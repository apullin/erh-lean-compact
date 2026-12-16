module

public import RankedSubspace.Tensor.IntervalMaps
public import Filtration.Valued.StepComparisons
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import PolynomialFiltration.GradedSaturation
public import Filtration.Valued.ConvolutionMoments
public import Filtration.Valued.MeasuredCells
public import PolynomialFiltration.DivisorGeneration
public import Filtration.Valued.OppositePairings

/-! Proves that divisor sections and fiber steps commute with compatible ultralimits and develops matrix maps on chain residues. -/

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.PolynomialFiltrations
open MetricCone
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{0} K} {M' : RankedSubspaceSystem.{0} K}
  {U : RankedSubspaceSystem.LatticeUltralimit 𝒰 M M'} {C : ℝ}
/-- The filtration limit relation is characterized by taking the infimum of ultralimit steps over all smaller thresholds. -/
theorem is_filtration_limit_iff_steps {x : ∀ i, (M i).F} {y : M'.F} :
    IsFiltrationUltralimit U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.inducedValuation fun i => (x i).step b := by
  refine ⟨fun h a => h (fun b => SubspaceSystem.assembleSubspaces fun i => (x i).step b) (fun _ _ => SubspaceSystem.mem_assembled_subspaces_iff) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (SubspaceSystem.Sub.ext fun w => SubspaceSystem.mem_assembled_subspaces_iff.trans (hA b w).symm)
theorem IsFiltrationUltralimit.eq_of_same_limit_data {x : ∀ i, (M i).F} {y y' : M'.F} (h : IsFiltrationUltralimit U x y) (h' : IsFiltrationUltralimit U x y') : y = y' :=
  ValuedFiltration.ext (funext fun a => (is_filtration_limit_iff_steps.1 h a).trans (is_filtration_limit_iff_steps.1 h' a).symm)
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
  · exact biInf_le (fun b => U.inducedValuation fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.inducedValuation fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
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
  refine (biInf_le (fun b => U.inducedValuation fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.inducedValuation (funext fun i => ?_))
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
end Shukta.PolynomialFiltrations
end
end
end

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.PolynomialFiltrations
variable {K : Type} [Field K] {M N P : RankedSubspaceSystem.{0} K}

theorem coordinate_product_unit_const (A : M.Sub Unit) : (coordinateProduct fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (SubspaceSystem.Sub.ext fun x => SubspaceSystem.Sub.mem_subspace_pullback.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (generated_subspace_action_apply _ _ _).trans (by simp))

theorem matrix_action_compLeft_comm {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    generated_subspace_action W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ generated_subspace_action W t :=
  LinearMap.ext fun x => funext fun k => by simp [generated_subspace_action_apply, map_sum]

/-- The subspace morphism induced by a linear map preserving admissible subspaces and contracting relative ranks. -/
def RankContractingSubspaceMap.ofCompatibleLinearMap (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    RankContractingSubspaceMap M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  subspace_hom_app_sup A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [SubspaceSystem.Sub.coe_subspace_sup, SubspaceSystem.Sub.coe_subspace_sup, Submodule.map_sup]
    rfl
  app_map_eq t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← matrix_action_compLeft_comm, Submodule.map_comp]
    rfl
  nonexpansive {ι} _ A B h := by
    rw [← RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le h, ← RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _) (rel ι A B h)
  subspace_hom_app_bot ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [SubspaceSystem.Sub.coe_subspace_bot, SubspaceSystem.Sub.coe_subspace_bot, Submodule.map_bot]

section FourCycleFactorData
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem residue_lift_le_iff {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    SubspaceSystem.quotientLiftSubmodule A B S ≤ SubspaceSystem.quotientLiftSubmodule A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v statusFlagWeight using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext statusFlagWeight
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2


open Classical in
def blockResidueEvaluationMatrix (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem block_residue_action_slice {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => generated_subspace_action M.W (blockResidueEvaluationMatrix ι t) x (i, k)) = generated_subspace_action M.W t fun k => x (i, k) := by
  funext k
  simp only [generated_subspace_action_apply, blockResidueEvaluationMatrix, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

/-- The linear map on subquotients induced by a matrix taking the numerator and denominator subspaces into their respective targets. -/
private def inducedSubquotientMap {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.toCompleteRelativeRankSystem.subquotientSystem A B hBA (RankedSubspaceSystem.relative_rank_ne_top _ _)).W →ₗ[K] (M.toCompleteRelativeRankSystem.subquotientSystem P Q hQP (RankedSubspaceSystem.relative_rank_ne_top _ _)).W :=
  Submodule.mapQ _ _ ((generated_subspace_action M.W t).restrict fun _ hx => SubspaceSystem.Sub.subspace_le_iff_coe_le.1 hA (SubspaceSystem.Sub.mem_subspace_map.2 ⟨_, hx, rfl⟩))
    fun _ hx => SubspaceSystem.Sub.subspace_le_iff_coe_le.1 hB (SubspaceSystem.Sub.mem_subspace_map.2 ⟨_, hx, rfl⟩)

/-- A matrix respecting two pairs of nested subspaces induces a morphism of their subquotients with an explicit representative criterion. -/
theorem exists_induced_subquotient_morphism {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : RankContractingSubspaceMap (M.toCompleteRelativeRankSystem.subquotientSystem A B hBA (RankedSubspaceSystem.relative_rank_ne_top _ _)) (M.toCompleteRelativeRankSystem.subquotientSystem P Q hQP (RankedSubspaceSystem.relative_rank_ne_top _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ SubspaceSystem.quotientLiftSubmodule P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ SubspaceSystem.quotientLiftSubmodule A B T.1, ((fun k => x ((), k)) - generated_subspace_action M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := inducedSubquotientMap hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ SubspaceSystem.quotientLiftSubmodule P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ SubspaceSystem.quotientLiftSubmodule A B S, ∀ i, ((fun k => x (i, k)) - generated_subspace_action M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v statusFlagWeight using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext statusFlagWeight
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (SubspaceSystem.Sub.subspace_le_iff_coe_le.1 hQP (hxy i)) (SubspaceSystem.Sub.subspace_le_iff_coe_le.1 hA (SubspaceSystem.Sub.mem_subspace_map.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.toCompleteRelativeRankSystem.subquotientSystem A B hBA (RankedSubspaceSystem.relative_rank_ne_top _ _)).Sub ι),
      SubspaceSystem.quotientLiftSubmodule P Q (S.1.map (F.compLeft ι)) = ((CompleteRelativeRankSystem.lift S).map (blockResidueEvaluationMatrix ι t) ⊔ Q.replicateSubspace ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - generated_subspace_action M.W (blockResidueEvaluationMatrix ι t) y) (i, k)) = (fun k => x (i, k)) - generated_subspace_action M.W t fun k => y (i, k) :=
      fun y i => by rw [← block_residue_action_slice]; rfl
    rw [key, SubspaceSystem.Sub.coe_subspace_sup, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, SubspaceSystem.Sub.mem_subspace_map.2 ⟨y, hy, rfl⟩, _, SubspaceSystem.Sub.mem_replicate_subspace_iff.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ SubspaceSystem.Sub.mem_replicate_subspace_iff.1 hq i)⟩
  refine ⟨RankContractingSubspaceMap.ofCompatibleLinearMap F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [CompleteRelativeRankSystem.subquotient_rel_eq_lift_rel]
  calc _ = M.rel ((CompleteRelativeRankSystem.lift S).map (blockResidueEvaluationMatrix ι t) ⊔ Q.replicateSubspace ι) ((CompleteRelativeRankSystem.lift T).map (blockResidueEvaluationMatrix ι t) ⊔ Q.replicateSubspace ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.rel_sup_sup_le _ _ _).trans (M.rel_image_le_of_val_control _ _ _)
end FourCycleFactorData

end Shukta.PolynomialFiltrations
end
end
end

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.PolynomialFiltrations
open MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

/-- The representatives of a restricted subspace are precisely the elements of its intersection with the numerator joined with the denominator. -/
theorem mem_restricted_residue_iff (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ SubspaceSystem.quotientLiftSubmodule A B (transportData A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((exists_interval_subspace_order_map A B h).choose_spec Unit S x).trans (by rw [coordinate_product_unit_const, coordinate_product_unit_const])
theorem restrict_subspace_inf_left (S : M.Sub Unit) : transportData A B h Unit (S ⊓ A) = transportData A B h Unit S :=
  CompleteRelativeRankSystem.injective_ranked_lift (SubspaceSystem.Sub.ext fun x => ((mem_restricted_residue_iff A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (mem_restricted_residue_iff A B h S x).symm)
theorem restrict_subspace_top : transportData A B h Unit ⊤ = ⊤ := by rw [interval_order_map_eq_system_map]; exact RankedSubspaceSystem.unit_subquotient_projection_top h Unit
theorem restrict_subspace_bot : transportData A B h Unit ⊥ = ⊥ := by rw [interval_order_map_eq_system_map]; exact RankedSubspaceSystem.unit_subquotient_projection_bot h Unit
theorem restrict_filtration_step (x : M.F) (a : ℝ) : (restrictFiltrationToInterval A B h x).step a = transportData A B h Unit (x.step a) := IsValuedFiltration.filtration_action_step2 _ a
/-- Restricting a filtration to a subquotient preserves its closed support bound. -/
theorem restrict_preserves_support {x : M.F} {R : ℝ} (hx : x.HasPrimeSupportInClosedInterval R) : (restrictFiltrationToInterval A B h x).HasPrimeSupportInClosedInterval R :=
  ⟨fun a ha => by rw [restrict_filtration_step, hx.low a ha, restrict_subspace_top],
    fun a ha => by rw [restrict_filtration_step, hx.high a ha, restrict_subspace_bot]⟩
end Res

section Chain
variable (C : M.FiniteSubspaceChain)

/-- Membership in the lifted chain residue is characterized by the corresponding subquotient condition at each chain position. -/
theorem mem_chain_residue_iff (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ SubspaceSystem.quotientLiftSubmodule _ _ (C.associatedGradedSubspace Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.exists_rank_preserving_graded_map Unit).choose_spec.2.2 S x).trans (by simp only [SubspaceSystem.Sub.subspace_pow_unit_eq])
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
    by_cases hj : j' = j
    · subst hj; simpa [chain_coordinate_matrix_apply] using hy
    · simp only [chain_coordinate_matrix_apply, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (chainCoordinateMatrix K j) ≤ SubspaceSystem.Sub.indexedSubspaceProduct fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => exists_induced_subquotient_morphism bot_le C.chain_lower_product_le_upper (chainCoordinateMatrix K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun hImageUpperBound j => le_trans (residue_lift_le_iff.1 fun x hx => ?_) hImageUpperBound, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (mem_restricted_residue_iff _ _ _ S y).1 hy
    refine (mem_chain_residue_iff C S x).2 fun j' => ?_
    have hd := SubspaceSystem.Sub.mem_indexed_subspace_product.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - generated_subspace_action M.W (chainCoordinateMatrix K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [chain_coordinate_matrix_apply]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [chain_coordinate_matrix_apply, hj] using hd)
  · refine residue_lift_le_iff.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_chain_residue_iff C S x).1 hx j)
    have gradedSlice : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        SubspaceSystem.quotientLiftSubmodule _ _ H.1 := by
      intro j; refine residue_lift_le_iff.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (mem_restricted_residue_iff _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), SubspaceSystem.Sub.mem_indexed_subspace_product.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [chain_coordinate_matrix_apply, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [chain_coordinate_matrix_apply, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => gradedSlice j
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

theorem mem_uncurry_submodule_iff {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ uncurrySubmodule A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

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
  simp only [mem_uncurry_submodule_iff, Submodule.mem_comap, replicated_matrix_action]

/-- Flattening a submodule commutes with matrix images after replication of the matrix on the extra coordinate. -/
theorem uncurry_submodule_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    uncurrySubmodule (A.map (generated_subspace_action (κ → W) t)) = (uncurrySubmodule A).map (generated_subspace_action W (replicatedMatrix κ t)) := by
  ext x
  simp only [mem_uncurry_submodule_iff, Submodule.mem_map]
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

theorem mem_flat_symm_iff {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.finitePower κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (mem_flat_iff (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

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
  rw [replicateSubspaceInFinitePower, mem_flat_symm_iff, Sub.mem_indexed_subspace_product]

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
end Shukta
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta

/-- If an integrable function integrates to zero on all upper rectangles, it remains orthogonal to integrable measurable functions of the coordinates. -/
theorem integral_mul_eq_zero_of_upper_rect {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (second_filtration_is_integral : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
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
  refine eq_zero_of_ae_zero_left_continuous ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((continuous_cone_pairing.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (tendsto_unit_step_nhdsWithin_left y a)

/-- The law of a scaled filtration is the pushforward of its original law by scalar multiplication. -/
theorem law_smul_eq_map (c : ℝ≥0) (x : ValuedFiltration L) : (c • x).slopeMeasure = x.slopeMeasure.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (slope_measure_eq_of_real_Ici (c • x) (μ := x.slopeMeasure.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul_cone_point, zero_filtration_step]
    by_cases ha : a ≤ 0 <;> simp [ha, slope_measure_real_univ, totalValuation, NormalizedCompleteValuedLattice.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, slope_measure_real_Ici, smul_filtration_step hc]

theorem jointMeasure_eq_prod_of_indep {x y : ValuedFiltration L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    jointSlopeMeasure x y = x.slopeMeasure.prod y.slopeMeasure := by
  refine (joint_slope_measure_eq_of_rectangle x y (μ := x.slopeMeasure.prod y.slopeMeasure) fun a b => ?_)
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
      profile_measurable := fun hz => hz.1
      memLp := fun hz => hz.2.1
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
  Sub.subspace_le_iff_coe_le.mpr fun _ hx => mem_iff_apply_unit_mem.mpr (h _ (mem_iff_apply_unit_mem.mp hx))

theorem mem_unit_inf_iff : w ∈ (U ⊓ V).unitSubmodule ↔ w ∈ U.unitSubmodule ∧ w ∈ V.unitSubmodule := by
  rw [mem_unit_submodule_const_iff, Sub.coe_subspace_inf, Submodule.mem_inf]; rfl

theorem mem_unit_sup_iff_exists_add : w ∈ (U ⊔ V).unitSubmodule ↔ ∃ a ∈ U.unitSubmodule, ∃ b ∈ V.unitSubmodule, a + b = w := by
  rw [mem_unit_submodule_const_iff, Sub.coe_subspace_sup, Submodule.mem_sup]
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
  rw [mem_unit_submodule_const_iff, Sub.mem_endomorphism_image_iff]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, statusFlagWeight, e⟩ => ⟨_, statusFlagWeight, funext fun _ => e⟩⟩

end Sub
end SubspaceSystem

end Shukta
end
end
end

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- The subspace of a real filtration at the given integer threshold. -/
def integerStep (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem integer_step_antitone (z : M.F) : Antitone (integerStep z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem integer_step_eq_top_of_le_neg_radius {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) {m : ℤ} (hm : m ≤ -R) : integerStep z m = ⊤ :=
  top_unique (h.2.1.symm.le.trans (z.anti (by exact_mod_cast hm)))
theorem integer_step_eq_bot_of_radius_lt {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) {m : ℤ} (hm : (R : ℤ) < m) : integerStep z m = ⊥ := by
  have hm' : (R : ℤ) + 1 ≤ m := Int.add_one_le_iff.2 hm
  exact eq_bot_iff.2 ((z.anti (by exact_mod_cast hm')).trans h.2.2.le)

private theorem coordinate_product_unit (A : M.Sub Unit) : (coordinateProduct fun _ : Unit => A) = A :=
  Subtype.ext (Submodule.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩)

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
    Sub.endomorphismImage (c.exists_idempotent_of_opposite_steps.choose m) (⊤ : M.Sub Unit) ≤ Sub.endomorphismPreimage (gradedProjector c l) ⊥ :=
  le_of_unit_submodule_le fun _ hw => by
    obtain ⟨v, -, rfl⟩ := mem_unit_submodule_end_image_iff.1 hw
    exact mem_unit_bot_iff.2 (grade_component_other_eq_zero c h v)

variable {c} {m : ℤ} {w : M.W}
/-- Membership in an integer filtration step is equivalent to vanishing of all lower grade components. -/
theorem mem_step_iff_lower_components_zero : w ∈ (integerStep c.z m).unitSubmodule ↔ ∀ l < m, uniformEventProb c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : integerStep c.z m ≤ Sub.endomorphismPreimage (gradedProjector c l) ⊥ := by
      rw [integerStep, c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => projector_range_le_other_kernel c (by omega)
    exact mem_unit_bot_iff.1 (unit_submodule_mono hle h)
  · rw [← sum_fiber_dens_eq_one c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge i m with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact unit_submodule_mono (integer_step_antitone c.z hi) (grade_component_mem_step c i w)
/-- Membership in an opposite integer step is equivalent to vanishing of all higher grade components. -/
theorem mem_opposite_iff_upper_components_zero : w ∈ (integerStep c.z' (-m)).unitSubmodule ↔ ∀ l > m, uniformEventProb c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : integerStep c.z' (-m) ≤ Sub.endomorphismPreimage (gradedProjector c l) ⊥ := by
      rw [integerStep, Int.cast_neg, c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => projector_range_le_other_kernel c (by omega)
    exact mem_unit_bot_iff.1 (unit_submodule_mono hle h)
  · rw [← sum_fiber_dens_eq_one c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge m i with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact unit_submodule_mono (integer_step_antitone c.z' (neg_le_neg hi)) (grade_component_mem_opposite c i w)

/-- Equality of every grade component within the support interval implies equality of the vectors. -/
theorem eq_of_grade_components_eq {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → uniformEventProb c l w = uniformEventProb c l w') : w = w' := by
  rw [← sum_fiber_dens_eq_one c w, ← sum_fiber_dens_eq_one c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
theorem component_eq_zero_above_radius (h : (c.R : ℤ) < m) (w : M.W) : uniformEventProb c m w = 0 := by
  have hw := grade_component_mem_step c m w
  rwa [integer_step_eq_bot_of_radius_lt c.int h, mem_unit_bot_iff] at hw
theorem component_eq_zero_below_radius (h : m < -(c.R : ℤ)) (w : M.W) : uniformEventProb c m w = 0 := by
  have hw := grade_component_mem_opposite c m w
  rwa [integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral (by omega), mem_unit_bot_iff] at hw

/-- A vector lying in the next filtration step and the current opposite step must vanish. -/
theorem eq_zero_of_mem_next_and_opposite (h : w ∈ (integerStep c.z (m + 1)).unitSubmodule) (h' : w ∈ (integerStep c.z' (-m)).unitSubmodule) : w = 0 :=
  eq_of_grade_components_eq (c := c) fun l _ _ => by
    rw [map_zero]
    rcases lt_or_ge l (m + 1) with hl | hl
    exacts [mem_step_iff_lower_components_zero.1 h l hl, mem_opposite_iff_upper_components_zero.1 h' l (by omega)]
/-- Subtracting the current grade component of a step vector leaves a vector in the next filtration step. -/
theorem sub_component_mem_next_step (h : w ∈ (integerStep c.z m).unitSubmodule) : w - uniformEventProb c m w ∈ (integerStep c.z (m + 1)).unitSubmodule :=
  mem_step_iff_lower_components_zero.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | hSideCondition
    · rw [grade_component_idempotent, sub_self]
    · rw [grade_component_other_eq_zero c hSideCondition, mem_step_iff_lower_components_zero.1 h l (by omega), sub_zero]
/-- Subtracting the current grade component of an opposite step vector leaves a vector in the preceding opposite step. -/
theorem sub_component_mem_prev_opposite (h : w ∈ (integerStep c.z' (-m)).unitSubmodule) : w - uniformEventProb c m w ∈ (integerStep c.z' (-(m - 1))).unitSubmodule :=
  mem_opposite_iff_upper_components_zero.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | hSideCondition
    · rw [grade_component_idempotent, sub_self]
    · rw [grade_component_other_eq_zero c hSideCondition, mem_opposite_iff_upper_components_zero.1 h l (by omega), sub_zero]

theorem grade_component_eq_self_of_mem (h : w ∈ (integerStep c.z m).unitSubmodule) (h' : w ∈ (integerStep c.z' (-m)).unitSubmodule) : uniformEventProb c m w = w :=
  eq_of_grade_components_eq (c := c) fun l _ _ => by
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
  simp only [coordinate_product_unit, integerStep, Int.cast_add, Int.cast_one, Int.cast_neg]

/-- The grade component of a vector belonging to both the subspace and the corresponding filtration step lies in the graded subspace. -/
theorem component_mem_graded_subspace {S : M.Sub Unit} (h : w ∈ S.unitSubmodule) (h' : w ∈ (integerStep c.z m).unitSubmodule) : uniformEventProb c m w ∈ (c.localAssociatedGradedSubspace Unit S).unitSubmodule := by
  rw [graded_subspace_eq_iSup]
  refine unit_submodule_mono (le_iSup (fun m : ℤ => ((S ⊓ integerStep c.z m) ⊔ integerStep c.z (m + 1)) ⊓ integerStep c.z' (-m)) m)
    (mem_unit_inf_iff.2 ⟨mem_unit_sup_iff_exists_sub.2 ⟨w, mem_unit_inf_iff.2 ⟨h, h'⟩, ?_⟩, grade_component_mem_opposite c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (sub_component_mem_next_step h')

end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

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

/-- Inserting a leading zero preserves membership in the corresponding transformed jet space. -/
theorem cons_zero_mem_jets_iff {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.jetFiber g (n + 1)).1 ↔ x ∈ (𝔟.jetFiber g n).1 := by
  rw [← 𝔟.jet_fiber_comap_X_pow hg n 1, mem_subspace_pullback, matrix_action_X_pow_one_eq_cons]

/-- When the new initial step is trivial, increasing length and threshold gives the image under multiplication by the variable. -/
theorem filtered_jets_succ_eq_shift_image (h : s (N + 1) = ⊥) :
    rowBasisProductSubspace 𝔟 s g (n + 1) (N + 1) = (rowBasisProductSubspace 𝔟 s g n N).map (polynomialMulMatrix (X ^ 1) n (n + 1)) := by
  refine subspace_eq_of_mem_iff fun y => ?_
  simp only [rowBasisProductSubspace, mem_subspace_map, mem_subspace_inf_iff, mem_step_window_iff, matrix_action_X_pow_one_eq_cons]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (mem_subspace_bot_iff.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(cons_zero_mem_jets_iff 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(cons_zero_mem_jets_iff 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

/-- Truncating the extended filtered jet space recovers the original space when the discarded coefficient has unrestricted filtration step. -/
theorem trunc_filtered_jets_succ (h : s (N - n) = ⊤) :
    (rowBasisProductSubspace 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = rowBasisProductSubspace 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine subspace_eq_of_mem_iff fun y => ?_
  rw [mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [rowBasisProductSubspace, mem_subspace_inf_iff, mem_step_window_iff] at hx ⊢
    rw [← 𝔟.trunc_map_jet_fiber_eq hg ht, mem_subspace_map]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [matrix_action_trunc_eq_ite ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [rowBasisProductSubspace, mem_subspace_inf_iff, mem_step_window_iff, ← 𝔟.trunc_map_jet_fiber_eq hg ht, mem_subspace_map] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, mem_subspace_inf_iff.2 ⟨hx, mem_step_window_iff.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [matrix_action_trunc_eq_ite ht] at this

/-- The filtered jet rank is unchanged by a simultaneous length and threshold increase with trivial new initial step. -/
theorem rank_filtered_jets_shift (h : s (N + 1) = ⊥) : RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g (n + 1) (N + 1)) = RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g n N) :=
  by
  have hk : pullbackTensorValuation (polynomialMulMatrix (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine subspace_eq_of_mem_iff fun x => ?_
    simp only [mem_subspace_pullback, mem_subspace_bot_iff, matrix_action_X_pow_one_eq_cons]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [filtered_jets_succ_eq_shift_image 𝔟 s hg h, RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (polynomialMulMatrix (X ^ 1) n (n + 1)) (rowBasisProductSubspace 𝔟 s g n N), hk, inf_bot_eq,
    RankedSubspaceSystem.subspace_rank_bot, add_zero]

/-- An unrestricted final coefficient increases the filtered jet rank by the fiber rank. -/
theorem rank_filtered_jets_succ (h : s (N - n) = ⊤) : RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g (n + 1) N) = RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g n N) + 𝔟.endomorphismRank :=
  by
  have ht := Nat.le_succ n
  have hw : pullbackTensorValuation (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ truncateAtLevel s (n + 1) N := by
    intro x hx
    rw [mem_subspace_pullback, mem_subspace_bot_iff, matrix_action_trunc_eq_ite ht] at hx
    refine mem_step_window_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (trunc K n (n + 1)) (rowBasisProductSubspace 𝔟 s g (n + 1) N)
  have hFirstDerivedBound := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (trunc K n (n + 1)) (𝔟.jetFiber g (n + 1))
  rw [trunc_filtered_jets_succ 𝔟 s hg h] at e2
  rw [𝔟.trunc_map_jet_fiber_eq hg ht, 𝔟.rank_jet_fiber hg, 𝔟.rank_jet_fiber hg] at hFirstDerivedBound
  simp only [rowBasisProductSubspace, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at hFirstDerivedBound
  linarith

/-- With both boundary conditions satisfied, the rank difference between consecutive filtered jet levels equals the fiber rank. -/
theorem rank_filtered_jets_sub_eq_fiber_rank (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g (n + 1) N) - RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g (n + 1) (N + 1)) = 𝔟.endomorphismRank := by
  rw [rank_filtered_jets_shift 𝔟 s hg h₀, rank_filtered_jets_succ 𝔟 s hg h₁]
  ring

end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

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
  SubspaceSystem.Sub.subspace_map_mono _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem mem_next_step_window_iff {x : Fin n → M.W} :
    x ∈ (truncateAtLevel (integerStep c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (integerStep c.z (N - i + 1)).unitSubmodule := by
  rw [mem_step_window_iff]; simp only [add_sub_right_comm]

private theorem proj_eq_zero_of_mem_next_window {x : Fin n → M.W} (hx : x ∈ (truncateAtLevel (integerStep c.z) n (N + 1)).1) (i : Fin n) :
    uniformEventProb c (N - i) (x i) = 0 :=
  mem_step_iff_lower_components_zero.1 (mem_next_step_window_iff.1 hx i) _ (lt_add_one _)

private theorem proj_eq_self_of_mem_grade_window {d : Fin n → M.W} (hd : d ∈ (diagonalEmbedding c n N).1) (i : Fin n) :
    uniformEventProb c (N - i) (d i) = d i := by
  have h : d i ∈ (integerStep c.z (N - i) ⊓ integerStep c.z' (-(N - i))).unitSubmodule := mem_step_window_iff.1 hd i
  exact grade_component_eq_self_of_mem (SubspaceSystem.Sub.mem_unit_inf_iff.1 h).1 (SubspaceSystem.Sub.mem_unit_inf_iff.1 h).2

private theorem projected_mem_grade_window (x : Fin n → M.W) : (fun i : Fin n => uniformEventProb c (N - i) (x i)) ∈ (diagonalEmbedding c n N).1 := by
  unfold diagonalEmbedding
  exact mem_step_window_iff.2 fun i => SubspaceSystem.Sub.mem_unit_inf_iff.2 ⟨grade_component_mem_step c _ _, grade_component_mem_opposite c _ _⟩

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
  rw [lead, SubspaceSystem.Sub.mem_unit_matrix_image_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := SubspaceSystem.Sub.mem_subspace_inf_iff.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := SubspaceSystem.Sub.mem_subspace_sup_iff.1 hy
    refine ⟨s, hs, ?_⟩
    rw [sum_row_matrix_apply, ← leading_sum_eq_sum_of_grade_window hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, proj_eq_zero_of_mem_next_window hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => uniformEventProb c (N - i) (x i), SubspaceSystem.Sub.mem_subspace_inf_iff.2 ⟨SubspaceSystem.Sub.mem_subspace_sup_iff.2
      ⟨x, hx, _, neg_mem (sub_projected_mem_next_window (hS hx)), by abel⟩, projected_mem_grade_window x⟩, ?_⟩
    rw [sum_row_matrix_apply]
    rfl

/-- The leading subspace rank equals the original rank minus the rank of its intersection with the next step window. -/
theorem rank_lead_eq_rank_sub : RankedSubspaceSystem.subspaceRank (lead c n N S) =
    RankedSubspaceSystem.subspaceRank S - RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ truncateAtLevel (integerStep c.z) n (N + 1)) := by
  have hKernelCondition : (S ⊔ truncateAtLevel (integerStep c.z) n (N + 1)) ⊓ diagonalEmbedding c n N ⊓ SubspaceSystem.Sub.pullbackTensorValuation (sumRowMatrix K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (SubspaceSystem.Sub.subspace_le_iff_mem_imp.2 fun y hy => SubspaceSystem.Sub.mem_subspace_bot_iff.2 ?_)
    obtain ⟨hT, h0⟩ := SubspaceSystem.Sub.mem_subspace_inf_iff.1 hy
    have hd := (SubspaceSystem.Sub.mem_subspace_inf_iff.1 hT).2
    have hs : ∑ j, y j = 0 := (sum_row_matrix_apply (K := K) y).symm.trans (congrFun (SubspaceSystem.Sub.mem_subspace_bot_iff.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← proj_eq_self_of_mem_grade_window hd i, ← proj_leading_sum, leading_sum_eq_sum_of_grade_window hd, hs, map_zero]
  have hinf : (S ⊔ truncateAtLevel (integerStep c.z) n (N + 1)) ⊓ diagonalEmbedding c n N ⊓ truncateAtLevel (integerStep c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (SubspaceSystem.Sub.subspace_le_iff_mem_imp.2 fun y hy => SubspaceSystem.Sub.mem_subspace_bot_iff.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := SubspaceSystem.Sub.mem_subspace_inf_iff.1 hy
    rw [← proj_eq_self_of_mem_grade_window (SubspaceSystem.Sub.mem_subspace_inf_iff.1 hT).2 i]
    exact proj_eq_zero_of_mem_next_window hy i
  have hsup : (S ⊔ truncateAtLevel (integerStep c.z) n (N + 1)) ⊓ diagonalEmbedding c n N ⊔ truncateAtLevel (integerStep c.z) n (N + 1) =
      S ⊔ truncateAtLevel (integerStep c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine SubspaceSystem.Sub.subspace_le_iff_mem_imp.2 fun x hx => SubspaceSystem.Sub.mem_subspace_sup_iff.2 ⟨fun i => uniformEventProb c (N - i) (x i),
      SubspaceSystem.Sub.mem_subspace_inf_iff.2 ⟨SubspaceSystem.Sub.mem_subspace_sup_iff.2 ⟨x, hx, _, neg_mem (sub_projected_mem_next_window (hS hx)), by abel⟩,
        projected_mem_grade_window x⟩, _, sub_projected_mem_next_window (hS hx), by abel⟩
  have h1 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (sumRowMatrix K n) ((S ⊔ truncateAtLevel (integerStep c.z) n (N + 1)) ⊓ diagonalEmbedding c n N)
  have h2 := RankedSubspaceSystem.subspace_rank_modular ((S ⊔ truncateAtLevel (integerStep c.z) n (N + 1)) ⊓ diagonalEmbedding c n N) (truncateAtLevel (integerStep c.z) n (N + 1))
  have h3 := RankedSubspaceSystem.subspace_rank_modular S (truncateAtLevel (integerStep c.z) n (N + 1))
  rw [hKernelCondition, RankedSubspaceSystem.subspace_rank_bot] at h1
  rw [hsup, hinf, RankedSubspaceSystem.subspace_rank_bot] at h2
  rw [lead]
  linarith
omit hS

/-- Two leading subspaces agree when their vectors have exactly the same realizations as leading sums. -/
private theorem lead_eq_of_leading_sum_iff {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ truncateAtLevel (integerStep c.z) n N) (hA' : A' ≤ truncateAtLevel (integerStep c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, leadingSum c n N x = w) ↔ ∃ x ∈ A'.1, leadingSum c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (SubspaceSystem.Sub.le_of_unit_submodule_le fun w hw => (mem_lead_iff_exists_leading_sum hA').2 ((h w).1 ((mem_lead_iff_exists_leading_sum hA).1 hw)))
    (SubspaceSystem.Sub.le_of_unit_submodule_le fun w hw => (mem_lead_iff_exists_leading_sum hA).2 ((h w).2 ((mem_lead_iff_exists_leading_sum hA').1 hw)))

private theorem leading_sum_cons_zero (x : Fin n → M.W) :
    leadingSum c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = leadingSum c n N x := by
  rw [leadingSum, leadingSum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

/-- Truncation preserves the leading sum when the removed coordinate lies below the grading support. -/
private theorem leading_sum_trunc (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    leadingSum c n N (generated_subspace_action M.W (trunc K n (n + 1)) y) = leadingSum c (n + 1) N y := by
  rw [matrix_action_trunc_eq_ite (Nat.le_succ n), leadingSum, leadingSum, Fin.sum_univ_castSucc, Fin.val_last,
      component_eq_zero_below_radius h, add_zero]
  rfl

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

/-- Above the upper support bound, simultaneously increasing the jet length and threshold leaves the leading subspace unchanged. -/
private theorem lead_filtered_jets_shift (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (rowBasisProductSubspace 𝔟 (integerStep c.z) g (n + 1) (N + 1)) =
        lead c n N (rowBasisProductSubspace 𝔟 (integerStep c.z) g n N) := by
  refine lead_eq_of_leading_sum_iff (filtered_jets_le_step_window 𝔟 _) (filtered_jets_le_step_window 𝔟 _) fun w => ?_
  rw [filtered_jets_succ_eq_shift_image 𝔟 (integerStep c.z) hg (integer_step_eq_bot_of_radius_lt c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [matrix_action_X_pow_one_eq_cons, leading_sum_cons_zero]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [matrix_action_X_pow_one_eq_cons, leading_sum_cons_zero]⟩

/-- Extending the jet length beyond the lower support bound leaves the leading subspace unchanged. -/
private theorem lead_filtered_jets_extend (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (rowBasisProductSubspace 𝔟 (integerStep c.z) g (n + 1) N) = lead c n N (rowBasisProductSubspace 𝔟 (integerStep c.z) g n N) := by
  refine lead_eq_of_leading_sum_iff (filtered_jets_le_step_window 𝔟 _) (filtered_jets_le_step_window 𝔟 _) fun w => ?_
  rw [← trunc_filtered_jets_succ 𝔟 (integerStep c.z) hg (integer_step_eq_top_of_le_neg_radius c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, leading_sum_trunc h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (leading_sum_trunc h y).symm⟩

/-- Every jet window containing the full supported grading interval yields the canonical leading fiber. -/
theorem lead_eq_leading_fiber_of_bounds (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (rowBasisProductSubspace 𝔟 (integerStep c.z) g n N) =
    leadingFiber 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [lead_filtered_jets_shift 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [lead_filtered_jets_extend 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SaturatedGradedFamily M}

/-- A graded piece consists of the coordinate values of constrained lifts modulo the next filtration step. -/
theorem mem_graded_piece_iff {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.shiftedMeet g z R j).unitSubmodule ↔ ∃ x ∈ (𝔟.jetFiber g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (integerStep z (R - i + if i < j then 1 else 0)).unitSubmodule) ∧
        w - x j ∈ (integerStep z (R - j + 1)).unitSubmodule := by
  unfold SaturatedGradedFamily.shiftedMeet
  simp only [mem_unit_sup_iff_exists_sub, mem_unit_matrix_image_iff, mem_subspace_inf_iff, mem_coordinate_product_iff, mem_iff_apply_unit_mem, matrix_action_pi_component, integerStep, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩


theorem graded_piece_le_filtration_step (𝔟 : SaturatedGradedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.shiftedMeet g z R j ≤ integerStep z (R - j) := by
  refine le_of_unit_submodule_le fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := mem_graded_piece_iff.1 hw
  have h := add_mem (by simpa using hx j)
      (unit_submodule_mono (integer_step_antitone z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

/-- Specialization is the supremum of the graded pieces intersected with the corresponding opposite steps. -/
theorem cell_specialization_eq_iSup (𝔟 : SaturatedGradedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) :
    𝔟.gradedJetEvaluation g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.shiftedMeet g c.z c.R j ⊓ integerStep c.z' (-(c.R - j)) := by
  unfold SaturatedGradedFamily.gradedJetEvaluation
  congr 1
  funext j
  rw [integerStep]
  congr 2
  push_cast
  ring

variable {c : IntegralOppositePair M}

/-- Membership in the filtered image is equivalent to admitting a lift with the specified step constraints. -/
theorem mem_filtered_image_iff {w : M.W} : w ∈ (leadingFiber 𝔟 g c).unitSubmodule ↔ ∃ x ∈ (𝔟.jetFiber g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (integerStep c.z (c.R - i)).unitSubmodule) ∧ leadingSum c _ c.R x = w := by
  unfold leadingFiber
  rw [mem_lead_iff_exists_leading_sum (filtered_jets_le_step_window 𝔟 (integerStep c.z))]
  simp only [rowBasisProductSubspace, mem_subspace_inf_iff, mem_step_window_iff]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem graded_inf_le_swapped_retract (j : Fin (2 * c.R + 1)) :
    𝔟.shiftedMeet g c.z c.R j ⊓ integerStep c.z' (-(c.R - j)) ≤ (swap c).localAssociatedGradedSubspace Unit (leadingFiber 𝔟 g c) := by
  rw [graded_subspace_eq_iSup]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (le_of_unit_submodule_le fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := mem_unit_inf_iff.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := mem_graded_piece_iff.1 hwc
  have hUniformPointwiseBound : ∀ i : Fin (2 * c.R + 1), x i ∈ (integerStep c.z (c.R - i)).unitSubmodule := fun i =>
    unit_submodule_mono (integer_step_antitone c.z (by split_ifs <;> omega)) (hi i)
  have statusFlagWeight : leadingSum c _ c.R x ∈ (integerStep c.z' (-(c.R - j))).unitSubmodule := by
    unfold leadingSum
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (integerStep c.z (c.R - i + 1)).unitSubmodule := by simpa [hij] using hi i
      rw [mem_step_iff_lower_components_zero.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact unit_submodule_mono (integer_step_antitone c.z' (by omega)) (grade_component_mem_opposite c _ _)
  have hProjectionEq : uniformEventProb c (c.R - j) (leadingSum c _ c.R x) = w := by
    have h := mem_step_iff_lower_components_zero.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [proj_leading_sum, ← h, grade_component_eq_self_of_mem (unit_submodule_mono (graded_piece_le_filtration_step 𝔟 g c.z j) hwc) hw']
  have hd : w - leadingSum c _ c.R x ∈ (integerStep c.z' (-((c.R : ℤ) - j - 1))).unitSubmodule := by
    have h := neg_mem (sub_component_mem_prev_opposite statusFlagWeight)
    rwa [hProjectionEq, neg_sub (leadingSum c _ c.R x)] at h
  refine mem_unit_inf_iff.2 ⟨mem_unit_sup_iff_exists_sub.2 ⟨_, mem_unit_inf_iff.2 ⟨mem_filtered_image_iff.2 ⟨x, hx, hUniformPointwiseBound, rfl⟩, statusFlagWeight⟩, ?_⟩, ?_⟩
  · show _ ∈ (integerStep c.z' _).unitSubmodule
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (integerStep c.z _).unitSubmodule
    rw [neg_neg]
    exact unit_submodule_mono (graded_piece_le_filtration_step 𝔟 g c.z j) hwc

private theorem swapped_retract_le_specialization : (swap c).localAssociatedGradedSubspace Unit (leadingFiber 𝔟 g c) ≤ 𝔟.gradedJetEvaluation g c := by
  rw [graded_subspace_eq_iSup, cell_specialization_eq_iSup]
  refine iSup_le fun m => ?_
  show ((leadingFiber 𝔟 g c ⊓ integerStep c.z' m) ⊔ integerStep c.z' (m + 1)) ⊓ integerStep c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral hm, integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [integer_step_eq_bot_of_radius_lt c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (le_of_unit_submodule_le fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := mem_unit_inf_iff.1 hw
  obtain ⟨v, statusFlagWeight, hwv⟩ := mem_unit_sup_iff_exists_sub.1 hw
  obtain ⟨hFirstMembership, hSecondMembership⟩ := mem_unit_inf_iff.1 statusFlagWeight
  obtain ⟨x, hx, hUniformPointwiseBound, rfl⟩ := mem_filtered_image_iff.1 hFirstMembership
  have hImageInOppositeStep : leadingSum c _ c.R x ∈ (integerStep c.z' (-(c.R - j))).unitSubmodule := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine mem_unit_inf_iff.2 ⟨mem_graded_piece_iff.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : uniformEventProb c (c.R - i) (x i) = 0 := by
        rw [← proj_leading_sum (c := c) (N := c.R) x i]
        exact mem_opposite_iff_upper_components_zero.1 hImageInOppositeStep _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using sub_component_mem_next_step (hUniformPointwiseBound i)
    · simpa using hUniformPointwiseBound i
  · refine mem_step_iff_lower_components_zero.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [mem_step_iff_lower_components_zero.1 hwz l (by omega), mem_step_iff_lower_components_zero.1 (hUniformPointwiseBound j) l hl]
    · have h1 := mem_opposite_iff_upper_components_zero.1 (show w - leadingSum c _ c.R x ∈ (integerStep c.z' (-((c.R : ℤ) - j - 1))).unitSubmodule by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, proj_leading_sum] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem hSecondMembership (unit_submodule_mono (integer_step_antitone c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2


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


end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem cell_specialization_mono {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) :
    𝔟.gradedJetEvaluation g c ≤ upperGradedFamily.gradedJetEvaluation g c := by
  unfold SaturatedGradedFamily.gradedJetEvaluation SaturatedGradedFamily.shiftedMeet
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (SubspaceSystem.Sub.subspace_map_mono _ (inf_le_inf_right _ (SaturatedGradedFamily.jet_fiber_mono h g _))) _

private theorem product_subspace_map_coordinate {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (coordinateProduct A).map (tensorFunctional K n j) = A j := by
  refine le_antisymm (le_of_unit_submodule_le fun w hw => ?_) (le_of_unit_submodule_le fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_unit_matrix_image_iff.1 hw
    rw [matrix_action_pi_component]; exact (mem_coordinate_product_iff A x).1 hx j
  · refine mem_unit_matrix_image_iff.2
      ⟨Pi.single j w, (mem_coordinate_product_iff A _).2 fun i => ?_, by rw [matrix_action_pi_component, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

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
  simp only [integerStep, hz, ValuedFiltration.step_translate_levels, Int.cast_sub]

omit hz in
private theorem opposite_step_eq_of_shift (k : ℤ) : integerStep c'.z' k = integerStep c.z' (k + m) := by
  simp only [integerStep, hz', ValuedFiltration.step_translate_levels, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem step_product_eq_of_index_eq {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    truncateAtLevel s n N = truncateAtLevel s' n N' := by
  unfold truncateAtLevel; congr 1; funext i; exact h i

/-- Opposite shifts of the two cell filtrations preserve the filtered image for an invertible matrix. -/
theorem filtered_image_eq_of_opposite_shifts (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) : leadingFiber 𝔟 g c' = leadingFiber 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : leadingFiber 𝔟 g c' = leadingFiber 𝔟 g c := by
    rw [← lead_eq_leading_fiber_of_bounds 𝔟 hg h₀ h₁, ← lead_eq_leading_fiber_of_bounds 𝔟 hg h₂ h₃]
    have e (k : ℤ) : truncateAtLevel (integerStep c'.z) n k = truncateAtLevel (integerStep c.z) n (k - m) :=
      step_product_eq_of_index_eq fun i => by rw [forward_step_eq_of_shift hz]; congr 1; ring
    have e₃ : diagonalEmbedding c' n N = diagonalEmbedding c n (N - m) :=
      step_product_eq_of_index_eq fun i => by simp only [forward_step_eq_of_shift hz, opposite_step_eq_of_shift hz']; ring_nf
    unfold lead rowBasisProductSubspace; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem swapped_cell_retract_eq_of_shifts (S : M.Sub Unit) : (swap c').localAssociatedGradedSubspace Unit S = (swap c).localAssociatedGradedSubspace Unit S := by
  rw [graded_subspace_eq_iSup, graded_subspace_eq_iSup]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, forward_step_eq_of_shift hz, opposite_step_eq_of_shift hz']
  ring_nf

theorem cell_specialization_eq_of_shifts (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) : 𝔟.gradedJetEvaluation g c' = 𝔟.gradedJetEvaluation g c := by
  rw [cell_specialization_eq_swapped_retract, cell_specialization_eq_swapped_retract, filtered_image_eq_of_opposite_shifts hz hz' hg, swapped_cell_retract_eq_of_shifts hz hz']
end Cells

theorem cell_specialization_eq_of_steps_eq (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) {c c' : IntegralOppositePair M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.gradedJetEvaluation g c' = 𝔟.gradedJetEvaluation g c :=
  cell_specialization_eq_of_shifts (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟


section TriangularAction
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem triangular_action_sub_diag_mem (h : ∀ k < i, y k ∈ U) : generated_subspace_action M.W T y i - T i i • y i ∈ U := by
  rw [generated_subspace_action_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem triangular_action_mem (h : ∀ k ≤ i, y k ∈ U) : generated_subspace_action M.W T y i ∈ U := by
  simpa using U.add_mem (triangular_action_sub_diag_mem hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end TriangularAction

private theorem sym_power_apply_of_lower_triangular {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    homogeneousSubstitutionMatrix τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (rowLinearPolynomial τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : rowLinearPolynomial τ 0 = C (τ 0 0) * X := by simp [rowLinearPolynomial, h]
  simp only [homogeneousSubstitutionMatrix, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem graded_piece_lower_triangular_mul_le {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : SaturatedGradedFamily M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.shiftedMeet (τ * g) z R j ≤ 𝔟.shiftedMeet g z R j :=
        by
  have hTransformNondegenerate : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold SaturatedGradedFamily.shiftedMeet
  refine sup_le ?_ le_sup_right
  have hmono := SaturatedGradedFamily.chart_trunc_images_monotone 𝔟 hTransformNondegenerate (2 * R + 1)
  rw [SaturatedGradedFamily.jetFiber, inf_comm, NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed hmono.directed_le, RankedSubspaceSystem.matrix_map_iSup]
  refine iSup_le fun e => (SubspaceSystem.Sub.subspace_map_mono _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine le_of_unit_submodule_le fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := mem_unit_matrix_image_iff.1 hw
  set T := homogeneousSubstitutionMatrix τ (e + (2 * R + 1)) with hTransformDef
  replace ha : generated_subspace_action M.W (homogeneousSubstitutionMatrix g _) (generated_subspace_action M.W T a) ∈ (𝔟.b _).1 := by rwa [generated_action_apply_apply_eq_mul, ← homogeneous_substitution_matrix_mul]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [hTransformDef, sym_power_apply_of_lower_triangular h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with hCoefficientDef
  have hc : c ≠ 0 := by
    simp [hCoefficientDef, hTransformDef, sym_power_apply_of_lower_triangular h, coeff_zero_eq_eval_zero, rowLinearPolynomial, hτ]
  have hx : ∀ i : Fin (2 * R + 1), generated_subspace_action M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [matrix_action_trunc_eq_ite hE]
  have hCoordinateConstraints : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).unitSubmodule :=
    fun i => by rw [← hx]; exact (mem_coordinate_product_iff _ _).1 hxD i
  have realizeFiltration : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), generated_subspace_action M.W (trunc K _ _) (generated_subspace_action M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).unitSubmodule := fun i => by
    rw [matrix_action_trunc_eq_ite hE]; beta_reduce
    refine triangular_action_mem hT fun k hk => ?_
    exact unit_submodule_mono (z.anti (realizeFiltration k i hk)) (hCoordinateConstraints ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : generated_subspace_action M.W T a J - c • a J ∈ (z.step (R - j + 1)).unitSubmodule := by
    refine triangular_action_sub_diag_mem hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := hCoordinateConstraints ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact unit_submodule_mono (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : generated_subspace_action M.W (trunc K _ _) (generated_subspace_action M.W T a) ∈ (𝔟.jetFiber g (2 * R + 1)).1 := by
    rw [SaturatedGradedFamily.jetFiber]
    exact SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (le_iSup (fun e' => ((𝔟.b e').pullbackTensorValuation (homogeneousSubstitutionMatrix g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (SubspaceSystem.Sub.mem_subspace_map.2 ⟨_, SubspaceSystem.Sub.mem_subspace_pullback.2 ha, rfl⟩)
  unfold SaturatedGradedFamily.shiftedMeet
  rw [matrix_action_pi_component, hx]
  refine mem_unit_sup_iff_exists_sub.2 ⟨generated_subspace_action M.W (tensorFunctional K _ j) (c⁻¹ • generated_subspace_action M.W (trunc K _ _) (generated_subspace_action M.W T a)) (),
    mem_unit_matrix_image_iff.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (mem_coordinate_product_iff _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [matrix_action_pi_component, Pi.smul_apply, matrix_action_trunc_eq_ite hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

/-- Cell specialization depends only on the projective class of the first row of the invertible coordinate matrix. -/
theorem specialization_eq_of_first_row_smul (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M) : 𝔟.gradedJetEvaluation g' c = 𝔟.gradedJetEvaluation g c := by
  have upperTriangularBound {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (statusFlagWeight : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.shiftedMeet v c.z c.R j ≤ 𝔟.shiftedMeet u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have hWitnessSideConditions : (v * u⁻¹) 0 1 = 0 := by
      have hComponentIdentity : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [hComponentIdentity, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have hMatrixDetNeZero : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using graded_piece_lower_triangular_mul_le hWitnessSideConditions hMatrixDetNeZero hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold SaturatedGradedFamily.gradedJetEvaluation
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (upperTriangularBound hg hg' h j) (upperTriangularBound hg' hg h' j))

end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)

private theorem hom_app_coordinate_product {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (coordinateProduct A) = coordinateProduct (M := N) fun j => φ.app Unit (A j) := by
  simp only [coordinateProduct, ← Finset.inf_univ_eq_iInf, SubspaceSystem.Hom.subspace_hom_app_finset_inf]
  exact Finset.inf_congr rfl fun j _ => φ.app_pullback_eq _ _

private theorem rank_preserving_hom_app_iSup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, SubspaceSystem.Hom.subspace_hom_app_finset_sup]

/-- Cell specialization commutes with rank preserving morphisms. -/
theorem cell_specialization_hom (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (c' : IntegralOppositePair N)
    (hz : c'.z = RankedSubspaceSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = RankedSubspaceSystem.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).gradedJetEvaluation g c' = φ.app Unit (𝔟.gradedJetEvaluation g c) := by
  have hR : IsBoundedIntegralFiltration (RankedSubspaceSystem.mapFiltration φ hφ c.z) c.R :=
    ⟨fun a => by simp only [RankedSubspaceSystem.map_filtration_step, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [cell_specialization_eq_of_steps_eq hg _ (c := ⟨_, _, c.R, RankedSubspaceSystem.opposite_map_filtration φ hφ c.opposite_pairs, hR⟩) hz hz', SaturatedGradedFamily.gradedJetEvaluation,
      SaturatedGradedFamily.gradedJetEvaluation, rank_preserving_hom_app_iSup]
  refine iSup_congr fun j => ?_
  simp only [SaturatedGradedFamily.shiftedMeet, φ.subspace_hom_app_inf, φ.subspace_hom_app_sup, φ.app_map_eq, hom_app_coordinate_product, SaturatedGradedFamily.hom_jet_fiber _ φ hφ,
      RankedSubspaceSystem.map_filtration_step]
end Hom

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

private theorem stride_matrix_action_apply {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : generated_subspace_action M.W (residueCoordinateMatrix K q r e) x j = x k := by
  rw [generated_subspace_action_apply, Finset.sum_eq_single k (fun i _ hi => by
    simp [residueCoordinateMatrix, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [residueCoordinateMatrix, h]

private theorem stride_sample_mem_of_mem_pull (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (GradedSubspaceFamily.pull q (𝔟.jetFiber g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.jetFiber g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : GradedSubspaceFamily.pull q (𝔟.jetFiber g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← SaturatedGradedFamily.trunc_map_jet_fiber_eq 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [matrix_action_trunc_eq_ite hn]
  exact stride_matrix_action_apply x _ (f i) (by simp [hf])

/-- Specializing a pulled family in a scaled cell agrees with specialization at the forward image of the point. -/
theorem cell_specialization_pull (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M) (Λ : IsAdmissibleReindexing K) (s : OnePoint K) :
    (𝔟.pull Λ).gradedJetEvaluation (projectiveChartMatrix s) (c.smul Λ.q) = 𝔟.gradedJetEvaluation (projectiveChartMatrix (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (projectiveChartMatrix t).det ≠ 0 := fun t => by simp [projective_chart_det_eq_one]
  have hq := Λ.q_pos
  refine RankedSubspaceSystem.eq_of_le_of_rank_ge ?_ (by rw [rank_cell_specialization (hg _), rank_cell_specialization (hg _), (𝔟.frobenius_pull_degree_defect Λ).1])
  rw [cell_specialization_eq_iSup, cell_specialization_eq_iSup]
  refine iSup_le fun j => Sub.le_of_unit_submodule_le fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := mem_graded_piece_iff.1 hw.1
  have hs : w ∈ (integerStep ((Λ.q : ℝ≥0) • c.z') _).unitSubmodule := hw.2
  have h1 := Sub.unit_submodule_mono (graded_piece_le_filtration_step _ _ _ j) hw.1
  dsimp only [IntegralOppositePair.smul] at hxj hs h1
  rw [SaturatedGradedFamily.frobenius_pull_jet_fiber] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [IntegralOppositePair.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := stride_sample_mem_of_mem_pull (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have hSelectedIndex : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.unit_submodule_mono (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.mem_unit_inf_iff.2 ⟨mem_graded_piece_iff.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [IntegralOppositePair.smul] at this
      rwa [replicated_step_at_div_index c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [hSelectedIndex]
      rwa [replicated_step_at_div_index c.int hq (c.R - j' + 1)] at hxj
    · rwa [replicated_step_at_div_index c.second_filtration_is_integral hq (-(c.R - j'))] at hs
  ·
    rw [replicated_step_at_div_index c.int hq (c.R - j' - 1 + 1)] at h1
    rw [replicated_step_at_div_index c.second_filtration_is_integral hq (-(c.R - j' - 1))] at hs
    exact eq_zero_of_mem_next_and_opposite h1 hs ▸ zero_mem _

end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M)

theorem cell_retract_pairing_compatible (y : M.F) : FlatLocus c.z c.z' (c.inducedRankedMorphism.actOnFiltration2 y) :=
  c.opposite_pairs.is_split_along_iff_flat_locus.1 fun a => by rw [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2]; exact c.associated_graded_compatible _

theorem box_cell_retract_compatible (y : M.F) : ValuedFiltration.IsSplitAlongFiltration c.z c.z' (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') :=
  c.opposite_pairs.is_split_along_box (c.opposite_pairs.is_split_along_iff_flat_locus.2 (cell_retract_pairing_compatible c y)) c.opposite_pairs.is_split_along_opposite_right

theorem integral_map_rank_hom {y : M.F} {S : ℕ} (hy : IsBoundedIntegralFiltration y S) : IsBoundedIntegralFiltration (c.inducedRankedMorphism.actOnFiltration2 y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.inducedRankedMorphism.image_top_eq_top Unit
  · rw [hy.2.2]; exact c.associated_graded_bot Unit

variable {n : ℕ} {N L : ℤ}

private theorem rank_of_cell_compatible_subspace {U : M.Sub Unit} (hU : ValuedFiltration.IsSplitElement c.z c.z' U) :
    RankedSubspaceSystem.subspaceRank (M := M) (leadingFiber 𝔟 g c ⊓ U) ≤ RankedSubspaceSystem.subspaceRank (M := M) (𝔟.gradedJetEvaluation g c ⊓ U) := by
  rw [← (swap c).associated_graded_rank_eq Unit, cell_specialization_eq_swapped_retract]
  refine RankedSubspaceSystem.subspace_rank_mono (le_inf ((swap c).associated_graded_monotone Unit inf_le_left) ?_)
  exact ((swap c).associated_graded_monotone Unit inf_le_right).trans ((swap c).associated_graded_eq_of_compatible (balanced_swap_iff.2 hU)).le

omit hg in
private theorem step_product_le_of_cutoff_gap {y y' : M.F} {S S' : ℕ} (hy : IsBoundedIntegralFiltration y S) (hy' : IsBoundedIntegralFiltration y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : truncateAtLevel (integerStep y) n N ≤ truncateAtLevel (integerStep y') n N' :=
  step_window_mono fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [integer_step_eq_top_of_le_neg_radius hy' h']; exact le_top
    · rw [integer_step_eq_bot_of_radius_lt hy (by omega)]; exact bot_le

include hg

/-- Advancing the cutoff by one in the interior range decreases the filtered rank by the family rank. -/
private theorem rank_drop_succ_cutoff (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g n N) - RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g n (N + 1)) = 𝔟.endomorphismRank := by
  have e : rowBasisProductSubspace 𝔟 (integerStep c.z) g n N ⊓ truncateAtLevel (integerStep c.z) n (N + 1) = rowBasisProductSubspace 𝔟 (integerStep c.z) g n (N + 1) := by
    rw [rowBasisProductSubspace, rowBasisProductSubspace, inf_assoc, inf_eq_right.2 (step_window_succ_le (integer_step_antitone _) n N)]
  rw [← e, ← rank_lead_eq_rank_sub (filtered_jets_le_step_window 𝔟 _), lead_eq_leading_fiber_of_bounds 𝔟 hg h₀ h₁, rank_leading_fiber 𝔟 hg]

/-- Within the allowed index range, shifting the cutoff decreases rank by the shift length times the family rank. -/
private theorem rank_drop_over_shift_eq_mul (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g n N) - RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g n (N + D)) = D * 𝔟.endomorphismRank := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [rank_drop_succ_cutoff hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem rank_cell_leading_piece (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    RankedSubspaceSystem.subspaceRank (M := M) (rowBasisProductSubspace 𝔟 (integerStep y) g n L ⊓ truncateAtLevel (integerStep c.z) n N) -
        RankedSubspaceSystem.subspaceRank (M := M) (rowBasisProductSubspace 𝔟 (integerStep y) g n L ⊓ truncateAtLevel (integerStep c.z) n (N + 1)) ≤
      RankedSubspaceSystem.subspaceRank (M := M) (𝔟.gradedJetEvaluation g c ⊓ integerStep (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') (L - N)) := by
  have hY : rowBasisProductSubspace 𝔟 (integerStep y) g n L ⊓ truncateAtLevel (integerStep c.z) n N ≤ truncateAtLevel (integerStep c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (step_window_succ_le (integer_step_antitone _) n N), ← inf_assoc, ← rank_lead_eq_rank_sub hY]
  refine (RankedSubspaceSystem.subspace_rank_mono (le_inf ?_ ?_)).trans (rank_of_cell_compatible_subspace 𝔟 c (box_cell_retract_compatible c y _))
  · rw [← lead_eq_leading_fiber_of_bounds 𝔟 hg h₀ h₁]
    exact lead_subspace_mono (inf_le_inf_right _ inf_le_left)
  · refine SubspaceSystem.Sub.le_of_unit_submodule_le fun v statusFlagWeight => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff_exists_leading_sum hY).1 statusFlagWeight
    have hy := mem_step_window_iff.1 ((inf_le_left.trans (filtered_jets_le_step_window 𝔟 (integerStep y))) hx)
    have hz := mem_step_window_iff.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := ValuedFiltration.step_inf_le_box_step_add (c.inducedRankedMorphism.actOnFiltration2 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact SubspaceSystem.Sub.unit_submodule_mono h ⟨component_mem_graded_subspace (hy i) (hz i), grade_component_mem_opposite c _ _⟩

/-- For an integrally bounded filtration, the local pairing difference is bounded by the pairing with the cell specialization. -/
theorem pairing_sub_le_of_bounded_steps {y : M.F} {S : ℕ} (hy : IsBoundedIntegralFiltration y S) :
    𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g c.z ≤ conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.gradedJetEvaluation g c
  set w := c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z'
  have hw : IsBoundedIntegralFiltration w D := ((integral_map_rank_hom c hy).box c.second_filtration_is_integral).mono (by omega)
  have level_pairing_eq_scaled_value : ∀ {x : M.F} {P : ℕ}, IsBoundedIntegralFiltration x P → P ≤ T →
      𝔟.asymptoticJetPairing g x = RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 (integerStep x) g (2 * T) T) - T * 𝔟.endomorphismRank := fun hx hP => by
    rw [SaturatedGradedFamily.slope_pairing_eq_at_cutoff hg 𝔟 (hx.mono hP), SaturatedGradedFamily.finiteJetPairing, local_steps_eq_step_window]; rfl
  rw [level_pairing_eq_scaled_value hy (by omega), level_pairing_eq_scaled_value c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    RankedSubspaceSystem.subspaceRank (M := M) (rowBasisProductSubspace 𝔟 (integerStep y) g (2 * T) T ⊓ truncateAtLevel (integerStep c.z) (2 * T) ((T : ℤ) - D + k))
  have hObjectiveNonneg : f 0 = RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 (integerStep y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((filtered_jets_le_step_window 𝔟 (integerStep y)).trans
      (step_product_le_of_cutoff_gap hy c.int (N := T) (N' := T - D) (by omega)))]
  have basisIndexFintype : f (2 * D) = RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g (2 * T) (T + D)) := by
    simp only [f, rowBasisProductSubspace]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (step_product_le_of_cutoff_gap c.int hy (by omega))]
  have binomialLayer : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ RankedSubspaceSystem.subspaceRank (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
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
    rw [← Real.sqrt_sq (radial_norm_nonneg _), ValuedFiltration.radial_norm_unit_step_sq, RankedSubspaceSystem.lattice_val_eq_subspace_rank, SaturatedGradedFamily.rank_jet_fiber 𝔟 hg]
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
  simp only [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2, ValuedFiltration.step_discretize_levels, ValuedFiltration.step_translate_levels]

omit hg in
private theorem bounded_steps_shift_round_truncate (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsBoundedIntegralFiltration (((y.truncateRange A).translateLevels θ).discretizeLevels 1 0 one_pos) (A + 1) := by
  have hA := ValuedFiltration.bounded_support_truncate_range y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [ValuedFiltration.step_discretize_levels, ValuedFiltration.step_translate_levels]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem cell_pairing_box_eq_add (y : M.F) : conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') =
    (SaturatedGradedFamily.const (𝔟.gradedJetEvaluation g c)).asymptoticJetPairing g (c.inducedRankedMorphism.actOnFiltration2 y) + conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) c.z' := by
  rw [SaturatedGradedFamily.const_slope_pairing_eq hg]
  exact FlatLocus.pairing_sum_le_pairing_box c.opposite_pairs.symm (cell_retract_pairing_compatible c y).symm (cell_specialization_compatible 𝔟 g c).symm

private theorem truncated_pairing_sub_le_cell_pairing (y : M.F) (A : ℕ) :
    𝔟.asymptoticJetPairing g (y.truncateRange A) - 𝔟.asymptoticJetPairing g c.z ≤
      conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 (y.truncateRange A) ⊞₂ c.z') := by
  have i₁ := (monotone_pairing_shift_round hg 𝔟 (y.truncateRange A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (monotone_pairing_shift_round hg (SaturatedGradedFamily.const (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 (y.truncateRange A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) c.z'))) fun θ hθ => by
      rw [← cell_retract_comm_shift_round, ← cell_pairing_box_eq_add hg 𝔟 c]
      exact pairing_sub_le_of_bounded_steps hg 𝔟 c (bounded_steps_shift_round_truncate y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← SaturatedGradedFamily.slope_pairing_eq_integral_slices hg,
    ← SaturatedGradedFamily.slope_pairing_eq_integral_slices hg] at h
  rw [cell_pairing_box_eq_add hg 𝔟 c]
  simpa using h

/-- The local pairing difference is bounded by the pairing of the specialized family with the retracted test filtration convolved with the opposite cell filtration. -/
theorem pairing_sub_le_cell_specialization (y : M.F) :
    𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g c.z ≤ conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') := by
  set φ := 𝔟.gradedJetEvaluation g c
  set k := √𝔟.endomorphismRank + radialNorm (ValuedFiltration.unitStep φ)
  have bound : ∀ A : ℕ, 𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g c.z - conePairing (ValuedFiltration.unitStep φ) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') ≤
      k * dist y (y.truncateRange A) := fun A => by
    have h₁ := local_pairing_sub_le_norm_mul_dist hg 𝔟 y (y.truncateRange A)
    have h₂ := truncated_pairing_sub_le_cell_pairing hg 𝔟 c y A
    rw [cell_pairing_box_eq_add hg 𝔟 c, SaturatedGradedFamily.const_slope_pairing_eq hg] at h₂ ⊢
    have h₃ := cone_pairing_sub_le_norm_mul_dist (ValuedFiltration.unitStep φ) (c.inducedRankedMorphism.actOnFiltration2 (y.truncateRange A)) (c.inducedRankedMorphism.actOnFiltration2 y)
    have h₄ := c.inducedRankedMorphism.lipschitz_filtration_morphism.dist_le_mul (y.truncateRange A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.truncateRange A)] at h₄
    nlinarith [radial_norm_nonneg (ValuedFiltration.unitStep φ)]
  have lim := (ValuedFiltration.tendsto_dist_truncate_nat y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end
