module

public import PolynomialFiltration.GeneratedPairings
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Valued.OppositePairings
public import Filtration.Partition.EntropyInputs
public import ShuktaDegree.LatticeDegrees
import Filtration.Valued.ConvolutionMoments
public import Ultraproduct.RankedSystems

/-! Develops rank-contracting interval maps, bounds quotient errors in filtration operations, and proves tensor identities under multiplicative rank. -/

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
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
theorem RankContractingSubspaceMap.app_comap_le_comap_app (π : RankContractingSubspaceMap M N) {ι κ : Type} [Fintype ι] [Fintype κ] t B :
    π.app ι (B.pullbackTensorValuation t) ≤ (π.app κ B).pullbackTensorValuation t :=
  SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 ((π.app_map_eq t _).symm.trans_le ((π.app κ).mono (SubspaceSystem.Sub.matrix_map_comap_le t B)))
private theorem RankContractingSubspaceMap.rank_preserving_hom_app_iSup (π : RankContractingSubspaceMap M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.subspace_hom_app_bot]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.subspace_hom_app_sup, ih]
private theorem RankContractingSubspaceMap.app_coordinate_product_le (π : RankContractingSubspaceMap M N) {J} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (coordinateProduct A) ≤ coordinateProduct A' := by
  unfold coordinateProduct
  exact le_iInf fun j ↦ ((π.app J).mono (iInf_le _ j)).trans
    ((π.app_comap_le_comap_app _ _).trans (SubspaceSystem.Sub.subspace_pullback_mono _ (h j)))
open DivisorFiltrationData SubspaceSystem in
/-- Containment of mapped input steps induces containment of the mapped generated transition spaces. -/
private theorem RankContractingSubspaceMap.app_generated_transition_le (π : RankContractingSubspaceMap M N) {k : ℕ} {D : DivisorFiltrationData M k} {D' : DivisorFiltrationData N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) e e' :
    π.app _ (D.divisorGeneratedFamily e e') ≤ D'.divisorGeneratedFamily e e' := by
  have hl : D'.divisorVanishingPolynomial = D.divisorVanishingPolynomial := by simp only [divisorVanishingPolynomial, hg, hR]
  have hAggregateEquality : D'.totalWindowRadius = D.totalWindowRadius := by simp only [totalWindowRadius, hR]
  unfold divisorGeneratedFamily
  rw [hl, hAggregateEquality]
  refine (π.app_comap_le_comap_app _ _).trans (Sub.subspace_pullback_mono _ ?_)
  unfold monomialGeneratedLevel
  rw [π.rank_preserving_hom_app_iSup]
  refine iSup_mono fun i ↦ ?_
  rw [π.app_map_eq]
  refine Sub.subspace_map_mono _ ?_
  unfold divisorConstrainedLevel
  refine le_iInf fun v ↦ ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.app_map_eq, hg, hR]
  exact Sub.subspace_map_mono _ (π.app_coordinate_product_le fun j ↦ hz v _)
private theorem exists_bounded_step_tails [Infinite K] {k} (D : DivisorFiltrationData M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : DivisorFiltrationData M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.divisorFiltration.evaluationFiber p = D.divisorFiltration.evaluationFiber p := by
  have hi : ∀ v, IsBoundedIntegralFiltration (D.z v) (R v) := fun v ↦ ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.pairwise_distinct_directions, D.z, R, hi⟩, rfl, rfl, rfl, fun p ↦ ?_⟩
  have e := generated_fiber_shift_of_embedding D ⟨D.g, D.det, D.pairwise_distinct_directions, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v ↦ ⟨1, (one_smul _ _).symm⟩) (fun v ↦ ValuedFiltration.ext (funext fun a ↦ by simp))
    (fun w hw ↦ (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact ValuedFiltration.ext (funext fun a ↦ by simp)
open DivisorFiltrationData in
/-- A rank-contracting subspace map that bounds the input steps also bounds the corresponding generated fiber steps. -/
theorem RankContractingSubspaceMap.app_generated_fiber_step_le [Infinite K] (π : RankContractingSubspaceMap M N) {k : ℕ} (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p} (hp : p ≠ 0) a :
    π.app Unit ((D.divisorFiltration.evaluationFiber p).step a) ≤ (D'.divisorFiltration.evaluationFiber p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := exists_bounded_step_tails D (R := fun v ↦ max (D.R v) (D'.R v)) fun v ↦ le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := exists_bounded_step_tails D' (R := fun v ↦ max (D.R v) (D'.R v)) fun v ↦ le_max_right _ _
  have hi : D₂.signedRelRank a = D₁.signedRelRank a := by simp only [signedRelRank, totalWindowRadius, R₁, R₂]
  rw [← f₁, ← f₂, generated_fiber_step_eq, generated_fiber_step_eq, divisor_generated_eval_eq_diagonal _ _ hp, divisor_generated_eval_eq_diagonal _ _ hp, hi,
    π.app_map_eq]
  exact SubspaceSystem.Sub.subspace_map_mono _ (π.app_generated_transition_le (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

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
  ⟨fun ι _ ↦ RankedSubspaceSystem.unitSubquotientProjection h ι, fun _ _ S x ↦ mem_interval_lift_iff h S x⟩
def transportData (A B : M.Sub Unit) (h : B ≤ A) ι [Fintype ι] :=
  (exists_interval_subspace_order_map A B h).choose ι
theorem interval_order_map_eq_system_map (A B : M.Sub Unit) (h : B ≤ A) ι [Fintype ι] : transportData A B h ι = RankedSubspaceSystem.unitSubquotientProjection h ι :=
  OrderHom.ext _ _ <| funext fun S ↦ CompleteRelativeRankSystem.injective_ranked_lift <| SubspaceSystem.Sub.ext fun x ↦
    ((exists_interval_subspace_order_map A B h).choose_spec ι S x).trans (mem_interval_lift_iff h S x).symm
open RankedSubspaceSystem in
theorem rank_interval_order_map_eq (A B : M.Sub Unit) (h : B ≤ A) {ι} [Fintype ι] (S : M.Sub ι) : subspaceRank (transportData A B h ι S) =
    subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ A) - subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ B) := by
  rw [interval_order_map_eq_system_map]
  exact (rank_unit_subquotient_projection h S).trans (by rw [coordinate_product_const_eq_pow_explicit, coordinate_product_const_eq_pow_explicit])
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
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ Sub.pow ι ⊤ := fun S ↦ by
    rw [Sub.subspace_coordinate_power_top]
    exact le_top
  refine ⟨⟨fun ι _ ↦ transportData ⊤ B le_top ι, fun S T ↦ ?_, fun t S ↦ ?_, fun {ι} _ _ _ hST ↦ ?_, fun ι _ ↦ ?_⟩,
    fun _ _ ↦ rfl⟩
  · simp only [interval_order_map_eq_system_map]
    exact unit_projection_sup_of_le_upper _ (top T)
  · simp only [interval_order_map_eq_system_map]
    exact unit_projection_matrix_map_of_le_upper _ t (top S)
  · simp only [rank_interval_order_map_eq, coordinate_product_const_eq_pow_explicit, Sub.subspace_coordinate_power_top, inf_top_eq]
    linarith [subspace_rank_mono (inf_le_inf_right (Sub.pow ι B) hST)]
  · simp only [interval_order_map_eq_system_map]
    exact unit_subquotient_projection_bot _ ι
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
  have hb := FiltrationDistanceBounds.dist_sq_map_box_le_dist_sq_loss (dist_interval_filtration_le ⊤ O le_top) (restrict_filtration_to_interval_smul ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := dist_interval_filtration_le ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (restrictFiltrationToInterval ⊤ O le_top x) (restrictFiltrationToInterval ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def IsUltrafilterTight {I : Type} (𝒰 : Ultrafilter I) {M : I → RankedSubspaceSystem.{0} K} (x : ∀ i, (M i).F) :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncateRange A) ≤ ε
def IsFiltrationUltralimit {I} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{0} K} {N : RankedSubspaceSystem.{0} K} (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) :=
  ∀ A : ℝ → (SubspaceSystem.indexedSubspaceProduct fun i ↦ (M i).toSubspaceSystem).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k ↦ w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta
namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- The rank of a filtration step is controlled by a shifted comparison step and the squared distance divided by the squared shift. -/
theorem step_rank_le_shift_add_dist_sq (x y : ValuedFiltration L) a {r} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (shift_sq_mul_rel_le_dist_sq x y a hr)
  have := val_le_val_of_le (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem eventually_dist_sq_div_lt {α X} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀} (hx : Tendsto x l (𝓝 x₀)) r {ε} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

/-- Pointwise inequalities between step ranks persist in the limits of two convergent filtration families. -/
theorem step_rank_le_of_tendsto {L' : Type*} [NormalizedCompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → ValuedFiltration L}
    {y : α → ValuedFiltration L'} {x₀} {y₀} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) a :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨b, hb, hbv⟩ := exists_left_step_val_approx y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((eventually_dist_sq_div_lt hx r (ε := ε / 3) (by positivity)).and
    (eventually_dist_sq_div_lt hy r (ε := ε / 3) (by positivity))).exists
  have e1 := step_rank_le_shift_add_dist_sq x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), step_rank_le_shift_add_dist_sq (y n) y₀ (a - r) hr]

private local instance step_rank_limit_upper_bound (x : ValuedFiltration L) : IsFiniteMeasure (jointSlopeMeasure x x) :=
  (exists_filtration_pair_measure x x).choose_spec.1

private local instance step_rank_limit_lower_bound (x : ValuedFiltration L) : IsFiniteMeasure x.slopeMeasure := by
  unfold slopeMeasure
  infer_instance

open Set in
private theorem law_real_Ici_eq_step_rank (x : ValuedFiltration L) a : x.slopeMeasure.real (Ici a) = val (x.step a) := by
  have h1 : (jointSlopeMeasure x x).real (Ici a ×ˢ Ici a) = val (x.step a ⊓ x.step a) :=
    (exists_filtration_pair_measure x x).choose_spec.2 a a
  rw [slopeMeasure, map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ,
    ← Ici_union_Iio (a := a), prod_union, measureReal_union
      (disjoint_prod.2 (.inr (Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, joint_slope_Ici_prod_Iio_eq_rel, rel, add_sub_cancel]

/-- Two limiting filtrations have equal laws if their approximating step ranks agree at every level. -/
theorem law_eq_of_tendsto_step_rank_eq {L'} [NormalizedCompleteValuedLattice L'] {α} {l : Filter α} [l.NeBot]
    {x : α → ValuedFiltration L}
    {y : α → ValuedFiltration L'} {x₀} {y₀} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.slopeMeasure = y₀.slopeMeasure := by
  refine Measure.ext_of_Ici _ _ fun a ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, law_real_Ici_eq_step_rank, law_real_Ici_eq_step_rank,
    le_antisymm (step_rank_le_of_tendsto hx hy (fun n b ↦ (h n b).le) a)
      (step_rank_le_of_tendsto hy hx (fun n b ↦ (h n b).ge) a)]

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
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  simp [smul_filtration_step ht, sub_div, ht]

private theorem dist_shift_shift_le (x : ValuedFiltration L) c d :
    dist (x.translateLevels c) (x.translateLevels d) ≤ |c - d| * √(totalValuation L) := by
  apply dist_le_of_mutual_translate_le (abs_nonneg _) <;> intro a <;> simp only [step_translate_levels] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

/-- Simultaneous convergence of filtrations and shift parameters implies convergence of their shifted filtrations. -/
theorem tendsto_filtration_shift {α} {l : Filter α} {x : α → ValuedFiltration L} {c : α → ℝ} {x₀}
    {c₀}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n ↦ (x n).translateLevels (c n)) l (𝓝 (x₀.translateLevels c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_triangle _ (x₀.translateLevels (c n)) _).trans
    (add_le_add (dist_translate_translate_eq (x n) x₀ (c n)).le (dist_shift_shift_le x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(totalValuation L)))

end ValuedFiltration
end Shukta
end
open scoped BigOperators Kronecker
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace DivisorProducts
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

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

theorem bot_tensor_subspace (T : M.Sub κ) : (⊥ : M.Sub ι).subspaceTensorBox T = ⊥ :=
  bot_unique fun _ hx ↦ (Submodule.mem_bot K).2 <| funext fun p ↦
    congrFun ((Submodule.mem_bot K).1 ((mem_subspaceTensorBox_iff.1 hx).1 p.2)) p.1

theorem tensor_subspace_swap (S : M.Sub ι) (T : M.Sub κ) : T.subspaceTensorBox S = (S.subspaceTensorBox T).pullbackTensorValuation (reindexMatrix K (Equiv.prodComm ι κ)) := by
  ext x
  rw [mem_pullback_reindex_matrix, mem_subspaceTensorBox_iff, mem_subspaceTensorBox_iff]
  exact And.comm

theorem tensor_swap_le_comap_iff {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.subspaceTensorBox S ≤ B.pullbackTensorValuation (reindexMatrix K (Equiv.prodComm ι κ)) ↔ S.subspaceTensorBox T ≤ B := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ (tensor_subspace_swap S T).trans_le (subspace_pullback_mono _ h)⟩
  have := mem_pullback_reindex_matrix.1 (h (show x ∘ Prod.swap ∈ (T.subspaceTensorBox S).1 from mem_subspaceTensorBox_iff.2 (mem_subspaceTensorBox_iff.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem kronecker_action_column (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) k' :
    (fun i' ↦ generated_subspace_action M.W (t ⊗ₖ t') x (i', k')) = generated_subspace_action M.W t (∑ k, t' k' k • fun i ↦ x (i, k)) := by
  funext i'
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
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

private theorem tensor_inf_ker_one_kronecker [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.subspaceTensorBox T ⊓ pullbackTensorValuation ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.subspaceTensorBox (T ⊓ pullbackTensorValuation t ⊥) := by
  ext x
  have hCoordinateFormula : ∀ i, generated_subspace_action M.W t (fun k ↦ x (i, k)) = fun k' ↦ generated_subspace_action M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i ↦ by simp [kronecker_action_row, Matrix.one_apply]
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspaceTensorBox_iff, mem_subspace_pullback, coe_subspace_bot, Submodule.mem_bot, hCoordinateFormula,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

/-- The tensor subspace of any two subspaces generated by the respective families has rank equal to the product of their ranks. -/
def HasMultiplicativeTensorRank (𝒰 𝒰' : Set (M.Sub Unit)) :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubspaceSystem.IsGeneratedSubspace 𝒰 ι S → SubspaceSystem.IsGeneratedSubspace 𝒰' κ T →
    subspaceRank (M := M) (S.subspaceTensorBox T) = subspaceRank S * subspaceRank T

namespace HasMultiplicativeTensorRank
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : HasMultiplicativeTensorRank 𝒰 𝒰')
include h

theorem symm : HasMultiplicativeTensorRank 𝒰' 𝒰 := fun _ _ _ _ S T hS hT ↦ by
  rw [tensor_subspace_swap T S, rank_reindex_subspace, h T S hT hS, mul_comm]

open SubspaceSystem in
/-- Under multiplicative tensor rank, mapping the first factor commutes with the subspace tensor construction. -/
theorem map_kronecker_one_eq_map_tensor [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : IsGeneratedSubspace 𝒰 ι S) (hT : IsGeneratedSubspace 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.subspaceTensorBox T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).subspaceTensorBox T := by
  refine eq_of_le_of_rank_ge ((map_kronecker_le_tensor_map S T t 1).trans_eq (by simp)) ?_
  have e₁ := rank_eq_matrix_image_add_kernel (t ⊗ₖ (1 : Matrix κ κ K)) (S.subspaceTensorBox T)
  rw [tensor_inf_ker_kronecker_one, h S T hS hT, h _ T (hS.inf ((IsGeneratedSubspace.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - subspaceRank T * rank_eq_matrix_image_add_kernel t S

open SubspaceSystem in
/-- Under multiplicative tensor rank, mapping the second factor commutes with the subspace tensor construction. -/
theorem map_one_kronecker_eq_tensor_map [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : IsGeneratedSubspace 𝒰 ι S) (hT : IsGeneratedSubspace 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.subspaceTensorBox T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.subspaceTensorBox (T.map t) := by
  refine eq_of_le_of_rank_ge ((map_kronecker_le_tensor_map S T 1 t).trans_eq (by simp)) ?_
  have e₁ := rank_eq_matrix_image_add_kernel ((1 : Matrix ι ι K) ⊗ₖ t) (S.subspaceTensorBox T)
  rw [tensor_inf_ker_one_kronecker, h S T hS hT, h S _ hS (hT.inf ((IsGeneratedSubspace.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - subspaceRank S * rank_eq_matrix_image_add_kernel t T

/-- For independently generated subspaces the Kronecker image equals the tensor of the two matrix images. -/
theorem map_kronecker_eq_tensor_map {S : M.Sub ι} {T : M.Sub κ} (hS : SubspaceSystem.IsGeneratedSubspace 𝒰 ι S) (hT : SubspaceSystem.IsGeneratedSubspace 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.subspaceTensorBox T).map (t ⊗ₖ t') = (S.map t).subspaceTensorBox (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← subspace_map_map_eq_mul,
    h.map_one_kronecker_eq_tensor_map hS hT, h.map_kronecker_one_eq_map_tensor hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

open SubspaceSystem in
/-- Multiplicative tensor rank ensures that the tensor construction distributes over joins of generated subspaces. -/
theorem sup_tensor_eq_sup {S S' : M.Sub ι} {T : M.Sub κ} (hS : IsGeneratedSubspace 𝒰 ι S) (hS' : IsGeneratedSubspace 𝒰 ι S')
    (hT : IsGeneratedSubspace 𝒰' κ T) : (S ⊔ S').subspaceTensorBox T = S.subspaceTensorBox T ⊔ S'.subspaceTensorBox T := by
  refine (eq_of_le_of_rank_ge (sup_le (tensor_subspace_mono le_sup_left le_rfl) (tensor_subspace_mono le_sup_right le_rfl)) ?_).symm
  have e₁ := subspace_rank_modular (S.subspaceTensorBox T) (S'.subspaceTensorBox T)
  rw [← inf_tensor_subspace, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination subspaceRank T * subspace_rank_modular S S' - e₁

theorem iSup_tensor_le_iSup {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, SubspaceSystem.IsGeneratedSubspace 𝒰 ι (S j))
    (hT : SubspaceSystem.IsGeneratedSubspace 𝒰' κ T) : subspaceTensorBox (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).subspaceTensorBox T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).subspaceTensorBox T ≤ s.sup fun j ↦ (S j).subspaceTensorBox T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bot_tensor_subspace]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.sup_tensor_eq_sup (hS j) (.generated_finset_sup s fun j _ ↦ hS j) hT]
    exact sup_le_sup_left ih _

open SubspaceSystem in
/-- A common upper bound for all pairwise tensors bounds the tensor of the two finite joins. -/
theorem iSup_tensor_iSup_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, IsGeneratedSubspace 𝒰 ι (S j)) (hT : ∀ j, IsGeneratedSubspace 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).subspaceTensorBox (T j') ≤ B) : subspaceTensorBox (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : IsGeneratedSubspace 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .generated_finset_sup _ fun j _ ↦ hT j
  refine (h.iSup_tensor_le_iSup hS hT').trans (iSup_le fun j ↦ tensor_swap_le_comap_iff.1 ?_)
  exact (h.symm.iSup_tensor_le_iSup hT (hS j)).trans (iSup_le fun j' ↦ tensor_swap_le_comap_iff.2 (hB j j'))
end HasMultiplicativeTensorRank

end DivisorProducts
end PolynomialFiltrations
end Shukta
end
open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace DivisorProducts
variable {A : Type} [CommRing A] {μ ι κ : Type}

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
  conv_rhs => rw [← HomogeneousPolynomialMatrices.sum_monomials_eq_of_degree_lt hf,
    ← HomogeneousPolynomialMatrices.sum_monomials_eq_of_degree_lt hf']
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
      (p * X ^ (k : ℕ)).degree < ((e : ℕ) : WithBot ℕ) :=
    (HomogeneousPolynomialMatrices.degree_mul_lt_add_of_nat_degree_le le_rfl (HomogeneousPolynomialMatrices.degree_X_pow_fin_lt k)).trans_le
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
      (HomogeneousPolynomialMatrices.degree_row_polynomial_basis_lt g i)
    (HomogeneousPolynomialMatrices.degree_row_polynomial_basis_lt g j) (fun _ ↦ rfl) (fun _ ↦ rfl)]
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
end PolynomialFiltrations
end Shukta
end
open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
namespace DivisorProducts
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

/-- Coefficient convolution maps the tensor of two step products into the product of the prescribed combined steps. -/
theorem coeff_conv_tensor_steps_le {U U' productSteps : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ productSteps (i + j)) (e e' n : ℕ) :
    ((coordinateProduct fun i : Fin e ↦ U i).subspaceTensorBox (coordinateProduct fun j : Fin e' ↦ U' j)).map (invariantPart K e e' n) ≤
      coordinateProduct fun r : Fin n ↦ productSteps r := by
  refine subspace_le_iff_coe_le.2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit ↦ x q) ∈ (productSteps (q.1 + q.2)).1 := fun q ↦
    subspace_le_iff_coe_le.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(mem_coordinate_product_iff _ _).1 ((mem_subspaceTensorBox_iff.1 hx).1 q.2) q.1, (mem_coordinate_product_iff _ _).1 ((mem_subspaceTensorBox_iff.1 hx).2 q.1) q.2⟩)
  refine (mem_coordinate_product_iff _ _).2 fun r ↦ ?_
  rw [show (fun _ : Unit ↦ generated_subspace_action M.W (invariantPart K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit ↦ x q from
    funext fun u ↦ by simp only [generated_subspace_action_apply, invariantPart, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ ↦ by split_ifs with hq <;> simp [hq, key q]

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
  rw [show min (d + 1) (2 * D.totalWindowRadius + 1) = min d (2 * D.totalWindowRadius) + 1 by omega,
    show n + 1 + 2 * D.totalWindowRadius = n + 2 * D.totalWindowRadius + 1 by omega]

/-- The global section space satisfies each of the prescribed local coefficient constraints. -/
private theorem sections_le_node_constraints (D : DivisorFiltrationData M k) v e :
    D.divisorConstrainedLevel e ≤ (coordinateProduct fun j : Fin e ↦ (D.z v).step (D.R v - j)).map (homogeneousSubstitutionMatrix (D.g v) e) :=
  iInf_le (fun w ↦ (coordinateProduct fun j : Fin e ↦ (D.z w).step (D.R w - j)).map (homogeneousSubstitutionMatrix (D.g w) e)) v

private theorem level_le_radius_sub_degree (D : DivisorFiltrationData M k) {a} {d} (h : D.signedRelRank a = d + 1) : a ≤ D.totalWindowRadius - d := by
  have : ⌈a⌉ ≤ (D.totalWindowRadius : ℤ) - d := by simp only [DivisorFiltrationData.signedRelRank] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem inf_le_tensor_diagonal_image (S T : M.Sub Unit) : S ⊓ T ≤ (S.subspaceTensorBox T).map (reindexMatrix K fun _ : Unit ↦ ((), ())) :=
  subspace_le_iff_coe_le.2 fun u hu ↦ mem_map_reindex_matrix.2
    ⟨fun _ ↦ u (), mem_subspaceTensorBox_iff.2 ⟨fun _ ↦ (Submodule.mem_inf.1 hu).1, fun _ ↦ (Submodule.mem_inf.1 hu).2⟩, rfl⟩

/-- Compatible divisor families have multiplicative tensor rank, generated steps, common coordinates, box-summed filtrations and added radii. -/
structure DivisorProductData (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : DivisorFiltrationData M k) : Prop where
  prod : HasMultiplicativeTensorRank 𝒰 𝒰'
  word : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰 Unit ((D.z v).step a)
  right_steps_generated : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace DivisorProductData
variable {D D' D'' : DivisorFiltrationData M k} (h : DivisorProductData 𝒰 𝒰' D D' D'')
include h

theorem totalWindowRadius : D''.totalWindowRadius = D.totalWindowRadius + D'.totalWindowRadius := by simp only [DivisorFiltrationData.totalWindowRadius, h.R, Finset.sum_add_distrib]

theorem divisorVanishingPolynomial : D''.divisorVanishingPolynomial = D.divisorVanishingPolynomial * D'.divisorVanishingPolynomial := by
  simp only [DivisorFiltrationData.divisorVanishingPolynomial, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem divisorConstrainedLevel (d d' : ℕ) : ((D.divisorConstrainedLevel (d + 1)).subspaceTensorBox (D'.divisorConstrainedLevel (d' + 1))).map (invariantPart K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.divisorConstrainedLevel (d + d' + 1) := by
  refine le_iInf fun v ↦ ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j ↦ by
    rw [h.z, h.R]
    exact (ValuedFiltration.step_inf_le_box_step_add _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (subspace_map_mono _ (tensor_subspace_mono (sections_le_node_constraints D v _) (h.g' ▸ sections_le_node_constraints D' v _))).trans ?_
  rw [← h.prod.map_kronecker_eq_tensor_map (is_generated_coordinate_product fun j ↦ h.word v _) (is_generated_coordinate_product fun j ↦ h.right_steps_generated v _), subspace_map_map_eq_mul,
    coeff_conv_mul_symm_power, ← subspace_map_map_eq_mul, h.g'']
  exact subspace_map_mono _ (coeff_conv_tensor_steps_le (U := fun i ↦ (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j ↦ (D'.z v).step ((D'.R v : ℝ) - j)) (productSteps := fun r ↦ (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem monomialGeneratedLevel {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.monomialGeneratedLevel (d + 1) (n + 1)).subspaceTensorBox (D'.monomialGeneratedLevel (d' + 1) (n' + 1))).map (invariantPart K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.monomialGeneratedLevel (d + d' + 1) (n + n' + 1) := by
  have hW := (D.divisor_families_are_generated h.word 0 (d + 1)).2
  have hW' := (D'.divisor_families_are_generated h.right_steps_generated 0 (d' + 1)).2
  simp only [DivisorFiltrationData.monomialGeneratedLevel]
  rw [subspace_map_le_iff_le_pullback]
  refine h.prod.iSup_tensor_iSup_le (fun i ↦ SubspaceSystem.IsGeneratedSubspace.map _ hW) (fun i ↦ SubspaceSystem.IsGeneratedSubspace.map _ hW') fun i i' ↦ ?_
  rw [← subspace_map_le_iff_le_pullback, ← h.prod.map_kronecker_eq_tensor_map hW hW', subspace_map_map_eq_mul,
    coeff_conv_mul_poly_matrices (by simp; omega) (by simp; omega), ← subspace_map_map_eq_mul, ← pow_add]
  exact (subspace_map_mono _ (h.divisorConstrainedLevel d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem divisorGeneratedFamily (d d' n n' : ℕ) :
    ((D.divisorGeneratedFamily (d + 1) (n + 1)).subspaceTensorBox (D'.divisorGeneratedFamily (d' + 1) (n' + 1))).map (invariantPart K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.divisorGeneratedFamily (d + d' + 1) (n + n' + 1) := by
  have hR := h.totalWindowRadius
  refine le_trans ?_ (D''.divisor_generated_monotone
    (show min d (2 * D.totalWindowRadius) + min d' (2 * D'.totalWindowRadius) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [saturated_sections_eq_comap D rfl rfl, saturated_sections_eq_comap D' rfl rfl, saturated_sections_eq_comap D'' (d := min d (2 * D.totalWindowRadius) + min d' (2 * D'.totalWindowRadius))
    (n := n + n') (m := min d (2 * D.totalWindowRadius) + min d' (2 * D'.totalWindowRadius)) (N := n + 2 * D.totalWindowRadius + (n' + 2 * D'.totalWindowRadius))
    (by omega) (by omega)]
  rw [← subspace_map_le_iff_le_pullback, subspace_map_map_eq_mul, h.divisorVanishingPolynomial, ← coeff_conv_mul_poly_matrices (clearing_poly_degree_add_lt D n) (clearing_poly_degree_add_lt D' n'), ← subspace_map_map_eq_mul]
  exact (subspace_map_mono _ ((map_kronecker_le_tensor_map _ _ _ _).trans (tensor_subspace_mono (subspace_map_le_iff_le_pullback.2 le_rfl) (subspace_map_le_iff_le_pullback.2 le_rfl)))).trans
    (h.monomialGeneratedLevel (by omega) (by omega))

theorem evaluationFiber {p} (hp : p ≠ 0) d d' :
    (D.saturatedDivisorFamily (d + 1)).evaluationFiber p ⊓ (D'.saturatedDivisorFamily (d' + 1)).evaluationFiber p ≤ (D''.saturatedDivisorFamily (d + d' + 1)).evaluationFiber p := by
  rw [D.divisor_generated_eval_eq_diagonal _ hp, D'.divisor_generated_eval_eq_diagonal _ hp, D''.divisor_generated_eval_eq_diagonal _ hp]
  refine (inf_le_tensor_diagonal_image _ _).trans ?_
  rw [← h.prod.map_kronecker_eq_tensor_map (D.divisor_families_are_generated h.word _ _).1 (D'.divisor_families_are_generated h.right_steps_generated _ _).1, subspace_map_map_eq_mul, ← eval_mul_coeff_conv,
    ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (h.divisorGeneratedFamily d d' d d')

theorem add_degree_step {p : K × K} (hp : p ≠ 0) a b :
    (D.divisorFiltration.evaluationFiber p).step a ⊓ (D'.divisorFiltration.evaluationFiber p).step b ≤ (D''.divisorFiltration.evaluationFiber p).step (a + b) := by
  rw [D.generated_fiber_step_eq, D'.generated_fiber_step_eq]
  rcases h1 : D.signedRelRank a with _ | d
  · simp [D.divisor_generated_eval_eq_diagonal 0 hp, D.divisor_generated_zero_eq_bot]
  rcases h2 : D'.signedRelRank b with _ | d'
  · simp [D'.divisor_generated_eval_eq_diagonal 0 hp, D'.divisor_generated_zero_eq_bot]
  have hc : D''.signedRelRank ((D''.totalWindowRadius : ℝ) - d - d') = d + d' + 1 := by
    rw [DivisorFiltrationData.signedRelRank, show ((D''.totalWindowRadius : ℝ) - d - d') = (((D''.totalWindowRadius : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.evaluationFiber hp d d').trans ?_
  rw [← hc, ← D''.generated_fiber_step_eq]
  exact (D''.divisorFiltration.evaluationFiber p).anti (by rw [h.totalWindowRadius]; push_cast; linarith [level_le_radius_sub_degree D h1, level_le_radius_sub_degree D' h2])

theorem add {p} (hp : p ≠ 0) : D''.divisorFiltration.evaluationFiber p = D.divisorFiltration.evaluationFiber p ⊞₂ D'.divisorFiltration.evaluationFiber p := by
  refine (ValuedFiltration.box_eq_of_step_inf_le_of_moment_le (h.add_degree_step hp) (le_of_eq ?_)).symm
  rw [D''.generated_fiber_mean_eq_sum hp, D.generated_fiber_mean_eq_sum hp, D'.generated_fiber_mean_eq_sum hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [h.z, ValuedFiltration.slope_moment_box_add]
end DivisorProductData

end DivisorProducts
end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubspaceSystem.IsGeneratedSubspace 𝒰 ι S → SubspaceSystem.IsGeneratedSubspace 𝒰' κ T →
    RankedSubspaceSystem.subspaceRank (M := M) (S.subspaceTensorBox T) = RankedSubspaceSystem.subspaceRank S * RankedSubspaceSystem.subspaceRank T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : DivisorFiltrationData M k)
    (hE : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰 Unit ((E.z v).step a)) (hPointwiseCompatibility : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) p (hp : p ≠ 0) :
    E''.divisorFiltration.evaluationFiber p = E.divisorFiltration.evaluationFiber p ⊞₂ E'.divisorFiltration.evaluationFiber p := by
  let D : DivisorFiltrationData M k := ⟨E''.g, E''.det, E''.pairwise_distinct_directions, E''.z, fun v ↦ E.R v + E'.R v,
    fun v ↦ by rw [hz v]; exact (E.int v).box (E'.int v)⟩
  have hs : DivisorProducts.DivisorProductData 𝒰 𝒰' E E' D :=
    { prod := fun _ _ _ _ S T hS hT ↦ h S T hS hT, word := hE, right_steps_generated := hPointwiseCompatibility, g' := hg.1, g'' := hg.2,
      z := hz, R := fun _ ↦ rfl }
  simpa [hs.add hp] using generated_fiber_shift_of_embedding D E'' (.refl _) 0 (fun _ ↦ ⟨1, by simp [D]⟩) (fun _ ↦ by simp [D])
    (fun w hw ↦ absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
end PolynomialFiltrations
end Shukta
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

end SubspaceSystem

namespace RankedSubspaceSystem.LatticeUltralimit
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{u} R}
  {N : RankedSubspaceSystem.{u} R}
  (U : LatticeUltralimit 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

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
end
