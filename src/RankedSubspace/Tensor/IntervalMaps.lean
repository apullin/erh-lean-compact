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
end
