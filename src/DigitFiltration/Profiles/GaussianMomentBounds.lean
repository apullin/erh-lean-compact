module

public import DigitFiltration.Profiles.LogarithmicMeasure
public import PolynomialFiltration.CellSpecialization
public import Filtration.Valued.ConvolutionMoments
import RankedSubspace.IndependentSublattices
import RankedSubspace.ConstraintRealization

/-! Derives Gaussian even-moment bounds for weighted digit sums and controls shifted stabilizer projections and interval restrictions. -/

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem IsDigitWeight.profile_value_bound {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ ↦ (γ μ : ℝ)) 2 m := by
  obtain ⟨ϱ, hϱ⟩ := h.2
  exact MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ
    ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ ↦ by simpa using hϱ ⟨μ, hμ, rfl⟩)
theorem isDigitWeight_simpleFunc (f : SimpleFunc ℝ ℝ≥0) : IsDigitWeight p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩
open Set SimpleFunc in
/-- Every digit weight admits nonnegative simple-function approximations whose squared integral error tends to zero under a finite measure supported on the prime interval. -/
theorem IsDigitWeight.exists_simpleFunc_weight_L2_approx {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : ∃ f : ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n ↦ ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 0) := by
  let f := approxOn γ h.1 univ 0 (mem_univ _)
  refine ⟨f, (by simp : ∫ μ, ((γ μ : ℝ) - γ μ) ^ 2 ∂m = 0) ▸
    tendsto_integral_of_dominated_convergence
    (fun μ ↦ (γ μ : ℝ) ^ 2) (fun n ↦ by have := h.1; fun_prop) (h.profile_value_bound hm).integrable_sq
    (fun n ↦ Eventually.of_forall fun μ ↦ ?_)
    (Eventually.of_forall fun μ ↦ ((NNReal.continuous_coe.tendsto _).comp
      (tendsto_approxOn h.1 (mem_univ (0 : ℝ≥0)) (x := μ) (by simp))
        |>.sub_const _).pow 2)⟩
  have h' := edist_approxOn_le h.1 (mem_univ (0 : ℝ≥0)) μ n
  simp only [edist_dist, NNReal.dist_eq] at h'
  rw [Real.norm_eq_abs, abs_pow, ← sq_abs (γ μ : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h') 2

open MetricCone CompleteCAT0Space

section IsLocallyUniform

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → Γ}

theorem IsLocallyUniform.trivialObject (hE : IsLocallyUniform fun ω α ↦ E α ω) α : IsLocallyUniform (E α) := (locally_uniform_pi_iff.mp hE).1 α

theorem IsLocallyUniform.of_reindexing [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : IsLocallyUniform fun ω α ↦ E α ω)
    {i : τ → σ} (hi : Function.Injective i) : IsLocallyUniform fun ω t ↦ E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t ↦ x (i t), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact IsLocallyUniform.comp hE (equal_fiber_sizes_of_surjective_add_hom f fun y ↦
    ⟨Function.extend i y 0, funext fun t ↦ hi.extend_apply y 0 t⟩)

theorem IsLocallyUniform.indep_uniform_coord_of_excluded_index (hE : IsLocallyUniform fun ω α ↦ E α ω) {a} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t ↦ E (i t) ω :=
  Indep.mono (locally_uniform_pair_iff.mp (DigitProbabilityLemmas.locally_uniform_comp_equiv hE (Equiv.funSplitAt a Γ) :
      IsLocallyUniform (commonRefinement (E a) fun ω (b : {b // b ≠ a}) ↦ E b ω))).2.2 (fun _ _ hω ↦ hω)
    fun _ _ hω ↦ funext fun t ↦ congrFun hω ⟨i t, hi t⟩

theorem exists_jointly_uniform_prime_digits (p : ℕ) [Fact p.Prime] σ [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → DigitSampleSpace → ZMod p, IsLocallyUniform fun ω α ↦ E α ω :=
  ⟨_, uniform_of_distinct_digit_coordinates (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

end IsLocallyUniform

/-- Flat representatives add pointwise to represent the finite convolution of their filtrations. -/
theorem rep_finset_sum_of_rep_box {L : Type} [NormalizedCompleteValuedLattice L] {Ω} [MeasurableSpace Ω] {ν}
    {Φ : ValuedFiltration.Flat L ν} {σ} s {X : σ → Ω → ℝ} {x : σ → ValuedFiltration L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω ↦ ∑ α ∈ s, X α ω) (finsetBoxFold s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω ↦ (l.map fun α ↦ X α ω).sum)
      (List.foldr (fun u v ↦ box u v) 0 (l.map x)) := fun l ↦ by
    induction l with
    | nil => simpa using Φ.inducedConstruction
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [finsetBoxFold, Finset.sum_toList] using key s.toList

open ValuedFiltration RankedSubspaceSystem in
theorem step_pairing_map_rank_preserving {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ S : M.Sub Unit, subspaceRank (M := N) (φ.app Unit S) = subspaceRank S) x y a :
    tailSecondMoment (mapFiltration φ hφ x) (mapFiltration φ hφ y) a = tailSecondMoment x y a := by
  unfold tailSecondMoment mapFiltration
  rw [joint_slope_measure_map_of_inf _ _ _ φ.subspace_hom_app_inf]

section Model

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

open FilteredSubspaceSystem in
theorem IsFixedOverVariable.fixed_step_inf_sup_indicators {Z : DigitSampleSpace → Γ} {y z : W.M.F} (hy : IsFixedOverVariable Z y) (hz : IsFixedOverVariable Z z) a b :
    IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a ⊓ z.step b) : W.M.F) ∧
      IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a ⊔ z.step b) : W.M.F) := by
  have H {x : W.M.F} (hx : IsFixedOverVariable Z x) g (hg : renameDigits g Z = Z) c : (W.act.hom g).app Unit (x.step c) = x.step c := by
    rw [← filtration_action_step, ← smul_eq_act_on_filtration, hx g hg]
  constructor <;> intro g hg <;>
  · rw [smul_eq_act_on_filtration]
    unfold actOnFiltration RankedSubspaceSystem.mapFiltration
    rw [ValuedFiltration.map_valuation_preserving_unit_step]
    simp only [OrderHom.coe_mk, SubspaceSystem.Hom.subspace_hom_app_inf, SubspaceSystem.Hom.subspace_hom_app_sup, H hy g hg, H hz g hg]

open IndexedPartitionFiltration ConstraintTerm in
/-- An independent partition and a fixed filtration have step intersection rank equal to the product of their individual step ranks. -/
theorem rank_partition_step_inf_of_indep [W.IsDense] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : IsFixedOverVariable Z y) a b :
    val ((kernelPartitionFiltration W E).step a ⊓ y.step b) = val ((kernelPartitionFiltration W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.exists_lift_of_slice_tuple_mem_up h
  have hY : IsFinitelySupportedSubspace (Setoid.ker (renameDigits B.g⁻¹ E)) B.I := by
    unfold IsFinitelySupportedSubspace
    rwa [← partition_move_le_iff (B.g : Equiv.Perm DigitSampleSpace), ← ker_rename_digits, DigitProbabilityLemmas.rename_digits_mul_inv_cancel]
  have hF : B.g⁻¹ • kernelPartitionFiltration W E = kernelPartitionFiltration W (renameDigits B.g⁻¹ E) := smul_partitionFiltration B.g⁻¹ h.1
  have hP : ∀ (x : W.M.F) (c : ℝ), (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ ↦ rfl
  have key := unitStep (ι := Unit) (⟨F (Setoid.ker (renameDigits B.g⁻¹ E)), a, ⟨B.I, isSupported_stepFiltration hY⟩, isSupported_stepFiltration hY, rfl⟩ :
    (kernelPartitionFiltration W (renameDigits B.g⁻¹ E)).step a ∈ supportedStepSet HasFiniteFiltrationSupport W.F B.I) (hy.complCoordPartition hoff b)
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at key
  calc val ((kernelPartitionFiltration W E).step a ⊓ y.step b)
      = RankedSubspaceSystem.subspaceRank ((B.g⁻¹ • y).step b ⊓ (kernelPartitionFiltration W (renameDigits B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← hP, ← hP, ← SubspaceSystem.Hom.subspace_hom_app_inf, W.subspace_action_preserves_rank]
        rfl
    _ = _ := by
        rw [key, ← hF, ← hP, ← hP, W.subspace_action_preserves_rank, W.subspace_action_preserves_rank]
        exact mul_comm _ _

end Model

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

namespace SingleDigitFiltrationSystem

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod p} {e : DigitSampleSpace → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem isFiniteMeasure_digit_system : IsFiniteMeasure D.m := (digit_measure_finite_support_mass D).1

theorem measure_compl_digit_interval : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (digit_measure_finite_support_mass D).2.1

theorem single_digit_congr_on_prime_interval (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (he : IsLocallyUniform e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.specialFiberSingleDigitFiltration γ e = D.specialFiberSingleDigitFiltration γ' e :=
  congr D hγ hγ' he (ae_iff.2 (measure_mono_null (fun μ hμ hmem ↦ hμ (h μ hmem)) D.measure_compl_digit_interval))

open Real in
theorem single_digit_comp_prime_power_scale (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √q) e = D.specialFiberSingleDigitFiltration γ e := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [hq, Nat.cast_pow, pow_mul', sqrt_sq (by positivity)]
  refine D.single_digit_congr_on_prime_interval (DigitReplication.isDigitWeight_comp_scale_mod_prime hγ (by positivity)) hγ he fun μ h ↦ congrArg γ ?_
  have hμ := one_pos.trans_le h.1
  have h1 : logb p μ < 1 := by rw [logb_lt_iff_lt_rpow hp hμ, rpow_one]; exact h.2
  have hfl : ⌊logb p ((p : ℝ) ^ n * μ)⌋ = n := by
    rw [logb_mul (by positivity) hμ.ne', logb_pow, logb_self_eq_one hp, mul_one,
      Int.floor_eq_iff]; push_cast; constructor <;> linarith [logb_nonneg hp h.1]
  rw [scaleModPrimePower, hfl, zpow_natCast, mul_div_cancel_left₀ _ (by positivity)]

open DigitReplication in
theorem dist_sq_eq_slope_difference_moment (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (he : IsLocallyUniform e) :
    dist (D.specialFiberSingleDigitFiltration γ e) (D.specialFiberSingleDigitFiltration γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.isFiniteMeasure_digit_system
  have h1 := integrable_slope_product D.measure_compl_digit_interval hγ hγ
  have h2 := integrable_slope_product D.measure_compl_digit_interval hγ' hγ'
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, cone_pairing_eq_joint_moment D hγ hγ he,
    cone_pairing_eq_joint_moment D hγ' hγ' he, cone_pairing_eq_joint_moment D hγ hγ' he, ← integral_add h1 h2,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact h1.add h2
  · exact (integrable_slope_product D.measure_compl_digit_interval hγ hγ').const_mul 2

/-- This convolves the weighted single-digit filtrations over the finite index family. -/
def digitBoxSum (γ : σ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod p) :=
  finsetBoxFold Finset.univ fun α ↦ D.specialFiberSingleDigitFiltration (γ α) (E α)

theorem single_digit_fixed_by_stabilizer (hγ : IsDigitWeight p γ) (hE : IsLocallyUniform fun ω α ↦ E α ω) α :
    IsFixedOverVariable (fun ω α ↦ E α ω) (D.specialFiberSingleDigitFiltration γ (E α)) :=
  ((D.eqv γ hγ).idempotent_fixes_image (hE.trivialObject α)).mono fun _ _ hω ↦ congrFun hω α

theorem digitBoxSum_fixed_by_joint_stabilizer {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsDigitWeight p (γ α)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    IsFixedOverVariable (fun ω α ↦ E α ω) (D.digitBoxSum γ E) := fun g hg ↦ by
  unfold digitBoxSum; rw [smul_finset_box_fold]
  exact congrArg _ (funext fun α ↦ D.single_digit_fixed_by_stabilizer (hγ α) hE α g hg)

open IsLocallyUniform in
theorem single_digit_pairing_away_coord_zero (hγ : IsDigitWeight p γ) (hE : IsLocallyUniform fun ω α ↦ E α ω) {a} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y} (hy : IsFixedOverVariable (fun ω t ↦ E (i t) ω) y) :
    conePairing (D.specialFiberSingleDigitFiltration γ (E a)) y = 0 :=
  pairing_eq_zero_of_indep (indep_uniform_coord_of_excluded_index hE hi) ((is_equivariant_replication_family D hγ).replication_bound _ (trivialObject hE a))
    ((D.eqv γ hγ).idempotent_fixes_image (trivialObject hE a)) hy

theorem exists_flat_representation (hE : IsLocallyUniform fun ω α ↦ E α ω) {J} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, IsDigitWeight p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω ↦ ω j) (D.specialFiberSingleDigitFiltration (γ j) (E (a j))) := by
  obtain ⟨E', hE'⟩ := exists_jointly_uniform_prime_digits p ((_ : σ) × Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := finitePower D (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) hE hE'
  obtain ⟨ν, hν, Φ, hΦ⟩ := ValuedFiltration.IsCompatibleOppositeFamily.exists_flat_representation
    (x := fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x (a j, ⟨γ j, hγ j⟩)))
    (x' := fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x' (a j, ⟨γ j, hγ j⟩)))
    ⟨fun _ ↦ RankedSubspaceSystem.opposite_map_filtration φ hφ (hc.1 _), fun _ _ ↦
      ⟨RankedSubspaceSystem.isometric_hom_preserves_convolution φ hφ (hc.1 _) (hc.2 _ _).1,
        RankedSubspaceSystem.isometric_hom_preserves_convolution φ hφ (hc.1 _) (hc.2 _ _).2⟩⟩
  exact ⟨ν, hν, Φ, fun j ↦ (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem single_digit_pairing_nonneg_of_fixed {γ} {e} (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e)
    {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) {u} (hu : IsFixedOverVariable Z u) : 0 ≤ conePairing u (D.specialFiberSingleDigitFiltration γ e) := by
  rw [cone_pairing_comm]
  exact pairing_invariant_nonneg_of_self_le (is_equivariant_replication_family D hγ) (le D hγ hγ fun _ _ ↦ le_rfl) he
    (hu.fixed_over_finite_digits_of_local integerNodeProjectiveConv)

private theorem fixed_step_indicator_of_fixed {Δ : Type} {Z : DigitSampleSpace → Δ} {y : W.M.F} (hy : IsFixedOverVariable Z y) a :
    IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a) : W.M.F) := by
  simpa using (hy.fixed_step_inf_sup_indicators hy a a).1

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν}

theorem integral_mul_joint_test_eq_zero (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    {y z : W.M.F} (hLeftFiltrationGenerated : IsFixedOverVariable Z y) (hRightFiltrationGenerated : IsFixedOverVariable Z z) (hDigitOrthogonalToFirst : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0)
    (spectralPairPlaces : conePairing (D.specialFiberSingleDigitFiltration γ e) z = 0) {f g h : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) (ry : Φ.Rep g y)
    (hSecondFlatRepresentative : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω ↦ f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := hLeftFiltrationGenerated.fixed_step_inf_sup_indicators hRightFiltrationGenerated
  have H {y : W.M.F} (hy : IsFixedOverVariable Z y) (h0 : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0) :=
    ValuedFiltration.step_pairing_eq_zero_of_nonneg ((is_equivariant_replication_family D hγ).replication_bound e he).slopeMoment
      (fun b ↦ single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (fixed_step_indicator_of_fixed hy b))
      (by rwa [cone_pairing_comm])
  exact ValuedFiltration.Flat.integral_mul_joint_test_eq_zero hDigitFlatRepresentative ry hSecondFlatRepresentative
    (fun a b ↦ single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (hfix a b).1)
    (fun a b ↦ single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (hfix a b).2)
    (H hLeftFiltrationGenerated hDigitOrthogonalToFirst) (H hRightFiltrationGenerated spectralPairPlaces) hF int

open ValuedFiltration in
theorem tail_energy_box_eq_add_of_cross_zero (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    {y z} (hLeftFiltrationGenerated : IsFixedOverVariable Z y) (hRightFiltrationGenerated : IsFixedOverVariable Z z) (hDigitOrthogonalToFirst : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0)
    (spectralPairPlaces : conePairing (D.specialFiberSingleDigitFiltration γ e) z = 0) {f g h : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) (ry : Φ.Rep g y)
    (hSecondFlatRepresentative : Φ.Rep h z) a :
    tailSecondMoment (D.specialFiberSingleDigitFiltration γ e ⊞₂ y) z a = tailSecondMoment (D.specialFiberSingleDigitFiltration γ e) z a + tailSecondMoment y z a := by
  refine Flat.tail_energy_box_eq_add_of_cross_zero hDigitFlatRepresentative ry hSecondFlatRepresentative a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.profile_measurable hSecondFlatRepresentative measurableSet_Ici
  have hFunctionEquality : (h ⁻¹' Set.Ici a).indicator (fun ω ↦ f ω * g ω) =
      fun ω ↦ f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, hFunctionEquality]
  exact D.integral_mul_joint_test_eq_zero hγ he integerNodeProjectiveConv hLeftFiltrationGenerated hRightFiltrationGenerated hDigitOrthogonalToFirst spectralPairPlaces hDigitFlatRepresentative ry hSecondFlatRepresentative
    (F := fun q ↦ if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (hFunctionEquality ▸ ((Φ.memLp hDigitFlatRepresentative).integrable_mul (Φ.memLp ry)).indicator hA)

open ValuedFiltration in
omit [IsFiniteMeasure ν] in
theorem rep_single_digit_has_all_moments (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {f : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) :
    HasAllAbsoluteMoments ν f := by
  refine ⟨Φ.profile_measurable hDigitFlatRepresentative, fun n ↦ (Flat.integrable_coord_mul_quantileMeasure hDigitFlatRepresentative (F := fun t ↦ |t| ^ n)
    (by fun_prop)).1 ?_⟩
  obtain ⟨ρ, hle⟩ := hγ.2
  have hγ' : IsDigitWeight p (fun μ ↦ ρ - γ μ) := (IsDigitWeight.const ρ).subtractProfiles hγ.1
  have hCoordIdentity := integral_slope_excess_le_box_of_pairing
    (fun a ↦ single_digit_pairing_nonneg_of_fixed D hγ' he he.1 (fixed_step_indicator_of_fixed (fun g hg ↦ by rw [D.eqv γ hγ g e he, hg]) a))
  rw [← add D hγ hγ' he, D.single_digit_congr_on_prime_interval (hγ.add hγ') (SpecialFiberModel.isDigitWeight_one.smul ρ) he
      (fun μ hμ ↦ by simp [add_tsub_cancel_of_le (hle ⟨μ, hμ, rfl⟩)]), smul D SpecialFiberModel.isDigitWeight_one he, D.one e he] at hCoordIdentity
  have hMeasureSliceBounds := law_partitionFiltration_gaussian (W := W) he.1
  have hFiltrationLawMass : ∀ x : W.M.F, IsProbabilityMeasure x.slopeMeasure := fun x ↦
    isProbabilityMeasure_iff_real.2 (by rw [slope_measure_real_univ, ← slope_measure_real_univ (kernelPartitionFiltration W e), hMeasureSliceBounds]; simp)
  refine integrable_abs_pow_of_stop_loss_order ?_ ?_ ?_ hCoordIdentity n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (integrable_fst_joint_slope_measure _ _)
  · intro s
    rw [law_smul_eq_map, hMeasureSliceBounds, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · exact ((is_equivariant_replication_family D hγ).replication_bound e he).slopeMoment.trans
      (IsNonpositiveOnFixedPoints.smul (partitionFiltration_replication_bound he.1) ρ).slopeMoment.symm

variable {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, IsDigitWeight p (β α))
  {E : Option σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω o ↦ E o ω) (a : ℝ)

/-- This is the step pairing of the distinguished weighted digit with the convolution of the remaining weighted digits. -/
def digitStepPairing (β : σ → ℝ → ℝ≥0) (E : Option σ → DigitSampleSpace → ZMod p) (a : ℝ) γ :=
  ValuedFiltration.tailSecondMoment (D.specialFiberSingleDigitFiltration γ (E none)) (D.digitBoxSum β fun α ↦ E (some α)) a

private lemma isDigitWeight_indicator_one {I} (hI : MeasurableSet I) : IsDigitWeight p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma norm_sq_single_digit_indicator {e} (he : IsLocallyUniform e) {I} (hI : MeasurableSet I) :
    radialNorm (D.specialFiberSingleDigitFiltration (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← cone_pairing_self, cone_pairing_eq_joint_moment D (isDigitWeight_indicator_one hI)
    (isDigitWeight_indicator_one hI) he, ← integral_indicator_one hI]
  congr 1; funext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

include hβ hE

theorem step_pairing_invariant_uniform_family (hγ : IsDigitWeight p γ) {E' : Option σ → DigitSampleSpace → ZMod p} (hPointwiseCompatibility : IsLocallyUniform fun ω o ↦ E' o ω) :
    D.digitStepPairing β E a γ = D.digitStepPairing β E' a γ := by
  obtain ⟨g, hg⟩ := conj' hE.1 hPointwiseCompatibility.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hE hPointwiseCompatibility)
  obtain rfl : (fun o ↦ renameDigits g (E o)) = E' := funext fun o ↦ funext fun ω ↦ congrFun (congrFun hg ω) o
  refine (step_pairing_map_rank_preserving (W.act.hom g) (W.subspace_action_preserves_rank g Unit) _ _ a).symm.trans ?_
  unfold digitStepPairing digitBoxSum
  congr 1
  · exact D.eqv γ hγ g _ (hE.trivialObject none)
  · exact (smul_finset_box_fold ..).trans (congrArg _ (funext fun α ↦ D.eqv (β α) (hβ α) g _ (hE.trivialObject (some α))))

theorem digit_step_pairing_smul_sq (hγ : IsDigitWeight p γ) (c : ℝ≥0) : D.digitStepPairing β E a (c • γ) = c ^ 2 * D.digitStepPairing β E a γ := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE (J := Option σ) (fun j ↦ j.elim none some) (fun j ↦ j.elim γ β)
    (by rintro (_ | α); exacts [hγ, hβ α])
  unfold digitStepPairing
  rw [smul D hγ (hE.trivialObject none)]
  exact ValuedFiltration.Flat.tail_energy_smul_eq_sq_mul (hΦ none) (rep_finset_sum_of_rep_box Finset.univ fun α ↦ hΦ (some α)) c a

/-- The square root of the step pairing varies by at most the distance between the corresponding digit filtrations. -/
theorem abs_sqrt_step_pairing_sub_le (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') :
    |√(D.digitStepPairing β E a γ) - √(D.digitStepPairing β E a γ')| ≤ dist (D.specialFiberSingleDigitFiltration γ (E none)) (D.specialFiberSingleDigitFiltration γ' (E none)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE (J := Option (Option σ)) (fun j ↦ j.elim none id)
    (fun j ↦ j.elim γ' fun o ↦ o.elim γ β) (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ValuedFiltration.Flat.abs_sqrt_tail_energy_sub_le_dist (hΦ (some none)) (hΦ none) (rep_finset_sum_of_rep_box Finset.univ fun α ↦ hΦ (some (some α))) a

/-- For disjoint weights, the step pairing of their sum is the sum of their step pairings. -/
theorem step_pairing_add_of_disjoint_weights (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.digitStepPairing β E a (γ + γ') = D.digitStepPairing β E a γ + D.digitStepPairing β E a γ' := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE (J := Option (Option σ)) (fun j ↦ j.elim none id)
    (fun j ↦ j.elim γ' fun o ↦ o.elim γ β) (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  have he := hE.trivialObject none
  have hz := digitBoxSum_fixed_by_joint_stabilizer D hβ (hE.of_reindexing (Option.some_injective σ))
  unfold digitStepPairing
  rw [add D hγ hγ' he]
  exact tail_energy_box_eq_add_of_cross_zero D hγ he hE.1 (single_digit_fixed_by_stabilizer D hγ' hE none)
    (hz.mono fun _ _ hω ↦ funext fun α ↦ congrFun hω (some α))
    (by simp [cone_pairing_eq_joint_moment D hγ hγ' he, ← NNReal.coe_mul, h])
    (single_digit_pairing_away_coord_zero D hγ hE (i := some) Option.some_ne_none hz) (hΦ (some none)) (hΦ none) (rep_finset_sum_of_rep_box Finset.univ fun α ↦ hΦ (some (some α))) a

theorem step_pairing_one_eq_rank_mul_log : D.digitStepPairing β E a 1 = val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * Real.log p := by
  have he := hE.trivialObject none
  unfold digitStepPairing
  rw [D.one _ he, ValuedFiltration.tail_second_moment_of_indep (rank_partition_step_inf_of_indep
    (hE.indep_uniform_coord_of_excluded_index (i := some) Option.some_ne_none)
    (digitBoxSum_fixed_by_joint_stabilizer D hβ (hE.of_reindexing (Option.some_injective σ)))) a,
    norm_sq_partitionFiltration he.1, he.H, ZMod.card]

open Finset ValuedFiltration IsLocallyUniform Sigma Option RankedSubspaceSystem NNReal in
theorem step_pairing_comp_sqrt_two_scale (hγ : IsDigitWeight p γ) : D.digitStepPairing β E a (γ ∘ scaleModPrimePower p √2) = D.digitStepPairing β E a γ := by
  let q : Option σ → ℕ := fun o ↦ o.elim 2 fun _ ↦ 1
  obtain ⟨E', hE'⟩ := exists_jointly_uniform_prime_digits p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := finitePower D q (by rintro (_ | _) <;> simp [q]) hE hE'
  have hw := DigitReplication.isDigitWeight_comp_scale_mod_prime hγ (c := √2) (by positivity)
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o ↦ ⟨o, o.rec l fun _ ↦ ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := fun _ _ _ h ↦ congrArg fst h
  let b l := D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √2) (E' (i l none))
  let y := D.digitBoxSum β fun α ↦ E' (i 0 (some α))
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE' (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l ↦ i l none) fun α ↦ i 0 (some α)) (Sum.elim (fun _ ↦ _) β)
    (by rintro (_ | α); exacts [hw, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω ↦ ω (.inl l)) (b l) := fun l ↦ hΦ (.inl l)
  have hy : Φ.Rep (fun ω ↦ ∑ α, ω (.inr α)) y := rep_finset_sum_of_rep_box univ fun α ↦ hΦ (.inr α)
  have hz : IsFixedOverVariable (fun ω α ↦ E' (i 0 (some α)) ω) y :=
    digitBoxSum_fixed_by_joint_stabilizer D hβ (of_reindexing hE' fun _ _ h ↦ some.inj (hi 0 h))
  have hsplit : tailSecondMoment (b 0 ⊞₂ b 1) y a = tailSecondMoment (b 0) y a + tailSecondMoment (b 1) y a :=
    tail_energy_box_eq_add_of_cross_zero D hw (trivialObject hE' _) hE'.1
      (single_digit_fixed_by_stabilizer D hw hE' _) (hz.mono fun _ _ h ↦ funext fun _ ↦ congrFun h _)
      (single_digit_pairing_away_coord_zero D hw hE' (i := fun _ : Unit ↦ i 1 none)
        (fun _ h ↦ absurd (congrArg (·.2.val) h) (by simp [i])) (single_digit_fixed_by_stabilizer D hw (of_reindexing hE' fun _ _ _ ↦ rfl) ()))
      (single_digit_pairing_away_coord_zero D hw hE' (fun _ h ↦ by have := congrArg fst h; simp [i] at this) hz) (hb 0) (hb 1) hy a
  have hconj : ∀ l, tailSecondMoment (b l) y a = D.digitStepPairing β E a (γ ∘ scaleModPrimePower p √2) :=
    fun l ↦ step_pairing_invariant_uniform_family D hβ (of_reindexing hE' (hi l)) a hw hE
  have hX : mapFiltration ψ hψ (x (none, ⟨γ, hγ⟩)) = (sqrt 2)⁻¹ • (b 0 ⊞₂ b 1) :=
    fin_two_filtration_convolution b ▸ (hx none ⟨γ, hγ⟩).2
  have hR : mapFiltration ψ hψ (finsetBoxFold univ fun α ↦ x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [DigitReplication.map_filtration_finset_box]
    refine congrArg _ (funext fun α ↦ ?_)
    rw [(hx (some α) ⟨β α, hβ α⟩).2, show sqrt (q (some α)) = 1 by simp [q], inv_one, one_smul,
      show (univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} from
      eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun _ _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩, finset_box_fold_singleton]
    exact single_digit_comp_prime_power_scale D (hβ α) (trivialObject hE' _) (n := 0) (by simp [q])
  have hrx : (D.digitBoxSum β fun α ↦ E (some α)) = mapFiltration φ hφ (finsetBoxFold univ fun α ↦ x (some α, ⟨β α, hβ α⟩)) := by
    simp only [DigitReplication.map_filtration_finset_box, hx]; rfl
  show _ = tailSecondMoment _ _ a
  rw [(hx none ⟨γ, hγ⟩).1.symm, hrx, step_pairing_map_rank_preserving, ← step_pairing_map_rank_preserving ψ hψ, hX, hR,
    Flat.tail_energy_smul_eq_sq_mul (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj, ← NNReal.coe_pow, inv_pow, NNReal.sq_sqrt]
  push_cast
  ring

open Real in
/-- For primes at least three, the distinguished digit's step pairing equals its squared norm times the step rank of the remaining convolution. -/
theorem step_pairing_eq_rank_mul_norm_sq (hp : 3 ≤ p) (hγ : IsDigitWeight p γ) :
    D.digitStepPairing β E a γ = val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * radialNorm (D.specialFiberSingleDigitFiltration γ (E none)) ^ 2 := open Set ValuedFiltration in by
  have he := IsLocallyUniform.trivialObject hE none
  have := isFiniteMeasure_digit_system D
  have h1 := step_pairing_one_eq_rank_mul_log D hβ hE a
  set s := val ((D.digitBoxSum β fun α ↦ E (some α)).step a)
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_left (by rw [← h1]; exact tail_second_moment_nonneg _ _ _) (log_pos (by exact_mod_cast (by omega : 1 < p)))
  have hI : ∀ I, MeasurableSet I → D.digitStepPairing β E a (I.indicator 1) = s * D.m.real I := by
    intro I hI
    obtain ⟨ν, hν, hνq⟩ := exists_measure_of_dominated_additive D.m (fun J ↦ D.digitStepPairing β E a (J.indicator 1))
      (fun _ _ ↦ tail_second_moment_nonneg _ _ _)
      (fun _ hJ ↦ (tail_second_moment_le_norm_sq _ _ _).trans (norm_sq_single_digit_indicator D he hJ).le)
      (fun J J' hJ hJ' hd ↦ by
        rw [indicator_union_of_disjoint hd]
        exact step_pairing_add_of_disjoint_weights D hβ hE a (isDigitWeight_indicator_one hJ) (isDigitWeight_indicator_one hJ') fun μ ↦ by
          by_cases hμ : μ ∈ J <;> simp [hμ, disjoint_left.1 hd])
    have huniv : ν.real univ = s * log p := by rw [hνq _ .univ, indicator_univ, h1]
    rw [← hνq I hI, digit_measure_eq_logDigitMeasure D hp]
    rcases hs.eq_or_lt with h0 | hs
    · rw [← h0, zero_mul] at huniv ⊢
      exact le_antisymm (huniv ▸ measureReal_mono (subset_univ I)) measureReal_nonneg
    have hK : MeasurableSet (Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hsupp : ν (Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm (by
      simpa [measureReal_def, measure_compl_digit_interval D] using (hνq _ hK).trans_le ((tail_second_moment_le_norm_sq _ _ _).trans (norm_sq_single_digit_indicator D he hK).le)) measureReal_nonneg)
    have hinv : ν.map (scaleModPrimePower p √2) = ν := Measure.ext fun J hJ ↦ by
      rw [Measure.map_apply (DigitReplication.measurable_scale_mod_prime _) hJ, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top ν _)]
      exact (hνq _ (DigitReplication.measurable_scale_mod_prime _ hJ)).trans ((step_pairing_comp_sqrt_two_scale D hβ hE a (isDigitWeight_indicator_one hJ)).trans (hνq _ hJ).symm)
    rw [← measure_eq_log_of_sqrt_two_invariant hp ((toNNReal s)⁻¹ • ν) (by simp [hsupp]) (by simp [hs.le, huniv, hs.ne'])
      (by rw [Measure.map_smul, hinv]; exact (DigitReplication.measurable_scale_mod_prime _).aemeasurable)]
    simp [hs.le, hs.ne']
  have hS : ∀ f : SimpleFunc ℝ NNReal, D.digitStepPairing β E a f = s * radialNorm (D.specialFiberSingleDigitFiltration f (E none)) ^ 2 := by
    refine SimpleFunc.induction (fun c {I} hI' ↦ ?_) (fun f g hdis hf hg ↦ ?_)
    · have hpc : ⇑(SimpleFunc.piecewise I hI' (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
        funext μ
        by_cases hμ : μ ∈ I <;> simp [hμ]
      rw [hpc, digit_step_pairing_smul_sq D hβ hE a (isDigitWeight_indicator_one hI') c, hI I hI',
        smul D (isDigitWeight_indicator_one hI') he, radial_norm_smul, mul_pow, norm_sq_single_digit_indicator D he hI']
      ring
    · have hfg : ∀ μ, f μ * g μ = 0 := fun μ ↦ Classical.byContradiction fun h ↦
        disjoint_left.1 hdis (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
      have hip : conePairing (D.specialFiberSingleDigitFiltration f (E none)) (D.specialFiberSingleDigitFiltration g (E none)) = 0 := by
        rw [cone_pairing_eq_joint_moment D (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) he]
        simp [← NNReal.coe_mul, hfg]
      rw [SimpleFunc.coe_add, step_pairing_add_of_disjoint_weights D hβ hE a (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) hfg,
        hf, hg, add D (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) he, radial_norm_sq_box, hip]
      ring
  obtain ⟨f, hf⟩ := IsDigitWeight.exists_simpleFunc_weight_L2_approx hγ (measure_compl_digit_interval D)
  set b := D.specialFiberSingleDigitFiltration γ (E none)
  have hd : Tendsto (fun n ↦ dist (D.specialFiberSingleDigitFiltration (f n) (E none)) b) atTop (𝓝 0) := by
    refine (sqrt_zero ▸ (continuous_sqrt.tendsto 0).comp hf).congr fun n ↦ ?_
    rw [Function.comp_apply, ← dist_sq_eq_slope_difference_moment D (isDigitWeight_simpleFunc (f n)) hγ he, sqrt_sq dist_nonneg]
  have hu : Tendsto (fun n ↦ √(D.digitStepPairing β E a (f n))) atTop (𝓝 √(D.digitStepPairing β E a γ)) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ abs_sqrt_step_pairing_sub_le D hβ hE a (isDigitWeight_simpleFunc (f n)) hγ) hd)
  have hv : Tendsto (fun n ↦ √(D.digitStepPairing β E a (f n))) atTop (𝓝 (√s * radialNorm b)) :=
    (((tendsto_iff_dist_tendsto_zero.2 hd).dist tendsto_const_nhds).const_mul √s).congr fun n ↦ by
      rw [hS, sqrt_mul hs, sqrt_sq (radial_norm_nonneg _)]; rfl
  have h0 : 0 ≤ D.digitStepPairing β E a γ := tail_second_moment_nonneg _ _ _
  rw [← sq_sqrt h0, tendsto_nhds_unique hu hv, mul_pow, sq_sqrt hs]

end SingleDigitFiltrationSystem

namespace SingleDigitFiltrationSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsDigitWeight p (γ α))
  {E : σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α ↦ E α ω)
include hγ hE

open Finset ValuedFiltration in
/-- The next even moment of a represented digit sum is controlled by the preceding moment times the second moment plus a sum of high individual moments. -/
private theorem even_moment_sum_recursion_with_error {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν} {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.specialFiberSingleDigitFiltration (γ α) (E α)))
    (hp : 3 ≤ p) {δ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∫ ω, (∑ i, X i ω) ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) := by
  have hX j := D.rep_single_digit_has_all_moments (hγ j) (hE.trivialObject j) (rep j)
  have hU := HasAllAbsoluteMoments.joinVal univ fun j _ ↦ hX j
  have r j : Φ.Rep (fun ω ↦ ∑ i, X i ω - X j ω) (D.digitBoxSum (fun i : {i // i ≠ j} ↦ γ i) fun i ↦ E i) := by
    convert rep_finset_sum_of_rep_box univ fun i : {i // i ≠ j} ↦ rep i with ω
    rw [← sum_erase_eq_sub (mem_univ j)]
    exact sum_subtype _ (by simp) _
    rfl
  have L j n : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
    have hR := hE.of_reindexing (τ := {i // i ≠ j}) Subtype.val_injective
    have hz := D.digitBoxSum_fixed_by_joint_stabilizer (fun i : {i // i ≠ j} ↦ hγ i) hR
    have h0 := D.single_digit_pairing_away_coord_zero (hγ j) hE (i := Subtype.val) (·.2) hz
    exact D.integral_mul_joint_test_eq_zero (hγ j) (hE.trivialObject j) hR.1 hz hz h0 h0 (rep j) (r j) (r j)
      (F := (·.1 ^ n)) (by fun_prop) ((hX j).mul ((hU.subtractProfiles (hX j)).pow n)).integrable_of_moment_or_weight
  convert even_sum_moment_le_variance_bound hX (fun j ↦ by positivity) hδ m L fun j ↦ Flat.integral_sq_mul_eq_mul_integral (rep j) (r j)
    (fun a ↦ D.step_pairing_eq_rank_mul_norm_sq (fun i : {i // i ≠ j} ↦ hγ i) (hE.of_reindexing (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ (2 * m))) (by fun_prop) (((hX j).pow 2).mul ((hU.subtractProfiles (hX j)).pow _)).integrable_of_moment_or_weight
    ((hU.subtractProfiles (hX j)).pow _).integrable_of_moment_or_weight using 5
  simp only [Equiv.optionSubtypeNe_none, Flat.radial_norm_sq_eq_weighted_rank_sum (rep _), sq, sum_mul]
  rw [integral_finsetSum _ fun j _ ↦ ((hX j).mul hU).integrable_of_moment_or_weight]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sub_eq_zero, ← integral_sub ((hX j).mul hU).integrable_of_moment_or_weight ((hX j).mul (hX j)).integrable_of_moment_or_weight]
  simpa [mul_sub] using L j 1

open Finset ValuedFiltration in
/-- The next even moment of a digit convolution is bounded by the current even moment times its squared norm and the Gaussian recursion factor. -/
theorem digit_box_even_moment_recursion (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.digitBoxSum γ E).slopeMeasure ≤
    (2 * m + 1) * (radialNorm (D.digitBoxSum γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.digitBoxSum γ E).slopeMeasure) := by
  refine ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ ↦ (2 * m + 1) * ((1 + t) ^ (2 * m) *
    (radialNorm (D.digitBoxSum γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.digitBoxSum γ E).slopeMeasure) + (t ^ 2 + t) ^ (2 * m) *
      ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.specialFiberSingleDigitFiltration (γ α) (E α)).slopeMeasure)).tendsto 0).comp
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt)))) (fun N ↦ ?_)
    |>.trans_eq (by simp [hm])
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := by positivity
  generalize hq : ((p ^ N) ^ 2) ^ 2 = q
  obtain ⟨E', hE'⟩ := exists_jointly_uniform_prime_digits p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.finitePower (fun _ ↦ q) (fun _ ↦ hq ▸ by positivity) hE hE'
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have hqR : (q : ℝ) = (((p : ℝ) ^ N) ^ 2) ^ 2 := by simp [← hq]
  have hcR : (c : ℝ) = (((p : ℝ) ^ N) ^ 2)⁻¹ := by simp [← hc, ← hq]
  have law := (RankedSubspaceSystem.map_filtration_slope_measure φ hφ (finsetBoxFold univ fun α ↦ x (α, ⟨γ α, hγ α⟩))).trans
    (RankedSubspaceSystem.map_filtration_slope_measure ψ hψ _).symm
  simp only [DigitReplication.map_filtration_finset_box, hx, hc,
    D.single_digit_comp_prime_power_scale (hγ _) (hE'.trivialObject _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_representation hE' (·) (fun j ↦ γ j.1) fun j ↦ hγ j.1
  have J k : ∫ s, s ^ k ∂(D.digitBoxSum γ E).slopeMeasure = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := by
    rw [digitBoxSum, law, Flat.integral_prod_measure_eq_quantile
      (rep_finset_sum_of_rep_box _ fun α ↦ Φ.smul c (rep_finset_sum_of_rep_box _ fun l ↦ rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, mul_sum]
  have B j k : ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.specialFiberSingleDigitFiltration (γ j.1) (E j.1)).slopeMeasure := by
    obtain ⟨g, hg⟩ := conj' (hE.trivialObject j.1).1 (hE'.trivialObject j).1
      fun c ↦ ((hE.trivialObject j.1).2 c).trans ((hE'.trivialObject j).2 c).symm
    rw [← (law_mean_invariant_under_action g _).1, D.eqv (γ j.1) (hγ j.1) g _ (hE.trivialObject j.1), hg,
      Flat.integral_prod_measure_eq_quantile (rep j) (F := (· ^ k)) (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.even_moment_sum_recursion_with_error (X := fun j (ω : _ → ℝ) ↦ c * ω j) (fun j ↦ (hγ j.1).smul c) hE'
    (fun j ↦ by rw [D.smul (hγ j.1) (hE'.trivialObject j) c]; exact Φ.smul c (rep j)) hp (inv_pos.2 u0) m
  simp only [B, J, Function.comp_apply, radial_norm_sq_eq_slope_second_moment, Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul, ← mul_sum] at key ⊢
  refine key.trans_eq ?_
  congr 2
  rw [hcR, hqR]
  generalize (p : ℝ) ^ N = u at u0 ⊢
  rw [pow_add, show u⁻¹ ^ 2 + u⁻¹ = (1 + u⁻¹⁻¹) * (u ^ 2)⁻¹ by field_simp, mul_pow]
  field_simp

/-- For primes at least three, every admissibly weighted jointly uniform digit convolution satisfies the Gaussian even moment bounds. -/
theorem digitBoxSum_has_gaussian_moment_bounds (hp : 3 ≤ p) : HasGaussianEvenMomentBounds (D.digitBoxSum γ E) := fun k ↦ ⟨by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_representation hE (·) γ hγ
  exact (ValuedFiltration.Flat.integrable_coord_mul_quantileMeasure (rep_finset_sum_of_rep_box _ rep) (by fun_prop)).2
    ((HasAllAbsoluteMoments.joinVal _ fun i _ ↦ D.rep_single_digit_has_all_moments (hγ i) (hE.trivialObject i) (rep i)).pow _).integrable_of_moment_or_weight, by
  induction k with
  | zero => simp [(ValuedFiltration.slope_measure_real_univ (D.digitBoxSum γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [ValuedFiltration.radial_norm_sq_eq_slope_second_moment]
    refine (D.digit_box_even_moment_recursion hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    simp [Nat.mul_succ]
    ring⟩
end SingleDigitFiltrationSystem

/-- Finite convolutions of admissibly weighted jointly uniform digits satisfy Gaussian bounds on their even moments. -/
theorem SingleDigitFiltrationSystem.finite_digit_box_gaussian_moments (D : SingleDigitFiltrationSystem W) (hp : 3 ≤ p) {σ} [Fintype σ] [DecidableEq σ]
    {E : σ → DigitSampleSpace → ZMod p}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsDigitWeight p (γ α)) :
    HasGaussianEvenMomentBounds (finsetBoxFold Finset.univ fun α ↦ D.specialFiberSingleDigitFiltration (γ α) (E α)) :=
  D.digitBoxSum_has_gaussian_moment_bounds hγ hE hp
