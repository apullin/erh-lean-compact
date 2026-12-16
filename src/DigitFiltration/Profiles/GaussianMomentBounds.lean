module

public import DigitFiltration.Profiles.LogarithmicMeasure
public import PolynomialFiltration.CellSpecialization
public import Filtration.Valued.ConvolutionMoments
import RankedSubspace.IndependentSublattices
import RankedSubspace.ConstraintRealization

/-! Derives Gaussian even-moment bounds for weighted digit sums and controls shifted stabilizer projections and interval restrictions. -/

section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem measurable_scale_mod_prime c : Measurable (scaleModPrimePower p c) :=
  (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)))
open Real in
theorem scale_mod_prime_mem_interval_of_pos {c μ} (h : 0 < c * μ) : scaleModPrimePower p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨(le_div_iff₀ hpos).2 ?_, (div_lt_iff₀ hpos).2 ?_⟩ <;> rw [← rpow_intCast]
  · rw [one_mul, ← le_logb_iff_rpow_le hp h]; exact Int.floor_le _
  · rw [mul_comm (p : ℝ), ← rpow_add_one (by positivity), ← logb_lt_iff_lt_rpow hp h]
    exact Int.lt_floor_add_one _
open Real in
theorem scale_mod_prime_pow_eq_self n {μ} (h : μ ∈ Set.Ico (1 : ℝ) p) : scaleModPrimePower p ((p : ℝ) ^ n) μ = μ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hμ := one_pos.trans_le h.1
  have h1 : logb p μ < 1 := by rw [logb_lt_iff_lt_rpow hp hμ, rpow_one]; exact h.2
  have hfl : ⌊logb p ((p : ℝ) ^ n * μ)⌋ = n := by
    rw [logb_mul (by positivity) hμ.ne', logb_pow, logb_self_eq_one hp, mul_one,
      Int.floor_eq_iff]; push_cast; constructor <;> linarith [logb_nonneg hp h.1]
  rw [scaleModPrimePower, hfl, zpow_natCast, mul_div_cancel_left₀ _ (by positivity)]
theorem IsDigitWeight.scaleModPrimePower {γ} (h : IsDigitWeight p γ) {c} (hc : 0 < c) :
    IsDigitWeight p (γ ∘ scaleModPrimePower p c) := by
  obtain ⟨b, hb⟩ := h.2
  exact ⟨h.1.comp (measurable_scale_mod_prime c), b, by
    rintro _ ⟨μ, hμ, rfl⟩; exact hb ⟨_, scale_mod_prime_mem_interval_of_pos (mul_pos hc (one_pos.trans_le hμ.1)), rfl⟩⟩
omit [Fact p.Prime] in
theorem IsDigitWeight.exists_uniform_digit_weight_bound {γ} (h : IsDigitWeight p γ) :
    ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ :=
  h.2.imp fun _ hb μ hμ ↦ hb ⟨μ, hμ, rfl⟩
omit [Fact p.Prime] in
theorem IsDigitWeight.profile_value_bound {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ ↦ (γ μ : ℝ)) 2 m := by
  obtain ⟨ϱ, hShiftNonneg⟩ := h.exists_uniform_digit_weight_bound
  exact MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ
    ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono
      fun μ hμ ↦ by simpa using hShiftNonneg μ hμ)
omit [Fact p.Prime] in
theorem isDigitWeight_simpleFunc (f : SimpleFunc ℝ ℝ≥0) : IsDigitWeight p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩
open Set SimpleFunc in
omit [Fact p.Prime] in
/-- Every digit weight admits nonnegative simple-function approximations whose squared integral error tends to zero under a finite measure supported on the prime interval. -/
theorem IsDigitWeight.exists_simpleFunc_weight_L2_approx {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : ∃ f : ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n ↦ ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 0) := by
  let f := approxOn γ h.1 univ 0 (mem_univ _)
  refine ⟨f, (by simp : ∫ μ, ((γ μ : ℝ) - γ μ) ^ 2 ∂m = 0) ▸
    tendsto_integral_of_dominated_convergence
    (fun μ ↦ (γ μ : ℝ) ^ 2) (fun n ↦ (((f n).measurable.coe_nnreal_real.sub
    h.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable) (h.profile_value_bound hm).integrable_sq
    (fun n ↦ ?_)
    (Eventually.of_forall fun μ ↦ ((NNReal.continuous_coe.tendsto _).comp
      (tendsto_approxOn h.1 (mem_univ (0 : ℝ≥0)) (x := μ) (by simp))
        |>.sub_const _).pow 2)⟩
  refine Eventually.of_forall fun μ ↦ ?_
  have h' := edist_approxOn_le h.1 (mem_univ (0 : ℝ≥0)) μ n
  simp only [edist_dist, NNReal.dist_eq] at h'
  rw [Real.norm_eq_abs, abs_pow, ← sq_abs (γ μ : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h') 2

end Shukta.DigitFiltrations
end
set_option linter.dupNamespace false

noncomputable section

namespace Shukta.DigitFiltrations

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
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, uniform_of_distinct_digit_coordinates (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem IsLocallyUniform.exists_renaming_of_fiber_card_eq {E' : σ → DigitSampleSpace → Γ} (hE : IsLocallyUniform fun ω α ↦ E α ω)
    (hPointwiseCompatibility : IsLocallyUniform fun ω α ↦ E' α ω) : ∃ g : DigitRenamingGroup, ∀ α, DigitFiltrations.renameDigits g (E α) = E' α :=
  (conj' hE.1 hPointwiseCompatibility.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hE hPointwiseCompatibility)).imp fun _ hg α ↦
    funext fun ω ↦ congrFun (congrFun hg ω) α

end IsLocallyUniform

/-- Flat representatives add pointwise to represent the finite convolution of their filtrations. -/
theorem rep_finset_sum_of_rep_box {L : Type} [NormalizedCompleteValuedLattice L] {Ω} [MeasurableSpace Ω] {ν}
    {Φ : ValuedFiltration.Flat L ν} {σ} s {X : σ → Ω → ℝ} {x : σ → ValuedFiltration L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω ↦ ∑ α ∈ s, X α ω) (finsetBoxFold s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω ↦ (l.map fun α ↦ X α ω).sum)
      (List.foldr (fun u v ↦ box u v) 0 (l.map x)) := fun l ↦ by
    induction l with
    | nil => simpa using ValuedFiltration.Flat.inducedConstruction Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [finsetBoxFold, Finset.sum_toList] using key s.toList

section FiltrationTransport

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
  (hφ : ∀ S : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit S) = RankedSubspaceSystem.subspaceRank S)

open RankedSubspaceSystem in
theorem map_filtration_finset_box {σ : Type} (s : Finset σ) (x : σ → M.F) :
    mapFiltration φ hφ (finsetBoxFold s x) = finsetBoxFold s fun α ↦ mapFiltration φ hφ (x α) := by
  unfold finsetBoxFold
  induction s.toList with
  | nil => exact map_filtration_zero φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, map_filtration_convolution, ih]

theorem map_filtration_slope_measure x : (RankedSubspaceSystem.mapFiltration φ hφ x).slopeMeasure = x.slopeMeasure := RankedSubspaceSystem.map_filtration_slope_measure φ hφ x

open ValuedFiltration RankedSubspaceSystem in
theorem step_pairing_map_rank_preserving x y a :
    tailSecondMoment (mapFiltration φ hφ x) (mapFiltration φ hφ y) a = tailSecondMoment x y a := by
  unfold tailSecondMoment mapFiltration
  rw [joint_slope_measure_map_of_inf _ _ _ φ.subspace_hom_app_inf]

theorem mapped_profiles_related {J} {x x' : J → M.F} (h : ValuedFiltration.IsCompatibleOppositeFamily x x') :
    ValuedFiltration.IsCompatibleOppositeFamily (fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x j)) fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x' j) :=
  ⟨fun j ↦ RankedSubspaceSystem.opposite_map_filtration φ hφ (h.opposite_pairs j), fun i j ↦
    ⟨RankedSubspaceSystem.isometric_hom_preserves_convolution φ hφ (h.opposite_pairs i) (h.pairwise_split i j).1,
      RankedSubspaceSystem.isometric_hom_preserves_convolution φ hφ (h.opposite_pairs i) (h.pairwise_split i j).2⟩⟩

end FiltrationTransport

section Model

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

theorem step_pairing_action_invariant (g : DigitRenamingGroup) (x y : W.M.F) a :
    ValuedFiltration.tailSecondMoment (g • x) (g • y) a = ValuedFiltration.tailSecondMoment x y a :=
  step_pairing_map_rank_preserving (W.act.hom g) (W.subspace_action_preserves_rank g Unit) x y a

open FilteredSubspaceSystem in
theorem IsFixedOverVariable.fixed_step_inf_sup_indicators {Z : DigitSampleSpace → Γ} {y z : W.M.F} (hy : IsFixedOverVariable Z y) (hz : IsFixedOverVariable Z z) a b :
    IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a ⊓ z.step b) : W.M.F) ∧
      IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a ⊔ z.step b) : W.M.F) := by
  have hPrimaryStepRepresentation : ∀ {x : W.M.F}, IsFixedOverVariable Z x → ∀ g : ↥DigitRenamingGroup, renameDigits g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← filtration_action_step, ← smul_eq_act_on_filtration, hx g hg]
  constructor <;> intro g hg <;>
  · rw [smul_eq_act_on_filtration]
    unfold actOnFiltration RankedSubspaceSystem.mapFiltration
    rw [ValuedFiltration.map_valuation_preserving_unit_step]
    simp only [OrderHom.coe_mk, SubspaceSystem.Hom.subspace_hom_app_inf, SubspaceSystem.Hom.subspace_hom_app_sup, hPrimaryStepRepresentation hy g hg, hPrimaryStepRepresentation hz g hg]

open IndexedPartitionFiltration ConstraintTerm in
/-- An independent partition and a fixed filtration have step intersection rank equal to the product of their individual step ranks. -/
theorem rank_partition_step_inf_of_indep [W.IsDense] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : IsFixedOverVariable Z y) a b :
    val ((kernelPartitionFiltration W E).step a ⊓ y.step b) = val ((kernelPartitionFiltration W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.exists_lift_of_slice_tuple_mem_up h
  have hGeneratedAwayFromBlock := IsFixedOverVariable.complCoordPartition hy hoff
  have hY : IsFinitelySupportedSubspace (Setoid.ker (renameDigits B.g⁻¹ E)) B.I := by
    unfold IsFinitelySupportedSubspace
    rw [← partition_move_le_iff (B.g : Equiv.Perm DigitSampleSpace), ← ker_rename_digits, DigitProbabilityLemmas.rename_digits_mul_inv_cancel]
    exact hon
  have hF : B.g⁻¹ • kernelPartitionFiltration W E = kernelPartitionFiltration W (renameDigits B.g⁻¹ E) := smul_partitionFiltration B.g⁻¹ h.1
  have hPrimaryStepRepresentation : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ ↦ rfl
  have hU : (kernelPartitionFiltration W (renameDigits B.g⁻¹ E)).step a ∈ supportedStepSet HasFiniteFiltrationSupport W.F B.I :=
    ⟨F (Setoid.ker (renameDigits B.g⁻¹ E)), a, ⟨B.I, isSupported_stepFiltration hY⟩, isSupported_stepFiltration hY, rfl⟩
  have key := unitStep hU (ι := Unit) (hGeneratedAwayFromBlock b)
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at key
  calc val ((kernelPartitionFiltration W E).step a ⊓ y.step b)
      = RankedSubspaceSystem.subspaceRank ((B.g⁻¹ • y).step b ⊓ (kernelPartitionFiltration W (renameDigits B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← hPrimaryStepRepresentation, ← hPrimaryStepRepresentation, ← SubspaceSystem.Hom.subspace_hom_app_inf, W.subspace_action_preserves_rank]
        rfl
    _ = val ((kernelPartitionFiltration W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← hPrimaryStepRepresentation, ← hPrimaryStepRepresentation, W.subspace_action_preserves_rank, W.subspace_action_preserves_rank]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

namespace SingleDigitFiltrationSystem

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod p} {e : DigitSampleSpace → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem isFiniteMeasure_digit_system : IsFiniteMeasure D.m := (digit_measure_finite_support_mass D).1

theorem measure_compl_digit_interval : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (digit_measure_finite_support_mass D).2.1

theorem single_digit_congr_on_prime_interval (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (he : IsLocallyUniform e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.specialFiberSingleDigitFiltration γ e = D.specialFiberSingleDigitFiltration γ' e := by
  refine congr D hγ hγ' he ?_
  rw [EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem ↦ hμ (h μ hmem)) (digit_measure_finite_support_mass D).2.1

theorem single_digit_comp_prime_power_scale (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √q) e = D.specialFiberSingleDigitFiltration γ e := by
  have hScaleIdentity : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [hScaleIdentity]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.single_digit_congr_on_prime_interval (IsDigitWeight.scaleModPrimePower hγ hpos) hγ he fun μ hμ ↦ by
    simp only [Function.comp_apply, scale_mod_prime_pow_eq_self n hμ]

open DigitReplication in
theorem dist_sq_eq_slope_difference_moment (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (he : IsLocallyUniform e) :
    dist (D.specialFiberSingleDigitFiltration γ e) (D.specialFiberSingleDigitFiltration γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := digit_measure_finite_support_mass D
  have := hm.1
  have finite_alphabet_instance := integrable_slope_product hm.2.1 hγ hγ
  have alphabet_auxiliary_instance := integrable_slope_product hm.2.1 hγ' hγ'
  have fintype_source_slots := integrable_slope_product hm.2.1 hγ hγ'
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, cone_pairing_eq_joint_moment D hγ hγ he,
    cone_pairing_eq_joint_moment D hγ' hγ' he, cone_pairing_eq_joint_moment D hγ hγ' he, ← integral_add finite_alphabet_instance alphabet_auxiliary_instance,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact finite_alphabet_instance.add alphabet_auxiliary_instance
  · exact fintype_source_slots.const_mul 2

/-- This convolves the weighted single-digit filtrations over the finite index family. -/
def digitBoxSum (γ : σ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod p) :=
  finsetBoxFold Finset.univ fun α ↦ D.specialFiberSingleDigitFiltration (γ α) (E α)

omit [W.IsDense] in
theorem single_digit_fixed_by_stabilizer (hγ : IsDigitWeight p γ) (hE : IsLocallyUniform fun ω α ↦ E α ω) α :
    IsFixedOverVariable (fun ω α ↦ E α ω) (D.specialFiberSingleDigitFiltration γ (E α)) :=
  IsFixedOverVariable.mono (Eqv.idempotent_fixes_image (D.eqv γ hγ) (IsLocallyUniform.trivialObject hE α)) fun _ _ hω ↦ congrFun hω α

omit [W.IsDense] in
theorem digitBoxSum_fixed_by_joint_stabilizer {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsDigitWeight p (γ α)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    IsFixedOverVariable (fun ω α ↦ E α ω) (D.digitBoxSum γ E) := fun g hg ↦ by
  unfold digitBoxSum; rw [smul_finset_box_fold]
  exact congrArg _ (funext fun α ↦ D.single_digit_fixed_by_stabilizer (hγ α) hE α g hg)

omit [W.IsDense] in
theorem smul_digitBoxSum (g : DigitRenamingGroup) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsDigitWeight p (γ α))
    (hE : IsLocallyUniform fun ω α ↦ E α ω) : g • D.digitBoxSum γ E = D.digitBoxSum γ fun α ↦ renameDigits g (E α) := by
  unfold digitBoxSum; rw [smul_finset_box_fold]
  exact congrArg _ (funext fun α ↦ D.eqv (γ α) (hγ α) g (E α) (IsLocallyUniform.trivialObject hE α))

open IsLocallyUniform in
theorem single_digit_pairing_away_coord_zero (hγ : IsDigitWeight p γ) (hE : IsLocallyUniform fun ω α ↦ E α ω) {a} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y} (hy : IsFixedOverVariable (fun ω t ↦ E (i t) ω) y) :
    conePairing (D.specialFiberSingleDigitFiltration γ (E a)) y = 0 :=
  pairing_eq_zero_of_indep (indep_uniform_coord_of_excluded_index hE hi) ((is_equivariant_replication_family D hγ).replication_bound _ (trivialObject hE a))
    (Eqv.idempotent_fixes_image (D.eqv γ hγ) (trivialObject hE a)) hy

theorem exists_flat_representation (hE : IsLocallyUniform fun ω α ↦ E α ω) {J} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, IsDigitWeight p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω ↦ ω j) (D.specialFiberSingleDigitFiltration (γ j) (E (a j))) := by
  obtain ⟨E', hPointwiseCompatibility⟩ := exists_jointly_uniform_prime_digits p ((α : σ) × Fin ((fun _ : σ ↦ 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    finitePower D (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) hE hPointwiseCompatibility
  have hc' : ValuedFiltration.IsCompatibleOppositeFamily (fun j ↦ x (a j, ⟨γ j, hγ j⟩)) fun j ↦ x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ ↦ hc.opposite_pairs _, fun _ _ ↦ hc.pairwise_split _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := ValuedFiltration.IsCompatibleOppositeFamily.exists_flat_representation (mapped_profiles_related φ hφ hc')
  exact ⟨ν, hν, Φ, fun j ↦ (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem single_digit_pairing_nonneg_of_fixed {γ} {e} (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e)
    {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) {u} (hu : IsFixedOverVariable Z u) : 0 ≤ conePairing (D.specialFiberSingleDigitFiltration γ e) u :=
  pairing_invariant_nonneg_of_self_le (is_equivariant_replication_family D hγ) (le D hγ hγ fun _ _ ↦ le_rfl) he
    (IsFixedOverVariable.fixed_over_finite_digits_of_local hu integerNodeProjectiveConv)

omit [W.IsDense] in
private theorem fixed_step_indicator_of_fixed {Δ : Type} {Z : DigitSampleSpace → Δ} {y : W.M.F} (hy : IsFixedOverVariable Z y) a :
    IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a) : W.M.F) := by
  simpa using (IsFixedOverVariable.fixed_step_inf_sup_indicators hy hy a a).1

/-- Zero pairing with a local fixed filtration forces zero pairing with every step indicator of that filtration. -/
private theorem pairing_step_zero_of_pairing_zero {γ : ℝ → ℝ≥0} {e} (hγ : IsDigitWeight p γ)
    (he : IsLocallyUniform e) {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) {y} (hy : IsFixedOverVariable Z y)
    (h0 : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0) a : conePairing (ValuedFiltration.unitStep (y.step a) : W.M.F) (D.specialFiberSingleDigitFiltration γ e) = 0 :=
  ValuedFiltration.step_pairing_eq_zero_of_nonneg (IsNonpositiveOnFixedPoints.slopeMoment ((is_equivariant_replication_family D hγ).replication_bound e he))
    (fun b ↦ by rw [cone_pairing_comm]; exact single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (fixed_step_indicator_of_fixed hy b))
    (by rw [cone_pairing_comm]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν}

theorem integral_mul_joint_test_eq_zero (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    {y z : W.M.F} (hLeftFiltrationGenerated : IsFixedOverVariable Z y) (hRightFiltrationGenerated : IsFixedOverVariable Z z) (hDigitOrthogonalToFirst : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0)
    (spectralPairPlaces : conePairing (D.specialFiberSingleDigitFiltration γ e) z = 0) {f g h : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) (ry : Φ.Rep g y)
    (hSecondFlatRepresentative : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω ↦ f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := IsFixedOverVariable.fixed_step_inf_sup_indicators hLeftFiltrationGenerated hRightFiltrationGenerated
  exact ValuedFiltration.Flat.integral_mul_joint_test_eq_zero hDigitFlatRepresentative ry hSecondFlatRepresentative
    (fun a b ↦ by rw [cone_pairing_comm]; exact single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (hfix a b).1)
    (fun a b ↦ by rw [cone_pairing_comm]; exact single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (hfix a b).2)
    (pairing_step_zero_of_pairing_zero D hγ he integerNodeProjectiveConv hLeftFiltrationGenerated hDigitOrthogonalToFirst) (pairing_step_zero_of_pairing_zero D hγ he integerNodeProjectiveConv hRightFiltrationGenerated spectralPairPlaces) hF int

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
theorem integrable_abs_pow_single_digit (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) (n : ℕ) :
    Integrable (fun t ↦ |t| ^ n) (D.specialFiberSingleDigitFiltration γ e).slopeMeasure := by
  obtain ⟨ρ, hle⟩ := hγ.exists_uniform_digit_weight_bound
  have hγ' : IsDigitWeight p (fun μ ↦ ρ - γ μ) := (IsDigitWeight.const ρ).subtractProfiles hγ.1
  have hBaseChangeRel : IsDigitWeight p (1 : ℝ → NNReal) := IsDigitWeight.const 1
  have hConvolutionClosed : box (D.specialFiberSingleDigitFiltration γ e) (D.specialFiberSingleDigitFiltration (fun μ ↦ ρ - γ μ) e) = ρ • kernelPartitionFiltration W e := by
    rw [← add D hγ hγ' he,
      D.single_digit_congr_on_prime_interval (hγ.add hγ') (hBaseChangeRel.smul ρ) he
        (fun μ hμ ↦ by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      smul D hBaseChangeRel he, D.one e he]
  have hfix : IsFixedOverVariable e (D.specialFiberSingleDigitFiltration γ e) := fun g hg ↦ by rw [D.eqv γ hγ g e he, hg]
  have hCoordIdentity := integral_slope_excess_le_box_of_pairing (x := D.specialFiberSingleDigitFiltration γ e) (y := D.specialFiberSingleDigitFiltration (fun μ ↦ ρ - γ μ) e)
    (fun a ↦ by rw [cone_pairing_comm]; exact single_digit_pairing_nonneg_of_fixed D hγ' he he.1 (fixed_step_indicator_of_fixed hfix a))
  rw [hConvolutionClosed] at hCoordIdentity
  have hMeasureSliceBounds := law_partitionFiltration_gaussian (W := W) he.1
  have hTotalValuationComparison : totalValuation (W.M.Sub Unit) = 1 := by rw [← slope_measure_real_univ (kernelPartitionFiltration W e), hMeasureSliceBounds]; simp
  have hFiltrationLawMass : ∀ x : W.M.F, IsProbabilityMeasure x.slopeMeasure := fun x ↦
    isProbabilityMeasure_iff_real.2 (by rw [slope_measure_real_univ, hTotalValuationComparison])
  have hIntegratedFormula : ∀ x : W.M.F, IsNonpositiveOnFixedPoints x → ∫ t, t ∂x.slopeMeasure = 0 := fun x hx ↦ IsNonpositiveOnFixedPoints.slopeMoment hx
  refine integrable_abs_pow_of_stop_loss_order (μ := (D.specialFiberSingleDigitFiltration γ e).slopeMeasure) (μ' := (ρ • kernelPartitionFiltration W e).slopeMeasure) ?_ ?_ ?_
    hCoordIdentity n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (integrable_fst_joint_slope_measure _ _)
  · intro s
    rw [law_smul_eq_map, hMeasureSliceBounds, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [hIntegratedFormula _ ((is_equivariant_replication_family D hγ).replication_bound e he), hIntegratedFormula _ (IsNonpositiveOnFixedPoints.smul (partitionFiltration_replication_bound he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem rep_single_digit_has_all_moments (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {f : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) :
    HasAllAbsoluteMoments ν f :=
  ⟨Φ.profile_measurable hDigitFlatRepresentative, fun n ↦ (ValuedFiltration.Flat.integrable_coord_mul_quantileMeasure hDigitFlatRepresentative (F := fun t ↦ |t| ^ n)
    (by fun_prop)).1 (D.integrable_abs_pow_single_digit hγ he n)⟩

end SingleDigitFiltrationSystem

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

namespace SingleDigitFiltrationSystem

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, IsDigitWeight p (β α))
  {E : Option σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω o ↦ E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

/-- This is the step pairing of the distinguished weighted digit with the convolution of the remaining weighted digits. -/
def digitStepPairing (β : σ → ℝ → ℝ≥0) (E : Option σ → DigitSampleSpace → ZMod p) (a : ℝ) γ :=
  ValuedFiltration.tailSecondMoment (D.specialFiberSingleDigitFiltration γ (E none)) (D.digitBoxSum β fun α ↦ E (some α)) a

private lemma uniform_some_subfamily {E : Option σ → DigitSampleSpace → ZMod p}
    (hE : IsLocallyUniform fun ω o ↦ E o ω) : IsLocallyUniform fun ω α ↦ E (some α) ω :=
  IsLocallyUniform.of_reindexing hE (Option.some_injective σ)

private lemma remaining_digit_box_fixed (D : SingleDigitFiltrationSystem W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, IsDigitWeight p (β α)) {E : Option σ → DigitSampleSpace → ZMod p}
    (hE : IsLocallyUniform fun ω o ↦ E o ω) :
    IsFixedOverVariable (fun ω o ↦ E o ω) (D.digitBoxSum β fun α ↦ E (some α)) :=
  IsFixedOverVariable.mono (digitBoxSum_fixed_by_joint_stabilizer D hβ (uniform_some_subfamily hE))
    fun _ _ hω ↦ funext fun α ↦ congrFun hω (some α)

/-- Two weighted realizations of the distinguished digit and the remaining convolution have simultaneous representatives in one finite-measure flat. -/
private lemma exists_flat_rep_digit_and_remainder (D : SingleDigitFiltrationSystem W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, IsDigitWeight p (β α)) {E : Option σ → DigitSampleSpace → ZMod p}
    (hE : IsLocallyUniform fun ω o ↦ E o ω) {γ γ' : ℝ → NNReal} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.specialFiberSingleDigitFiltration γ (E none)) ∧ Φ.Rep f' (D.specialFiberSingleDigitFiltration γ' (E none)) ∧
        Φ.Rep g (D.digitBoxSum β fun α ↦ E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE
    (J := Option (Option σ))
    (fun j ↦ j.elim none id) (fun j ↦ j.elim γ' fun o ↦ o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω ↦ ω (some none), fun ω ↦ ω none, fun ω ↦ ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, rep_finset_sum_of_rep_box Finset.univ fun α ↦ hΦ (some (some α))⟩

private lemma isDigitWeight_indicator_one {I} (hI : MeasurableSet I) : IsDigitWeight p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma norm_sq_single_digit_indicator (D : SingleDigitFiltrationSystem W)
    {e} (he : IsLocallyUniform e) {I} (hI : MeasurableSet I) :
    radialNorm (D.specialFiberSingleDigitFiltration (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← cone_pairing_self, cone_pairing_eq_joint_moment D (isDigitWeight_indicator_one hI)
    (isDigitWeight_indicator_one hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem step_pairing_invariant_uniform_family (hγ : IsDigitWeight p γ) {E' : Option σ → DigitSampleSpace → ZMod p} (hPointwiseCompatibility : IsLocallyUniform fun ω o ↦ E' o ω) :
    D.digitStepPairing β E a γ = D.digitStepPairing β E' a γ := by
  obtain ⟨g, hg⟩ := IsLocallyUniform.exists_renaming_of_fiber_card_eq hE hPointwiseCompatibility
  have hb : g • D.specialFiberSingleDigitFiltration γ (E none) = D.specialFiberSingleDigitFiltration γ (E' none) := by
    rw [D.eqv γ hγ g _ (IsLocallyUniform.trivialObject hE none), hg]
  have hr : g • D.digitBoxSum β (fun α ↦ E (some α)) = D.digitBoxSum β fun α ↦ E' (some α) := by
    rw [SingleDigitFiltrationSystem.smul_digitBoxSum D g hβ (uniform_some_subfamily hE)]
    simp only [hg]
  show ValuedFiltration.tailSecondMoment _ _ a = ValuedFiltration.tailSecondMoment _ _ a
  rw [← hb, ← hr, step_pairing_action_invariant]

open ValuedFiltration in
theorem digit_step_pairing_smul_sq (hγ : IsDigitWeight p γ) (c : ℝ≥0) : D.digitStepPairing β E a (c • γ) = c ^ 2 * D.digitStepPairing β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := exists_flat_rep_digit_and_remainder D hβ hE hγ hγ
  show tailSecondMoment _ _ a = _ * tailSecondMoment _ _ a
  rw [smul D hγ (IsLocallyUniform.trivialObject hE none)]
  exact Flat.tail_energy_smul_eq_sq_mul hf hg c a

/-- The square root of the step pairing varies by at most the distance between the corresponding digit filtrations. -/
theorem abs_sqrt_step_pairing_sub_le (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') :
    |√(D.digitStepPairing β E a γ) - √(D.digitStepPairing β E a γ')| ≤ dist (D.specialFiberSingleDigitFiltration γ (E none)) (D.specialFiberSingleDigitFiltration γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := exists_flat_rep_digit_and_remainder D hβ hE hγ hγ'
  exact ValuedFiltration.Flat.abs_sqrt_tail_energy_sub_le_dist hf hf' hg a

open ValuedFiltration in
/-- For disjoint weights, the step pairing of their sum is the sum of their step pairings. -/
theorem step_pairing_add_of_disjoint_weights (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.digitStepPairing β E a (γ + γ') = D.digitStepPairing β E a γ + D.digitStepPairing β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := exists_flat_rep_digit_and_remainder D hβ hE hγ hγ'
  have he := IsLocallyUniform.trivialObject hE none
  have hz := digitBoxSum_fixed_by_joint_stabilizer D hβ (uniform_some_subfamily hE)
  have hip : conePairing (D.specialFiberSingleDigitFiltration γ (E none)) (D.specialFiberSingleDigitFiltration γ' (E none)) = 0 := by
    rw [cone_pairing_eq_joint_moment D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have hDualWeightPairing :=
    single_digit_pairing_away_coord_zero D hγ hE (i := some) (fun t ↦ Option.some_ne_none t) hz
  show tailSecondMoment _ _ a = tailSecondMoment _ _ a + tailSecondMoment _ _ a
  rw [add D hγ hγ' he]
  exact tail_energy_box_eq_add_of_cross_zero D hγ he hE.1
    (single_digit_fixed_by_stabilizer D hγ' hE none) (remaining_digit_box_fixed D hβ hE) hip hDualWeightPairing hf hf' hg a

theorem step_pairing_one_eq_rank_mul_log : D.digitStepPairing β E a 1 = val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * Real.log p := by
  have he := IsLocallyUniform.trivialObject hE none
  have hind := IsLocallyUniform.indep_uniform_coord_of_excluded_index hE (a := none) (i := some)
    fun t ↦ Option.some_ne_none t
  have hz := digitBoxSum_fixed_by_joint_stabilizer D hβ (uniform_some_subfamily hE)
  show ValuedFiltration.tailSecondMoment _ _ a = _
  rw [D.one _ he, ValuedFiltration.tail_second_moment_of_indep (rank_partition_step_inf_of_indep hind hz) a,
    norm_sq_partitionFiltration he.1, IsLocallyUniform.H he, ZMod.card]


open Finset ValuedFiltration IsLocallyUniform Sigma Option RankedSubspaceSystem NNReal in
theorem step_pairing_comp_sqrt_two_scale (hγ : IsDigitWeight p γ) : D.digitStepPairing β E a (γ ∘ scaleModPrimePower p √2) = D.digitStepPairing β E a γ := by
  let q : Option σ → ℕ := fun o ↦ o.elim 2 fun _ ↦ 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', hPointwiseCompatibility⟩ := exists_jointly_uniform_prime_digits p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := finitePower D q hq hE hPointwiseCompatibility
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set rescaledWeight := γ ∘ scaleModPrimePower p √((2 : ℕ) : ℝ)
  have hRescaledDigitWeight : IsDigitWeight p rescaledWeight := IsDigitWeight.scaleModPrimePower hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o ↦
    o.elim ⟨none, l⟩ fun α ↦ ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg fst hh) nofun
    · exact absurd (congrArg fst hh) nofun
    · exact congrArg some (some.inj (congrArg fst hh))
  let b : Fin 2 → W.M.F := fun l ↦ D.specialFiberSingleDigitFiltration rescaledWeight (E' (i l none))
  let y : W.M.F := D.digitBoxSum β fun α ↦ E' (i 0 (some α))
  have hRestrictedFamilyUniform := fun l ↦ of_reindexing hPointwiseCompatibility (hi l)
  have hbx := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.digitBoxSum β fun α ↦ E (some α)) =
      mapFiltration φ hφ (finsetBoxFold univ fun α ↦ x (some α, ⟨β α, hβ α⟩)) := by
    rw [map_filtration_finset_box]
    exact congrArg _ <| funext fun α ↦ (hx (some α) ⟨β α, hβ α⟩).1.symm
  have hFirstCommonModelImage : mapFiltration ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (sqrt ((2 : ℕ) : NNReal))⁻¹ • finsetBoxFold (univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have hRemainingCommonModelImage : mapFiltration ψ hψ (finsetBoxFold univ fun α ↦ x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [map_filtration_finset_box]
    refine congrArg (finsetBoxFold univ) (funext fun α ↦ ?_)
    have hs : sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have hBaseChangeRel : (univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun l _ ↦ Fin.ext (by
        have := l.2
        simp only [q, elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, hBaseChangeRel]
    simp only [finsetBoxFold, toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [cone_box_comm, box_zero_left]
    exact single_digit_comp_prime_power_scale D (hβ α) (trivialObject hPointwiseCompatibility _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hPointwiseCompatibility (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l ↦ i l none) fun α ↦ i 0 (some α)) (Sum.elim (fun _ ↦ rescaledWeight) β)
    (by rintro (_ | α); exacts [hRescaledDigitWeight, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω ↦ ω (Sum.inl l)) (b l) := fun l ↦ hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω ↦ ∑ α, ω (Sum.inr α)) y := rep_finset_sum_of_rep_box univ fun α ↦ hΦ (Sum.inr α)
  have hB : finsetBoxFold univ b = box (b 0) (b 1) := by
    have := rep_finset_sum_of_rep_box univ hb
    simp only [Fin.sum_univ_two] at this
    exact Flat.eq_of_same_limit_data this (Φ.add (hb 0) (hb 1))
  have hSecondBlockFixed : IsFixedOverVariable (fun ω (_ : Unit) ↦ E' (i 1 none) ω) (b 1) :=
    IsFixedOverVariable.mono (Eqv.idempotent_fixes_image (D.eqv rescaledWeight hRescaledDigitWeight) (trivialObject hPointwiseCompatibility _))
      fun _ _ hω ↦ congrFun hω ()
  have hFirstRemainderFixed : IsFixedOverVariable (fun ω α ↦ E' (i 0 (some α)) ω) y :=
    digitBoxSum_fixed_by_joint_stabilizer D hβ (of_reindexing hPointwiseCompatibility fun α α' hh ↦ some.inj (hi 0 hh))
  have hip : conePairing (b 0) (b 1) = 0 :=
    single_digit_pairing_away_coord_zero D hRescaledDigitWeight hPointwiseCompatibility (i := fun _ : Unit ↦ i 1 none)
      (fun _ hh ↦ absurd (congrArg (fun s ↦ s.2.val) hh) (by simp [i])) hSecondBlockFixed
  have hDualWeightPairing : conePairing (b 0) y = 0 :=
    single_digit_pairing_away_coord_zero D hRescaledDigitWeight hPointwiseCompatibility (i := fun α ↦ i 0 (some α))
      (fun _ hh ↦ by have := congrArg fst hh; simp [i] at this) hFirstRemainderFixed
  have hsplit : tailSecondMoment (box (b 0) (b 1)) y a = tailSecondMoment (b 0) y a + tailSecondMoment (b 1) y a :=
    tail_energy_box_eq_add_of_cross_zero D hRescaledDigitWeight (trivialObject hPointwiseCompatibility _) hPointwiseCompatibility.1
      (single_digit_fixed_by_stabilizer D hRescaledDigitWeight hPointwiseCompatibility _)
      (IsFixedOverVariable.mono hFirstRemainderFixed fun _ _ hω ↦ funext fun α ↦ congrFun hω _)
      hip hDualWeightPairing (hb 0) (hb 1) hy a
  have hconj : ∀ l, tailSecondMoment (b l) y a = D.digitStepPairing β E a rescaledWeight := by
    intro l
    rw [← step_pairing_invariant_uniform_family D hβ (hRestrictedFamilyUniform l) a hRescaledDigitWeight hE]
    rfl
  show _ = tailSecondMoment _ _ a
  rw [hbx, hrx, step_pairing_map_rank_preserving, ← step_pairing_map_rank_preserving ψ hψ, hFirstCommonModelImage, hRemainingCommonModelImage, hB,
    Flat.tail_energy_smul_eq_sq_mul (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

open Set Real ValuedFiltration in
/-- At primes at least three, the step pairing of an indicator-weight digit equals the other step rank times the indicator-set measure. -/
theorem step_pairing_indicator_eq_rank_mul_mass (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.digitStepPairing β E a (I.indicator 1) = val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * D.m.real I := by
  have he := IsLocallyUniform.trivialObject hE none
  have := isFiniteMeasure_digit_system D
  set s := val ((D.digitBoxSum β fun α ↦ E (some α)).step a)
  obtain ⟨ν, hν, hIndicatorMeasureFormula⟩ := exists_measure_of_dominated_additive D.m (fun J ↦ D.digitStepPairing β E a (J.indicator 1))
    (fun _ _ ↦ tail_second_moment_nonneg _ _ _)
    (fun _ shift_scale_tendsto_atTop ↦ (tail_second_moment_le_norm_sq _ _ _).trans (norm_sq_single_digit_indicator D he shift_scale_tendsto_atTop).le)
    (fun J J' shift_scale_tendsto_atTop hJ' hd ↦ by
      rw [indicator_union_of_disjoint hd]
      refine step_pairing_add_of_disjoint_weights D hβ hE a (isDigitWeight_indicator_one shift_scale_tendsto_atTop) (isDigitWeight_indicator_one hJ') fun μ ↦ ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real univ = s * log p := by
    rw [hIndicatorMeasureFormula _ MeasurableSet.univ, indicator_univ]
    exact step_pairing_one_eq_rank_mul_log D hβ hE a
  rw [← hIndicatorMeasureFormula I hI, digit_measure_eq_logDigitMeasure D hp]
  have log_node_abs_le_sq : 0 < log p := log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := univ)]
    · exact h1
  have hsupp : ν (Ico 1 (p : ℝ))ᶜ = 0 := by
    have shift_scale_tendsto_atTop : MeasurableSet (Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (hIndicatorMeasureFormula _ shift_scale_tendsto_atTop).trans_le ((tail_second_moment_le_norm_sq _ _ _).trans (norm_sq_single_digit_indicator D he shift_scale_tendsto_atTop).le)
    have hm0 : D.m.real (Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, measure_compl_digit_interval D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have hNormalizedWeightCondition : Measure.map (scaleModPrimePower p √2) ν = ν := by
    refine Measure.ext fun J shift_scale_tendsto_atTop ↦ ?_
    have hJ' : MeasurableSet (scaleModPrimePower p √2 ⁻¹' J) := measurable_scale_mod_prime _ shift_scale_tendsto_atTop
    rw [Measure.map_apply (measurable_scale_mod_prime (p := p) _) shift_scale_tendsto_atTop, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [hIndicatorMeasureFormula _ hJ', hIndicatorMeasureFormula _ shift_scale_tendsto_atTop]
    have hind : (scaleModPrimePower p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ scaleModPrimePower p √2 := by
      funext μ
      by_cases hμ : scaleModPrimePower p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact step_pairing_comp_sqrt_two_scale D hβ hE a (isDigitWeight_indicator_one shift_scale_tendsto_atTop)
  set c : NNReal := (toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have hRealMeasureMass : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J ↦ by
    simp [measureReal_def, hc]
  have hNormalizedMeasureIdentification := measure_eq_log_of_sqrt_two_invariant hp (c • ν)
    (by simp [hsupp])
    (by rw [hRealMeasureMass, huniv]; field_simp)
    (by rw [Measure.map_smul, hNormalizedWeightCondition]; exact (measurable_scale_mod_prime (p := p) _).aemeasurable)
  rw [← hNormalizedMeasureIdentification, hRealMeasureMass]
  field_simp

private lemma step_pairing_simple_eq_rank_mul_norm_sq (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.digitStepPairing β E a f =
      val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * radialNorm (D.specialFiberSingleDigitFiltration f (E none)) ^ 2 := by
  have he := IsLocallyUniform.trivialObject hE none
  refine SimpleFunc.induction (fun c {I} hI ↦ ?_) (fun f g hdis hf hg ↦ ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, digit_step_pairing_smul_sq D hβ hE a (isDigitWeight_indicator_one hI) c, step_pairing_indicator_eq_rank_mul_mass D hβ hE a hp hI,
      smul D (isDigitWeight_indicator_one hI) he, radial_norm_smul, mul_pow,
      norm_sq_single_digit_indicator D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have hDisjointSupportsAtPoint := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at hDisjointSupportsAtPoint
        simp [hDisjointSupportsAtPoint]
    have hip : conePairing (D.specialFiberSingleDigitFiltration f (E none)) (D.specialFiberSingleDigitFiltration g (E none)) = 0 := by
      rw [cone_pairing_eq_joint_moment D (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, step_pairing_add_of_disjoint_weights D hβ hE a (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) hfg,
      hf, hg, add D (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) he,
      radial_norm_sq_box, hip]
    ring

open Real in
/-- For primes at least three, the distinguished digit's step pairing equals its squared norm times the step rank of the remaining convolution. -/
theorem step_pairing_eq_rank_mul_norm_sq (hp : 3 ≤ p) (hγ : IsDigitWeight p γ) :
    D.digitStepPairing β E a γ = val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * radialNorm (D.specialFiberSingleDigitFiltration γ (E none)) ^ 2 := by
  have he := IsLocallyUniform.trivialObject hE none
  have := isFiniteMeasure_digit_system D
  set s := val ((D.digitBoxSum β fun α ↦ E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := step_pairing_one_eq_rank_mul_log D hβ hE a
    have h2 : 0 ≤ D.digitStepPairing β E a 1 := ValuedFiltration.tail_second_moment_nonneg _ _ _
    have log_node_abs_le_sq : 0 < log p := log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 log_node_abs_le_sq
  obtain ⟨f, hf⟩ := IsDigitWeight.exists_simpleFunc_weight_L2_approx hγ
    (measure_compl_digit_interval D)
  set b := D.specialFiberSingleDigitFiltration γ (E none)
  have hd : Tendsto (fun n ↦ dist (D.specialFiberSingleDigitFiltration (f n) (E none)) b) atTop (nhds 0) := by
    have hsq := (continuous_sqrt.tendsto 0).comp hf
    rw [sqrt_zero] at hsq
    refine hsq.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [← dist_sq_eq_slope_difference_moment D (isDigitWeight_simpleFunc (f n)) hγ he,
      sqrt_sq dist_nonneg]
  have hu : Tendsto (fun n ↦ √(D.digitStepPairing β E a (f n))) atTop
      (nhds √(D.digitStepPairing β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ ?_) hd)
    rw [norm_eq_abs]
    exact abs_sqrt_step_pairing_sub_le D hβ hE a (isDigitWeight_simpleFunc (f n)) hγ
  have statusFlagWeight : Tendsto (fun n ↦ √(D.digitStepPairing β E a (f n))) atTop
      (nhds (√s * radialNorm b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ ?_) hmul)
    rw [step_pairing_simple_eq_rank_mul_norm_sq D hβ hE a hp (f n), sqrt_mul hs, sqrt_sq (radial_norm_nonneg _),
      norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu statusFlagWeight
  have h0 : 0 ≤ D.digitStepPairing β E a γ := ValuedFiltration.tail_second_moment_nonneg _ _ _
  rw [← sq_sqrt h0, hlim, mul_pow, sq_sqrt hs]

end SingleDigitFiltrationSystem

namespace SingleDigitFiltrationSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsDigitWeight p (γ α))
  {E : σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α ↦ E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.specialFiberSingleDigitFiltration (γ α) (E α)))
include rep
open Finset in
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem rep_sum_sub_digit_eq_rest (j : σ) :
    Φ.Rep (fun ω ↦ ∑ i, X i ω - X j ω) (D.digitBoxSum (fun i : {i // i ≠ j} ↦ γ i) fun i ↦ E i) := by
  have e : (fun ω ↦ ∑ i, X i ω - X j ω) = fun ω ↦ ∑ i : {i // i ≠ j}, X i ω := funext fun ω ↦ by
    rw [← sum_erase_eq_sub (mem_univ j)]
    exact sum_subtype _ (by simp) _
  rw [e]
  exact rep_finset_sum_of_rep_box _ fun i ↦ rep i
private theorem rest_sum_has_all_moments (j : σ) : HasAllAbsoluteMoments ν fun ω ↦ ∑ i, X i ω - X j ω :=
  (HasAllAbsoluteMoments.joinVal _ fun i _ ↦ D.rep_single_digit_has_all_moments (hγ i) (hE.trivialObject i) (rep i)).subtractProfiles
    (D.rep_single_digit_has_all_moments (hγ j) (hE.trivialObject j) (rep j))
/-- This is the mixed moment linear in the distinguished digit and weighted by a power of the remaining sum, which vanishes in the flat calculation. -/
private theorem mixedDigitLinearMoment (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.of_reindexing (τ := {i // i ≠ j}) Subtype.val_injective
  have hLeftFiltrationGenerated := D.digitBoxSum_fixed_by_joint_stabilizer (fun i : {i // i ≠ j} ↦ hγ i) hR
  have hDigitOrthogonalToFirst := D.single_digit_pairing_away_coord_zero (hγ j) hE (i := Subtype.val) (fun t ↦ t.2) hLeftFiltrationGenerated
  have r := D.rep_sum_sub_digit_eq_rest rep j
  exact D.integral_mul_joint_test_eq_zero (hγ j) (hE.trivialObject j) hR.1 hLeftFiltrationGenerated hLeftFiltrationGenerated hDigitOrthogonalToFirst hDigitOrthogonalToFirst (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.rep_single_digit_has_all_moments (hγ j) (hE.trivialObject j) (rep j)).mul ((D.rest_sum_has_all_moments hγ hE rep j).pow n)).integrable_of_moment_or_weight
/-- Under the prime bound, the mixed moment of a squared digit and a power of the remaining sum factors into variance and remainder moment. -/
private theorem integral_digit_sq_mul_rest_pow (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    radialNorm (D.specialFiberSingleDigitFiltration (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.rest_sum_has_all_moments hγ hE rep j
  exact ValuedFiltration.Flat.integral_sq_mul_eq_mul_integral (rep j) (D.rep_sum_sub_digit_eq_rest rep j) (fun a ↦ D.step_pairing_eq_rank_mul_norm_sq
    (fun i : {i // i ≠ j} ↦ hγ i) (hE.of_reindexing (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.rep_single_digit_has_all_moments (hγ j) (hE.trivialObject j) (rep j)).pow 2).mul (hO.pow n)).integrable_of_moment_or_weight (hO.pow n).integrable_of_moment_or_weight
/-- The next even moment of a digit sum is controlled by the preceding moment times total variance plus a sum of high individual moments. -/
private theorem even_moment_sum_recursion_with_error (hp : 3 ≤ p) {δ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  even_sum_moment_le_variance_bound (fun j ↦ D.rep_single_digit_has_all_moments (hγ j) (hE.trivialObject j) (rep j))
    (fun j ↦ integral_nonneg fun ω ↦ sq_nonneg _) hδ m (D.mixedDigitLinearMoment hγ hE rep) fun j ↦
      ValuedFiltration.Flat.radial_norm_sq_eq_weighted_rank_sum (rep j) ▸ D.integral_digit_sq_mul_rest_pow hγ hE rep hp j (2 * m)
end Flat

theorem integrable_pow_digitBoxSum (n : ℕ) : Integrable (fun t : ℝ ↦ t ^ n) (D.digitBoxSum γ E).slopeMeasure := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_representation hE (·) γ hγ
  exact (ValuedFiltration.Flat.integrable_coord_mul_quantileMeasure (rep_finset_sum_of_rep_box _ rep) (by fun_prop)).2
    ((HasAllAbsoluteMoments.joinVal _ fun i _ ↦ D.rep_single_digit_has_all_moments (hγ i) (hE.trivialObject i) (rep i)).pow n).integrable_of_moment_or_weight
theorem sum_digit_norm_sq_le_box_norm_sq : ∑ α, radialNorm (D.specialFiberSingleDigitFiltration (γ α) (E α)) ^ 2 ≤ radialNorm (D.digitBoxSum γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_representation hE (·) γ hγ
  have hX := fun α ↦ D.rep_single_digit_has_all_moments (hγ α) (hE.trivialObject α) (rep α)
  have hU := HasAllAbsoluteMoments.joinVal Finset.univ fun α _ ↦ hX α
  rw [digitBoxSum, ValuedFiltration.Flat.radial_norm_sq_eq_weighted_rank_sum (rep_finset_sum_of_rep_box Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, radialNorm (D.specialFiberSingleDigitFiltration (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ ↦ ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ ↦ ((hX α).mul hU).integrable_of_moment_or_weight]
      simp only [← Finset.sum_mul, sq]
  rw [ValuedFiltration.Flat.radial_norm_sq_eq_weighted_rank_sum (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).integrable_of_moment_or_weight ((hX α).pow 2).integrable_of_moment_or_weight]
  simpa [mul_sub, sq] using D.mixedDigitLinearMoment hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem digit_law_eq_of_uniform_inputs α {e e'} (he : IsLocallyUniform e) (hBasisEmbeddingOrPos : IsLocallyUniform e') :
    (D.specialFiberSingleDigitFiltration (γ α) e).slopeMeasure = (D.specialFiberSingleDigitFiltration (γ α) e').slopeMeasure := by
  obtain ⟨g, hg⟩ := conj' he.1 hBasisEmbeddingOrPos.1 fun c ↦ (he.2 c).trans (hBasisEmbeddingOrPos.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (law_mean_invariant_under_action g _).1.symm
open Finset ValuedFiltration in
/-- Replication gives the digit convolution moment recursion with an explicit error term at inverse prime-power scale. -/
theorem digit_box_moment_replication_error (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.digitBoxSum γ E).slopeMeasure ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, radialNorm (D.specialFiberSingleDigitFiltration (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.digitBoxSum γ E).slopeMeasure) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.specialFiberSingleDigitFiltration (γ α) (E α)).slopeMeasure) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', hPointwiseCompatibility⟩ := exists_jointly_uniform_prime_digits p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.finitePower (fun _ ↦ q) (fun _ ↦ hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE hPointwiseCompatibility
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have hReplicationScaleSq : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [hReplicationScaleSq, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (map_filtration_slope_measure φ hφ (finsetBoxFold univ fun α ↦ x (α, ⟨γ α, hγ α⟩))).trans
    (map_filtration_slope_measure ψ hψ _).symm
  simp only [map_filtration_finset_box, hx, hc,
    D.single_digit_comp_prime_power_scale (hγ _) (hPointwiseCompatibility.trivialObject _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_representation hPointwiseCompatibility (·) (fun j ↦ γ j.1) fun j ↦ hγ j.1
  have jetDeficitMoment : ∀ k : ℕ, ∫ s, s ^ k ∂(D.digitBoxSum γ E).slopeMeasure = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k ↦ by
    rw [digitBoxSum, law, Flat.integral_prod_measure_eq_quantile
      (rep_finset_sum_of_rep_box _ fun α ↦ Φ.smul c (rep_finset_sum_of_rep_box _ fun l ↦ rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, mul_sum]
  have bounded_measurable_real_restrict : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.specialFiberSingleDigitFiltration (γ j.1) (E j.1)).slopeMeasure := fun j k ↦ by
    rw [← D.digit_law_eq_of_uniform_inputs hγ j.1 (hPointwiseCompatibility.trivialObject j) (hE.trivialObject j.1), Flat.integral_prod_measure_eq_quantile (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.even_moment_sum_recursion_with_error (X := fun j (ω : _ → ℝ) ↦ c * ω j) (fun j ↦ (hγ j.1).smul c) hPointwiseCompatibility
    (fun j ↦ by rw [D.smul (hγ j.1) (hPointwiseCompatibility.trivialObject j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [bounded_measurable_real_restrict, Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul,
    ← mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [jetDeficitMoment, radial_norm_sq_eq_slope_second_moment, Fintype.sum_sigma, ← mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [hReplicationScaleSq, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
/-- The next even moment of a digit convolution is bounded by the current even moment times its squared norm and the Gaussian recursion factor. -/
theorem digit_box_even_moment_recursion (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.digitBoxSum γ E).slopeMeasure ≤
    (2 * m + 1) * (radialNorm (D.digitBoxSum γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.digitBoxSum γ E).slopeMeasure) := by
  have ht : Tendsto (fun N : ℕ ↦ ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ ↦ (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h ↦
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ ↦ (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N ↦ D.digit_box_moment_replication_error hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.sum_digit_norm_sq_le_box_norm_sq hγ hE)
      (integral_nonneg fun s ↦ (even_two_mul m).pow_nonneg s)) (by positivity))
/-- For primes at least three, every admissibly weighted jointly uniform digit convolution satisfies the Gaussian even moment bounds. -/
theorem digitBoxSum_has_gaussian_moment_bounds (hp : 3 ≤ p) : HasGaussianEvenMomentBounds (D.digitBoxSum γ E) := fun k ↦ ⟨D.integrable_pow_digitBoxSum hγ hE _, by
  induction k with
  | zero => simp [(ValuedFiltration.slope_measure_real_univ (D.digitBoxSum γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [ValuedFiltration.radial_norm_sq_eq_slope_second_moment]
    refine (D.digit_box_even_moment_recursion hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end SingleDigitFiltrationSystem

end Shukta.DigitFiltrations
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]

/-- Finite convolutions of admissibly weighted jointly uniform digits satisfy Gaussian bounds on their even moments. -/
theorem SingleDigitFiltrationSystem.finite_digit_box_gaussian_moments (D : SingleDigitFiltrationSystem W) (hp : 3 ≤ p) {σ} [Fintype σ] [DecidableEq σ]
    {E : σ → DigitSampleSpace → ZMod p}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsDigitWeight p (γ α)) :
    HasGaussianEvenMomentBounds (finsetBoxFold Finset.univ fun α ↦ D.specialFiberSingleDigitFiltration (γ α) (E α)) :=
  D.digitBoxSum_has_gaussian_moment_bounds hγ hE hp
end Shukta.DigitFiltrations
end
end
end
