module

public import DigitFiltration.Projective.KernelConvolutions
public import Ultraproduct.EquivariantExtensions

/-! Builds actions from eventual subgroup actions and uses ultralimits of shifted kernels to obtain projective pairs. -/

section
@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- Builds a group action on an ultralimit from actions of subgroups that eventually contain each group element. -/
theorem exists_action_of_eventual_subgroups {I} {𝒰 : Ultrafilter I} {P : I → RankedSubspaceSystem.{0} K} {N : RankedSubspaceSystem.{0} K}
    (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 P N)
    {Γ} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, SubspaceSystemAction (H i) (P i)) : ∃ (B : RankedSubspaceSystem.SubspaceSystemAction Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.inducedValuation S) = U.inducedValuation fun i ↦ ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i ↦ if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g ↦
    (hH g).mono fun i hi ↦ by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.exists_equivariant_group_action fun i ↦ (⟨(b i).toSubspaceSystemAction, (b i).subspaceRank⟩ : RankedSubspaceSystem.SubspaceSystemAction (H i) (P i))
  refine ⟨⟨⟨fun g ↦ b'.hom (π g), fun ι _ A ↦ ?_, fun g h ι _ A ↦ ?_⟩, fun g ↦ b'.subspaceRank (π g)⟩,
    π, hπ, fun g ι _ S ↦ hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.surjective_quotient_projection A <;>
    simp only [hb']
  · exact U.cls_eq_of_eventually_eq ((hπ 1).mono fun i hi ↦ by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.cls_eq_of_eventually_eq (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi ↦ by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

open RankedSubspaceSystem in
/-- Packages stagewise shifted embeddings and an equivariant ultralimit used to construct the dual filtrations. -/
structure EquivariantLimitData (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (Q : PrimalDigitRealization O.a) where
  N : ℕ → RankedSubspaceSystem.{0} K
  c : ∀ n, RankPreservingSubspaceMorphism O.M (N n)
  V' : ∀ n, (N n).F
  transportByMap : ∀ n, IsAsymptoticFiltrationModel (c n) (integratedStepPenalty Q (A p n)) (V' n)
  Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)
  U : LatticeUltralimit (hyperfilter ℕ) N Ω.M
  commutes_with_action : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.inducedRankedMorphism c).gradedTarget ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.inducedRankedMorphism c).gradedTarget ι S)
  act_shifted_ultralimit : ∀ g (x : ℕ → O.M.F), (ValuedFiltration.IsUltrafilterTight (hyperfilter ℕ) fun n ↦ (c n).actOnFiltration2 (x n) ⊞₂ V' n) →
    Ω.a.actOnFiltration2 g (U.filtrationUltralimit fun n ↦ (c n).actOnFiltration2 (x n) ⊞₂ V' n) =
      U.filtrationUltralimit fun n ↦ (c n).actOnFiltration2 (O.a.actOnFiltration2 g (x n)) ⊞₂ V' n

variable {O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)} {Q : PrimalDigitRealization O.a}
/-- Transfers an eventual property along the hyperfilter and records preservation or constancy in the associated constructions. -/
private theorem eventually_preserved_condition {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem nonempty_equivariant_limit_data (hQ : Q.HasNonpositivePairingOnFixedTail) : Nonempty (EquivariantLimitData O Q) := by
  let a : ∀ n, SubspaceSystemAction (partitionStabilizer (A p n)) O.M := fun n ↦ O.a.comp (partitionStabilizer (A p n)).subtype
  have fix : ∀ n (g : partitionStabilizer (A p n)), (a n).actOnFiltration2 g (integratedStepPenalty Q (A p n)) = integratedStepPenalty Q (A p n) := fun n g ↦ by
    rw [SubspaceSystemAction.filtration_action_comp, act_subspace_convolution hQ]
    exact congrArg (integratedStepPenalty Q) (map_subspace_eq_of_mem_stabilizer g.2)
  choose N c V' b hc using fun n ↦
    RankedSubspaceSystem.exists_equivariant_asymptotic_model O.M (integratedStepPenalty Q (A p n)) ⟨(a n).toSubspaceSystemAction, (a n).subspaceRank⟩ (fix n)
  have mass := fun n ↦ (ambient_rank_eq_of_rank_morphism (c n)).trans O.one
  obtain ⟨limitRankedSystem, ⟨U⟩⟩ := RankedSubspaceSystem.ultralimit_order_map_compat (hyperfilter ℕ) N 1 fun n ↦ (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := exists_action_of_eventual_subgroups U (fun n ↦ partitionStabilizer (A p n))
    (fun g ↦ eventually_preserved_condition (eventually_mem_initial_span_stabilizer g)) fun n ↦ ⟨(b n).toSubspaceSystemAction, (b n).subspaceRank⟩
  have one :=
    tendsto_nhds_unique U.tendsto_total_valuation_ultralimit (tendsto_const_nhds.congr fun n ↦ (mass n).symm)
  let valuationTableBits : ∀ n, SubspaceSystemAction (partitionStabilizer (A p n)) (N n) := fun n ↦ ⟨(b n).toSubspaceSystemAction, (b n).subspaceRank⟩
  refine ⟨⟨N, c, V', fun n ↦ (hc n).1, ⟨limitRankedSystem, ⟨B.toSubspaceSystemAction, B.subspaceRank⟩, one⟩, U, fun g ι _ S ↦ ?_,
    fun g x hx ↦ ?_⟩⟩
  · show U.inducedValuation (fun n ↦ (c n).gradedTarget ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.inducedValuation fun n ↦ (c n).gradedTarget ι S)
    rw [hB]
    exact U.cls_eq_of_eventually_eq ((hπ g).mono fun n hn ↦
      (congrArg (fun g' ↦ (c n).gradedTarget ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.action_ultraproduct_filtration (b := B) (φ := fun n ↦ (b n).hom (π g n)) (fun n ↦ (b n).group_hom_is_rank_preserving _)
      (hB g Unit) hx).trans ((U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr ((hπ g).mono fun n hn ↦ ?_))
    have e2 := (congrArg (fun g' ↦ (c n).actOnFiltration2 (O.a.actOnFiltration2 g' (x n))) hn.symm).trans
      (EquivariantRankMorphism.filtration_map_commutes_with_action (a := a n) (b := valuationTableBits n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).actOnFiltration2 (π g n) ((c n).actOnFiltration2 (x n) ⊞₂ V' n) = _
    rw [RankedSubspaceSystem.SubspaceSystemAction.filtration_action_convolution, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace EquivariantLimitData
variable (T : EquivariantLimitData O Q)
def d : EquivariantRankMorphism O.a T.Ω.a := ⟨T.U.inducedRankedMorphism T.c, T.commutes_with_action⟩
def low (φ : DigitCovector p) n := (T.c n).actOnFiltration2 (integratedStepPenalty Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : DigitCovector p) := T.U.filtrationUltralimit (T.low φ)
theorem map_filtration_eq_ultralimit_images (x : O.M.F) : T.d.actOnFiltration2 x = T.U.filtrationUltralimit fun n ↦ (T.c n).actOnFiltration2 x := T.U.induced_morphism_filtration_eq T.c x
private theorem ultralimit_admissible_stage_image x : ValuedFiltration.IsUltrafilterTight (hyperfilter ℕ) fun n ↦ (T.c n).actOnFiltration2 x :=
  RankedSubspaceSystem.LatticeUltralimit.ultrafilter_bounded_morphism_filtration T.c x
private theorem inner_prod_ultralimit_eq_zero {x y : ∀ n, (T.N n).F} (hx : ValuedFiltration.IsUltrafilterTight (hyperfilter ℕ) x)
    (hy : ValuedFiltration.IsUltrafilterTight (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, conePairing (x n) (y n) = 0) :
    conePairing (T.U.filtrationUltralimit x) (T.U.filtrationUltralimit y) = 0 :=
  tendsto_nhds_unique ((T.U.subspaceLatticeUltraproduct Unit).ultralimit_extensionality hx hy)
    (tendsto_const_nhds.congr' ((eventually_preserved_condition h).mono fun _ e ↦ e.symm))
variable (hQ : Q.HasNonpositivePairingOnFixedTail) {u v : DigitVector p} {φ ψ : DigitCovector p}
include hQ
theorem coordinate_opposite_shifted_kernel (h : φ u ≠ 0) : ∀ᶠ n in atTop, ValuedFiltration.IsOppositeFiltration ((T.c n).actOnFiltration2 (Q.F u)) (T.low φ n) :=
  (eventually_mem_initial_coordinate_span u).mono fun n hn ↦ Top.coordinate_opposite_shifted_kernel hQ (T.transportByMap n) hn h
theorem ultralimit_admissible_shifted_kernel (h : φ ≠ 0) : ValuedFiltration.IsUltrafilterTight (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .tight_of_eventually_fixed_slope_measure (μ := (Q.F u).slopeMeasure.map Neg.neg) (eventually_preserved_condition ((T.coordinate_opposite_shifted_kernel hQ hu).mono fun n hn ↦ ?_))
  rw [hn.slopeMeasure, (T.c n).morphism_filtration_slope_measure]
open ValuedFiltration in
theorem opposite_pairs (h : φ u ≠ 0) : IsOppositeFiltration (T.d.actOnFiltration2 (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [IsOppositeFiltration, T.map_filtration_eq_ultralimit_images, H, ← ((T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_box (ultralimit_admissible_stage_image T _) (T.ultralimit_admissible_shifted_kernel hQ hφ)).2,
    (T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr (y := fun _ ↦ const 0) (eventually_preserved_condition (T.coordinate_opposite_shifted_kernel hQ h)),
    ((T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_const 0).2, ultralimit_cone_smul_compat]
theorem inner_prod_zero_of_kernel_incidence (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (T.d.actOnFiltration2 (Q.F u)) (T.d.actOnFiltration2 (Q.F v)) = 0 ∧ conePairing (T.d.actOnFiltration2 (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_mem_initial_coordinate_span u).and (eventually_mem_initial_coordinate_span v)).mono fun n hn ↦
    Top.inner_prod_zero_of_kernel_incidence hQ (T.transportByMap n) hn.1 hn.2 u0 h₀ h₁
  simp only [map_filtration_eq_ultralimit_images]
  exact ⟨inner_prod_ultralimit_eq_zero T (ultralimit_admissible_stage_image T _) (ultralimit_admissible_stage_image T _) (ev.mono fun _ h ↦ h.1),
    inner_prod_ultralimit_eq_zero T (ultralimit_admissible_stage_image T _) (T.ultralimit_admissible_shifted_kernel hQ hψ) (ev.mono fun _ h ↦ h.2)⟩
theorem kernel_shift_conv_eq_inter (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.filtrationUltralimit fun n ↦
        (T.c n).actOnFiltration2 (integratedStepPenalty Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have hFirstFunctionalNeZero : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have hSecondFunctionalCondition : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_mem_initial_coordinate_span u).and (eventually_mem_initial_coordinate_span v)).mono fun n hn ↦
    Top.kernel_shift_conv_eq_inter hQ (T.transportByMap n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨inner_prod_ultralimit_eq_zero T (T.ultralimit_admissible_shifted_kernel hQ hFirstFunctionalNeZero) (T.ultralimit_admissible_shifted_kernel hQ hSecondFunctionalCondition) (ev.mono fun _ h ↦ h.1), ?_⟩
  rw [H, H, ← ((T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_box (T.ultralimit_admissible_shifted_kernel hQ hFirstFunctionalNeZero) (T.ultralimit_admissible_shifted_kernel hQ hSecondFunctionalCondition)).2]
  exact (T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr (eventually_preserved_condition (ev.mono fun _ h ↦ h.2))
theorem act_ultralimit_kernel (g : finitaryDigitAutomorphisms p) (h : φ ≠ 0) : T.Ω.a.actOnFiltration2 g (T.H φ) = T.H (contragredientAction g φ) := by
  refine (T.act_shifted_ultralimit g (fun n ↦ integratedStepPenalty Q (A p n ⊓ LinearMap.ker φ)) (T.ultralimit_admissible_shifted_kernel hQ h)).trans ?_
  refine (T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr (eventually_preserved_condition ((eventually_mem_initial_span_stabilizer g).mono fun n hn ↦ ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [act_subspace_convolution hQ, map_inf_ker_of_mem_stabilizer hn]
theorem map_coord_conv_of_kernel_incidence (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.actOnFiltration2 (Q.F u ⊞₂ Q.F v) = T.d.actOnFiltration2 (Q.F u) ⊞₂ T.d.actOnFiltration2 (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ projectiveLineSubspace v := fun hu ↦ by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with hBoundaryCase | e
    exacts [u0 (by rw [hBoundaryCase, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).actOnFiltration2 (Q.F u ⊞₂ Q.F v) = (T.c n).actOnFiltration2 (Q.F u) ⊞₂ (T.c n).actOnFiltration2 (Q.F v) := fun n hn ↦ by
    refine ValuedFiltration.map_box_of_dist_eq _ _ _ ((T.transportByMap n).model_dist_eq_of_pairing_add ?_)
    have sourceCutLabel := (span_singleton_le_iff_mem _ _).2 hn.1
    have localCharacterData := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← subspace_conv_span_singleton hQ v0, ← subspace_conv_line_sup hQ out, ← subspace_conv_span_singleton hQ u0, cone_pairing_comm,
      inner_prod_subspace_eq_of_le hQ (sup_le sourceCutLabel localCharacterData), cone_pairing_comm, inner_prod_subspace_eq_of_le hQ sourceCutLabel, cone_pairing_comm, inner_prod_subspace_eq_of_le hQ localCharacterData,
      finrank_line_sup_of_not_mem out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [map_filtration_eq_ultralimit_images]
  rw [← ((T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_box (ultralimit_admissible_stage_image T _) (ultralimit_admissible_stage_image T _)).2]
  exact (T.U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr
    (eventually_preserved_condition (((eventually_mem_initial_coordinate_span u).and (eventually_mem_initial_coordinate_span v)).mono step))
/-- The coordinate images and the limiting shifted kernels satisfy the projective pair conditions. -/
theorem is_projective_pair_of_kernel_limits : IsProjectiveDigitRealization T.Ω.a (fun v ↦ T.d.actOnFiltration2 (Q.F v)) T.H where
  vector_equivariant g v statusFlagWeight := by simp only [← T.d.filtration_map_commutes_with_action, Q.vector_equivariant g v statusFlagWeight]
  covector_equivariant g φ hφ := T.act_ultralimit_kernel hQ g hφ.1
  vector_smul_invariant c d hc := by simp only [Q.vector_smul_invariant c d hc]
  covector_smul_invariant c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (rank_morphism_filtration_mean (d := T.d.toRankPreservingSubspaceMorphism) (Q.F (e p 0))).trans Q.mean
  opposite_pairs := T.opposite_pairs hQ (by simp)
  basis_vector_pairing_zero := (T.inner_prod_zero_of_kernel_incidence hQ (ψ := coordinateCovector p 1) (digit_basis_vector_ne_zero 0) (by simp) (by simp)).1
  basis_vector_dual_pairing_zero := (T.inner_prod_zero_of_kernel_incidence hQ (v := e p 1) (digit_basis_vector_ne_zero 0) (by simp) (by simp)).2
  basis_dual_pairing_zero := (T.kernel_shift_conv_eq_inter hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  vector_basis_shear_box := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h ↦ by simpa using congrArg (coordinateCovector p 0) h
    beta_reduce
    rw [← T.map_coord_conv_of_kernel_incidence hQ (ψ := coordinateCovector p 1 - coordinateCovector p 0) ne (by simp) (by simp),
      ← T.map_coord_conv_of_kernel_incidence hQ (ψ := coordinateCovector p 1) (digit_basis_vector_ne_zero 0) (by simp) (by simp), Q.vector_basis_shear_box]
  dual_basis_shear_box := by
    have k : LinearMap.ker (coordinateCovector p 1) ⊓ LinearMap.ker (coordinateCovector p 0 + coordinateCovector p 1) =
        LinearMap.ker (coordinateCovector p 1) ⊓ LinearMap.ker (coordinateCovector p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, coordinate_covector_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.kernel_shift_conv_eq_inter hQ (u := e p 0) (v := e p 1) (φ := coordinateCovector p 0 + coordinateCovector p 1) (by simp) (by simp)
      (by simp)).2, (T.kernel_shift_conv_eq_inter hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
open ValuedFiltration in
theorem pairwise_split {n n' : O.M.F} (ho : IsOppositeFiltration n n') (hk : ∀ i, IsSplitAlongFiltration n n' (Q.F (e p i))) :
    IsOppositeFiltration (T.d.actOnFiltration2 n) (T.d.actOnFiltration2 n') ∧
      ∀ i, IsSplitAlongFiltration (T.d.actOnFiltration2 n) (T.d.actOnFiltration2 n') (T.H (coordinateCovector p i)) := by
  have hStageOppositeCompatibility : ∀ i m, IsOppositeFiltration ((T.c m).actOnFiltration2 n) ((T.c m).actOnFiltration2 n') ∧
      IsSplitAlongFiltration ((T.c m).actOnFiltration2 n) ((T.c m).actOnFiltration2 n') (T.low (coordinateCovector p i) m) := fun i m ↦
    shift_preserves_opposite_compatibility (T.transportByMap m) ho (supported_conv_compatible_of_basis hQ ho hk _)
      (by rw [supported_inf_coord_ker]; exact supported_conv_compatible_of_basis hQ ho hk _)
  have o : IsOppositeFiltration (T.d.actOnFiltration2 n) (T.d.actOnFiltration2 n') := T.U.opposite_ultraproduct_morphism_eventually T.c (.of_forall fun m ↦ (hStageOppositeCompatibility 0 m).1)
  refine ⟨o, fun i ↦ (IsOppositeFiltration.is_split_along_iff_pairing_sum_zero o _).2 ?_⟩
  have hi : coordinateCovector p i ≠ 0 := fun z ↦ by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.subspaceLatticeUltraproduct Unit).ultralimit_extensionality (T.ultralimit_admissible_shifted_kernel hQ hi) (ultralimit_admissible_stage_image T n)).add
    ((T.U.subspaceLatticeUltraproduct Unit).ultralimit_extensionality (T.ultralimit_admissible_shifted_kernel hQ hi) (ultralimit_admissible_stage_image T n'))
  rw [map_filtration_eq_ultralimit_images, map_filtration_eq_ultralimit_images]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m ↦ (((hStageOppositeCompatibility i m).1.is_split_along_iff_pairing_sum_zero _).1 (hStageOppositeCompatibility i m).2).symm)

end EquivariantLimitData

/-- Extends the lifted lines to a projective configuration, with compatible extensions of every related configuration. -/
theorem exists_extend_lines_to_projective_pair (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (Q : PrimalDigitRealization O.a) (hQ : Q.HasNonpositivePairingOnFixedTail) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (P : ProjectiveDigitRealization O'.a),
      (∀ v ≠ 0, P.F v = d.actOnFiltration2 (Q.F v)) ∧
      ∀ G : ProjectiveDigitRealization O.a, Q.IsParallelCompatible G →
        ∃ G' : ProjectiveDigitRealization O'.a, d.RelatesRealizations G G' ∧ ProjectiveDigitRealization.AreCompatibleRealizations G' P := by
  obtain ⟨T⟩ := nonempty_equivariant_limit_data (O := O) hQ
  refine ⟨T.Ω, T.d, (T.is_projective_pair_of_kernel_limits hQ).linearProductPullback, fun v _ ↦ rfl, fun G hG ↦ ?_⟩
  obtain ⟨o, hk⟩ := T.pairwise_split hQ G.opposite_pairs (line_compatible_of_lifted_relation hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, ProjectiveDigitRealization.AreCompatibleRealizations.symm
    ⟨(map_parallel_and_pairing_eq (d := T.d.toRankPreservingSubspaceMorphism) o (line_compatible_of_lifted_relation hG 0)).1, hk 0,
      (map_parallel_and_pairing_eq (d := T.d.toRankPreservingSubspaceMorphism) o (line_compatible_of_lifted_relation hG 1)).1, hk 1⟩⟩
end Shukta.DigitFiltrations.Top
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ProjectiveDigitRealization
theorem PrimalDigitRealization.exists_extend_lines_to_projective_pair (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (Q : PrimalDigitRealization O.a) (hQ : Q.HasNonpositivePairingOnFixedTail) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (P : ProjectiveDigitRealization O'.a),
      (∀ v ≠ 0, P.F v = d.actOnFiltration2 (Q.F v)) ∧
      ∀ G : ProjectiveDigitRealization O.a, Q.IsParallelCompatible G → ∃ G' : ProjectiveDigitRealization O'.a, d.RelatesRealizations G G' ∧ AreCompatibleRealizations G' P :=
  Top.exists_extend_lines_to_projective_pair O Q hQ
end Shukta.DigitFiltrations
end
end
end
