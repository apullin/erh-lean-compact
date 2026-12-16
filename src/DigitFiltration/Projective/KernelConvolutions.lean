module

public import DigitFiltration.Projective.RealizationOperations
public import DigitFiltration.Projective.CoordinateSubspaces
public import Ultraproduct.EquivariantExtensions

/-! Constructs filtrations by adjoining coordinate lines and identifies convolutions of shifted kernel filtrations using incidence and orthogonality. -/

section
@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.Top
open MetricCone

section Cone
variable {X} [MetricSpace X] [MetricCone X]
theorem eq_of_norm_sq_le_inner_prod_both {x y : X} (hx : radialNorm x ^ 2 ≤ conePairing x y) (hy : radialNorm y ^ 2 ≤ conePairing x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing x y, dist_nonneg (x := x) (y := y)])

variable [CompleteCAT0Space X]
theorem inner_prod_left_conv (x y : X) : conePairing x (x ⊞₂ y) = radialNorm x ^ 2 + conePairing x y := by
  have h := dist_sq_eq_norm_sq_sub_pairing x (x ⊞₂ y)
  rw [dist_left_box_eq_radial_norm, radial_norm_sq_box] at h
  linarith

/-- Two convolutions on the left commute when each of two specified pairings satisfies its subadditivity bound. -/
theorem conv_left_comm_of_inner_prod_le {x y z : X} (hx : conePairing x (y ⊞₂ z) ≤ conePairing x y + conePairing x z)
    (hy : conePairing y (x ⊞₂ z) ≤ conePairing y x + conePairing y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine eq_of_norm_sq_le_inner_prod_both ?_ ?_ <;> linarith [pairing_sum_le_pairing_box (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), pairing_sum_le_pairing_box x y z,
    pairing_sum_le_pairing_box (x ⊞₂ (y ⊞₂ z)) x z, inner_prod_left_conv x (y ⊞₂ z), pairing_sum_le_pairing_box y x (y ⊞₂ z), inner_prod_left_conv y z,
    pairing_sum_le_pairing_box z x (y ⊞₂ z), pairing_sum_le_pairing_box z y z, cone_pairing_self z, radial_norm_sq_box x (y ⊞₂ z), radial_norm_sq_box y z,
    radial_norm_sq_box y (x ⊞₂ z), radial_norm_sq_box x z,
    cone_pairing_comm x y, cone_pairing_comm x z, cone_pairing_comm y z, cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) x, cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) y,
    cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  (Q : PrimalDigitRealization a)

def subquotientSystem := radialNorm (Q.F (e p 0)) ^ 2

private theorem filtration_action_convolution g z w : a.actOnFiltration2 g (z ⊞₂ w) = a.actOnFiltration2 g z ⊞₂ a.actOnFiltration2 g w :=
  map_filtration_convolution _ _ z w


theorem vector_realization_norm_eq {d} (hd : d ≠ 0) : radialNorm (Q.F d) ^ 2 = subquotientSystem Q := by
  obtain ⟨g, hg, -⟩ := exists_translate_dist_sq_eq_two_norm_sq (B := ⊥) (d := d) (by simpa using hd)
  rw [subquotientSystem, ← hg, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0)]
  exact congrArg (· ^ 2) (rank_hom_filtration_norm _ _ _)

theorem coordinate_inner_prod_nonneg {u v} (hu : u ≠ 0) (statusFlagWeight : v ≠ 0) : 0 ≤ conePairing (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ projectiveLineSubspace u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.vector_smul_invariant c u fun hc ↦ statusFlagWeight (by simp [hc]), cone_pairing_self]
    positivity
  obtain ⟨g, h0, h1⟩ := exists_common_covering_system hu huv
  rw [← h0, ← h1, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 1), cone_pairing_comm]
  exact ((isometric_hom_map_innerProd_eq _ _ _ _).trans Q.basis_vector_pairing_zero).ge

theorem flat {u v} (statusFlagWeight : v ≠ 0) (hu : u ∉ projectiveLineSubspace v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := exists_common_covering_system statusFlagWeight hu
  have := congrArg (a.actOnFiltration2 g) Q.vector_basis_shear_box
  rwa [filtration_action_convolution, filtration_action_convolution, Q.vector_equivariant g _ fun h ↦ by simpa using congrArg (coordinateCovector p 0) h,
    Q.vector_equivariant g _ (digit_basis_vector_ne_zero 1), Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0),
    map_add, h0, h1] at this

/-- Relates a finite dimensional coordinate subspace to a convolution built by adjoining independent coordinate lines. -/
inductive IsSubspaceConvolution : CoordinateSubspace p → M.F → Prop
  | bot : IsSubspaceConvolution ⊥ 0
  | step {B x d} : IsSubspaceConvolution B x → d ∉ B → IsSubspaceConvolution (projectiveLineSubspace d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : CoordinateSubspace p} {x y ξ : M.F} {d : DigitVector p}
theorem ne_zero_of_not_mem_subspace (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem exists_subspace_conv_of_finite (Q : PrimalDigitRealization a) (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] : ∃ x, IsSubspaceConvolution Q B x :=
  finite_subspace_induction_on_span (P := fun D ↦ ∃ x, IsSubspaceConvolution Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ ↦
    ⟨_, hx.step hd⟩

namespace IsSubspaceConvolution
theorem fin (h : IsSubspaceConvolution Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact finiteDimensional_sup _ _

theorem map (h : IsSubspaceConvolution Q B x) g : IsSubspaceConvolution Q (B.map g.1.toLinearMap) (a.actOnFiltration2 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.actOnFiltration2 g 0 = 0 from map_filtration_zero _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, filtration_action_convolution,
      Q.vector_equivariant g d (ne_zero_of_not_mem_subspace hd)]
    exact ih.step fun hm ↦ hd (by obtain ⟨w, hw, hTransportedMembership⟩ := mem_map.1 hm; rwa [← g.1.injective hTransportedMembership])

theorem center_fixed_of_eventually_fixed (h : IsSubspaceConvolution Q B x) {g} (hg : ∀ v ∈ B, g.1 v = v) : a.actOnFiltration2 g x = x := by
  induction h with
  | bot => exact map_filtration_zero _ _
  | @step B x d h hd ih =>
    rw [filtration_action_convolution, Q.vector_equivariant g d (ne_zero_of_not_mem_subspace hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw ↦ hg w (mem_sup_right hw)]

/-- Derives a lower bound on a pairing from the individual bounds for the constituent filtrations. -/
theorem lower_bound_le_inner_prod (h : IsSubspaceConvolution Q B x) {t} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ conePairing ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [finrank_line_sup_of_not_mem hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (ne_zero_of_not_mem_subspace hd),
      ih fun w hw ↦ ht w (mem_sup_right hw), pairing_sum_le_pairing_box ξ (Q.F d) x]

theorem coordinate_inner_prod_subspace_nonneg (h : IsSubspaceConvolution Q B x) (hd : d ≠ 0) : 0 ≤ conePairing (Q.F d) x := by
  simpa using h.lower_bound_le_inner_prod fun w _ hw ↦ coordinate_inner_prod_nonneg Q hd hw

variable (hQ : Q.HasNonpositivePairingOnFixedTail)
include hQ
theorem mul_eq_zero_of_ne (h : IsSubspaceConvolution Q B x) (hd : d ∉ B) : conePairing (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.coordinate_inner_prod_subspace_nonneg (ne_zero_of_not_mem_subspace hd))
  obtain ⟨g, hg, hTailIndexCondition⟩ := exists_translate_dist_sq_eq_two_norm_sq hd
  rw [← hg, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← SubspaceSystemAction.filtration_action_one2 (a := a) (x := x), ← mul_inv_cancel g,
    SubspaceSystemAction.filtration_action_mul2]
  exact (isometric_hom_map_innerProd_eq _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [hTailIndexCondition] with n hn using (h.map g⁻¹).center_fixed_of_eventually_fixed hn

theorem radial_norm_sq_eq_weighted_rank_sum (h : IsSubspaceConvolution Q B x) : radialNorm x ^ 2 = subquotientSystem Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [radial_norm_sq_box, ih, vector_realization_norm_eq Q (ne_zero_of_not_mem_subspace hd), h.mul_eq_zero_of_ne hQ hd, finrank_line_sup_of_not_mem hd]
    ring

theorem swap {u v} (h : IsSubspaceConvolution Q C x) (hu : u ∉ C) (statusFlagWeight : v ∉ projectiveLineSubspace u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := ne_zero_of_not_mem_subspace hu
  have hComponentIdentity := ne_zero_of_not_mem_subspace statusFlagWeight
  apply conv_left_comm_of_inner_prod_le
  · rw [(h.step hu).mul_eq_zero_of_ne hQ statusFlagWeight]
    linarith [coordinate_inner_prod_nonneg Q hComponentIdentity hu0, h.coordinate_inner_prod_subspace_nonneg hComponentIdentity]
  · rw [(h.step fun hAdjoinedVectorMem ↦ statusFlagWeight (mem_sup_right hAdjoinedVectorMem)).mul_eq_zero_of_ne hQ (not_mem_line_sup_of_independent hu statusFlagWeight)]
    linarith [coordinate_inner_prod_nonneg Q hu0 hComponentIdentity, h.coordinate_inner_prod_subspace_nonneg hu0]

private theorem subspace_conv_eq_of_line_pairing_ge (h : IsSubspaceConvolution Q B x) (lines : ∀ u ∈ B, u ≠ 0 → subquotientSystem Q ≤ conePairing x (Q.F u))
    (h' : IsSubspaceConvolution Q B y) :
    x = y := by
  have := h'.lower_bound_le_inner_prod lines
  exact eq_of_norm_sq_le_inner_prod_both (by rwa [h.radial_norm_sq_eq_weighted_rank_sum hQ]) (by rwa [h'.radial_norm_sq_eq_weighted_rank_sum hQ])

theorem norm_sq_le_inner_prod_of_mem_subspace (h : IsSubspaceConvolution Q B x) : ∀ d ∈ B, d ≠ 0 → subquotientSystem Q ≤ conePairing x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, IsSubspaceConvolution Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      subquotientSystem Q ≤ conePairing x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h statusFlagWeight =>
  have := h.fin
  have hComponentIdentity := ne_zero_of_not_mem_subspace statusFlagWeight
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrank_line_sup_of_not_mem statusFlagWeight]
    linarith
  have hNondegenerateScaleBound : ∀ u Y, u ≠ 0 → subquotientSystem Q ≤ conePairing Y (Q.F w) → subquotientSystem Q ≤ conePairing (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY ↦ by
    rw [cone_pairing_comm] at hY ⊢
    linarith [pairing_sum_le_pairing_box (Q.F w) (Q.F u) Y, coordinate_inner_prod_nonneg Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact hNondegenerateScaleBound v x hComponentIdentity (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 ↦ hwB (by simpa [h0] using ht)
  by_cases hPositiveOrNonneg : t = 0
  · rw [hPositiveOrNonneg, add_zero, Q.vector_smul_invariant r v hr, cone_pairing_comm, inner_prod_left_conv, vector_realization_norm_eq Q hComponentIdentity]
    linarith [h.coordinate_inner_prod_subspace_nonneg hComponentIdentity]
  by_cases hle : B ≤ projectiveLineSubspace t
  · have hB := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx := subspace_conv_eq_of_line_pairing_ge hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [box_zero_right] using bot.step (Q := Q) (d := t) (by simpa using hPositiveOrNonneg))
    rw [hx, ← Q.vector_smul_invariant r v hr,
      ← flat Q hPositiveOrNonneg fun hm ↦ hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      cone_pairing_comm, inner_prod_left_conv, vector_realization_norm_eq Q hw0]
    linarith [coordinate_inner_prod_nonneg Q hw0 hPositiveOrNonneg]
  obtain ⟨w', hWitnessMemLargerSubspace, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := exists_dual_eval_eq_one hwt
  have hFunctionalOnStep := hφ ▸ one_ne_zero
  have hsup := line_sup_inf_ker_eq_of_apply_ne_zero hWitnessMemLargerSubspace hFunctionalOnStep
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := finiteDimensional_of_le inf_le_left
  have hWitnessConstraint : w' ∉ D := fun hm ↦ hFunctionalOnStep (mem_inf.1 hm).2
  have hVectorExclusion : v ∉ D := fun hm ↦ statusFlagWeight (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := exists_subspace_conv_of_finite Q D
  rw [subspace_conv_eq_of_line_pairing_ge hQ h (ih _ hlt h rfl) (hsup ▸ hz.step hWitnessConstraint), hz.swap hQ hWitnessConstraint (by rwa [hsup])]
  refine hNondegenerateScaleBound w' _ (ne_zero_of_not_mem_subspace hWitnessConstraint) (ih _ ?_ (hz.step hVectorExclusion) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrank_line_sup_of_not_mem hVectorExclusion, ← finrank_inf_ker_add_one hWitnessMemLargerSubspace hFunctionalOnStep]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem eq_of_same_limit_data (h : IsSubspaceConvolution Q B x) (h' : IsSubspaceConvolution Q B y) : x = y :=
  subspace_conv_eq_of_line_pairing_ge hQ h (h.norm_sq_le_inner_prod_of_mem_subspace hQ) h'

end IsSubspaceConvolution

end Shukta.DigitFiltrations.Top
namespace Shukta.DigitFiltrations.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {Q : PrimalDigitRealization a}
def integratedStepPenalty (Q : PrimalDigitRealization a) B := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (IsSubspaceConvolution Q B)

variable {B B' C : CoordinateSubspace p} {ξ : M.F} {d : DigitVector p}
theorem is_subspace_convolution_choice (Q : PrimalDigitRealization a) (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] : IsSubspaceConvolution Q B (integratedStepPenalty Q B) :=
  Classical.epsilon_spec (exists_subspace_conv_of_finite Q B)

variable (hQ : Q.HasNonpositivePairingOnFixedTail)
include hQ
theorem subspace_conv_bot : integratedStepPenalty Q ⊥ = 0 := (is_subspace_convolution_choice Q ⊥).eq_of_same_limit_data hQ .bot
theorem subspace_conv_line_sup [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    integratedStepPenalty Q (projectiveLineSubspace d ⊔ B) = Q.F d ⊞₂ integratedStepPenalty Q B := (is_subspace_convolution_choice Q _).eq_of_same_limit_data hQ ((is_subspace_convolution_choice Q B).step hd)
theorem subspace_conv_span_singleton (hd : d ≠ 0) : integratedStepPenalty Q (projectiveLineSubspace d) = Q.F d := by
  simpa [subspace_conv_bot hQ] using subspace_conv_line_sup hQ (B := ⊥) (by simpa using hd)
theorem act_subspace_convolution (g : finitaryDigitAutomorphisms p) (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] :
    a.actOnFiltration2 g (integratedStepPenalty Q B) = integratedStepPenalty Q (B.map g.1.toLinearMap) := ((is_subspace_convolution_choice Q B).map g).eq_of_same_limit_data hQ (is_subspace_convolution_choice Q _)
theorem norm_sq_subspace_conv_eq_mul_finrank (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] :
    radialNorm (integratedStepPenalty Q B) ^ 2 = subquotientSystem Q * finrank (ZMod p) B := (is_subspace_convolution_choice Q B).radial_norm_sq_eq_weighted_rank_sum hQ
theorem inner_prod_subspace_sub_rank_mono [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    conePairing ξ (integratedStepPenalty Q C) - t * finrank (ZMod p) C ≤ conePairing ξ (integratedStepPenalty Q B) - t * finrank (ZMod p) B := by
  refine finite_subspace_induction_on_span (P := fun D ↦ conePairing ξ (integratedStepPenalty Q C) - t * finrank (ZMod p) C ≤
    conePairing ξ (integratedStepPenalty Q D) - t * finrank (ZMod p) D) le le_rfl fun D d boxBoundB hAdjoinWitness basisIndexDecidableEq ih ↦ ?_
  have := finiteDimensional_of_le boxBoundB
  rw [subspace_conv_line_sup hQ basisIndexDecidableEq, finrank_line_sup_of_not_mem basisIndexDecidableEq]
  linarith [pairing_sum_le_pairing_box ξ (Q.F d) (integratedStepPenalty Q D), ht d hAdjoinWitness (ne_zero_of_not_mem_subspace basisIndexDecidableEq)]
theorem inner_prod_subspace_eq_of_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    conePairing (integratedStepPenalty Q C) (integratedStepPenalty Q B) = subquotientSystem Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (is_subspace_convolution_choice Q B).norm_sq_le_inner_prod_of_mem_subspace hQ
  have up := inner_prod_subspace_sub_rank_mono hQ le lines
  rw [cone_pairing_self, norm_sq_subspace_conv_eq_mul_finrank hQ, sub_self] at up
  linarith [(is_subspace_convolution_choice Q C).lower_bound_le_inner_prod fun u hu u0 ↦ lines u (le hu) u0, cone_pairing_comm (integratedStepPenalty Q C) (integratedStepPenalty Q B)]
theorem common_finrank_mul_le_pairing [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B)
    (le' : C ≤ B') : subquotientSystem Q * finrank (ZMod p) C ≤ conePairing (integratedStepPenalty Q B) (integratedStepPenalty Q B') := by
  have h := inner_prod_subspace_sub_rank_mono hQ le' (ξ := integratedStepPenalty Q B) (t := 0) fun u _ u0 ↦
    (cone_pairing_comm _ _).trans_ge ((is_subspace_convolution_choice Q B).coordinate_inner_prod_subspace_nonneg u0)
  linarith [inner_prod_subspace_eq_of_le hQ le, cone_pairing_comm (integratedStepPenalty Q C) (integratedStepPenalty Q B)]
open ValuedFiltration in
theorem supported_conv_compatible_of_basis {n n' : M.F} (h : IsOppositeFiltration n n') (hk : ∀ i, IsSplitAlongFiltration n n' (Q.F (e p i)))
    (s : Finset ℕ) : IsSplitAlongFiltration n n' (integratedStepPenalty Q (tensorFunctional p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [supported_empty_eq_bot, subspace_conv_bot hQ]; exact (h.is_split_along_iff_pairing_sum_zero _).2 (zero_mem_flat_locus _ _)
  | insert i s hi ih =>
    rw [supported_insert_eq_line_sup, subspace_conv_line_sup hQ (basis_mem_supported_iff.not.2 hi)]
    exact (h.is_split_along_iff_pairing_sum_zero _).2 (FlatLocus.box h ((h.is_split_along_iff_pairing_sum_zero _).1 (hk i)) ((h.is_split_along_iff_pairing_sum_zero _).1 ih))
omit hQ in
theorem line_compatible_of_lifted_relation {G} (h : Q.IsParallelCompatible G) i : G.IsParallelToDigitBasis 0 (Q.F (e p i)) := by
  obtain hi | hi := lt_or_ge i 2
  · interval_cases i; exacts [h.1, h.2]
  let g := finitaryBasisSwap p 1 i
  have ⟨e0, s0⟩ : g.1 (e p 0) = e p 0 ∧ contragredientAction g (coordinateCovector p 0) = coordinateCovector p 0 := by
    simp [g, finitaryBasisSwap, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega : 0 ≠ i)]
  rw [contragredientAction] at s0
  have e1 : g.1 (e p 1) = e p i := by simp [g, finitaryBasisSwap]
  change ValuedFiltration.IsSplitAlongFiltration (G.F (e p 0)) (G.H (coordinateCovector p 0)) _
  rw [← e0, ← s0, ← e1, ← G.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← G.covector_equivariant g _ (coordinate_covector_is_finite 0),
    ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 1)]
  exact (isometric_hom_preserves_convolution _ _).2 h.2

end Shukta.DigitFiltrations.Top
namespace Shukta.DigitFiltrations.Top
open MetricCone
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V' : N.F}

section Shift
variable {V : M.F} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c V V')
include h
theorem inner_prod_map_opposite_shift x : conePairing (c.actOnFiltration2 x) V' = -conePairing x V := by
  linarith [(h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (h.pairwise_split x), h.cone_pairing_eq_joint_moment x]
theorem inner_prod_map_shift_eq_sub x y : conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 y ⊞₂ V') = conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 y) - conePairing x V := by
  rw [h.opposite_pairs.symm.pairing_sum_le_pairing_box (h.pairwise_split y).symm (h.pairwise_split x).symm, inner_prod_map_opposite_shift h x]; ring
theorem norm_opposite_shift_eq : radialNorm V' = radialNorm V := by
  rw [(opposite_box_norm_pairing_dist h.opposite_pairs).1, rank_morphism_filtration_norm]
/-- Expands the pairing of two shifted images into their unshifted pairing, two cross terms, and the squared shift norm. -/
theorem inner_prod_shift_shift_eq x y : conePairing (c.actOnFiltration2 x ⊞₂ V') (c.actOnFiltration2 y ⊞₂ V') =
    conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 y) - conePairing x V - conePairing y V + radialNorm V ^ 2 := by
  have o := h.opposite_pairs.symm
  have hPairingSymmetryRewrite := (h.pairwise_split x).symm
  have hFiltrationCompatibility := (h.pairwise_split y).symm
  rw [o.pairing_sum_le_pairing_box hFiltrationCompatibility (o.is_split_along_box hPairingSymmetryRewrite o.is_split_along_opposite_left), cone_pairing_comm _ (c.actOnFiltration2 y), o.pairing_sum_le_pairing_box hPairingSymmetryRewrite hFiltrationCompatibility,
    cone_pairing_comm (c.actOnFiltration2 x ⊞₂ V') V', o.pairing_sum_le_pairing_box hPairingSymmetryRewrite o.is_split_along_opposite_left, cone_pairing_self, norm_opposite_shift_eq h,
    cone_pairing_comm V' (c.actOnFiltration2 x), inner_prod_map_opposite_shift h, inner_prod_map_opposite_shift h, cone_pairing_comm (c.actOnFiltration2 y)]; ring
open ValuedFiltration in
/-- A shift along the image of an opposite filtration preserves the opposite pair and the compatibility of the shifted image. -/
theorem shift_preserves_opposite_compatibility {n n' x : M.F} (ho : IsOppositeFiltration n n') (hV : IsSplitAlongFiltration n n' V)
    (hx : IsSplitAlongFiltration n n' x) :
    IsOppositeFiltration (c.actOnFiltration2 n) (c.actOnFiltration2 n') ∧ IsSplitAlongFiltration (c.actOnFiltration2 n) (c.actOnFiltration2 n') (c.actOnFiltration2 x ⊞₂ V') := by
  obtain ⟨o, -, eventually_base_compatible_with_extension⟩ := reduction_preserves_compatible_opposites h ho hV
  exact ⟨o, o.is_split_along_box (map_parallel_and_pairing_eq c o hx).1 eventually_base_compatible_with_extension⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {Q : PrimalDigitRealization a} (hQ : Q.HasNonpositivePairingOnFixedTail) {E B B' C : CoordinateSubspace p}
  [FiniteDimensional (ZMod p) E] (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c (integratedStepPenalty Q E) V') {u v : DigitVector p} {φ ψ : DigitCovector p}
include hQ h
theorem norm_sq_shift_eq_rank_difference (le : B ≤ E) :
    radialNorm (c.actOnFiltration2 (integratedStepPenalty Q B) ⊞₂ V') ^ 2 = subquotientSystem Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [radial_norm_sq_box, rank_morphism_filtration_norm, norm_opposite_shift_eq h, norm_sq_subspace_conv_eq_mul_finrank hQ, norm_sq_subspace_conv_eq_mul_finrank hQ, inner_prod_map_opposite_shift h, inner_prod_subspace_eq_of_le hQ le]
  ring
/-- Bounds the pairing of shifted subspace images from below by the corresponding inclusion and exclusion expression in their dimensions. -/
theorem shifted_subspace_inner_prod_ge_rank (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    subquotientSystem Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      conePairing (c.actOnFiltration2 (integratedStepPenalty Q B) ⊞₂ V') (c.actOnFiltration2 (integratedStepPenalty Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [inner_prod_shift_shift_eq h, norm_sq_subspace_conv_eq_mul_finrank hQ, inner_prod_subspace_eq_of_le hQ le, inner_prod_subspace_eq_of_le hQ le']
  linarith [(common_finrank_mul_le_pairing hQ hC hC').trans (pairing_le_rank_morphism_pairing c (integratedStepPenalty Q B) (integratedStepPenalty Q B'))]
theorem inner_prod_coord_shifted_subspace_ge (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have hl := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := inner_prod_subspace_eq_of_le hQ hl
  have h2 := inner_prod_subspace_eq_of_le hQ (hl.trans le)
  rw [subspace_conv_span_singleton hQ u0] at h1 h2; rw [inner_prod_map_shift_eq_sub h]
  linarith [pairing_le_rank_morphism_pairing c (Q.F u) (integratedStepPenalty Q B)]
open LinearMap in
theorem coordinate_opposite_shifted_kernel (hu : u ∈ E) (hφ : φ u ≠ 0) :
    ValuedFiltration.IsOppositeFiltration (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ ker φ := fun m ↦ hφ m.2
  have u0 : u ≠ 0 := fun e ↦ hφ (e ▸ map_zero φ)
  have hsum := subspace_conv_line_sup hQ hd
  rw [line_sup_inf_ker_eq_of_apply_ne_zero hu hφ] at hsum
  have hdim := finrank_inf_ker_add_one (B := E) hu hφ
  have h0 := (is_subspace_convolution_choice Q _).mul_eq_zero_of_ne hQ hd
  have hu1 := inner_prod_subspace_eq_of_le hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [subspace_conv_span_singleton hQ u0, finrank_span_singleton u0] at hu1
  have hAmbientPairingFormula : conePairing (integratedStepPenalty Q E) (Q.F u ⊞₂ integratedStepPenalty Q (E ⊓ ker φ)) =
      conePairing (integratedStepPenalty Q E) (Q.F u) + conePairing (integratedStepPenalty Q E) (integratedStepPenalty Q (E ⊓ ker φ)) := by
    rw [← hsum, cone_pairing_self, norm_sq_subspace_conv_eq_mul_finrank hQ, cone_pairing_comm _ (Q.F u), hu1, cone_pairing_comm (integratedStepPenalty Q E),
      inner_prod_subspace_eq_of_le hQ inf_le_left, hdim]; ring
  have hip : conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ))) = 0 := by
    simp only [conePairing, rank_morphism_filtration_norm, h.model_dist_eq_of_pairing_add hAmbientPairingFormula]
    simpa [conePairing] using h0
  refine box_eq_zero_of_eq_norm_pairing_le ?_ ?_
  · rw [← pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero, norm_sq_shift_eq_rank_difference hQ h inf_le_left,
      rank_morphism_filtration_norm, vector_realization_norm_eq Q u0, hdim]; ring
  · rw [inner_prod_map_shift_eq_sub h, hip, rank_morphism_filtration_norm, vector_realization_norm_eq Q u0, hu1]; simp
/-- An incidence configuration gives two vanishing pairings, one with the second coordinate image and one with the shifted kernel filtration. -/
theorem inner_prod_zero_of_kernel_incidence (hu : u ∈ E) (statusFlagWeight : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (Q.F v)) = 0 ∧
      conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (coordinate_inner_prod_nonneg Q u0 fun e : v = 0 ↦ h₁ (e ▸ map_zero ψ)).trans
    (pairing_le_rank_morphism_pairing c (Q.F u) (Q.F v))
  have hb := inner_prod_coord_shifted_subspace_ge hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (coordinate_opposite_shifted_kernel hQ h statusFlagWeight h₁).pairing_opposite_add_nonpos (c.actOnFiltration2 (Q.F u))
  constructor <;> linarith
open LinearMap in
/-- Under the incidence hypotheses, shifted kernel filtrations are orthogonal and convolve to the shifted intersection filtration. -/
theorem kernel_shift_conv_eq_inter (hu : u ∈ E) (statusFlagWeight : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V')
             (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V') = 0 ∧
      (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V') ⊞₂
          (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V') =
        c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ ⊓ ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ ker ψ := ⟨hu, h₀⟩
  have hFirstKernelCodimension := finrank_inf_ker_add_one (B := E) hu hφ
  have hSecondKernelCodimension := finrank_inf_ker_add_one (B := E) statusFlagWeight h₁
  have residueIndexDecidableEq := finrank_inf_ker_add_one hu' hφ
  obtain ⟨hFirstKernelLeAmbient, hSecondKernelLeAmbient⟩ : E ⊓ ker φ ≤ E ∧ E ⊓ ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have hDoubleKernelLeAmbient : E ⊓ ker ψ ⊓ ker φ ≤ E := inf_le_left.trans hSecondKernelLeAmbient
  have hDoubleKernelLeFirst := le_inf hDoubleKernelLeAmbient (inf_le_right : _ ≤ ker φ)
  have lo := shifted_subspace_inner_prod_ge_rank hQ h hFirstKernelLeAmbient hSecondKernelLeAmbient hDoubleKernelLeFirst inf_le_left
  have a1 := shifted_subspace_inner_prod_ge_rank hQ h hDoubleKernelLeAmbient hFirstKernelLeAmbient le_rfl hDoubleKernelLeFirst
  have a2 := shifted_subspace_inner_prod_ge_rank hQ h hDoubleKernelLeAmbient hSecondKernelLeAmbient le_rfl inf_le_left
  have n1 := norm_sq_shift_eq_rank_difference hQ h hDoubleKernelLeAmbient
  have hIntermediateEstimate := norm_sq_shift_eq_rank_difference hQ h hFirstKernelLeAmbient
  have standardTripleLabels := norm_sq_shift_eq_rank_difference hQ h hSecondKernelLeAmbient
  have hs := (coordinate_opposite_shifted_kernel hQ h hu hφ).pairing_opposite_add_nonpos (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V')
  have h0 := (inner_prod_zero_of_kernel_incidence hQ h hu statusFlagWeight (fun e ↦ hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq residueIndexDecidableEq.symm, eq_sub_of_add_eq hFirstKernelCodimension.symm,
    eq_sub_of_add_eq hSecondKernelCodimension.symm] at lo a1 a2 n1 hIntermediateEstimate standardTripleLabels
  rw [cone_pairing_comm] at h0; rw [h0, zero_add, cone_pairing_comm] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (eq_box_of_norm_and_pairing_bounds (le_of_pow_le_pow_left₀ two_ne_zero (radial_norm_nonneg _) ?_) ?_).symm⟩
  · rw [n1, radial_norm_sq_box]; linarith
  · rw [radial_norm_sq_box]; linarith

end Shukta.DigitFiltrations.Top
end
end
end
