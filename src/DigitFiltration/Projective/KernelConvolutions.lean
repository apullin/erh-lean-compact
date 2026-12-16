module

public import DigitFiltration.Projective.RealizationOperations
public import DigitFiltration.Projective.CoordinateSubspaces
public import Ultraproduct.EquivariantExtensions

/-! Constructs filtrations by adjoining coordinate lines and identifies convolutions of shifted kernel filtrations using incidence and orthogonality. -/

section
@[expose] public section

open Module Submodule
noncomputable section
namespace Shukta.DigitFiltrations.Top
open MetricCone DigitRealizationLemmas

section
variable {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

/-- Two convolutions on the left commute when each of two specified pairings satisfies its subadditivity bound. -/
theorem conv_left_comm_of_inner_prod_le {x y z : X} (hy : conePairing y (x ⊞₂ z) ≤ conePairing y x + conePairing y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine ConeCalculus.eq_of_norm_sq_sum_le_pairing ?_
  linarith [pairing_sum_le_pairing_box (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z),
    pairing_sum_le_pairing_box (x ⊞₂ (y ⊞₂ z)) x z, ConeCalculus.pairing_left_box x (y ⊞₂ z), pairing_sum_le_pairing_box y x (y ⊞₂ z), ConeCalculus.pairing_left_box y z,
    pairing_sum_le_pairing_box z x (y ⊞₂ z), pairing_sum_le_pairing_box z y z, cone_pairing_self z, radial_norm_sq_box x (y ⊞₂ z), radial_norm_sq_box y z,
    radial_norm_sq_box y (x ⊞₂ z), radial_norm_sq_box x z,
    cone_pairing_comm x z, cone_pairing_comm y z, cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) x, cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) y,
    cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) z]
theorem pairing_box_self_add (x y : X) : conePairing (x ⊞₂ y) (x ⊞₂ y) = conePairing (x ⊞₂ y) x + conePairing (x ⊞₂ y) y := by
  rw [cone_pairing_comm _ x, cone_pairing_comm _ y, ConeCalculus.pairing_left_box, cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_self, radial_norm_sq_box, cone_pairing_comm x]
  ring


variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  (Q : PrimalDigitRealization a)

def subquotientSystem := radialNorm (Q.F (e p 0)) ^ 2


theorem vector_realization_norm_eq {d} (hd : d ≠ 0) : radialNorm (Q.F d) ^ 2 = subquotientSystem Q := by
  obtain ⟨g, hg, -⟩ := exists_translate_dist_sq_eq_two_norm_sq (B := ⊥) (d := d) (by simp_all)
  rw [subquotientSystem, ← hg, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0)]
  exact congrArg (· ^ 2) (rank_hom_filtration_norm _ _ _)

theorem coordinate_inner_prod_nonneg {u v} (hu : u ≠ 0) (statusFlagWeight : v ≠ 0) : 0 ≤ conePairing (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ projectiveLineSubspace u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.vector_smul_invariant c u fun hc ↦ statusFlagWeight (by simp_all), cone_pairing_self]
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

variable {Q} {B B' C : CoordinateSubspace p} {x y ξ : M.F} {d : DigitVector p}
theorem ne_zero_of_not_mem_subspace (hd : d ∉ B) : d ≠ 0 := by
  aesop

theorem exists_subspace_conv_of_finite (Q : PrimalDigitRealization a) (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] : ∃ x, IsSubspaceConvolution Q B x :=
  finite_subspace_induction_on_span (P := fun D ↦ ∃ x, IsSubspaceConvolution Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ ↦
    ⟨_, hx.step hd⟩

namespace IsSubspaceConvolution
theorem fin (h : IsSubspaceConvolution Q B x) : FiniteDimensional (ZMod p) B := by
  induction h <;> infer_instance

theorem map (h : IsSubspaceConvolution Q B x) g : IsSubspaceConvolution Q (B.map g.1.toLinearMap) (a.actOnFiltration2 g x) := by
  induction h with
  | bot => simpa [show a.actOnFiltration2 g 0 = 0 from map_filtration_zero _ _] using bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, filtration_action_convolution,
      Q.vector_equivariant g d (ne_zero_of_not_mem_subspace hd)]
    exact ih.step fun hm ↦ hd (by simp_all)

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
    rw [finrank_line_sup_of_not_mem hd]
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
  rw [← hg, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← a.filtration_action_one2 x, ← mul_inv_cancel g, a.filtration_action_mul2]
  exact (isometric_hom_map_innerProd_eq _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [hTailIndexCondition] with n hn using (h.map g⁻¹).center_fixed_of_eventually_fixed hn

theorem radial_norm_sq_eq_weighted_rank_sum (h : IsSubspaceConvolution Q B x) : radialNorm x ^ 2 = subquotientSystem Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [radial_norm_sq_box, ih, vector_realization_norm_eq Q (ne_zero_of_not_mem_subspace hd), h.mul_eq_zero_of_ne hQ hd, finrank_line_sup_of_not_mem hd]
    ring

private theorem subspace_conv_eq_of_line_pairing_ge (h : IsSubspaceConvolution Q B x) (lines : ∀ u ∈ B, u ≠ 0 → subquotientSystem Q ≤ conePairing x (Q.F u))
    (h' : IsSubspaceConvolution Q B y) : x = y :=
  ConeCalculus.eq_of_norm_sq_sum_le_pairing (by linarith [h'.lower_bound_le_inner_prod lines, h.radial_norm_sq_eq_weighted_rank_sum hQ, h'.radial_norm_sq_eq_weighted_rank_sum hQ])

theorem norm_sq_le_inner_prod_of_mem_subspace (h : IsSubspaceConvolution Q B x) : ∀ d ∈ B, d ≠ 0 → subquotientSystem Q ≤ conePairing x (Q.F d) := by
  induction' hn : finrank (ZMod p) B using Nat.strong_induction_on with n ih generalizing B x
  intro w hw hw0
  cases h with
  | bot => simp_all
  | @step B x v h hv =>
  have := h.fin
  have hv0 := ne_zero_of_not_mem_subspace hv
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrank_line_sup_of_not_mem hv]
    linarith
  have key : ∀ u Y, u ≠ 0 → subquotientSystem Q ≤ conePairing Y (Q.F w) → subquotientSystem Q ≤ conePairing (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY ↦ by
    rw [cone_pairing_comm] at hY ⊢
    linarith [pairing_sum_le_pairing_box (Q.F w) (Q.F u) Y, coordinate_inner_prod_nonneg Q hw0 hu]
  by_cases hwB : w ∈ B
  · grind
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := by aesop
  by_cases ht0 : t = 0
  · rw [ht0, add_zero, Q.vector_smul_invariant r v hr, cone_pairing_comm, ConeCalculus.pairing_left_box, vector_realization_norm_eq Q hv0]
    linarith [h.coordinate_inner_prod_subspace_nonneg hv0]
  by_cases hle : B ≤ projectiveLineSubspace t
  · obtain rfl := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    rw [subspace_conv_eq_of_line_pairing_ge hQ h (ih _ hlt h rfl) (by simpa using bot.step (Q := Q) (d := t) (by simpa using ht0)), ← Q.vector_smul_invariant r v hr,
      ← flat Q ht0 fun hm ↦ hwB (add_mem hm (mem_span_singleton_self t)), cone_pairing_comm, ConeCalculus.pairing_left_box, vector_realization_norm_eq Q hw0]
    linarith [coordinate_inner_prod_nonneg Q hw0 ht0]
  obtain ⟨w', hw', hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := exists_dual_eval_eq_one hwt
  have hφ1 := hφ ▸ one_ne_zero
  have hsup := line_sup_inf_ker_eq_of_apply_ne_zero hw' hφ1
  set D := B ⊓ LinearMap.ker φ
  have hw'D : w' ∉ D := by aesop
  have hvD : v ∉ D := by aesop
  obtain ⟨z, hz⟩ := exists_subspace_conv_of_finite Q D
  rw [subspace_conv_eq_of_line_pairing_ge hQ h (ih _ hlt h rfl) (hsup ▸ hz.step hw'D), conv_left_comm_of_inner_prod_le]
  refine key w' _ (ne_zero_of_not_mem_subspace hw'D) (ih _ ?_ (hz.step hvD) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrank_line_sup_of_not_mem hvD, ← finrank_inf_ker_add_one hw' hφ1]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left hs) (mem_sup_right ⟨ht, hφt t (mem_span_singleton_self t)⟩)
  linarith [coordinate_inner_prod_nonneg Q (ne_zero_of_not_mem_subspace hw'D) hv0, hz.coordinate_inner_prod_subspace_nonneg (ne_zero_of_not_mem_subspace hw'D),
    (hz.step hvD).mul_eq_zero_of_ne hQ (not_mem_line_sup_of_independent hw'D (hsup ▸ hv))]

theorem eq_of_same_limit_data (h : IsSubspaceConvolution Q B x) (h' : IsSubspaceConvolution Q B y) : x = y :=
  subspace_conv_eq_of_line_pairing_ge hQ h (h.norm_sq_le_inner_prod_of_mem_subspace hQ) h'

end IsSubspaceConvolution

def integratedStepPenalty (Q : PrimalDigitRealization a) B := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (IsSubspaceConvolution Q B)

theorem is_subspace_convolution_choice [FiniteDimensional (ZMod p) B] : IsSubspaceConvolution Q B (integratedStepPenalty Q B) :=
  Classical.epsilon_spec (exists_subspace_conv_of_finite Q B)

variable (hQ : Q.HasNonpositivePairingOnFixedTail)
include hQ
theorem subspace_conv_bot : integratedStepPenalty Q ⊥ = 0 := is_subspace_convolution_choice.eq_of_same_limit_data hQ .bot
theorem subspace_conv_line_sup [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    integratedStepPenalty Q (projectiveLineSubspace d ⊔ B) = Q.F d ⊞₂ integratedStepPenalty Q B := is_subspace_convolution_choice.eq_of_same_limit_data hQ (is_subspace_convolution_choice.step hd)
theorem subspace_conv_span_singleton (hd : d ≠ 0) : integratedStepPenalty Q (projectiveLineSubspace d) = Q.F d := by
  simpa [subspace_conv_bot hQ] using subspace_conv_line_sup hQ (B := ⊥) (by simp_all)
theorem act_subspace_convolution (g : finitaryDigitAutomorphisms p) (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] :
    a.actOnFiltration2 g (integratedStepPenalty Q B) = integratedStepPenalty Q (B.map g.1.toLinearMap) := (is_subspace_convolution_choice.map g).eq_of_same_limit_data hQ is_subspace_convolution_choice
theorem norm_sq_subspace_conv_eq_mul_finrank [FiniteDimensional (ZMod p) B] :
    radialNorm (integratedStepPenalty Q B) ^ 2 = subquotientSystem Q * finrank (ZMod p) B := is_subspace_convolution_choice.radial_norm_sq_eq_weighted_rank_sum hQ
theorem inner_prod_subspace_sub_rank_mono [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    conePairing ξ (integratedStepPenalty Q C) - t * finrank (ZMod p) C ≤ conePairing ξ (integratedStepPenalty Q B) - t * finrank (ZMod p) B := by
  refine finite_subspace_induction_on_span (P := fun D ↦ _ ≤ conePairing ξ (integratedStepPenalty Q D) - t * finrank (ZMod p) D) le le_rfl fun D d boxBoundB hAdjoinWitness basisIndexDecidableEq ih ↦ ?_
  have := finiteDimensional_of_le boxBoundB
  rw [subspace_conv_line_sup hQ basisIndexDecidableEq, finrank_line_sup_of_not_mem basisIndexDecidableEq]
  linarith [pairing_sum_le_pairing_box ξ (Q.F d) (integratedStepPenalty Q D), ht d hAdjoinWitness (ne_zero_of_not_mem_subspace basisIndexDecidableEq)]
theorem inner_prod_subspace_eq_of_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    conePairing (integratedStepPenalty Q C) (integratedStepPenalty Q B) = subquotientSystem Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (is_subspace_convolution_choice (B := B)).norm_sq_le_inner_prod_of_mem_subspace hQ
  linarith [inner_prod_subspace_sub_rank_mono hQ le lines, cone_pairing_self (integratedStepPenalty Q B), norm_sq_subspace_conv_eq_mul_finrank hQ (B := B),
    (is_subspace_convolution_choice (B := C)).lower_bound_le_inner_prod fun u hu u0 ↦ lines u (le hu) u0, cone_pairing_comm (integratedStepPenalty Q C) (integratedStepPenalty Q B)]
open ValuedFiltration in
theorem supported_conv_compatible_of_basis {n n' : M.F} (h : IsOppositeFiltration n n') (hk : ∀ i, IsSplitAlongFiltration n n' (Q.F (e p i)))
    (s : Finset ℕ) : IsSplitAlongFiltration n n' (integratedStepPenalty Q (tensorFunctional p s)) := by
  induction s using Finset.induction_on with
  | empty => simp [supported_empty_eq_bot, subspace_conv_bot hQ, h.is_split_along_iff_pairing_sum_zero]
  | insert i s hi ih =>
    rw [supported_insert_eq_line_sup, subspace_conv_line_sup hQ (basis_mem_supported_iff.not.2 hi)]
    exact h.is_split_along_box (hk i) ih
omit hQ in
theorem line_compatible_of_lifted_relation {G} (h : Q.IsParallelCompatible G) i : G.IsParallelToDigitBasis 0 (Q.F (e p i)) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact h.1
  let g := finitaryBasisSwap p 1 i
  have ⟨e0, s0, e1⟩ : g.1 (e p 0) = e p 0 ∧ contragredientAction g (coordinateCovector p 0) = coordinateCovector p 0 ∧ g.1 (e p 1) = e p i := by
    simp [g, finitaryBasisSwap, Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm]
  show ValuedFiltration.IsSplitAlongFiltration (G.F _) (G.H _) _
  rw [← e0, ← s0, ← e1, ← G.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← G.covector_equivariant g _ (coordinate_covector_is_finite 0),
    ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 1)]
  exact (isometric_hom_preserves_convolution _ _).2 h.2

end
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V' : N.F}

section
variable {V : M.F} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c V V')
include h
theorem inner_prod_map_opposite_shift x : conePairing (c.actOnFiltration2 x) V' = -conePairing x V := by
  linarith [(h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (h.pairwise_split x), h.cone_pairing_eq_joint_moment x]
theorem inner_prod_map_shift_eq_sub x y : conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 y ⊞₂ V') = conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 y) - conePairing x V := by
  linarith [h.opposite_pairs.symm.pairing_sum_le_pairing_box (h.pairwise_split y).symm (h.pairwise_split x).symm, inner_prod_map_opposite_shift h x]
open ValuedFiltration in
/-- A shift along the image of an opposite filtration preserves the opposite pair and the compatibility of the shifted image. -/
theorem shift_preserves_opposite_compatibility {n n' x : M.F} (ho : IsOppositeFiltration n n') (hV : IsSplitAlongFiltration n n' V)
    (hx : IsSplitAlongFiltration n n' x) :
    IsOppositeFiltration (c.actOnFiltration2 n) (c.actOnFiltration2 n') ∧ IsSplitAlongFiltration (c.actOnFiltration2 n) (c.actOnFiltration2 n') (c.actOnFiltration2 x ⊞₂ V') := by
  obtain ⟨o, -, eventually_base_compatible_with_extension⟩ := reduction_preserves_compatible_opposites h ho hV
  exact ⟨o, o.is_split_along_box (map_parallel_and_pairing_eq c o hx).1 eventually_base_compatible_with_extension⟩

end

variable {p : ℕ} [Fact p.Prime] {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {Q : PrimalDigitRealization a} (hQ : Q.HasNonpositivePairingOnFixedTail) {E B B' C : CoordinateSubspace p}
  [FiniteDimensional (ZMod p) E] (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c (integratedStepPenalty Q E) V') {u v : DigitVector p} {φ ψ : DigitCovector p}
include hQ h
theorem norm_sq_shift_eq_rank_difference (le : B ≤ E) :
    radialNorm (c.actOnFiltration2 (integratedStepPenalty Q B) ⊞₂ V') ^ 2 = subquotientSystem Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [radial_norm_sq_box, rank_morphism_filtration_norm, (opposite_box_norm_pairing_dist h.opposite_pairs).1, rank_morphism_filtration_norm, norm_sq_subspace_conv_eq_mul_finrank hQ, norm_sq_subspace_conv_eq_mul_finrank hQ, inner_prod_map_opposite_shift h, inner_prod_subspace_eq_of_le hQ le]
  ring
/-- Bounds the pairing of shifted subspace images from below by the corresponding inclusion and exclusion expression in their dimensions. -/
theorem shifted_subspace_inner_prod_ge_rank (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    subquotientSystem Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      conePairing (c.actOnFiltration2 (integratedStepPenalty Q B) ⊞₂ V') (c.actOnFiltration2 (integratedStepPenalty Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  have o := h.opposite_pairs.symm
  have hy := (h.pairwise_split (integratedStepPenalty Q B')).symm
  rw [cone_pairing_comm, o.pairing_sum_le_pairing_box (h.pairwise_split _).symm (o.is_split_along_box hy o.is_split_along_opposite_left), cone_pairing_comm _ (c.actOnFiltration2 (integratedStepPenalty Q B)), inner_prod_map_shift_eq_sub h,
    cone_pairing_comm _ V', o.pairing_sum_le_pairing_box hy o.is_split_along_opposite_left, cone_pairing_self, (opposite_box_norm_pairing_dist h.opposite_pairs).1, rank_morphism_filtration_norm, cone_pairing_comm V', inner_prod_map_opposite_shift h,
    norm_sq_subspace_conv_eq_mul_finrank hQ, inner_prod_subspace_eq_of_le hQ le, inner_prod_subspace_eq_of_le hQ le']
  linarith [pairing_le_rank_morphism_pairing c (integratedStepPenalty Q B) (integratedStepPenalty Q B'), inner_prod_subspace_eq_of_le hQ hC, cone_pairing_comm (integratedStepPenalty Q C) (integratedStepPenalty Q B),
    inner_prod_subspace_sub_rank_mono hQ hC' (ξ := integratedStepPenalty Q B) (t := 0) fun u _ u0 ↦
      (cone_pairing_comm _ _).trans_ge ((is_subspace_convolution_choice (B := B)).coordinate_inner_prod_subspace_nonneg u0)]
open LinearMap in
theorem coordinate_opposite_shifted_kernel (hu : u ∈ E) (hφ : φ u ≠ 0) :
    ValuedFiltration.IsOppositeFiltration (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V') := by
  rw [← line_sup_inf_ker_eq_of_apply_ne_zero hu hφ, subspace_conv_line_sup hQ (by simp_all : u ∉ E ⊓ ker φ)] at h
  unfold ValuedFiltration.IsOppositeFiltration
  rw [← h.opposite_pairs.symm.box_assoc_of_split_along (h.pairwise_split _).symm (h.pairwise_split _).symm, ← map_box_eq_of_pairing_le c]
  · exact h.opposite_pairs
  simp only [conePairing, rank_morphism_filtration_norm, h.model_dist_eq_of_pairing_add (pairing_box_self_add _ _), le_refl]
/-- An incidence configuration gives two vanishing pairings, one with the second coordinate image and one with the shifted kernel filtration. -/
theorem inner_prod_zero_of_kernel_incidence (hu : u ∈ E) (statusFlagWeight : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (Q.F v)) = 0 ∧
      conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have hl := (span_singleton_le_iff_mem u (E ⊓ LinearMap.ker ψ)).2 ⟨hu, h₀⟩
  have h1 := inner_prod_subspace_eq_of_le hQ hl
  have h2 := inner_prod_subspace_eq_of_le hQ (hl.trans inf_le_left)
  rw [subspace_conv_span_singleton hQ u0] at h1 h2
  have := (coordinate_opposite_shifted_kernel hQ h statusFlagWeight h₁).pairing_opposite_add_nonpos (c.actOnFiltration2 (Q.F u))
  rw [inner_prod_map_shift_eq_sub h] at this ⊢
  constructor <;> linarith [pairing_le_rank_morphism_pairing c (Q.F u) (integratedStepPenalty Q (E ⊓ LinearMap.ker ψ)),
    (coordinate_inner_prod_nonneg Q u0 fun e : v = 0 ↦ h₁ (e ▸ map_zero ψ)).trans (pairing_le_rank_morphism_pairing c (Q.F u) (Q.F v))]
open LinearMap in
/-- Under the incidence hypotheses, shifted kernel filtrations are orthogonal and convolve to the shifted intersection filtration. -/
theorem kernel_shift_conv_eq_inter (hu : u ∈ E) (statusFlagWeight : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V')
             (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V') = 0 ∧
      (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V') ⊞₂
          (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V') =
        c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ ⊓ ker φ)) ⊞₂ V' := by
  have h1 : E ⊓ ker φ ≤ E := inf_le_left
  have h2 : E ⊓ ker ψ ≤ E := inf_le_left
  have h3 : E ⊓ ker ψ ⊓ ker φ ≤ E := inf_le_left.trans h2
  have h4 := inf_le_inf_right (ker φ) h2
  have lo := shifted_subspace_inner_prod_ge_rank hQ h h1 h2 h4 inf_le_left
  have a1 := shifted_subspace_inner_prod_ge_rank hQ h h3 h1 le_rfl h4
  have a2 := shifted_subspace_inner_prod_ge_rank hQ h h3 h2 le_rfl inf_le_left
  have n1 := norm_sq_shift_eq_rank_difference hQ h h3
  have n2 := norm_sq_shift_eq_rank_difference hQ h h1
  have n3 := norm_sq_shift_eq_rank_difference hQ h h2
  have hs := (coordinate_opposite_shifted_kernel hQ h hu hφ).pairing_opposite_add_nonpos (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V')
  have h0 := (inner_prod_zero_of_kernel_incidence hQ h hu statusFlagWeight (fun e ↦ hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [finrank_inf_ker_add_one hu hφ, finrank_inf_ker_add_one (show u ∈ E ⊓ ker ψ by simp_all) hφ] at lo a1 a2 n1 n2 n3
  rw [cone_pairing_comm] at h0
  rw [h0, zero_add, cone_pairing_comm] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (ConeCalculus.eq_box_of_norm_sq_and_pairing_bounds (n1.trans_le ?_) ?_).symm⟩ <;> rw [radial_norm_sq_box] <;> linarith


