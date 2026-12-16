module

public import DigitFiltration.Replication.RescaledBlocks
public import DigitFiltration.Replication.EmbeddingTransport

/-! Extends unit line and hyperplane pairs to weighted basis pairs in fiber cones and proves their common profile relation. -/

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone

variable {p : ℕ} [Fact p.Prime]

private theorem profile_relation_of_mapped_relation {M₀ N : RankedSubspaceSystem (PrimeFieldClosure p)} (φ : M₀.Hom N.toSubspaceSystem)
    (hφ : ∀ S : M₀.Sub Unit, RankedSubspaceSystem.subspaceRank (φ.app Unit S) = RankedSubspaceSystem.subspaceRank S) {J : Type} {x x' : J → M₀.F}
    (h : ValuedFiltration.IsCompatibleOppositeFamily (fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x j)) fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x' j)) :
    ValuedFiltration.IsCompatibleOppositeFamily x x' := by
  refine ⟨fun j ↦ (RankedSubspaceSystem.isometric_hom_orthog_iff φ hφ).1 (h.opposite_pairs j), fun i j ↦ ?_⟩
  have o := (RankedSubspaceSystem.isometric_hom_orthog_iff φ hφ).1 (h.opposite_pairs i)
  obtain ⟨k, k'⟩ := h.pairwise_split i j
  rw [(h.opposite_pairs i).is_split_along_iff_pairing_sum_zero, RankedSubspaceSystem.isometric_hom_map_innerProd_eq, RankedSubspaceSystem.isometric_hom_map_innerProd_eq] at k k'
  exact ⟨(o.is_split_along_iff_pairing_sum_zero _).2 k, (o.is_split_along_iff_pairing_sum_zero _).2 k'⟩

private theorem model_F_basis_eq_single_digit {W} (D : SingleDigitFiltrationSystem W) {γ} (hγ : IsDigitWeight p γ)
    (n : ℕ) : (D.B all).F γ (e p n) = D.specialFiberSingleDigitFiltration γ (tensorFunctional p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [constraintProjection, e, Finsupp.sum_single_index]

/-- A pair fiber cone containing all unit line and hyperplane pairs also contains the weighted basis line pair and its coordinate hyperplane pair. -/
theorem weighted_basis_pair_mem_of_unit_pairs {M M'} (B : DigitFiltrationModel p M) (B' : DigitFiltrationModel p M')
    {𝒦 : Set (M.F × M'.F)} (hCone : IsPairFiberCone 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : IsDigitWeight p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (coordinateCovector p 0), B'.H γ (coordinateCovector p 0)) ∈ 𝒦 := by
  have key := DigitFiltrationModel.profile_pair_mem_closed_conv_cone B B' hCone 1 0 (fun d hd ↦ hF d fun h0 ↦ hd (by simp [HasInitialDigitSupport, h0]))
    (fun φ hφ _ ↦ by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (coordinateCovector p 0) (coordinate_covector_is_finite 0) (fun l hl ↦ absurd hl (Nat.not_lt_zero l)) using 3
  rfl

/-- The weighted line and hyperplane families indexed by distinct basis coordinates satisfy the stated common-profile relation. -/
theorem line_hyperplane_profiles_related {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {σ} [Fintype σ] [DecidableEq σ]
    {n} (hn : Function.Injective n) :
    ValuedFiltration.IsCompatibleOppositeFamily (fun j : σ × {γ : ℝ → ℝ≥0 // IsDigitWeight p γ} ↦ B.F j.2.1 (e p (n j.1)))
      fun j ↦ B.H j.2.1 (coordinateCovector p (n j.1)) := by
  obtain ⟨C, -, hmem, hAllSublatticeElementsSplit⟩ := DigitFiltrationModel.flat_reindex_sumSumSumComm B (fun α ↦ e p (n α)) (fun α ↦ coordinateCovector p (n α))
    (fun α ↦ coordinate_covector_is_finite _) (fun α β ↦ by simp [coordinate_covector_apply_basis, hn.eq_iff])
  exact ⟨fun j ↦ DigitFiltrationModel.opposite_pairs B j.2.2 (coordinate_covector_is_finite _) (by simp [coordinate_covector_apply_basis]), fun i j ↦
    ⟨hAllSublatticeElementsSplit _ _ i.2.2 _ (hmem _ _ j.2.2).1, hAllSublatticeElementsSplit _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

open Nat in
theorem exists_disjoint_coordinate_embeddings L [Finite L] : ∃ t : L → ℕ ↪ ℕ, HasLeaveOneOutProjection t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l ↦ ⟨fun m ↦ pair (f l) m, fun _ _ h ↦ (pair_eq_pair.1 h).2⟩,
    fun a b hab ↦ Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (pair_eq_pair.1 h).1.symm))

theorem HasLeaveOneOutProjection.injective_app_of_rank_preserving {L} {t : L → ℕ ↪ ℕ} (h : HasLeaveOneOutProjection t) :
    Function.Injective fun l ↦ t l 0 := fun a b e ↦
  by_contra fun hab ↦ Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : PrimeFiberFilteredSystem p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : HasLeaveOneOutProjection s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t)

include hq hs ht

open RankedSubspaceSystem Finset in
theorem exists_common_model_for_block_copies : ∃ (M₀ : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubspaceSystem.Hom W.M.toSubspaceSystem)
    (hφ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (φ.app Unit S) = subspaceRank S)
    (hψ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (ψ.app Unit S) = subspaceRank S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, HasInitialEmbeddingTransport i y) → ∃ x, mapFiltration φ hφ x = y (s α) ∧
      mapFiltration ψ hψ x = (NNReal.sqrt (q α))⁻¹ • finsetBoxFold univ fun l ↦ y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), HasInitialEmbeddingTransport i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • finsetBoxFold univ fun l ↦ y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := exists_common_model_of_join_rank R
    (Eventually.of_forall fun _ ↦ Or.inl rfl) fun {ρ κ} _ _ v z a hz ↦ by
    obtain ⟨i, hi⟩ := (eventually_all.2 fun k ↦ hz k).exists
    refine matrix_join_rank_eq_of_replication (I := fun α ↦ prefixDigitCoordinates p (s α) i)
      (fun α β h ↦ initial_coordinate_supports_disjoint (hs h)) hq
      (g := fun α k ↦ reindexSubspace ((PreservesCellSteps.nonempty_of_construction i (s α) (t ⟨α, k⟩)).some.basisPermutationAction p))
      (I' := fun α k ↦ prefixDigitCoordinates p (t ⟨α, k⟩) i) (fun α k ↦ PreservesCellSteps.move _)
      (fun a b h ↦ initial_coordinate_supports_disjoint (ht h))
      v z a fun k ↦ ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := HasInitialEmbeddingTransport.exists_supported_realization_at_embedding hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (finsetBoxFold univ) (funext fun l ↦ (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy ↦ hR _ (hy.mono fun i hi ↦ Or.inr ⟨α, y, hi, rfl⟩)⟩

open RankedSubspaceSystem NNReal IsDigitWeight in
theorem exists_common_model_for_digit_replication [DecidableEq σ] (D : SingleDigitFiltrationSystem W) :
    ∃ (M₀ : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubspaceSystem.Hom W.M.toSubspaceSystem)
    (hφ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (φ.app Unit S) = subspaceRank S)
    (hψ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (ψ.app Unit S) = subspaceRank S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsDigitWeight p γ} → M₀.F), ValuedFiltration.IsCompatibleOppositeFamily x x' ∧ ∀ α γ,
      mapFiltration φ hφ (x (α, γ)) = D.specialFiberSingleDigitFiltration γ.1 (tensorFunctional p (s α 0)) ∧ mapFiltration ψ hψ (x (α, γ)) =
        (sqrt (q α))⁻¹ • finsetBoxFold Finset.univ fun l ↦
          D.specialFiberSingleDigitFiltration (γ.1 ∘ scaleModPrimePower p √(q α)) (tensorFunctional p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, hPowerOrMembershipBound⟩ := exists_common_model_for_block_copies (W := W) hq hs ht
  set B := D.B all
  have key : ∀ j : σ × {γ // IsDigitWeight p γ}, ∃ z : M₀.F × M₀.F,
      mapFiltration φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      mapFiltration ψ hψ z.1 = (sqrt (q j.1))⁻¹ •
        finsetBoxFold Finset.univ (fun l ↦ D.specialFiberSingleDigitFiltration (j.2 ∘ scaleModPrimePower p √(q j.1)) (tensorFunctional p (t ⟨j.1, l⟩ 0))) ∧
      mapFiltration φ hφ z.2 = B.H j.2 (coordinateCovector p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := exists_interval_subspace_order_map B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := exists_rescaled_block_digit_model B (t := fun l : Fin (q α) ↦ t ⟨α, l⟩)
      (fun a b hab ↦ ht (by simpa using hab)) (sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := weighted_basis_pair_mem_of_unit_pairs B₁ B₂ (is_pair_fiber_cone_range_two_maps φ ψ hφ hψ)
      (fun d hd ↦ by
        rw [(hB₁ 1 (const 1)).1 d, (hB₂ 1 (const 1)).1 d hd]
        exact (hPowerOrMembershipBound α _ (eventually_F_one_has_embedding_transport D hd)).imp fun x h ↦ Prod.ext h.1 h.2)
      (fun φ' hφ' ↦ by
        rw [(hB₁ 1 (const 1)).2 φ', (hB₂ 1 (const 1)).2 φ' hφ']
        exact (hPowerOrMembershipBound α _ (eventually_H_one_has_embedding_transport D hφ')).imp fun x h ↦ Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, embed_digit_vector_basis], ?_, by rw [hx'.1, (hB₁ γ hγ).2, embed_coordinate_covector]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [embed_digit_vector_basis, ← hcast, model_F_basis_eq_single_digit D (hcast ▸ isDigitWeight_comp_scale_mod_prime hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j ↦ (z j).1, fun j ↦ (z j).2, profile_relation_of_mapped_relation φ hφ ?_,
    fun α γ ↦ ⟨(hz (α, γ)).1.trans (model_F_basis_eq_single_digit D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j ↦ mapFiltration φ hφ (z j).1) = _ from funext fun j ↦ (hz j).1,
    funext fun j ↦ (hz j).2.2]
  exact line_hyperplane_profiles_related B (n := fun α ↦ s α 0) (HasLeaveOneOutProjection.injective_app_of_rank_preserving hs)

end Shukta.DigitFiltrations.DigitReplication
