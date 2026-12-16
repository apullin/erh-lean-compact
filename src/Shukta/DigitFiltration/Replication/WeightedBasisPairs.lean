module

public import Shukta.DigitFiltration.Replication.RescaledBlocks
public import Shukta.DigitFiltration.Replication.EmbeddingTransport

/-! Extends unit line and hyperplane pairs to weighted basis pairs in fiber cones and proves their common profile relation. -/

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone

variable {p : ℕ} [Fact p.Prime]

open Nat in
theorem exists_disjoint_coordinate_embeddings L [Finite L] : ∃ t : L → ℕ ↪ ℕ, HasLeaveOneOutProjection t := by
  obtain ⟨f, hf⟩ := exists_injective_nat L
  refine ⟨fun l ↦ ⟨pair (f l), fun _ _ h ↦ (pair_eq_pair.1 h).2⟩, fun _ _ hab ↦ Set.disjoint_left.2 ?_⟩
  rintro _ ⟨_, h⟩ ⟨_, rfl⟩
  exact hab (hf (pair_eq_pair.1 h).1)

theorem HasLeaveOneOutProjection.injective_app_of_rank_preserving {L} {t : L → ℕ ↪ ℕ} (h : HasLeaveOneOutProjection t) :
    Function.Injective fun l ↦ t l 0 := fun _ _ e ↦
  by_contra fun hab ↦ Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : PrimeFiberFilteredSystem p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : HasLeaveOneOutProjection s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t)

include hq hs ht

open RankedSubspaceSystem NNReal IsDigitWeight in
theorem exists_common_model_for_digit_replication [DecidableEq σ] (D : SingleDigitFiltrationSystem W) :
    ∃ (M₀ : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubspaceSystem.Hom W.M.toSubspaceSystem)
    (hφ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (φ.app Unit S) = subspaceRank S)
    (hψ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (ψ.app Unit S) = subspaceRank S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsDigitWeight p γ} → M₀.F), ValuedFiltration.IsCompatibleOppositeFamily x x' ∧ ∀ α γ,
      mapFiltration φ hφ (x (α, γ)) = D.specialFiberSingleDigitFiltration γ.1 (tensorFunctional p (s α 0)) ∧ mapFiltration ψ hψ (x (α, γ)) =
        (sqrt (q α))⁻¹ • finsetBoxFold Finset.univ fun l ↦
          D.specialFiberSingleDigitFiltration (γ.1 ∘ scaleModPrimePower p √(q α)) (tensorFunctional p (t ⟨α, l⟩ 0)) := by
  let replicatedPair (a : σ) (y : (ℕ ↪ ℕ) → W.M.F) :=
    (y (s a), (sqrt (q a))⁻¹ • finsetBoxFold Finset.univ fun l ↦ y (t ⟨a, l⟩))
  let R := {z | ∀ᶠ i in atTop, z = (0, 0) ∨
    ∃ a y, HasInitialEmbeddingTransport i y ∧ z = replicatedPair a y}
  obtain ⟨M, f, g, hf, hg, hR⟩ := exists_common_model_of_join_rank R
    (Eventually.of_forall fun _ ↦ .inl rfl) fun {_ _} _ _ v z a hz ↦ by
    -- Use one cutoff for every column of the matrix.
    obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
    refine matrix_join_rank_eq_of_replication
      (fun _ _ h ↦ initial_coordinate_supports_disjoint (hs h)) hq
      (fun a k ↦ (PreservesCellSteps.nonempty_of_construction i (s a) (t ⟨a, k⟩)).some.move (p := p))
      (fun _ _ h ↦ initial_coordinate_supports_disjoint (ht h)) v z a fun k ↦ ?_
    rcases hi k with h | ⟨a, y, hy, hk⟩
    · exact .inl h
    obtain ⟨x, hx, hxy⟩ := hy.exists_supported_realization_at_embedding (s a)
    refine .inr ⟨a, x, hx, ?_⟩
    simp only [hk, replicatedPair, hxy, hy.carry]
  simp only [← Prod.mk.injEq] at hR
  have transportMem a y hy :=
    hR (replicatedPair a y) (Eventually.mono hy fun _ h ↦ .inr ⟨a, y, h, rfl⟩)
  let B := D.B all
  choose A hAF hAH using fun a ↦ exists_interval_subspace_order_map B (s a)
  have sqrtPos a : 0 < sqrt (q a) := by simpa using hq a
  choose C hCF hCH using fun a ↦
    letI := Fin.pos_iff_nonempty.1 (hq a)
    exists_rescaled_block_digit_model B (ht.comp_of_injective (sigma_mk_injective (i := a))) (sqrtPos a)
  have lift a γ (hγ : IsDigitWeight p γ) :=
    (A a).profile_pair_mem_closed_conv_cone (C a) (is_pair_fiber_cone_range_two_maps f g hf hg) 1 0
      (fun d hd ↦ by
        have h : d ≠ 0 := by simpa [HasInitialDigitSupport] using hd
        erw [hAF a 1 SpecialFiberModel.isDigitWeight_one, hCF a 1 SpecialFiberModel.isDigitWeight_one _ h]
        exact transportMem a _ (eventually_F_one_has_embedding_transport D h))
      (fun k hk _ ↦ by
        erw [hAH a 1 SpecialFiberModel.isDigitWeight_one, hCH a 1 SpecialFiberModel.isDigitWeight_one _ hk]
        exact transportMem a _ (eventually_H_one_has_embedding_transport D hk)) hγ
  simp +contextual only [Subgroup.coe_one, LinearEquiv.coe_one, id_eq, hAF, hAH, Set.mem_range, Prod.mk.injEq] at lift
  let J := σ × {γ // IsDigitWeight p γ}
  choose x hLine hCopies using fun (j : J) ↦ (lift j.1 j.2.1 j.2.2).1 (e p 0) (digit_basis_vector_ne_zero 0)
  choose y hHyperplane _ using fun (j : J) ↦
    (lift j.1 j.2.1 j.2.2).2 (coordinateCovector p 0) (coordinate_covector_is_finite 0) nofun
  simp only [embed_digit_vector_basis, embed_coordinate_covector] at hLine hHyperplane
  have basis {γ} (hγ : IsDigitWeight p γ) n :=
    (D.link all γ _ hγ (digit_basis_vector_ne_zero n)).trans
      (congrArg (D.specialFiberSingleDigitFiltration γ) (digit_linear_form_single_one all n))
  have hn := hs.injective_app_of_rank_preserving
  obtain ⟨K, -, hK, hsplit⟩ := B.flat_reindex_sumSumSumComm (fun a ↦ e p (s a 0))
    (fun a ↦ coordinateCovector p (s a 0)) (fun _ ↦ coordinate_covector_is_finite _)
    (fun a b ↦ by simp [coordinate_covector_apply_basis, hn.eq_iff])
  refine ⟨M, f, g, hf, hg, x, y, ?_, fun a j ↦ ⟨(hLine (a, j)).trans (basis j.2 _), ?_⟩⟩
  · have opp (i : J) : ValuedFiltration.IsOppositeFiltration (x i) (y i) := by
      apply (isometric_hom_orthog_iff f hf).1
      rw [hLine, hHyperplane]
      exact B.opposite_pairs i.2.2 (coordinate_covector_is_finite _) (by simp)
    refine ⟨opp, fun i j ↦ ?_⟩
    have o := (isometric_hom_orthog_iff f hf).2 (opp i)
    -- The first map preserves the pairings that characterize splitting.
    have split z (hz : mapFiltration f hf z ∈ K) :=
      ((opp i).is_split_along_iff_pairing_sum_zero z).2 (by
        simpa only [← hLine i, ← hHyperplane i, o.is_split_along_iff_pairing_sum_zero, isometric_hom_map_innerProd_eq]
          using hsplit _ i.1 i.2.2 _ hz)
    exact ⟨split _ (hLine j ▸ (hK _ _ j.2.2).1), split _ (hHyperplane j ▸ (hK _ _ j.2.2).2)⟩
  · rw [hCopies, hCF a j.1 j.2 _ (digit_basis_vector_ne_zero 0)]
    simp only [B, embed_digit_vector_basis, basis (isDigitWeight_comp_scale_mod_prime j.2 (coe_pos.2 (sqrtPos a)))]
    simp

end Shukta.DigitFiltrations.DigitReplication
