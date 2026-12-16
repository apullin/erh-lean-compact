module

public import DigitFiltration.Projective.CompatibleModelTowers
public import DigitFiltration.Profiles.RoundingRepresentation
import DigitFiltration.Projective.StarNormBounds
import DigitFiltration.Projective.SplitComponentBounds
import DigitFiltration.Probability.SampleSpaces

/-! Constructs extensions with exact functionals, invariant elements, and lifted lines to obtain a decomposition of a dominated projective system. -/

@[expose] public section
open scoped NNReal
namespace Shukta.DigitFiltrations
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
namespace ProjectiveFiltrationModel
variable [IsAlgClosed K] (σ : ProjectiveFiltrationModel K p)
open BoundedMeasurableProfile ConfigurationSpectrum EquivariantEmbeddingLemmas ProjectiveDigitRealization EquivariantFiltrationGeometry LiftedLineExtension ProfileRepresentation EquivariantRankEmbedding
def IsDominatedProjectiveFamily G :=
  ∃ γ, ∃ C : ℝ≥0, σ.HasValuationTableEntry G γ ∧ Le G (C • σ.X)
/-- Shows that the base projective system σ.X satisfies the dominated-system predicate σ.IsDominatedProjectiveFamily. -/
theorem isDominated_self : σ.IsDominatedProjectiveFamily σ.X :=
  have h := digit_realization_one_smul σ.X
  ⟨_, 1, h ▸ σ.hasValuationTableEntry_const_smul 1, h.symm ▸ .reductionChain_refl _⟩
variable {σ} in
theorem IsDominatedProjectiveFamily.push {G} (h : σ.IsDominatedProjectiveFamily G) {T} (E : Ext σ.S T) :
    (σ.push E).IsDominatedProjectiveFamily (G.mapAlongEmbedding E.i) :=
  let ⟨_, _, hG, hC⟩ := h
  ⟨_, _, hG.push E, map_embedding_smul E.i _ _ ▸ hC.mapAlongEmbedding E.i⟩
variable {σ} in
theorem IsDominatedProjectiveFamily.dual_isDominated {G} (h : σ.IsDominatedProjectiveFamily G) : σ.dual_isDominated.IsDominatedProjectiveFamily G.dual_isDominated :=
  let ⟨_, C, hG, hC⟩ := h
  ⟨_, C, hG.dual_isDominated, dual_realization_smul C σ.X ▸ hC.dual_isDominated⟩
/-- Produces an extension carrying a group-invariant element u orthogonal to all dominated systems. -/
theorem exists_ext_invariant_element {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : _) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.actOnFiltration2 u = (σ.push E).B.realizeFiltration (const l).roundingExcess (const l).roundingShortfall 0 ∧
      (∀ g, T.src.a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) u = u) ∧ (σ.X.mapAlongEmbedding E.i).IsParallelToDigitBasis 0 u ∧
      (∀ G, σ.IsDominatedProjectiveFamily G → (G.mapAlongEmbedding E.i).IsParallelToDigitBasis 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordinateCovector p 2 v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → ValuedFiltration.IsSplitElement (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (ValuedFiltration.unitStep (E.i.hom.app Unit A)) u := by
  rcases σ.dual_isDominated.exists_ext_exact_split_witness (by simpa using hl) with ⟨T, E, Φ, good, hreal⟩
  have key G (hG : σ.IsDominatedProjectiveFamily G) :=
    let ⟨_, _, hG, hC⟩ := hG.dual_isDominated
    have hc := (map_embedding_compatible_iff E.i).2 (compatible_smul_left hG.compat l)
    have hk := σ.dual_isDominated.dominated_compat_of_zero_proj_filt (by simpa using hl) hG hC E.i Φ good
    And.intro
      (show IsParallelToDigitBasis _ 0 Φ.adjustedBasisAverage from
        (is_opposite_basis_filtrations _ 0).is_split_along_box
          (hk.base_compatible_and_orthogonal_of_exact Φ).1
          ((is_opposite_basis_filtrations _ 0).is_split_along_smul hc.2.1 _))
      (Φ.base_and_residual_compatible_succ hc (hk 2 le_rfl) 0).2
  refine ⟨_, E.transferActionTwist, Φ.adjustedBasisAverage, ?_, fun g ↦ ?_,
    ?_, fun G hG ↦ ?_, fun A hA ↦ ?_⟩
  · simpa [realizeFiltration, dual_realization_vector_apply, cone_box_comm,
      dual_realization_covector_apply _ (coordinate_covector_is_finite 0)] using! hreal
  · simpa [transpose_reindex_finitary] using
      Φ.shifted_action_fixes_adjusted_average (matrixDefectLogSum p g)
  · convert (key _ σ.isDominated_self).1.symm using 1 <;> exact congrArg E.i.actOnFiltration2 (by simp)
  · convert (key G hG).2.symm using 1 <;> exact congrArg E.i.actOnFiltration2 (by simp)
  · erw [← rank_hom_map_const_filtration E.i.hom (E.i.subspaceRank Unit)]
    apply nonneg_inner_split_part_of_orth Φ good <;> intros <;>
      simp (disch := first | assumption | simp [digit_basis_vector_ne_zero]) [inner_embedding_eq,
        cone_pairing_smul_right, dual_realization_vector_apply,
        dual_realization_covector_apply _ (coordinate_covector_is_finite 0), step_orth_F_and_H_of_coord_zero σ.X hA]
/-- Builds an extension carrying a lifted line configuration satisfying the (p ^ 2 + 1) norm-squared inequality and positivity. -/
theorem exists_ext_lifted_lines {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : _) (E : Ext σ.S T) (Q : PrimalDigitRealization T.src.a),
      (∀ v ≠ 0, T.d.actOnFiltration2 (Q.F v) = ((σ.push E).B.filtrationEntropyProfile (const l).roundProfileUp).F v) ∧
      (p ^ 2 + 1) * radialNorm (Q.F (e p 0)) ^ 2 ≤ primeFieldSectionNorm (fun s ↦ Q.F (projectiveDigitVector s)) ^ 2 ∧
      (∀ G, σ.IsDominatedProjectiveFamily G → Q.IsParallelCompatible (G.mapAlongEmbedding E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordinateCovector p 1 v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → ValuedFiltration.IsSplitElement (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (ValuedFiltration.unitStep (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  rcases exists_reindexing_extension succIndexEmbedding σ.S with ⟨_, ⟨S⟩⟩
  rcases (σ.push S.E).exists_ext_invariant_element (by simpa using hl) with ⟨_, E1, u, hbq, hfix, hku, hDomOrthOne, hpu⟩
  let τ := (σ.push S.E).push E1
  rcases τ.exists_ext_exact_split_witness (by simpa [τ] using hl) with ⟨_, E2, Φ, good, hbl⟩
  have hDomFiltCompat G (hG : τ.IsDominatedProjectiveFamily G) :=
    let ⟨_, _, hG, hC⟩ := hG
    And.intro (hG.push E2).compat
      (τ.dominated_compat_of_zero_proj_filt (by simpa [τ] using hl) hG hC E2.i Φ good)
  revert Φ
  rw [map_embedding_smul]
  intro Φ good hbl hDomFiltCompat
  rcases (⟨by simpa [τ] using hl, hbl, by
      simpa [τ, hbq, realizeFiltration, h, ← embedding_filtration_box] using E2.comm u,
      fun g ↦ by rw [← filtration_map_commutes_with_action, hfix],
      (isometric_hom_preserves_convolution _ _).2 hku⟩ : InvariantSplitWitness (τ.push E2) l Φ (E2.i.actOnFiltration2 u)).exists_ext_lifted_lines with ⟨T, E, Q, hF, hLiftedNormSq, hK, hpos⟩
  let tail := (E1.transportData _).trans ((E2.transportData _).trans E)
  refine ⟨T, S.E'.trans tail, Q, ?_, hLiftedNormSq, ?_, ?_⟩
  · intro v hv
    simpa only [τ, hF v hv, profile_map_apply] using!
      congrArg tail.i'.actOnFiltration2 ((S.target_reindexed_family_equivalent _).F hv).symm
  · intro G hG
    have hg := hG.push S.E
    have eqv := S.eqv_box_of_is_box G
    have h := (hDomFiltCompat _ (hg.push E1)).elim (hK _) ((isometric_hom_preserves_convolution _ _).2 (hDomOrthOne _ hg))
    simp only [PrimalDigitRealization.IsParallelCompatible, IsParallelToDigitBasis] at h ⊢
    convert h using 2 <;> first | exact congrArg tail.i.actOnFiltration2 eqv.1 | exact congrArg tail.i.actOnFiltration2 eqv.2
  · intro A hA
    have hA0 := S.preserves_compatible_subspaces σ.X 1 A hA
    let z := ValuedFiltration.unitStep (S.E'.i.hom.app Unit A)
    let f := fun x ↦ E2.i.actOnFiltration2 (E1.i.actOnFiltration2 x)
    have h v hv h2 := step_orth_F_and_H_of_coord_zero _ hA0 (v := v) hv h2
    have map_zero {x} (hx : conePairing z x = 0) : conePairing (f z) (l • f x) = 0 := by
      simp [f, cone_pairing_smul_right, inner_embedding_eq, hx]
    have h0 := map_zero (h _ (digit_basis_vector_ne_zero 0) (by simp)).2
    rw [coordinate_dual_basis] at h0
    have hz v hv h2 := map_zero (h v hv h2).1
    simpa only [f, z, actOnFiltration2, rank_hom_map_const_filtration] using! hpos _
      (hz _ (digit_basis_vector_ne_zero 0) (by simp)) h0
      (nonneg_inner_H_basis_of_orth Φ good h0 hz zero_ne_one)
      (nonneg_inner_split_part_of_orth Φ good h0 hz)
      (by rw [inner_embedding_eq]; simpa only [z, actOnFiltration2, rank_hom_map_const_filtration] using hpu _ hA0)
/-- Constructs a single-scale extension containing a compatible projective system realizing the constant weight l. -/
theorem exists_ext_scaled_system {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : _) (E : Ext σ.S T) (P : ProjectiveDigitRealization T.src.a),
      (σ.push E).HasValuationTableEntry P (const l).roundProfileUp ∧
      HasSharpStarComparison (l • σ.X.mapAlongEmbedding E.i) P ∧ ∀ G, σ.IsDominatedProjectiveFamily G → AreCompatibleRealizations (G.mapAlongEmbedding E.i) P := by
  rcases σ.dual_isDominated.exists_ext_lifted_lines (by simpa using hl) with ⟨_, E1, Q', hF', -, hK', -⟩
  rcases (σ.push E1.transferActionTwist).exists_ext_lifted_lines (by simpa using hl) with ⟨T2, E2, Q, hF, hLiftedNormSq, hK, hpos⟩
  rcases exists_push_line_config Q' E2.i.transferActionTwist with ⟨Q'', hPushedLineEq⟩
  let X := σ.B.filtrationEntropyProfile (const l).roundProfileUp
  let E := E1.transferActionTwist.trans E2
  let d := T2.d.toRankPreservingSubspaceMorphism
  have down i : d.actOnFiltration2 (Q''.F (e p i)) = E.i'.actOnFiltration2 (X.h i) := by
    rw [hPushedLineEq]
    refine (E2.comm _).trans ?_
    erw [hF' _ (digit_basis_vector_ne_zero i)]
    simp
    rfl
  have up : d.actOnFiltration2 (Q.F (e p 0)) = E.i'.actOnFiltration2 (X.f 0) := by
    simpa using! hF _ (digit_basis_vector_ne_zero 0)
  rcases exists_realization_of_primal_and_dual Q Q'' (by
    apply is_opposite_of_map_is_opposite d
    rw [up, down]
    exact (opposite_map_filtration _ _).2 (is_opposite_basis_filtrations X 0)) (by
    refine le_antisymm ((pairing_le_rank_morphism_pairing d _ _).trans_eq ?_) ?_
    · rw [up, down, inner_embedding_eq]
      exact X.basis_vector_dual_pairing_zero
    · rw [cone_pairing_comm]
      refine nonneg_inner_of_step_nonneg Q.mean fun t ↦ ?_
      rw [hPushedLineEq, actOnFiltration2, RankedSubspaceSystem.map_filtration_step]
      refine hpos _ fun v ψ hv hψ h' ↦ orth_pair_F_H_of_stabilizer_fixed _
        (dual_stabilizer_fixes_line_one Q') ?_ hv hψ h' t
      convert (hK' _ σ.dual_isDominated.isDominated_self).2.symm using 1 <;>
        exact congrArg E1.i.actOnFiltration2 (by simp)) with ⟨P, hPairLineF, hPairLineH⟩
  have compat G (hG : σ.IsDominatedProjectiveFamily G) : AreCompatibleRealizations (G.mapAlongEmbedding E.i) P := by
    refine (compatible_of_primal_and_dual_parallel (Q' := Q'') (fun _ ↦ hPairLineF _) ?_ (hK _ (hG.push E1.transferActionTwist)) ?_).symm
    · intro i
      simp [h, hPairLineH, coordinate_covector_is_finite]
    · have lift {x y z} := (@isometric_hom_preserves_convolution _ _ _ _ E2.i.hom (E2.i.subspaceRank Unit) x y z).2
      simpa [PrimalDigitRealization.IsParallelCompatible, IsParallelToDigitBasis, hPushedLineEq, f, h,
        dual_realization_vector_apply, dual_realization_covector_apply _ (coordinate_covector_is_finite 0)] using!
        And.imp lift lift (hK' _ hG.dual_isDominated)
  have X0 := compat σ.X σ.isDominated_self
  refine ⟨T2, E, P, ?e, adjoint_of_table_adjoint ((σ.push E).hasValuationTableEntry_const_smul l) ?e
    (compatible_smul_left X0 l)
    (is_sharp_star_of_line_norm_sq_ge T2.src.one (by
      simpa [thetaSeries, vectorLineSection, hPairLineF] using! hLiftedNormSq))
    ((σ.push E).B.rounded_profile_is_projective_step T2.tgt.one _), compat⟩
  exact ⟨X0, by
      simpa [EquivariantRankMorphism.RelatesRealizations, f, h, hPairLineF, hPairLineH,
        coordinate_covector_is_finite] using! And.intro up.symm (down 0).symm⟩
open Function in
/-- Constructs an extension via sequential direct limit carrying a dense compatible family of scaled projective systems. -/
theorem exists_ext_dense_family :
    Nonempty (ProfileRepresentation σ.X) := by
  rcases @exists_dense_admissible_scales p _ _ σ.B.fin with ⟨l, hd, hl⟩
  let Model := {τ : ProjectiveFiltrationModel K p // τ.B.m = σ.B.m}
  choose T E P hP using fun (τ : Model) n ↦ τ.1.exists_ext_scaled_system (τ.2 ▸ hl n)
  let s : ℕ → Model := Nat.rec ⟨σ, rfl⟩ fun n τ ↦ ⟨τ.1.push (E τ n), by simpa using τ.2⟩
  rcases exists_direct_limit_model_chain (Subtype.val ∘ s) (fun n ↦ E (s n) n)
    (fun _ ↦ over_push_model _ _) with ⟨Ω, L, hL, hActionCompatibility⟩
  let Q n := (P (s n) n).mapAlongEmbedding (L (n + 1)).i
  have all m n : AreCompatibleRealizations (Q m) (Q n) := by
    wlog h : m < n generalizing m n
    · rcases eq_or_gt_of_not_lt h with rfl | h
      exacts [realizations_compatible_self _, (this _ _ h).symm]
    obtain ⟨Y, hY, e⟩ : ∃ Y, (s n).1.IsDominatedProjectiveFamily Y ∧ Y.mapAlongEmbedding (L n).i = Q m :=
      Nat.le_induction (have h := hP (s m) m; ⟨_, ⟨_, _, h.1, by simpa [digit_realization_smul_smul] using (h.2.1.le (T _ _).src.one).2⟩, rfl⟩)
        (fun n _ ⟨Y, hY, e⟩ ↦ ⟨_, hY.push _, (hActionCompatibility n Y).trans e⟩) n h
    rw [← e, ← hActionCompatibility, map_embedding_compatible_iff]
    exact (hP (s n) n).2.2 _ hY
  have pick t (ht : t ∈ Set.range l) : Ω.HasValuationTableEntry (Q (invFun l t)) (const t).roundProfileUp ∧
      HasSharpStarComparison (t • Ω.X) (Q (invFun l t)) := by
    have e := invFun_eq ht
    generalize invFun l t = k at e ⊢
    subst e
    have hk := hP (s k) k
    have r := embedding_relates_mapped_realization (L (k + 1)).i
    rw [(hL _).X, ← map_embedding_smul]
    exact ⟨(hL _).hasValuationTableEntry_of_over hk.1, hk.2.1.preserves_extremality (T _ _).src.one (r _) (r _)⟩
  choose pick1 pick2 using pick
  exact (DenseProjectiveStepFamily.profile_representation Ω.S.src.one ⟨Set.range l, hd, Q ∘ invFun l, pick2,
    fun t ht ↦ (pick1 t ht).compat, fun _ _ _ _ ↦ all _ _,
    fun t ht t' ht' h0 h1 h2 ↦ (adjoint_of_table_adjoint (pick1 t ht) (pick1 t' ht') (all _ _)
      (pick2 t' ht').conv_triple_eq_self (Ω.B.rounded_const_projective_step_of_nearby Ω.S.tgt.one h0 h1 h2)).le Ω.S.src.one⟩).elim ((hL 0).X ▸ hom_preserves_generated_subspace σ.S.src.one (L 0).i σ.X)
end ProjectiveFiltrationModel
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
/-- Proves existence of a decomposition object for any projective system X over an algebraically closed field with M.totalValuation = 1. -/
theorem nonempty_projective_system_decomp [IsAlgClosed K] (hM : M.totalValuation = 1) (X : ProjectiveDigitRealization a) :
    Nonempty (ProfileRepresentation X) :=
  let ⟨O', d, X', modelTransfer, ⟨B⟩⟩ := exists_extension_valuation_table ⟨M, a, hM⟩ X
  ProjectiveFiltrationModel.exists_ext_dense_family ⟨⟨_, O', d⟩, X, X', modelTransfer, B⟩
