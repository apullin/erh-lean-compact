module

public import RankedSubspace.IndependentSublattices
public import Valuation.Local.Saturation
public import Filtration.Partition.EntropyInputs

/-! Extends generator isometries to closed subspaces and introduces abstract shift profiles for realizing complete ranked systems. -/

section
@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta
universe u

namespace SubspaceEMetric
variable {R : Type} [CommRing R] {M : CompleteRelativeRankSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem valuation_distance_triangle (A B C : M.toSubspaceSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.rel_triangle_bound _ _ _) (M.rel_triangle_bound _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem eq_of_valuation_distance_eq_zero {A B : M.toSubspaceSystem.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance relativeRankPseudoEMetric : EMetricSpace (M.toSubspaceSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.rel_eq_zero_of_le le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := valuation_distance_triangle
  eq_of_edist_eq_zero := eq_of_valuation_distance_eq_zero

theorem edist_eq_rel_add_rel (A B : M.toSubspaceSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem rel_le_subspace_edist (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem rel_le_subspace_edist_swap (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_symm_rel_tendsto_zero {α} {l} {A : α → M.toSubspaceSystem.Sub ι} {B} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x ↦ M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem continuous_relative_rank : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι ↦ M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q ↦ ?_
  have h1 := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle_bound _ q.1 _).trans (by gcongr; exact M.rel_triangle_bound _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(rel_le_subspace_edist _ _).trans h1, (rel_le_subspace_edist_swap _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem continuous_of_relative_rank_le {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B ↦ add_le_add (h A B) (h B A)).continuous

theorem edist_eq_relative_rank_sum {μ} [Fintype μ]
    {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub κ → M.toSubspaceSystem.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub κ ↦ f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q ↦ ?_).continuous
  have h1 := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, edist_eq_rel_add_rel]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem continuous_subspace_map (t : Matrix κ ι R) : Continuous (SubspaceSystem.Sub.map (M := M.toSubspaceSystem) t) :=
  continuous_of_relative_rank_le fun A B ↦ M.rel_image_le_of_val_control t A B

theorem continuous_subspace_comap (t : Matrix κ ι R) : Continuous (SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) t) :=
  continuous_of_relative_rank_le fun A B ↦ M.rel_matrix_comap_le t A B

theorem continuous_subspace_inf : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι ↦ p.1 ⊓ p.2 :=
  edist_eq_relative_rank_sum (f := fun A B ↦ A ⊓ B) fun _ _ _ _ ↦ M.rel_inf_inf_le_add _ _ _ _

theorem continuous_subspace_sup : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι ↦ p.1 ⊔ p.2 :=
  edist_eq_relative_rank_sum (f := fun A B ↦ A ⊔ B) fun _ _ _ _ ↦ M.rel_sup_sup_le_add _ _ _ _

theorem continuous_subspace_directSum : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub κ ↦ p.1.degree_direct_sum_of_generated p.2 :=
  edist_eq_relative_rank_sum (f := fun A B ↦ A.degree_direct_sum_of_generated B) fun _ _ _ _ ↦ (M.rel_direct_sum_direct_sum _ _ _ _).le

section Tendsto
variable {α} {l : Filter α} {A A' : α → M.toSubspaceSystem.Sub ι} {S S' : M.toSubspaceSystem.Sub ι}
  {B : α → M.toSubspaceSystem.Sub κ} {T : M.toSubspaceSystem.Sub κ}

theorem tendsto_rel_to_limit_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x ↦ M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_relative_rank.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_subspace_matrix_map (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x ↦ (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_subspace_map t).tendsto S).comp h

theorem tendsto_subspace_matrix_comap (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x ↦ (B x).pullbackTensorValuation t) l (𝓝 (T.pullbackTensorValuation t)) :=
  ((continuous_subspace_comap t).tendsto T).comp h

theorem tendsto_subspace_inf (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x ↦ A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (continuous_subspace_inf.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_subspace_directSum (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x ↦ (A x).degree_direct_sum_of_generated (B x)) l (𝓝 (S.degree_direct_sum_of_generated T)) :=
  by
    have hc := ((continuous_subspace_directSum (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem isClosed_valuation_order : IsClosed {p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p ↦ ⟨M.rel_eq_zero_of_le, M.strict⟩
  simp_rw [h]
  exact isClosed_eq continuous_relative_rank continuous_const

/-- Every Cauchy sequence in the relative-rank extended metric converges to a subspace. -/
private theorem tendsto_of_cauchySeq_subspace {u : ℕ → M.toSubspaceSystem.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.exists_limit_of_valuation_cauchy u fun ε hε ↦ by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn ↦ (rel_le_subspace_edist _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, tendsto_iff_symm_rel_tendsto_zero.2 hE⟩


scoped instance completeSpace_of_lattice_limits : CompleteSpace (M.toSubspaceSystem.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu ↦ tendsto_of_cauchySeq_subspace hu
end SubspaceEMetric

end Shukta
end
open Filter Topology
open scoped ENNReal Shukta.SubspaceEMetric
noncomputable section
namespace Shukta
universe u
open SubspaceSystem SubspaceSystem.Sub

namespace PositiveSubspaceTerm
variable {R : Type} [CommRing R] {A : Type} {M : CompleteRelativeRankSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def chosenEndomorphismGraph (U V : A → M.toSubspaceSystem.Sub Unit) ι [Fintype ι] :=
  closure (Set.range fun e : PositiveSubspaceTerm R A ι ↦ (e.eval U, e.eval V))

def valuationClosure (U : A → M.toSubspaceSystem.Sub Unit) ι [Fintype ι] := {S | (S, S) ∈ chosenEndomorphismGraph U U ι}

/-- Predicate asserting that two generator families induce identical relative ranks on all positive subspace terms. -/
def IsIsometricGeneratorPair (U V : A → M.toSubspaceSystem.Sub Unit) :=
  ∀ (ι : Type) [Fintype ι] (e e' : PositiveSubspaceTerm R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toSubspaceSystem.Sub Unit} {S S' T T' : M.toSubspaceSystem.Sub ι} {B B' : M.toSubspaceSystem.Sub κ}

theorem eval_mem_evalGraphClosure (e : PositiveSubspaceTerm R A ι) : (e.eval U, e.eval V) ∈ chosenEndomorphismGraph U V ι :=
  subset_closure ⟨e, rfl⟩

theorem pow_mem_evalGraphClosure (a : A) : ((U a).pow ι, (V a).pow ι) ∈ chosenEndomorphismGraph U V ι := by
  obtain ⟨e, he⟩ := exists_repeat_pow.{u} (R := R) a ι
  simpa only [he] using eval_mem_evalGraphClosure (U := U) (V := V) e

theorem mem_evalGraphClosure_iff_seq : (S, S') ∈ chosenEndomorphismGraph U V ι ↔ ∃ e : ℕ → PositiveSubspaceTerm R A ι,
    Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n ↦ (e n).eval V) atTop (𝓝 S') := by
  rw [chosenEndomorphismGraph, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose e he using hx
    have hx' := funext fun n ↦ (he n).symm
    subst hx'
    exact ⟨e, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n ↦ ((e n).eval U, (e n).eval V), fun n ↦ ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

theorem evalGraphClosure_directSum (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S.degree_direct_sum_of_generated B, S'.degree_direct_sum_of_generated B') ∈ chosenEndomorphismGraph U V (ι ⊕ κ) := by
  obtain ⟨e, h1, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  obtain ⟨e', hNormalizationStep, h2'⟩ := mem_evalGraphClosure_iff_seq.1 h'
  exact mem_evalGraphClosure_iff_seq.2 ⟨fun n ↦ .degree_direct_sum_of_generated (e n) (e' n), SubspaceEMetric.tendsto_subspace_directSum h1 hNormalizationStep,
      SubspaceEMetric.tendsto_subspace_directSum h2 h2'⟩

theorem evalGraphClosure_map_of_splitSurj {t : Matrix κ ι R} (ht : IsSplitSurjective t) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) :
    (S.map t, S'.map t) ∈ chosenEndomorphismGraph U V κ := by
  obtain ⟨e, h1, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  exact mem_evalGraphClosure_iff_seq.2 ⟨fun n ↦ .map t ht (e n), SubspaceEMetric.tendsto_subspace_matrix_map t h1,
      SubspaceEMetric.tendsto_subspace_matrix_map t h2⟩

open SubspaceEMetric in
theorem evalGraphClosure_inf_comap (t : Matrix κ ι R) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S ⊓ B.pullbackTensorValuation t, S' ⊓ B'.pullbackTensorValuation t) ∈ chosenEndomorphismGraph U V ι := by
  obtain ⟨e, h1, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  obtain ⟨e', hNormalizationStep, h2'⟩ := mem_evalGraphClosure_iff_seq.1 h'
  exact mem_evalGraphClosure_iff_seq.2 ⟨fun n ↦ .infComapTerm t (e n) (e' n),
      tendsto_subspace_inf h1 (tendsto_subspace_matrix_comap t hNormalizationStep),
    tendsto_subspace_inf h2 (tendsto_subspace_matrix_comap t h2')⟩

theorem evalGraphClosure_map_sup (t : Matrix κ ι R) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ chosenEndomorphismGraph U V κ := by
  classical
  simpa only [Sub.matrix_map_direct_sum_fromCols, Sub.subspace_map_one] using
    evalGraphClosure_map_of_splitSurj (isSplitSurjective_fromCols_one t) (evalGraphClosure_directSum h h')

theorem evalGraphClosure_comap_of_right_inv [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (scalarExtensionGaloisAction : t * s = 1)
    (h : (S, S') ∈ chosenEndomorphismGraph U V ι) : (S.pullbackTensorValuation s, S'.pullbackTensorValuation s) ∈ chosenEndomorphismGraph U V κ := by
  have ht := isSplitSurjective_iff_mul_eq_one.2 ⟨s, scalarExtensionGaloisAction⟩
  have hle : ∀ X : M.toSubspaceSystem.Sub ι, X.map t ⊓ X.pullbackTensorValuation s = X.pullbackTensorValuation s := fun X ↦
    inf_eq_right.2 fun y hy ↦ ⟨_, hy, by rw [generated_action_apply_apply_eq_mul, scalarExtensionGaloisAction, generated_subspace_action_one_apply]⟩
  simpa only [hle] using evalGraphClosure_inf_comap s (evalGraphClosure_map_of_splitSurj ht h) h

theorem evalGraphClosure_sup (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ chosenEndomorphismGraph U V ι := by
  classical
  simpa only [Sub.subspace_map_one] using evalGraphClosure_map_sup (1 : Matrix ι ι R) h h'

theorem evalGraphClosure_inf (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ chosenEndomorphismGraph U V ι := by
  classical
  simpa only [Sub.subspace_pullback_one] using evalGraphClosure_inf_comap (1 : Matrix ι ι R) h h'

theorem le_of_mem_evalGraphClosure_le (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) : S ≤ S' :=
  closure_minimal (Set.range_subset_iff.2 fun e ↦ positiveTerm_eval_mono hUV e) SubspaceEMetric.isClosed_valuation_order h

theorem mem_evalClosure_iff_seq : S ∈ valuationClosure U ι ↔ ∃ e : ℕ → PositiveSubspaceTerm R A ι, Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ chosenEndomorphismGraph U U ι ↔ _
  exact mem_evalGraphClosure_iff_seq.trans (exists_congr fun _ ↦ and_self_iff)

theorem isClosed_evalClosure : IsClosed (valuationClosure U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem snd_mem_evalClosure_of_comp {f : A → A} (h : (S, S') ∈ chosenEndomorphismGraph V (U ∘ f) ι) : S' ∈ valuationClosure U ι := by
  obtain ⟨e, -, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  exact mem_evalClosure_iff_seq.2 ⟨fun n ↦ (e n).reindexTermLabels f, by simpa only [positiveTerm_reindex_eval] using h2⟩

theorem exists_term_edist_lt_of_closure (h : S ∈ valuationClosure U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : PositiveSubspaceTerm R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := mem_evalClosure_iff_seq.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rw [edist_comm]; exact hn⟩

namespace IsIsometricGeneratorPair

theorem isometric_pair_rel_eq (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h1, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  obtain ⟨e', hNormalizationStep, h2'⟩ := mem_evalGraphClosure_iff_seq.1 h'
  refine tendsto_nhds_unique (SubspaceEMetric.tendsto_rel_to_limit_rel h2 h2') ?_
  simpa only [hI ι] using SubspaceEMetric.tendsto_rel_to_limit_rel h1 hNormalizationStep

theorem isometric_pair_edist_eq (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    edist S' T' = edist S T := by
  rw [SubspaceEMetric.edist_eq_rel_add_rel, SubspaceEMetric.edist_eq_rel_add_rel, hI.isometric_pair_rel_eq h h', hI.isometric_pair_rel_eq h' h]

theorem app_le_app_iff_of_order_reflecting (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) : S' ≤ T' ↔ S ≤ T := by
  have key : ∀ X Y : M.toSubspaceSystem.Sub ι, X ≤ Y ↔ M.rel X Y = 0 := fun _ _ ↦ ⟨M.rel_eq_zero_of_le, M.strict⟩
  rw [key, key, hI.isometric_pair_rel_eq h h']

theorem eq_of_same_limit_data (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (S, T') ∈ chosenEndomorphismGraph U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.isometric_pair_edist_eq h h', edist_self])

/-- An isometric generator pair extends to a total functional relation on the closure of generated subspaces. -/
theorem exists_image_of_isometric_pair (hI : IsIsometricGeneratorPair U V) (h : S ∈ valuationClosure U ι) : ∃ S', (S, S') ∈ chosenEndomorphismGraph U V ι := by
  obtain ⟨e, he⟩ := mem_evalClosure_iff_seq.1 h
  have hc : CauchySeq fun n ↦ (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [hI.isometric_pair_edist_eq (eval_mem_evalGraphClosure (e m)) (eval_mem_evalGraphClosure (e n))]
    exact hN m hm n hn
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', mem_evalGraphClosure_iff_seq.2 ⟨e, he, hS'⟩⟩

theorem evalGraphClosure_comp_reindex (hI : IsIsometricGeneratorPair U V) {f} {S''} (h : (S, S') ∈ chosenEndomorphismGraph U (U ∘ f) ι)
    (h' : (S', S'') ∈ chosenEndomorphismGraph U V ι) : (S, S'') ∈ chosenEndomorphismGraph U (V ∘ f) ι := by
  obtain ⟨e, h1, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  refine mem_evalGraphClosure_iff_seq.2 ⟨e, h1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at h2 ⊢
  have key := fun n ↦ by
    simpa only [positiveTerm_reindex_eval] using hI.isometric_pair_edist_eq (eval_mem_evalGraphClosure ((e n).reindexTermLabels f)) h'
  simpa only [key] using h2
end IsIsometricGeneratorPair
end PositiveSubspaceTerm

end Shukta
namespace Shukta.ClosedSystemExtension
open ClosedSubspaceSystem PositiveSubspaceTerm

variable {T : ClosedSubspaceSystem} {A ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem base_mem_closed_unit : T.o ∈ T.C Unit := by
  simpa only [subspace_pow_unit_eq] using (base_pow_mem_closed : T.o.pow Unit ∈ T.C Unit)

private theorem positiveTerm_eval_mem_closed (hU : ∀ a, U a ∈ T.L Unit) (e : PositiveSubspaceTerm ℤ A ι) : e.eval U ∈ T.C ι :=
  T.lattice_le_closed ι (T.toShiftedLatticeSystem.positiveTerm_eval_mem_lattice hU e)

theorem truncateAtLevel_mem_lattice_closed φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ S ∈ T.L ι := T.truncateAtLevel_mem_lattice φ S hS

theorem truncateAtLevel_idem_of_le {φ φ'} (h : φ ≤ φ') (S : T.Sub ι) : T.truncateAtLevel φ (T.truncateAtLevel φ' S) = T.truncateAtLevel φ S := by
  unfold truncateAtLevel; rw [sup_assoc, sup_eq_right.2 (shift_anti_closed h base_pow_mem_closed)]

theorem truncateAtLevel_sup_eq φ (S X : T.Sub ι) : T.truncateAtLevel φ (S ⊔ X) = T.truncateAtLevel φ S ⊔ T.truncateAtLevel φ X := by
  unfold truncateAtLevel; exact sup_sup_distrib_right _ _ _

theorem truncateAtLevel_map_eq φ t (S : T.Sub ι) :
    T.truncateAtLevel φ (S.map t) = (T.truncateAtLevel φ S).map t ⊔ T.approx_tensor_pow φ (T.o.pow κ) := by
  have hle : (T.approx_tensor_pow φ (T.o.pow ι)).map t ≤ T.approx_tensor_pow φ (T.o.pow κ) := by
    rw [shift_pow_closed φ base_mem_closed_unit, shift_pow_closed φ base_mem_closed_unit]; exact SubspaceSystem.Sub.matrix_map_pow_le t _
  unfold truncateAtLevel; rw [SubspaceSystem.Sub.subspace_map_sup, sup_assoc, sup_eq_right.2 hle]

theorem truncateAtLevel_directSum_eq φ (S : T.Sub ι) (B : T.Sub κ) : T.truncateAtLevel φ (S.degree_direct_sum_of_generated B) =
    (T.truncateAtLevel φ S).degree_direct_sum_of_generated (T.truncateAtLevel φ B) := by
  unfold truncateAtLevel; rw [SubspaceSystem.Sub.generated_direct_sum_sup, SubspaceSystem.Sub.subspace_pow_sum, shift_directSum_closed φ base_pow_mem_closed base_pow_mem_closed]

theorem truncateAtLevel_shift_eq φ t (hS : S ∈ T.C ι) : T.truncateAtLevel φ (T.approx_tensor_pow t S) = T.approx_tensor_pow t (T.truncateAtLevel (φ - t) S) :=
    T.shift_sup_base_eq t φ S hS

theorem limit_positiveTerm_mem_lattice (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → PositiveSubspaceTerm ℤ A ι}
    (h : Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n ↦ T.toShiftedLatticeSystem.positiveTerm_eval_mem_lattice hU (e n)) (SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.1 h)

theorem mem_evalClosure_of_mem_lattice (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U) (hS : S ∈ T.L ι) : S ∈ valuationClosure (M := T.toCompleteRelativeRankSystem) U ι := by
  have h :=
    fun n ↦ gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine mem_evalClosure_iff_seq.2 ⟨e, SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ ↦ zero_le) fun n ↦ ?_
  rw [add_comm]; exact (he n).le

theorem positiveTerm_eval_shift_comm (hU : ∀ a, U a ∈ T.L Unit) t (e : PositiveSubspaceTerm ℤ A ι) :
    (e.eval fun a ↦ T.approx_tensor_pow t (U a)) = T.approx_tensor_pow t (e.eval U) := by
  induction e with
  | gen a => rfl
  | degree_direct_sum_of_generated e e' ih ih' =>
    simp only [eval]; rw [ih, ih', shift_directSum_closed t (positiveTerm_eval_mem_closed hU e) (positiveTerm_eval_mem_closed hU e')]
  | map g _ e ih => simp only [eval]; rw [ih, shift_map_closed t g (positiveTerm_eval_mem_closed hU e)]
  | infComapTerm g e e' ih ih' =>
    simp only [eval]; rw [ih, ih', shift_inf_comap_closed t g (positiveTerm_eval_mem_closed hU e) (positiveTerm_eval_mem_closed hU e')]

theorem tendsto_positiveTerm_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → PositiveSubspaceTerm ℤ A ι}
    (h : Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n ↦ (e n).eval fun a ↦ T.approx_tensor_pow t (U a)) atTop (𝓝 (T.approx_tensor_pow t S)) := by
  have hS := T.lattice_le_closed ι (limit_positiveTerm_mem_lattice hU h)
  refine (?_ : Tendsto (fun n ↦ T.approx_tensor_pow t ((e n).eval U)) atTop _).congr
      fun n ↦ (positiveTerm_eval_shift_comm hU t (e n)).symm
  rw [SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero] at h ⊢
  refine h.congr fun n ↦ ?_
  rw [rel_shift_closed_eq t (positiveTerm_eval_mem_closed hU _) hS, rel_shift_closed_eq t hS (positiveTerm_eval_mem_closed hU _)]

variable (U V) in
/-- Package of generating, lattice-membership, isometric-pair, base-fixing, and shift-compatibility hypotheses on two generator families. -/
structure IsGeneratorIsometryData : Prop where
  gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U
  mem : ∀ a, V a ∈ T.L Unit
  isom : IsIsometricGeneratorPair (M := T.toCompleteRelativeRankSystem) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.approx_tensor_pow t (U a) ∧ V a' = T.approx_tensor_pow t (V a)

namespace IsGeneratorIsometryData
variable (c : IsGeneratorIsometryData U V)
include c

theorem exists_image_of_isometric_pair (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_image_of_isometric_pair (mem_evalClosure_of_mem_lattice c.gen hS)
  obtain ⟨e, -, he⟩ := mem_evalGraphClosure_iff_seq.1 h
  exact ⟨S', limit_positiveTerm_mem_lattice c.mem he, h⟩

theorem base_pow_mem_evalGraphClosure : (T.o.pow ι, T.o.pow ι) ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι := by
  obtain ⟨a, hU, hV⟩ := c.base
  have h := pow_mem_evalGraphClosure (M := T.toCompleteRelativeRankSystem) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem evalGraphClosure_shift (t : ℝ) (h : (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι) :
    (T.approx_tensor_pow t S, T.approx_tensor_pow t S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι := by
  obtain ⟨e, hU, hV⟩ := mem_evalGraphClosure_iff_seq.1 h
  choose f hfU hShiftV using fun a ↦ c.shift t a
  have hCompShiftU : U ∘ f = fun a ↦ T.approx_tensor_pow t (U a) := funext hfU
  have hCompShiftV : V ∘ f = fun a ↦ T.approx_tensor_pow t (V a) := funext hShiftV
  refine mem_evalGraphClosure_iff_seq.2 ⟨fun n ↦ (e n).reindexTermLabels f, ?_, ?_⟩
  · simp only [positiveTerm_reindex_eval, hCompShiftU]; exact tendsto_positiveTerm_shift c.gen.1 t hU
  · simp only [positiveTerm_reindex_eval, hCompShiftV]; exact tendsto_positiveTerm_shift c.mem t hV

theorem evalGraphClosure_truncateAtLevel (φ : ℝ) (h : (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι) :
    (T.truncateAtLevel φ S, T.truncateAtLevel φ S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι :=
        evalGraphClosure_sup h (c.evalGraphClosure_shift φ c.base_pow_mem_evalGraphClosure)
end IsGeneratorIsometryData

variable (U V) in
/-- Relation pairing two closed subspaces whose truncations at every real level lie in the generator graph closure. -/
structure ClosedCorrespondence (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  truncateAtLevel : ∀ φ, (T.truncateAtLevel φ S, T.truncateAtLevel φ S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι

namespace ClosedCorrespondence

theorem reductionChain_refl (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U) (hS : S ∈ T.C ι) : ClosedCorrespondence U U S S :=
    ⟨hS, hS, fun φ ↦ mem_evalClosure_of_mem_lattice gen (truncateAtLevel_mem_lattice_closed φ hS)⟩

theorem join_closed (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : ClosedCorrespondence U V (S ⊔ X) (S' ⊔ X') :=
    ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ ↦ by
  rw [truncateAtLevel_sup_eq, truncateAtLevel_sup_eq]; exact evalGraphClosure_sup (h.truncateAtLevel φ) (h'.truncateAtLevel φ)⟩

theorem degree_direct_sum_of_generated (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V B B') : ClosedCorrespondence U V (S.degree_direct_sum_of_generated B) (S'.degree_direct_sum_of_generated B') :=
    ⟨T.directSum_mem_closed _ h.left _ h'.left, T.directSum_mem_closed _ h.right _ h'.right, fun φ ↦ by
  rw [truncateAtLevel_directSum_eq, truncateAtLevel_directSum_eq]; exact evalGraphClosure_directSum (h.truncateAtLevel φ) (h'.truncateAtLevel φ)⟩
end ClosedCorrespondence

namespace IsGeneratorIsometryData
variable (c : IsGeneratorIsometryData U V)
include c

theorem correspondence_of_evalGraphClosure (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι) :
    ClosedCorrespondence U V S S' := ⟨hS, hS', fun φ ↦ c.evalGraphClosure_truncateAtLevel φ h⟩

theorem correspondence_generators (a : A) : ClosedCorrespondence U V (U a) (V a) :=
    c.correspondence_of_evalGraphClosure (T.lattice_le_closed Unit (c.gen.1 a)) (T.lattice_le_closed Unit (c.mem a))
    (eval_mem_evalGraphClosure (M := T.toCompleteRelativeRankSystem) (PositiveSubspaceTerm.gen a : PositiveSubspaceTerm ℤ A Unit))

theorem correspondence_base_pow : ClosedCorrespondence U V (T.o.pow ι) (T.o.pow ι) :=
    c.correspondence_of_evalGraphClosure base_pow_mem_closed base_pow_mem_closed c.base_pow_mem_evalGraphClosure

/-- Every closed subspace admits a unique image under the closed correspondence of a generator isometry. -/
theorem exists_correspondence_of_closed (hS : S ∈ T.C ι) : ∃ S', ClosedCorrespondence U V S S' := by
  choose W hTruncImgMemLattice hTruncImgGraph using fun n : ℕ ↦ c.exists_image_of_isometric_pair (truncateAtLevel_mem_lattice_closed n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.approx_tensor_pow n (T.o.pow ι) := fun n ↦ by
    have h := c.evalGraphClosure_truncateAtLevel (n : ℝ) (hTruncImgGraph (n + 1))
    rw [truncateAtLevel_idem_of_le (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.eq_of_same_limit_data (hTruncImgGraph n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W hTruncImgMemLattice step
  refine ⟨S', hS, hS', fun φ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.evalGraphClosure_truncateAtLevel φ (hTruncImgGraph n)
  rwa [← hlim n, show S' ⊔ T.approx_tensor_pow n (T.o.pow ι) = T.truncateAtLevel n S' from rfl, truncateAtLevel_idem_of_le hn, truncateAtLevel_idem_of_le hn] at h

theorem isometric_pair_rel_eq (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.rel_eq_iSup_truncate S h.left X h'.left, T.rel_eq_iSup_truncate S' h.right X' h'.right]
  refine iSup_congr fun n ↦ ?_
  have e := c.isom.isometric_pair_rel_eq (evalGraphClosure_sup (h.truncateAtLevel n) (h'.truncateAtLevel n)) (h'.truncateAtLevel n)
  rw [← truncateAtLevel_sup_eq, ← truncateAtLevel_sup_eq] at e
  exact e

theorem app_le_app_iff_of_order_reflecting (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.isometric_pair_rel_eq h h'
  exact ⟨fun hle ↦ T.strict (by rw [← e]; exact T.rel_eq_zero_of_le hle),
    fun hle ↦ T.strict (by rw [e]; exact T.rel_eq_zero_of_le hle)⟩

theorem eq_of_same_limit_data (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V S X') : S' = X' :=
    le_antisymm ((c.app_le_app_iff_of_order_reflecting h h').2 le_rfl) ((c.app_le_app_iff_of_order_reflecting h' h).2 le_rfl)

theorem correspondence_map (t : Matrix κ ι ℤ) (h : ClosedCorrespondence U V S S') : ClosedCorrespondence U V (S.map t) (S'.map t) :=
    ⟨T.map_mem_closed t S h.left, T.map_mem_closed t S' h.right, fun φ ↦ by
  rw [truncateAtLevel_map_eq, truncateAtLevel_map_eq]; exact evalGraphClosure_map_sup t (h.truncateAtLevel φ) (c.evalGraphClosure_shift φ c.base_pow_mem_evalGraphClosure)⟩

theorem correspondence_shift t (h : ClosedCorrespondence U V S S') : ClosedCorrespondence U V (T.approx_tensor_pow t S) (T.approx_tensor_pow t S') :=
    ⟨T.shift_mem_closed t S h.left, T.shift_mem_closed t S' h.right, fun φ ↦ by
  rw [truncateAtLevel_shift_eq φ t h.left, truncateAtLevel_shift_eq φ t h.right]; exact c.evalGraphClosure_shift t (h.truncateAtLevel (φ - t))⟩

theorem correspondence_comp_reindex {f} {S''} (h : ClosedCorrespondence U (U ∘ f) S S') (h' : ClosedCorrespondence U V S' S'') :
    ClosedCorrespondence U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ ↦ c.isom.evalGraphClosure_comp_reindex (h.truncateAtLevel φ) (h'.truncateAtLevel φ)⟩

open SubspaceSystem in
/-- A surjective generator isometry preserves meet-preimages under the closed correspondence. -/
theorem correspondence_inf_comap_of_surj (exists_output_row_eq_input : ∀ Y' ∈ T.C ι, ∃ Y, ClosedCorrespondence U V Y Y') (t : Matrix κ ι ℤ)
    (h : ClosedCorrespondence U V S S')
    (h' : ClosedCorrespondence U V B B') : ClosedCorrespondence U V (S ⊓ B.pullbackTensorValuation t) (S' ⊓ B'.pullbackTensorValuation t) := by
  obtain ⟨Y', hY⟩ := c.exists_correspondence_of_closed (T.inf_comap_mem_closed t S h.left B h'.left)
  obtain ⟨Z, integerNodeProjectiveConv⟩ := exists_output_row_eq_input _ (T.inf_comap_mem_closed t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.pullbackTensorValuation t by rwa [← e]
  refine le_antisymm (le_inf ((c.app_le_app_iff_of_order_reflecting hY h).2 inf_le_left) (Sub.subspace_map_le_iff_le_pullback.1
    ((c.app_le_app_iff_of_order_reflecting (c.correspondence_map t hY) h').2 (Sub.subspace_map_le_iff_le_pullback.2 inf_le_right)))) ?_
  refine (c.app_le_app_iff_of_order_reflecting integerNodeProjectiveConv hY).2 (le_inf ((c.app_le_app_iff_of_order_reflecting integerNodeProjectiveConv h).1 inf_le_left) (Sub.subspace_map_le_iff_le_pullback.1 ?_))
  exact (c.app_le_app_iff_of_order_reflecting (c.correspondence_map t integerNodeProjectiveConv) h').1 (Sub.subspace_map_le_iff_le_pullback.2 inf_le_right)

open Classical in
def mapGenerated (S : T.Sub ι) := if h : S ∈ T.C ι then (c.exists_correspondence_of_closed h).choose else S

theorem correspondence_extendMap (hS : S ∈ T.C ι) : ClosedCorrespondence U V S (c.mapGenerated S) := by
  unfold mapGenerated; simp only [hS, ↓reduceDIte]; exact (c.exists_correspondence_of_closed hS).choose_spec

theorem extendMap_eq_of_correspondence (h : ClosedCorrespondence U V S S') : c.mapGenerated S = S' := c.eq_of_same_limit_data (c.correspondence_extendMap h.left) h
end IsGeneratorIsometryData

end Shukta.ClosedSystemExtension
end
open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem boxDefect_unit_scalar_eq_map q (U : M.Sub Unit) : U.localFiltrationBoxDefect (fun _ : Unit ↦ q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem boxDefect_unit_one_eq_self (U : M.Sub Unit) : U.localFiltrationBoxDefect (fun _ : Unit ↦ 1) = U := by rw [boxDefect_unit_scalar_eq_map, one_smul, subspace_map_one]
theorem matrixSup_bool_eq_sup (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    matrixSupSubspace v U = (U false).localFiltrationBoxDefect (fun j ↦ v j false) ⊔ (U true).localFiltrationBoxDefect fun j ↦ v j true := by
  simp only [matrixSupSubspace, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem matrixSup_unit_one_eq (U : M.Sub Unit) : matrixSupSubspace (1 : Matrix Unit Unit R) (fun _ ↦ U) = U := by
  simpa [matrixSupSubspace] using boxDefect_unit_one_eq_self U
theorem matrixSup_fromCols_elim v (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) U' :
    matrixSupSubspace (fromCols v v') (Sum.elim U U') = matrixSupSubspace v U ⊔ matrixSupSubspace v' U' := by
  rw [matrixSupSubspace, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem matrixSup_one_const_eq_pow [DecidableEq ρ] (U : M.Sub Unit) : matrixSupSubspace (1 : Matrix ρ ρ R) (fun _ ↦ U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) fun x hx ↦ ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_subspace_vector_image.1 hx
    refine mem_subspace_coordinate_power.2 fun j ↦ ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j ↦ (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ ↦
      Finset.le_sup (f := fun i ↦ localFiltrationBoxDefect (fun j ↦ (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (mem_subspace_vector_image.2 ⟨x i, mem_subspace_coordinate_power.1 hx i, rfl⟩)
end SubspaceSystem.Sub

open PositiveSubspaceTerm in
/-- Substituting unit positive terms for generators of a positive term yields another positive term. -/
theorem PositiveSubspaceTerm.exists_positiveTerm_subst {R : Type} [CommRing R] {A B : Type} {M : SubspaceSystem.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : PositiveSubspaceTerm R B Unit, e.eval V = U a) {ι} [Fintype ι] (e : PositiveSubspaceTerm R A ι) :
    ∃ e' : PositiveSubspaceTerm R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | degree_direct_sum_of_generated _ _ ih₁ ih₂ =>
    exact ⟨.degree_direct_sum_of_generated ih₁.choose ih₂.choose, by simp only [eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [eval, ih.choose_spec]⟩
  | infComapTerm t _ _ ih₁ ih₂ =>
    exact ⟨.infComapTerm t ih₁.choose ih₂.choose,
      by simp only [eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem PositiveSubspaceTerm.exists_positiveTerm_sup_unit {R} [CommRing R] {A} {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) a b :
    ∃ e : PositiveSubspaceTerm R A Unit, e.eval U = U a ⊔ U b := by
  have exists_output_row_eq_input : IsSplitSurjective (fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ ↦ by simp [fromCols_mul_fromRows]⟩
  refine ⟨.map _ exists_output_row_eq_input
     (PositiveSubspaceTerm.degree_direct_sum_of_generated (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [PositiveSubspaceTerm.eval, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, SubspaceSystem.Sub.subspace_map_one]

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_ne_top_lattice_closed (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) ⟨S, hS⟩ ⟨S', hS'⟩
theorem rel_toReal_eq_lattice_rel (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toShiftedLatticeSystem.integerMatrixDegreeDefect (S ⊔ S') - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' := by
  rw [ShiftedLatticeSystem.defect_sub_eq_rel_sub_rel (N := T.toShiftedLatticeSystem) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.toRelativeRankSubspaceSystem.rel_sup_right_eq, T.rel_eq_zero_of_le le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem eq_of_le_of_defect_le_closed (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.toShiftedLatticeSystem.defect_strictMono ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem truncateAtLevel_mem_lattice_closed φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ S ∈ T.L ι := T.truncateAtLevel_mem_lattice φ S hS
theorem le_truncateAtLevel φ (S : T.Sub ι) : S ≤ T.truncateAtLevel φ S := le_sup_left
theorem truncateAtLevel_anti_level {φ φ'} (h : φ ≤ φ') (S : T.Sub ι) : T.truncateAtLevel φ' S ≤ T.truncateAtLevel φ S :=
  sup_le_sup_left (shift_anti_closed h base_pow_mem_closed) S
open ENNReal in
/-- A closed subspace whose truncations have uniformly bounded-below degree defects belongs to the distinguished sublattice. -/
theorem mem_lattice_of_truncate_defect_bdd (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.truncateAtLevel φ S)) : S ∈ T.L ι := by
  have ho := T.base_pow_mem_lattice ι
  rw [mem_lattice_iff_rel_base_ne_top hS, T.rel_eq_iSup_truncate _ base_pow_mem_closed _ hS]
  refine ne_top_of_le_ne_top (ofReal_ne_top (r := T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.o.pow ι ⊔ T.truncateAtLevel 0 S) - c))
    (iSup_le fun n ↦ ?_)
  rw [sup_assoc, T.toRelativeRankSubspaceSystem.rel_sup_right_eq]
  change T.rel _ (T.truncateAtLevel n S) ≤ _
  rw [← ofReal_toReal (rel_ne_top_lattice_closed ho (truncateAtLevel_mem_lattice_closed n hS)), rel_toReal_eq_lattice_rel ho (truncateAtLevel_mem_lattice_closed n hS)]
  refine ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.toShiftedLatticeSystem.defect_strictMono ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (truncateAtLevel_mem_lattice_closed n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (truncateAtLevel_mem_lattice_closed 0 hS)⟩) (sup_le_sup_left (truncateAtLevel_anti_level (Nat.cast_nonneg n) S) _)
end ClosedSubspaceSystem

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace ClosedSubspaceSystem

structure SubspaceSystemAction (T : ClosedSubspaceSystem) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap_mem_closed : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.pullbackTensorValuation t) = app g S ⊓ (app g B).pullbackTensorValuation t
  degree_direct_sum_of_generated : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.degree_direct_sum_of_generated B) = (app g S).degree_direct_sum_of_generated (app g B)
  approx_tensor_pow : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.approx_tensor_pow t S) = T.approx_tensor_pow t (app g S)

namespace SubspaceSystemAction
variable {T : ClosedSubspaceSystem} {Γ : Type} [Group Γ] (a : T.SubspaceSystemAction Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem action_inv_app_app g (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem action_app_inv_app g (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem app_le_app_iff_of_order_reflecting g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.rel_eq_zero_of_le h
  · rw [a.rel g S hS S' hS']; exact T.rel_eq_zero_of_le h
private theorem le_action_iff_inv_le g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.app_le_app_iff_of_order_reflecting g (a.mem _ _ hS) hS', a.action_app_inv_app g hS]
theorem meet_closed g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have shift_scale_tendsto_atTop := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.app_le_app_iff_of_order_reflecting g hI hS).2 inf_le_left) ((a.app_le_app_iff_of_order_reflecting g hI hS').2 inf_le_right)) ?_
  rw [a.le_action_iff_inv_le g shift_scale_tendsto_atTop hI]
  exact le_inf ((a.le_action_iff_inv_le g shift_scale_tendsto_atTop hS).1 inf_le_left) ((a.le_action_iff_inv_le g shift_scale_tendsto_atTop hS').1 inf_le_right)
theorem bottomStep (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.app_le_app_iff_of_order_reflecting g h (a.mem _ _ h)).2 bot_le).trans_eq (a.action_app_inv_app g h))
theorem rel_base_pow_action_eq g (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ base_pow_mem_closed S hS, a.o]
theorem rel_action_base_pow_eq g (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ base_pow_mem_closed, a.o]
theorem action_mem_lattice g (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.lattice_le_closed ι hS
  rw [mem_lattice_iff_rel_base_ne_top (a.mem g S hC), a.rel_base_pow_action_eq g hC]
  exact (mem_lattice_iff_rel_base_ne_top hC).1 hS
theorem integerMatrixDegreeDefect g (hS : S ∈ T.L ι) : T.toShiftedLatticeSystem.integerMatrixDegreeDefect (a.app g S) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S := by
  rw [ShiftedLatticeSystem.integerMatrixDegreeDefect, ShiftedLatticeSystem.integerMatrixDegreeDefect, a.rel_base_pow_action_eq g (T.lattice_le_closed ι hS), a.rel_action_base_pow_eq g (T.lattice_le_closed ι hS)]
theorem action_fixes_shift_base_pow g t : a.app g (T.approx_tensor_pow t (T.o.pow ι)) = T.approx_tensor_pow t (T.o.pow ι) := by
  rw [a.approx_tensor_pow g t _ base_pow_mem_closed, a.o]
theorem action_preserves_saturated_and_rank g (h : T.IsSaturatedSubspace S) : T.IsSaturatedSubspace (a.app g S) ∧ T.endomorphismRank (a.app g S) = T.endomorphismRank S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.approx_tensor_pow t (T.o.pow ι) ∈ T.C ι := fun t ↦ T.shift_mem_closed t _ base_pow_mem_closed
  refine ⟨⟨a.mem g S hS, ((a.app_le_app_iff_of_order_reflecting g hS base_pow_mem_closed).2 ho).trans (a.o g ι).le, fun t ht ↦ ?_⟩, ?_⟩
  · rw [← a.action_fixes_shift_base_pow g t, ← a.meet_closed g hS (hp t), hw t ht, a.approx_tensor_pow g t S hS]
  · rw [endomorphismRank, endomorphismRank, ← a.rel g S hS _ (hp 1), a.action_fixes_shift_base_pow]
private theorem saturate_action_le_action_saturate g (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.saturateSubspace (a.app g S) ≤ a.app g (T.saturateSubspace S) := by
  obtain ⟨hp, hle, -⟩ := saturateSubspace_spec hS ho
  exact saturateSubspace_le_of_saturated (a.mem g S hS) (a.action_preserves_saturated_and_rank g hp).1 ((a.app_le_app_iff_of_order_reflecting g hS hp.1).2 hle)
theorem saturateSubspace g (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.saturateSubspace S) = T.saturateSubspace (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' := ((a.app_le_app_iff_of_order_reflecting g hS base_pow_mem_closed).2 ho).trans (a.o g ι).le
  have hp := (saturateSubspace_spec hS' ho').1.1
  have key := a.saturate_action_le_action_saturate g⁻¹ hS' ho'
  rw [a.action_inv_app_app g hS] at key
  refine le_antisymm ?_ (a.saturate_action_le_action_saturate g hS ho)
  rw [← a.action_app_inv_app g hp, a.app_le_app_iff_of_order_reflecting g (saturateSubspace_spec hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem action_preserves_isClosedInf g {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.IsClosedInf s S) :
    T.IsClosedInf (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, hGreatestLowerBound⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.app_le_app_iff_of_order_reflecting g hS (hs A hA)).2 (low A hA)
  · rw [a.le_action_iff_inv_le g hB hS]
    exact hGreatestLowerBound _ (a.mem _ _ hB) fun A hA ↦ (a.le_action_iff_inv_le g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

/-- Restriction of a closed-system group action to the unit distinguished sublattice. -/
def actUnitLattice (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.action_mem_lattice g A.2⟩
theorem actUnitLattice_inf g (A B : T.L Unit) : a.actUnitLattice g (A ⊓ B) = a.actUnitLattice g A ⊓ a.actUnitLattice g B :=
  Subtype.ext (a.meet_closed g (T.lattice_le_closed _ A.2) (T.lattice_le_closed _ B.2))
theorem actUnitLattice_val_eq g (A : T.L Unit) : val (a.actUnitLattice g A) = val A := a.integerMatrixDegreeDefect g A.2
private theorem lattice_shift_eq_neg_shift s (A : T.L Unit) : (ShiftedValuedLattice.shift s A).1 = T.approx_tensor_pow (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.shift_eq_lattice_shift_neg, neg_neg]
open ShiftedValuedLattice in
theorem actUnitLattice_shift_eq g (s : ℝ) (A : T.L Unit) : a.actUnitLattice g (shift s A) = shift s (a.actUnitLattice g A) := by
  apply Subtype.ext
  show a.app g (shift s A).1 = (shift s (a.actUnitLattice g A)).1
  rw [lattice_shift_eq_neg_shift, lattice_shift_eq_neg_shift]
  exact a.approx_tensor_pow g _ _ (T.lattice_le_closed _ A.2)
theorem actUnitLattice_base_eq (g : Γ) : a.actUnitLattice g ShiftedValuedLattice.base = ShiftedValuedLattice.base := Subtype.ext (a.o g Unit)
private theorem lattice_rel_action_eq g (A B : T.L Unit) : ContinuousValuedLattice.rel (a.actUnitLattice g A) (a.actUnitLattice g B) = ContinuousValuedLattice.rel A B := by
  rw [ContinuousValuedLattice.rel, ContinuousValuedLattice.rel, ← a.actUnitLattice_inf, a.actUnitLattice_val_eq, a.actUnitLattice_val_eq]
theorem actUnitLattice_le_shift (g : Γ) (n : T.X) s (hs : 0 ≤ s) :
    a.actUnitLattice g n.pt ≤ ShiftedValuedLattice.shift s (a.actUnitLattice g n.pt) := by
  rw [← a.actUnitLattice_shift_eq]
  exact (a.app_le_app_iff_of_order_reflecting g (T.lattice_le_closed _ n.pt.2) (T.lattice_le_closed _ (ShiftedValuedLattice.shift s n.pt).2)).2 (n.chain s hs)
theorem action_integrable_pt_to_base g (n : T.X) : IntegrableOn
    (fun r ↦ ContinuousValuedLattice.rel (a.actUnitLattice g n.pt) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) := by
  refine n.integrable_point_from_shifted_base.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← a.lattice_rel_action_eq g n.pt, a.actUnitLattice_shift_eq, a.actUnitLattice_base_eq]
theorem action_integrable_base_to_pt g (n : T.X) : IntegrableOn
    (fun r ↦ ContinuousValuedLattice.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r (a.actUnitLattice g n.pt))) (Set.Ioi 0) := by
  refine n.integrable_shifted_point_from_base.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← a.lattice_rel_action_eq g ShiftedValuedLattice.base, a.actUnitLattice_base_eq, a.actUnitLattice_shift_eq]
/-- Action of a group element on the CAT(0) filtration space associated to a closed subspace system. -/
def actSpacePt (g : Γ) (n : T.X) : T.X := ⟨a.actUnitLattice g n.pt, a.actUnitLattice_le_shift g n, a.action_integrable_pt_to_base g n, a.action_integrable_base_to_pt g n⟩
theorem actSpacePt_one (n : T.X) : a.actSpacePt 1 n = n := ShiftedLatticeFiltration.ext (Subtype.ext (a.one _ (T.lattice_le_closed _ n.pt.2)))
theorem actSpacePt_mul g h (n : T.X) : a.actSpacePt (g * h) n = a.actSpacePt g (a.actSpacePt h n) := ShiftedLatticeFiltration.ext (Subtype.ext (a.mul g h _ (T.lattice_le_closed _ n.pt.2)))
/-- The induced group action on the CAT(0) space of a closed subspace system is by isometries. -/
theorem actSpacePt_isometry (g : Γ) : Isometry (a.actSpacePt g) := Isometry.of_dist_eq fun n n' ↦ by
  simp only [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift, actSpacePt, ← a.actUnitLattice_shift_eq, a.lattice_rel_action_eq]
theorem actSpacePt_origin_eq (g : Γ) : a.actSpacePt g ShiftedLatticeFiltration.o = ShiftedLatticeFiltration.o := ShiftedLatticeFiltration.ext (a.actUnitLattice_base_eq g)
def quotientAction : MulAction Γ T.X where
  smul := a.actSpacePt
  one_smul := a.actSpacePt_one
  mul_smul := a.actSpacePt_mul
end SubspaceSystemAction

open ClosedSystemExtension in
theorem exists_equivariant_group_action (T : ClosedSubspaceSystem) {A : Type} (U : A → T.Sub Unit) (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U)
    {Γ} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (integerMatrixDegreeDefect : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), IsSplitSurjective v →
      T.toShiftedLatticeSystem.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (ψ g (α i))) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.approx_tensor_pow t (U α) ∧ ∀ g, U (ψ g α') = T.approx_tensor_pow t (U (ψ g α))) :
    ∃ a : T.SubspaceSystemAction Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, IsGeneratorIsometryData U fun α ↦ U (ψ g α) := fun g ↦
    { gen
      mem := fun α ↦ gen.1 _
      isom := fun ι _ e e' ↦ by
        have h := (PositiveSubspaceTerm.positiveTerm_defect_and_rel_scale T.toShiftedLatticeSystem T.toShiftedLatticeSystem U (fun α ↦ U (ψ g α)) gen.1 (fun α ↦ gen.1 _) 1
          (fun v α statusFlagWeight ↦ by simpa using integerMatrixDegreeDefect g v α statusFlagWeight) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α ↦ let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : IsGeneratorIsometryData U U := by
    have h := c 1
    rwa [show (fun α ↦ U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α ↦ U (ψ g α)) ∘ ψ h) = fun α ↦ U (ψ (g * h) α) :=
    fun g h ↦ funext fun α ↦ (mul g h α).symm
  have exists_output_row_eq_input : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, ClosedCorrespondence U (fun α ↦ U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).correspondence_extendMap hY
    have h₂ := (c g).correspondence_extendMap h₁.right
    have h₃ := (c g).correspondence_comp_reindex (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, funext one] at h₃
    exact ⟨_, c1.eq_of_same_limit_data h₃ (ClosedCorrespondence.reductionChain_refl gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S ↦ (c g).mapGenerated S
            mem := fun g {ι} [Fintype ι] S hS ↦ ((c g).correspondence_extendMap hS).right
            one := fun {ι} [Fintype ι] S hS ↦ (c 1).extendMap_eq_of_correspondence (by
              rw [show (fun α ↦ U (ψ 1 α)) = U from funext one]; exact ClosedCorrespondence.reductionChain_refl gen hS)
            mul := fun g h {ι} [Fintype ι] S hS ↦ (c (g * h)).extendMap_eq_of_correspondence (by
              have h' := (c g).correspondence_comp_reindex (f := ψ h) ((c h).correspondence_extendMap hS) ((c g).correspondence_extendMap ((c h).correspondence_extendMap hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' ↦ (c g).isometric_pair_rel_eq ((c g).correspondence_extendMap hS) ((c g).correspondence_extendMap hS')
            o := fun g ι [Fintype ι] ↦ (c g).extendMap_eq_of_correspondence (c g).correspondence_base_pow
            sup := fun g {ι} [Fintype ι] S hS S' hS' ↦ (c g).extendMap_eq_of_correspondence (((c g).correspondence_extendMap hS).join_closed ((c g).correspondence_extendMap hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS ↦ (c g).extendMap_eq_of_correspondence ((c g).correspondence_map t ((c g).correspondence_extendMap hS))
            inf_comap_mem_closed := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB ↦
              (c g).extendMap_eq_of_correspondence ((c g).correspondence_inf_comap_of_surj (exists_output_row_eq_input g) t ((c g).correspondence_extendMap hS) ((c g).correspondence_extendMap hB))
            degree_direct_sum_of_generated := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB ↦ (c g).extendMap_eq_of_correspondence (((c g).correspondence_extendMap hS).degree_direct_sum_of_generated ((c g).correspondence_extendMap hB))
            approx_tensor_pow := fun g t {ι} [Fintype ι] S hS ↦ (c g).extendMap_eq_of_correspondence ((c g).correspondence_shift t ((c g).correspondence_extendMap hS)) },
    fun g α ↦ (c g).extendMap_eq_of_correspondence ((c g).correspondence_generators α)⟩
end ClosedSubspaceSystem

/-- Axiomatic shift-indexed rank profile on a preorder capturing the data needed to construct a closed subspace system. -/
structure AbstractShiftProfile (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  shift_mono : ∀ ϑ, Monotone (sh ϑ)
  shift_add_equiv : ∀ ϑ shiftDelta l, sh shiftDelta (sh ϑ l) ≤ sh (ϑ + shiftDelta) l ∧ sh (ϑ + shiftDelta) l ≤ sh shiftDelta (sh ϑ l)
  shift_zero_le : ∀ l, sh 0 l ≤ l
  le_shift_of_nonneg2 : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  rank_empty_cols_eq_zero : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  rank_fromCols_one_shift_eq : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ ↦ sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  rank_shift_invariance : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i ↦ sh ϑ (l i)) = r φ v l
  rank_fromBlocks_diag_eq_add : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  rank_right_mul_le_of_le : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  rank_left_mul_le : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  rank_fromBlocks_upper_ge : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (fromBlocks v w 0 v') (Sum.elim l l')
  tendsto_unit_rank_atBot_zero : ∀ l, Tendsto (fun φ ↦ r φ (fun _ _ : Unit ↦ 1) fun _ ↦ l) atBot (𝓝 0)

/-- Base power subspace shifted negatively by a real level inside a shifted lattice system. -/
def ShiftedLatticeSystem.shiftedBasePow {R} [CommRing R] (N : ShiftedLatticeSystem.{u} R) (φ : ℝ) ι [Fintype ι] :=
  (N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩).1
/-- Predicate asserting that positive shifts are increasing and relative ranks to extreme base shifts vanish. -/
structure ShiftedLatticeSystem.IsRegularShiftedSystem {R : Type} [CommRing R] (N : ShiftedLatticeSystem.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ ↦ N.rel A (N.shiftedBasePow (-φ) ι) + N.rel (N.shiftedBasePow φ ι) A) atTop (𝓝 0)

/-- Structure-preserving order isomorphism between the distinguished sublattices of two shifted lattice systems. -/
structure ShiftedLatticeSystem.ShiftedSystemIso {R : Type} [CommRing R] (N N' : ShiftedLatticeSystem.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.base_pow_mem_lattice ι⟩ = ⟨_, N'.base_pow_mem_lattice ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), IsSplitSurjective t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  inf_comap_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.inf_comap_mem_lattice t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.pullbackTensorValuation t
  degree_direct_sum_of_generated : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.directSum_mem_lattice A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.degree_direct_sum_of_generated (e κ B).1

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)

/-- Pre-realization of an abstract shift-rank profile inside a complete relative-rank system over the integers. -/
structure PreRealization where
  N : CompleteRelativeRankSystem.{0} ℤ
  U : T → N.toSubspaceSystem.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

/-- Realization of an abstract shift-rank profile inside a regular shifted lattice system over the integers. -/
structure LatticeRealization where
  N : ShiftedLatticeSystem.{0} ℤ
  prime_gap_nonneg_on_test_tensors : N.IsRegularShiftedSystem
  U : T → N.toSubspaceSystem.Sub Unit
  mono : Monotone U
  eval_base_eq : ∀ φ, U (τ.sh (-φ) τ.o) = N.shiftedBasePow φ Unit
  gen : N.DigitFiltrationRelations fun p : T × ℝ ↦ U p.1 ⊔ N.shiftedBasePow p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.shiftedBasePow (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v (fun i ↦ U (l i)) ⊔ N.shiftedBasePow φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : ClosedSubspaceSystem
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  eval_base_eq : U τ.o = C.o
  eval_shift_eq : ∀ ϑ l, U (τ.sh ϑ l) = C.approx_tensor_pow (-ϑ) (U l)
  gen : C.toShiftedLatticeSystem.DigitFiltrationRelations fun p : T × ℝ ↦ C.truncateAtLevel p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toShiftedLatticeSystem.integerMatrixDegreeDefect (C.truncateAtLevel φ (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end AbstractShiftProfile

end Shukta
end
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.FiniteProfileRealization
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem profile_rank_zero_le φ l : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.rank_right_mul_le_of_le φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i ↦ i.elim0
  rwa [Matrix.zero_mul, τ.rank_empty_cols_eq_zero φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem profile_rank_nonneg φ (v : Matrix ρ κ ℤ) l : 0 ≤ τ.r φ v l := by
  have h := τ.rank_right_mul_le_of_le φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i ↦ i.elim0
  rwa [τ.rank_empty_cols_eq_zero φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem profile_rank_submatrix_le φ (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [mul_apply, one_apply]
  rw [← e]
  refine τ.rank_right_mul_le_of_le φ v l _ l' fun k i hk ↦ ?_
  obtain rfl : k = f i := by_contra fun hSideCondition ↦ hk (one_apply_ne hSideCondition)
  exact h i

open Function in
theorem profile_rank_submatrix_surjective (φ : ℝ) (v : Matrix ρ κ ℤ) l {f : κ' → κ} (hf : Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (profile_rank_submatrix_le τ φ v (l := l) (l' := l ∘ f) f fun _ ↦ le_rfl) ?_
  have key := profile_rank_submatrix_le τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (surjInv hf)
    fun k ↦ (congrArg l (surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (surjInv hf) = v := by
    ext i k; simp [surjInv_eq hf]
  rwa [e] at key

/-- For a finite set of levels, this predicate says that the given level lies below one of its members. -/
def BoundedLevel (𝓛 : Finset T) s := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
/-- Returns the underlying level when it is bounded by the finite set and the chosen fallback otherwise. -/
def finsetLevelOrFallback (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) := if BoundedLevel 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem finset_level_eq_of_bounded {l : T} (h : BoundedLevel 𝓛 l) (m : 𝓛) : finsetLevelOrFallback 𝓛 l m = l := by
  simp [finsetLevelOrFallback, h]

theorem finset_level_eq_fallback {s : WithTop T} (h : ¬ BoundedLevel 𝓛 s) (m : 𝓛) : finsetLevelOrFallback 𝓛 s m = m.1 := by
  simp [finsetLevelOrFallback, h]

theorem BoundedLevel.exists_coe_of_finset_bounded {s : WithTop T} (h : BoundedLevel 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem exists_fallback_level_mono {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', finsetLevelOrFallback 𝓛 s m ≤ finsetLevelOrFallback 𝓛 s' m' := by
  by_cases hb : BoundedLevel 𝓛 s'
  ·
    have ha : BoundedLevel 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.exists_coe_of_finset_bounded
    obtain ⟨y, rfl⟩ := hb.exists_coe_of_finset_bounded
    exact ⟨m, by rw [finset_level_eq_of_bounded ha, finset_level_eq_of_bounded hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : BoundedLevel 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.exists_coe_of_finset_bounded
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [finset_level_eq_of_bounded ha, finset_level_eq_fallback hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (finset_level_eq_fallback ha m).trans_le (finset_level_eq_fallback hb m).ge⟩

/-- Extends the filtered rank to labels in WithTop by duplicating columns over a finite set of levels. -/
def extendedFilteredRank (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p ↦ finsetLevelOrFallback 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem shifted_lattice_rank_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ extendedFilteredRank τ 𝓛 φ a t := profile_rank_nonneg τ φ _ _

theorem extended_rank_zero (a : κ → WithTop T) : extendedFilteredRank τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (shifted_lattice_rank_nonneg τ 𝓛 φ a 0)
  rw [extendedFilteredRank, submatrix_zero]
  exact profile_rank_zero_le τ φ _

theorem extended_rank_mul_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    extendedFilteredRank τ 𝓛 φ a (s * t) ≤ extendedFilteredRank τ 𝓛 φ a t := τ.rank_left_mul_le φ s (t.submatrix id Prod.fst) _

/-- Right multiplication by a matrix compatible with the column labels does not increase extended filtered rank. -/
theorem extended_rank_mul_le_left (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : extendedFilteredRank τ 𝓛 φ a (s * t) ≤ extendedFilteredRank τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' ↦
    if hki : a i ≤ b k then (exists_fallback_level_mono hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := of fun p p' ↦
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold extendedFilteredRank
  refine Eq.trans_le ?_ (τ.rank_right_mul_le_of_le φ (s.submatrix id Prod.fst) _ q (fun p ↦ finsetLevelOrFallback 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq ↦ ?_)
  · congr 1
    refine ext fun r ⟨i, m'⟩ ↦ ?_
    rw [mul_apply, Fintype.sum_prod_type]
    simp [q, mul_apply]
  have hki : t k i ≠ 0 := fun h0 ↦ hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm ↦ hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (exists_fallback_level_mono (h k i hki) m').choose_spec

open Prod in
/-- Computes the extended rank of an upper triangular block matrix by expanding each block over the finite level set. -/
theorem extended_rank_from_blocks {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    extendedFilteredRank τ 𝓛 φ (Sum.elim a a') (fromBlocks t w 0 t') =
      τ.r φ (fromBlocks (t.submatrix id (fst : κ × 𝓛 → κ)) (w.submatrix id (fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id fst))
        (Sum.elim (fun p ↦ finsetLevelOrFallback 𝓛 (a p.1) p.2) fun p ↦ finsetLevelOrFallback 𝓛 (a' p.1) p.2) := by
  unfold extendedFilteredRank
  rw [← profile_rank_submatrix_surjective τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

/-- The filtered matrix rank over integer matrices obtained by extending labels through a finite set of levels. -/
def finsetExtendedMatrixRank : FilteredMatrixRank ℤ (WithTop T) where
  rk _ a t := ⟨extendedFilteredRank τ 𝓛 φ a t, shifted_lattice_rank_nonneg τ 𝓛 φ a t⟩
  filtered_matrix_rank_zero _ a := NNReal.eq (extended_rank_zero τ 𝓛 φ a)
  filtered_matrix_rank_mul_le _ b a s t _ h := ⟨extended_rank_mul_le_left τ 𝓛 φ b a s t h, extended_rank_mul_le_right τ 𝓛 φ a s t⟩
  filtered_matrix_rank_block_bounds _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((extended_rank_from_blocks τ 𝓛 φ a a' t 0 t').trans (τ.rank_fromBlocks_diag_eq_add φ _ _ _ _)),
      (τ.rank_fromBlocks_upper_ge φ _ _ _ _ _).trans (extended_rank_from_blocks τ 𝓛 φ a a' t w t').ge⟩

/-- Extended rank agrees with the original rank when the level set is nonempty and bounds every column label. -/
theorem extended_rank_eq_of_bounded_labels (hLevelsNonempty : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, BoundedLevel 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    extendedFilteredRank τ 𝓛 φ (fun i ↦ l i) v = τ.r φ v l := by
  have := hLevelsNonempty.to_subtype
  unfold extendedFilteredRank
  rw [← profile_rank_submatrix_surjective τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact finset_level_eq_of_bounded (hl p.1) p.2

end Shukta.FiniteProfileRealization
end
end
end
