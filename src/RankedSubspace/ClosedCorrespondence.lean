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
  convert add_le_add (M.rel_triangle_bound A B C) (M.rel_triangle_bound C B A) using 1
  ac_rfl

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
  calc
    edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
      simpa only [edist_eq_rel_add_rel, add_add_add_comm] using
        add_le_add (h p.1 q.1 p.2 q.2) (h q.1 p.1 q.2 p.2)
    _ ≤ _ := by
      rw [ENNReal.coe_ofNat, two_mul, Prod.edist_eq]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)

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

private theorem le_iff_rel_eq_zero {A B : M.toSubspaceSystem.Sub ι} : A ≤ B ↔ M.rel A B = 0 :=
  ⟨M.rel_eq_zero_of_le, M.strict⟩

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
open SubspaceSystem SubspaceSystem.Sub SubspaceEMetric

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
    rw [← funext he] at hlim
    exact ⟨e, (Prod.tendsto_iff _ _).1 hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n ↦ ((e n).eval U, (e n).eval V), fun n ↦ ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

private theorem evalGraphClosure_induction₂
    {s : Set ((M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι) ×
      (M.toSubspaceSystem.Sub κ × M.toSubspaceSystem.Sub κ))}
    (hs : IsClosed s) (he : ∀ (e : PositiveSubspaceTerm R A ι) (f : PositiveSubspaceTerm R A κ),
      ((e.eval U, e.eval V), (f.eval U, f.eval V)) ∈ s)
    (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    ((S, S'), (B, B')) ∈ s := by
  rw [chosenEndomorphismGraph] at h h'
  have hp := Set.mk_mem_prod h h'
  rw [← closure_prod_eq] at hp
  refine closure_minimal ?_ hs hp
  rintro ⟨_, _⟩ ⟨⟨e, rfl⟩, ⟨f, rfl⟩⟩
  exact he e f

theorem evalGraphClosure_directSum (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S.degree_direct_sum_of_generated B, S'.degree_direct_sum_of_generated B') ∈ chosenEndomorphismGraph U V (ι ⊕ κ) := by
  exact evalGraphClosure_induction₂ (isClosed_closure.preimage
    ((continuous_subspace_directSum.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
     (continuous_subspace_directSum.comp (continuous_fst.snd.prodMk continuous_snd.snd))))
    (fun e f ↦ eval_mem_evalGraphClosure (.degree_direct_sum_of_generated e f)) h h'

theorem evalGraphClosure_map_of_splitSurj {t : Matrix κ ι R} (ht : IsSplitSurjective t) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) :
    (S.map t, S'.map t) ∈ chosenEndomorphismGraph U V κ := by
  rw [chosenEndomorphismGraph] at h ⊢
  have hc := continuous_subspace_map (M := M) t
  refine map_mem_closure (f := fun p ↦ (p.1.map t, p.2.map t))
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)) h ?_
  rintro _ ⟨e, rfl⟩
  exact ⟨.map t ht e, rfl⟩

open SubspaceEMetric in
theorem evalGraphClosure_inf_comap (t : Matrix κ ι R) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S ⊓ B.pullbackTensorValuation t, S' ⊓ B'.pullbackTensorValuation t) ∈ chosenEndomorphismGraph U V ι := by
  have hc := continuous_subspace_comap (M := M) t
  exact evalGraphClosure_induction₂ (isClosed_closure.preimage
    ((continuous_subspace_inf.comp (continuous_fst.fst.prodMk (hc.comp continuous_snd.fst))).prodMk
     (continuous_subspace_inf.comp (continuous_fst.snd.prodMk (hc.comp continuous_snd.snd)))))
    (fun e f ↦ eval_mem_evalGraphClosure (.infComapTerm t e f)) h h'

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

theorem le_of_mem_evalGraphClosure_le (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) : S ≤ S' := by
  have hs : IsClosed {p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι | p.1 ≤ p.2} := by
    simp_rw [le_iff_rel_eq_zero]
    exact isClosed_eq continuous_relative_rank continuous_const
  exact closure_minimal (Set.range_subset_iff.2 fun e ↦ positiveTerm_eval_mono hUV e) hs h

theorem mem_evalClosure_iff_seq : S ∈ valuationClosure U ι ↔ ∃ e : ℕ → PositiveSubspaceTerm R A ι, Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ chosenEndomorphismGraph U U ι ↔ _
  exact mem_evalGraphClosure_iff_seq.trans (exists_congr fun _ ↦ and_self_iff)

theorem isClosed_evalClosure : IsClosed (valuationClosure U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem snd_mem_evalClosure_of_comp {f : A → A} (h : (S, S') ∈ chosenEndomorphismGraph V (U ∘ f) ι) : S' ∈ valuationClosure U ι := by
  obtain ⟨e, -, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  exact mem_evalClosure_iff_seq.2 ⟨fun n ↦ (e n).reindexTermLabels f, by simpa only [positiveTerm_reindex_eval] using h2⟩

theorem exists_term_edist_lt_of_closure (h : S ∈ valuationClosure U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : PositiveSubspaceTerm R A ι, edist S (e.eval U) < ε := by
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := EMetric.mem_closure_iff.1 h ε hε
  exact ⟨e, by simpa only [Prod.edist_eq, max_self] using he⟩

namespace IsIsometricGeneratorPair

theorem isometric_pair_rel_eq (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    M.rel S' T' = M.rel S T := by
  exact evalGraphClosure_induction₂
    (isClosed_eq (continuous_relative_rank.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      (continuous_relative_rank.comp (continuous_fst.fst.prodMk continuous_snd.fst))) (hI ι) h h'

theorem isometric_pair_edist_eq (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    edist S' T' = edist S T := by
  simp only [edist_eq_rel_add_rel, hI.isometric_pair_rel_eq h h', hI.isometric_pair_rel_eq h' h]

theorem app_le_app_iff_of_order_reflecting (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) : S' ≤ T' ↔ S ≤ T := by
  rw [le_iff_rel_eq_zero, le_iff_rel_eq_zero, hI.isometric_pair_rel_eq h h']

theorem eq_of_same_limit_data (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (S, T') ∈ chosenEndomorphismGraph U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.isometric_pair_edist_eq h h', edist_self])

/-- An isometric generator pair extends to a total functional relation on the closure of generated subspaces. -/
theorem exists_image_of_isometric_pair (hI : IsIsometricGeneratorPair U V) (h : S ∈ valuationClosure U ι) : ∃ S', (S, S') ∈ chosenEndomorphismGraph U V ι := by
  obtain ⟨e, he⟩ := mem_evalClosure_iff_seq.1 h
  have hc : CauchySeq fun n ↦ (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦
      (hI.isometric_pair_edist_eq (eval_mem_evalGraphClosure (e m)) (eval_mem_evalGraphClosure (e n))).symm ▸ hN m hm n hn⟩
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
open ClosedSubspaceSystem PositiveSubspaceTerm SubspaceEMetric ClosedSystemBasic

variable {T : ClosedSubspaceSystem} {A ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem positiveTerm_eval_mem_closed (hU : ∀ a, U a ∈ T.L Unit) (e : PositiveSubspaceTerm ℤ A ι) : e.eval U ∈ T.C ι :=
  T.lattice_le_closed ι (T.toShiftedLatticeSystem.positiveTerm_eval_mem_lattice hU e)

theorem truncateAtLevel_sup_eq φ (S X : T.Sub ι) : T.truncateAtLevel φ (S ⊔ X) = T.truncateAtLevel φ S ⊔ T.truncateAtLevel φ X := by
  unfold truncateAtLevel
  exact sup_sup_distrib_right _ _ _

theorem truncateAtLevel_directSum_eq φ (S : T.Sub ι) (B : T.Sub κ) : T.truncateAtLevel φ (S.degree_direct_sum_of_generated B) =
    (T.truncateAtLevel φ S).degree_direct_sum_of_generated (T.truncateAtLevel φ B) := by
  unfold truncateAtLevel; rw [SubspaceSystem.Sub.generated_direct_sum_sup, SubspaceSystem.Sub.subspace_pow_sum, shift_directSum_closed φ base_pow_mem_closed base_pow_mem_closed]

theorem limit_positiveTerm_mem_lattice (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → PositiveSubspaceTerm ℤ A ι}
    (h : Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n ↦ T.toShiftedLatticeSystem.positiveTerm_eval_mem_lattice hU (e n)) (SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.1 h)

theorem mem_evalClosure_of_mem_lattice (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U) (hS : S ∈ T.L ι) : S ∈ valuationClosure (M := T.toCompleteRelativeRankSystem) U ι := by
  apply EMetric.mem_closure_iff.2
  intro ε hε
  obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  exact ⟨_, ⟨e, rfl⟩, by simpa only [Prod.edist_eq, max_self, edist_eq_rel_add_rel, add_comm] using he⟩

theorem positiveTerm_eval_shift_comm (hU : ∀ a, U a ∈ T.L Unit) t (e : PositiveSubspaceTerm ℤ A ι) :
    (e.eval fun a ↦ T.approx_tensor_pow t (U a)) = T.approx_tensor_pow t (e.eval U) := by
  induction e <;> simp only [eval, *, shift_directSum_closed t, shift_map_closed t, shift_inf_comap_closed t,
    positiveTerm_eval_mem_closed hU]

theorem tendsto_positiveTerm_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → PositiveSubspaceTerm ℤ A ι}
    (h : Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n ↦ (e n).eval fun a ↦ T.approx_tensor_pow t (U a)) atTop (𝓝 (T.approx_tensor_pow t S)) := by
  have hS := T.lattice_le_closed ι (limit_positiveTerm_mem_lattice hU h)
  rw [tendsto_iff_symm_rel_tendsto_zero] at h ⊢
  simpa only [positiveTerm_eval_shift_comm hU, rel_shift_closed_eq t, positiveTerm_eval_mem_closed hU, hS] using h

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
  choose f hfU hfV using fun a ↦ c.shift t a
  refine mem_evalGraphClosure_iff_seq.2 ⟨fun n ↦ (e n).reindexTermLabels f, ?_⟩
  simpa only [positiveTerm_reindex_eval, show U ∘ f = _ from funext hfU, show V ∘ f = _ from funext hfV]
    using And.intro (tendsto_positiveTerm_shift c.gen.1 t hU) (tendsto_positiveTerm_shift c.mem t hV)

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
    ⟨hS, hS, fun φ ↦ mem_evalClosure_of_mem_lattice gen (T.truncateAtLevel_mem_lattice φ S hS)⟩

theorem join_closed (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : ClosedCorrespondence U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ ↦ by
    rw [truncateAtLevel_sup_eq, truncateAtLevel_sup_eq]
    exact evalGraphClosure_sup (h.truncateAtLevel φ) (h'.truncateAtLevel φ)⟩

theorem degree_direct_sum_of_generated (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V B B') : ClosedCorrespondence U V (S.degree_direct_sum_of_generated B) (S'.degree_direct_sum_of_generated B') :=
  ⟨T.directSum_mem_closed _ h.left _ h'.left, T.directSum_mem_closed _ h.right _ h'.right, fun φ ↦ by
    simpa only [truncateAtLevel_directSum_eq] using evalGraphClosure_directSum (h.truncateAtLevel φ) (h'.truncateAtLevel φ)⟩
end ClosedCorrespondence

namespace IsGeneratorIsometryData
variable (c : IsGeneratorIsometryData U V)
include c

theorem correspondence_of_evalGraphClosure (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι) :
    ClosedCorrespondence U V S S' := ⟨hS, hS', fun φ ↦ c.evalGraphClosure_truncateAtLevel φ h⟩

theorem correspondence_generators (a : A) : ClosedCorrespondence U V (U a) (V a) :=
    c.correspondence_of_evalGraphClosure (T.lattice_le_closed Unit (c.gen.1 a)) (T.lattice_le_closed Unit (c.mem a))
    (eval_mem_evalGraphClosure (.gen a))

theorem correspondence_base_pow : ClosedCorrespondence U V (T.o.pow ι) (T.o.pow ι) :=
    c.correspondence_of_evalGraphClosure base_pow_mem_closed base_pow_mem_closed c.base_pow_mem_evalGraphClosure

/-- Every closed subspace admits a unique image under the closed correspondence of a generator isometry. -/
theorem exists_correspondence_of_closed (hS : S ∈ T.C ι) : ∃ S', ClosedCorrespondence U V S S' := by
  choose W hW hGraph using fun n : ℕ ↦ c.exists_image_of_isometric_pair (truncateAtLevel_mem_lattice_of_closed n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.approx_tensor_pow n (T.o.pow ι) := fun n ↦ by
    have h := c.evalGraphClosure_truncateAtLevel (n : ℝ) (hGraph (n + 1))
    rw [truncateAtLevel_idem_of_le (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.eq_of_same_limit_data (hGraph n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W hW step
  change ∀ n : ℕ, T.truncateAtLevel n S' = W n at hlim
  refine ⟨S', hS, hS', fun φ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.evalGraphClosure_truncateAtLevel φ (hGraph n)
  simpa only [← hlim n, truncateAtLevel_idem_of_le hn] using h

theorem isometric_pair_rel_eq (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : T.rel S' X' = T.rel S X := by
  rw [rel_eq_iSup_nat_truncate h.left h'.left, rel_eq_iSup_nat_truncate h.right h'.right]
  exact iSup_congr fun n ↦ c.isom.isometric_pair_rel_eq (h.truncateAtLevel n) (h'.truncateAtLevel n)

theorem app_le_app_iff_of_order_reflecting (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : S' ≤ X' ↔ S ≤ X := by
  simp only [le_iff_rel_eq_zero (M := T.toCompleteRelativeRankSystem), c.isometric_pair_rel_eq h h']

theorem eq_of_same_limit_data (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V S X') : S' = X' :=
    le_antisymm ((c.app_le_app_iff_of_order_reflecting h h').2 le_rfl) ((c.app_le_app_iff_of_order_reflecting h' h).2 le_rfl)

theorem correspondence_map (t : Matrix κ ι ℤ) (h : ClosedCorrespondence U V S S') : ClosedCorrespondence U V (S.map t) (S'.map t) :=
    ⟨T.map_mem_closed t S h.left, T.map_mem_closed t S' h.right, fun φ ↦ by
  rw [truncateAtLevel_map_eq, truncateAtLevel_map_eq]; exact evalGraphClosure_map_sup t (h.truncateAtLevel φ) (c.evalGraphClosure_shift φ c.base_pow_mem_evalGraphClosure)⟩

theorem correspondence_shift t (h : ClosedCorrespondence U V S S') : ClosedCorrespondence U V (T.approx_tensor_pow t S) (T.approx_tensor_pow t S') :=
    ⟨T.shift_mem_closed t S h.left, T.shift_mem_closed t S' h.right, fun φ ↦ by
  rw [truncateAtLevel_shift_eq t φ h.left, truncateAtLevel_shift_eq t φ h.right]; exact c.evalGraphClosure_shift t (h.truncateAtLevel (φ - t))⟩

open SubspaceSystem in
/-- A surjective generator isometry preserves meet-preimages under the closed correspondence. -/
theorem correspondence_inf_comap_of_surj (surj : ∀ Y' ∈ T.C ι, ∃ Y, ClosedCorrespondence U V Y Y') (t : Matrix κ ι ℤ)
    (h : ClosedCorrespondence U V S S')
    (h' : ClosedCorrespondence U V B B') : ClosedCorrespondence U V (S ⊓ B.pullbackTensorValuation t) (S' ⊓ B'.pullbackTensorValuation t) := by
  have lower {Y Y' : T.Sub ι} (hY : ClosedCorrespondence U V Y Y') :
      Y' ≤ S' ⊓ B'.pullbackTensorValuation t ↔ Y ≤ S ⊓ B.pullbackTensorValuation t := by
    simp only [le_inf_iff, ← Sub.subspace_map_le_iff_le_pullback,
      c.app_le_app_iff_of_order_reflecting hY h, c.app_le_app_iff_of_order_reflecting (c.correspondence_map t hY) h']
  obtain ⟨Y', hY⟩ := c.exists_correspondence_of_closed (T.inf_comap_mem_closed t S h.left B h'.left)
  obtain ⟨Z, hZ⟩ := surj _ (T.inf_comap_mem_closed t S' h.right B' h'.right)
  have e := le_antisymm ((lower hY).2 le_rfl)
    ((c.app_le_app_iff_of_order_reflecting hZ hY).2 ((lower hZ).1 le_rfl))
  exact e ▸ hY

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
  · have h := matrix_map_pow_le (Matrix.of fun j (_ : Unit) ↦ (1 : Matrix ρ ρ R) j i) U
    rwa [subspace_pow_unit_eq] at h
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
  refine ⟨.map _ (isSplitSurjective_fromCols_one (1 : Matrix Unit Unit R))
     (.degree_direct_sum_of_generated (.gen a) (.gen b)), ?_⟩
  simp only [PositiveSubspaceTerm.eval, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, SubspaceSystem.Sub.subspace_map_one]

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_ne_top_lattice_closed (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) ⟨S, hS⟩ ⟨S', hS'⟩
theorem rel_toReal_eq_lattice_rel (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toShiftedLatticeSystem.integerMatrixDegreeDefect (S ⊔ S') - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' := by
  simpa only [signedRelRank, T.toRelativeRankSubspaceSystem.rel_sup_right_eq, T.rel_eq_zero_of_le le_sup_right,
    ENNReal.toReal_zero, sub_zero] using signedRelRank_eq_defect_sub ((T.L ι).sup_mem hS hS') hS'
theorem eq_of_le_of_defect_le_closed (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect S) : S = S' := by
  by_contra ne
  exact h.not_gt (T.toShiftedLatticeSystem.defect_strictMono ι
    (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le (ne ∘ congrArg Subtype.val)))
theorem truncateAtLevel_mem_lattice_closed φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ S ∈ T.L ι := T.truncateAtLevel_mem_lattice φ S hS
theorem le_truncateAtLevel φ (S : T.Sub ι) : S ≤ T.truncateAtLevel φ S := le_sup_left
open ENNReal in
/-- A closed subspace whose truncations have uniformly bounded-below degree defects belongs to the distinguished sublattice. -/
theorem mem_lattice_of_truncate_defect_bdd (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.truncateAtLevel φ S)) : S ∈ T.L ι := by
  have ho := T.base_pow_mem_lattice ι
  have ht : ∀ φ, T.truncateAtLevel φ S ∈ T.L ι := fun φ ↦ truncateAtLevel_mem_lattice_closed φ hS
  rw [mem_lattice_iff_rel_base_ne_top hS, T.rel_eq_iSup_truncate _ base_pow_mem_closed _ hS]
  refine ne_top_of_le_ne_top (ofReal_ne_top (r := T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.o.pow ι ⊔ T.truncateAtLevel 0 S) - c))
    (iSup_le fun n ↦ ?_)
  rw [sup_assoc]
  change T.rel (T.o.pow ι ⊔ T.truncateAtLevel n S) (T.truncateAtLevel n S) ≤ _
  rw [SaturationCalculus.rel_lattice_eq_ofReal_defect_sub ((T.L ι).sup_mem ho (ht n)) (ht n) le_sup_right]
  exact ofReal_le_ofReal (sub_le_sub (SaturationCalculus.defect_mono_lattice ((T.L ι).sup_mem ho (ht 0))
    ((T.L ι).sup_mem ho (ht n)) (sup_le_sup_left (ClosedSystemBasic.truncateAtLevel_anti_level (Nat.cast_nonneg n) S) _)) (h n))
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
theorem action_app_inv_app g (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem app_le_app_iff_of_order_reflecting g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  simp only [SubspaceEMetric.le_iff_rel_eq_zero (M := T.toCompleteRelativeRankSystem), a.rel g S hS S' hS']
private theorem le_action_iff_inv_le g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.app_le_app_iff_of_order_reflecting g (a.mem _ _ hS) hS', a.action_app_inv_app g hS]
theorem meet_closed g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [SubspaceSystem.Sub.subspace_pullback_one] using
    a.inf_comap_mem_closed g (1 : Matrix ι ι ℤ) S hS S' hS'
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
private theorem saturate_action_le_action_saturate g (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.saturateSubspace (a.app g S) ≤ a.app g (T.saturateSubspace S) := by
  obtain ⟨⟨hC, hbase, hshift⟩, hle, -⟩ := saturateSubspace_spec hS ho
  refine saturateSubspace_le_of_saturated (a.mem g S hS) ⟨a.mem g _ hC,
    ((a.app_le_app_iff_of_order_reflecting g hC base_pow_mem_closed).2 hbase).trans (a.o g ι).le,
    fun t ht ↦ ?_⟩ ((a.app_le_app_iff_of_order_reflecting g hS hC).2 hle)
  rw [← a.action_fixes_shift_base_pow g t, ← a.meet_closed g hC (T.shift_mem_closed t _ base_pow_mem_closed),
    hshift t ht, a.approx_tensor_pow g t _ hC]
theorem saturateSubspace g (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.saturateSubspace S) = T.saturateSubspace (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' := ((a.app_le_app_iff_of_order_reflecting g hS base_pow_mem_closed).2 ho).trans (a.o g ι).le
  have hp := (saturateSubspace_spec hS' ho').1.1
  have key := a.saturate_action_le_action_saturate g⁻¹ hS' ho'
  rw [show a.app g⁻¹ (a.app g S) = S by simpa only [inv_inv] using a.action_app_inv_app g⁻¹ hS] at key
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
open ShiftedValuedLattice in
theorem actUnitLattice_shift_eq g (s : ℝ) (A : T.L Unit) : a.actUnitLattice g (shift s A) = shift s (a.actUnitLattice g A) := by
  have h (B : T.L Unit) : (shift s B).1 = T.approx_tensor_pow (-s) B.1 := by
    show (T.shift s Unit B).1 = _
    rw [T.shift_eq_lattice_shift_neg, neg_neg]
  apply Subtype.ext
  show a.app g (shift s A).1 = (shift s (a.actUnitLattice g A)).1
  rw [h, h]
  exact a.approx_tensor_pow g _ _ (T.lattice_le_closed _ A.2)
theorem actUnitLattice_base_eq (g : Γ) : a.actUnitLattice g ShiftedValuedLattice.base = ShiftedValuedLattice.base := Subtype.ext (a.o g Unit)
open ShiftedValuedLattice in
private theorem lattice_rel_action_eq g (A B : T.L Unit) r :
    ContinuousValuedLattice.rel (a.actUnitLattice g A) (shift r (a.actUnitLattice g B)) = ContinuousValuedLattice.rel A (shift r B) := by
  rw [← a.actUnitLattice_shift_eq, ContinuousValuedLattice.rel, ContinuousValuedLattice.rel,
    ← a.actUnitLattice_inf, a.actUnitLattice_val_eq, a.actUnitLattice_val_eq]
theorem actUnitLattice_le_shift (g : Γ) (n : T.X) s (hs : 0 ≤ s) :
    a.actUnitLattice g n.pt ≤ ShiftedValuedLattice.shift s (a.actUnitLattice g n.pt) := by
  rw [← a.actUnitLattice_shift_eq]
  exact (a.app_le_app_iff_of_order_reflecting g (T.lattice_le_closed _ n.pt.2) (T.lattice_le_closed _ (ShiftedValuedLattice.shift s n.pt).2)).2 (n.chain s hs)
theorem action_integrable_pt_to_base g (n : T.X) : IntegrableOn
    (fun r ↦ ContinuousValuedLattice.rel (a.actUnitLattice g n.pt) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) := by
  refine n.integrable_point_from_shifted_base.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simpa only [a.actUnitLattice_base_eq] using (a.lattice_rel_action_eq g n.pt ShiftedValuedLattice.base r).symm
theorem action_integrable_base_to_pt g (n : T.X) : IntegrableOn
    (fun r ↦ ContinuousValuedLattice.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r (a.actUnitLattice g n.pt))) (Set.Ioi 0) := by
  refine n.integrable_shifted_point_from_base.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simpa only [a.actUnitLattice_base_eq] using (a.lattice_rel_action_eq g ShiftedValuedLattice.base n.pt r).symm
/-- Action of a group element on the CAT(0) filtration space associated to a closed subspace system. -/
def actSpacePt (g : Γ) (n : T.X) : T.X := ⟨a.actUnitLattice g n.pt, a.actUnitLattice_le_shift g n, a.action_integrable_pt_to_base g n, a.action_integrable_base_to_pt g n⟩
theorem actSpacePt_one (n : T.X) : a.actSpacePt 1 n = n := ShiftedLatticeFiltration.ext (Subtype.ext (a.one _ (T.lattice_le_closed _ n.pt.2)))
theorem actSpacePt_mul g h (n : T.X) : a.actSpacePt (g * h) n = a.actSpacePt g (a.actSpacePt h n) := ShiftedLatticeFiltration.ext (Subtype.ext (a.mul g h _ (T.lattice_le_closed _ n.pt.2)))
/-- The induced group action on the CAT(0) space of a closed subspace system is by isometries. -/
theorem actSpacePt_isometry (g : Γ) : Isometry (a.actSpacePt g) := Isometry.of_dist_eq fun n n' ↦ by
  simp only [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift, actSpacePt, a.lattice_rel_action_eq]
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
  let V g α := U (ψ g α)
  have c (g : Γ) : IsGeneratorIsometryData U (V g) :=
    { gen
      mem := fun _ ↦ gen.1 _
      isom := fun _ _ e e' ↦ by
        simpa using (PositiveSubspaceTerm.positiveTerm_defect_and_rel_scale T.toShiftedLatticeSystem T.toShiftedLatticeSystem U (V g) gen.1 (fun _ ↦ gen.1 _) 1
          (fun v α hv ↦ by simpa using integerMatrixDegreeDefect g v α hv) e e').2
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α ↦ let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  classical
  let f (g : Γ) {ι} [Fintype ι] (S : T.Sub ι) :=
    if hS : S ∈ T.C ι then ((c g).exists_correspondence_of_closed hS).choose else S
  have graph (g : Γ) {ι} [Fintype ι] {S : T.Sub ι} (hS : S ∈ T.C ι) :
      ClosedCorrespondence U (V g) S (f g S) := by
    simpa only [f, hS, ↓reduceDIte] using ((c g).exists_correspondence_of_closed hS).choose_spec
  have image (g : Γ) {ι} [Fintype ι] {S S' : T.Sub ι}
      (h : ClosedCorrespondence U (V g) S S') : f g S = S' := (c g).eq_of_same_limit_data (graph g h.left) h
  have comp g h : V g ∘ ψ h = V (g * h) := funext fun α ↦ (mul g h α).symm
  have f_one {ι} [Fintype ι] (S : T.Sub ι) (hS : S ∈ T.C ι) : f 1 S = S := by
    apply image 1
    rw [show V 1 = U from funext one]
    exact ClosedCorrespondence.reductionChain_refl gen hS
  have f_mul g h {ι} [Fintype ι] (S : T.Sub ι) (hS : S ∈ T.C ι) : f (g * h) S = f g (f h S) := by
    apply image (g * h)
    rw [← comp g h]
    have hh := graph h hS
    have hg := graph g hh.right
    exact ⟨hS, hg.right, fun φ ↦ (c g).isom.evalGraphClosure_comp_reindex (f := ψ h) (hh.truncateAtLevel φ) (hg.truncateAtLevel φ)⟩
  have onto g {ι} [Fintype ι] (Y : T.Sub ι) (hY : Y ∈ T.C ι) : ∃ X, ClosedCorrespondence U (V g) X Y := by
    have e : f g (f g⁻¹ Y) = Y := by rw [← f_mul g g⁻¹ Y hY, mul_inv_cancel, f_one Y hY]
    exact ⟨_, e ▸ graph g (graph g⁻¹ hY).right⟩
  exact ⟨{
    app := f
    mem := fun g {_} [Fintype _] _ hS ↦ (graph g hS).right
    one := @f_one
    mul := @f_mul
    rel := fun g {_} [Fintype _] _ hS _ hS' ↦ (c g).isometric_pair_rel_eq (graph g hS) (graph g hS')
    o := fun g _ [Fintype _] ↦ image g (c g).correspondence_base_pow
    sup := fun g {_} [Fintype _] _ hS _ hS' ↦ image g ((graph g hS).join_closed (graph g hS'))
    map := fun g {_ _} [Fintype _] [Fintype _] t _ hS ↦ image g ((c g).correspondence_map t (graph g hS))
    inf_comap_mem_closed := fun g {_ _} [Fintype _] [Fintype _] t _ hS _ hB ↦
      image g ((c g).correspondence_inf_comap_of_surj (onto g) t (graph g hS) (graph g hB))
    degree_direct_sum_of_generated := fun g {_ _} [Fintype _] [Fintype _] _ hS _ hB ↦
      image g ((graph g hS).degree_direct_sum_of_generated (graph g hB))
    approx_tensor_pow := fun g t {_} [Fintype _] _ hS ↦ image g ((c g).correspondence_shift t (graph g hS)) },
    fun g α ↦ image g ((c g).correspondence_generators α)⟩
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

theorem profile_rank_nonneg φ (v : Matrix ρ κ ℤ) l : 0 ≤ τ.r φ v l := by
  simpa only [τ.rank_empty_cols_eq_zero] using
    τ.rank_right_mul_le_of_le φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i ↦ i.elim0

theorem profile_rank_submatrix_le φ (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  rw [← show v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f from mul_submatrix_one (Equiv.refl κ) f v]
  refine τ.rank_right_mul_le_of_le φ v l _ l' fun k i hk ↦ ?_
  have : k = f i := by_contra fun hne ↦ hk (one_apply_ne hne)
  subst k
  exact h i

open Function in
theorem profile_rank_submatrix_surjective (φ : ℝ) (v : Matrix ρ κ ℤ) l {f : κ' → κ} (hf : Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (profile_rank_submatrix_le τ φ v f fun _ ↦ le_rfl) ?_
  simpa only [submatrix_submatrix, id_comp, comp_surjInv hf, submatrix_id_id] using
    profile_rank_submatrix_le τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (surjInv hf)
      (fun k ↦ (congrArg l (surjInv_eq hf k)).ge)

/-- For a finite set of levels, this predicate says that the given level lies below one of its members. -/
def BoundedLevel (𝓛 : Finset T) s := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
/-- Returns the underlying level when it is bounded by the finite set and the chosen fallback otherwise. -/
def finsetLevelOrFallback (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) := if BoundedLevel 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem BoundedLevel.exists_coe_of_finset_bounded {s : WithTop T} (h : BoundedLevel 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem exists_fallback_level_mono {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', finsetLevelOrFallback 𝓛 s m ≤ finsetLevelOrFallback 𝓛 s' m' := by
  have hb (hb : BoundedLevel 𝓛 s') : BoundedLevel 𝓛 s :=
    let ⟨m', hm'⟩ := hb; ⟨m', h.trans hm'⟩
  by_cases hs : BoundedLevel 𝓛 s
  · obtain ⟨x, rfl⟩ := hs.exists_coe_of_finset_bounded
    by_cases hs' : BoundedLevel 𝓛 s'
    · obtain ⟨y, rfl⟩ := hs'.exists_coe_of_finset_bounded
      exact ⟨m, by simpa [finsetLevelOrFallback, hs, hs'] using h⟩
    · obtain ⟨m', hm'⟩ := id hs
      exact ⟨m', by simpa [finsetLevelOrFallback, hs, hs'] using hm'⟩
  · exact ⟨m, by simp [finsetLevelOrFallback, hs, mt hb hs]⟩

/-- Extends the filtered rank to labels in WithTop by duplicating columns over a finite set of levels. -/
def extendedFilteredRank (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p ↦ finsetLevelOrFallback 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem shifted_lattice_rank_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ extendedFilteredRank τ 𝓛 φ a t := profile_rank_nonneg τ φ _ _

theorem extended_rank_zero (a : κ → WithTop T) : extendedFilteredRank τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (shifted_lattice_rank_nonneg τ 𝓛 φ a 0)
  rw [extendedFilteredRank, submatrix_zero]
  change τ.r φ (0 : Matrix ρ (κ × 𝓛) ℤ) _ ≤ 0
  simpa only [Matrix.zero_mul, τ.rank_empty_cols_eq_zero] using
    τ.rank_right_mul_le_of_le φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) (κ × 𝓛) ℤ) _ fun i ↦ i.elim0

theorem extended_rank_mul_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    extendedFilteredRank τ 𝓛 φ a (s * t) ≤ extendedFilteredRank τ 𝓛 φ a t := τ.rank_left_mul_le φ s (t.submatrix id Prod.fst) _

/-- Right multiplication by a matrix compatible with the column labels does not increase extended filtered rank. -/
theorem extended_rank_mul_le_left (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : extendedFilteredRank τ 𝓛 φ a (s * t) ≤ extendedFilteredRank τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' ↦
    if ht : t k i ≠ 0 then (exists_fallback_level_mono (h k i ht) m').choose else m'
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
  rw [hm, show g k i m' = _ from dite_eq_left hki]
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
  simp [finsetLevelOrFallback, hl]

end Shukta.FiniteProfileRealization
end
end
end
