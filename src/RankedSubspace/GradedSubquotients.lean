module

public import RankedSubspace.ConstraintRealization
public import Filtration.Valued.MeasuredCells
import Filtration.Valued.ConvolutionMoments
public import Filtration.Valued.OppositePairings

/-! Develops admissible endomorphisms, relative ranks of subquotients, and rank-preserving associated graded maps for finite chains. -/

section
@[expose] public section

open Filter Topology
noncomputable section
namespace Shukta.EndomorphismRankCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem

section Elements
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι : Type} [Fintype ι]

theorem endomorphism_image_mono f {A B : M.Sub ι} (h : A ≤ B) : A.endomorphismImage f ≤ B.endomorphismImage f :=
  (endomorphism_image_preimage_gc f).monotone_l h

theorem endomorphism_image_neg f (A : M.Sub ι) : A.endomorphismImage (-f) = A.endomorphismImage f := by
  refine ext fun y ↦ ?_
  simp only [mem_endomorphism_image_iff]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem endomorphism_image_top_mul_le (f g : M.admissibleEndomorphismAlgebra) :
    (⊤ : M.Sub ι).endomorphismImage (f * g) ≤ (⊤ : M.Sub ι).endomorphismImage f :=
  (endomorphism_image_mul f g ⊤).trans_le (endomorphism_image_mono f le_top)

theorem endomorphism_image_top_eq_bot_iff {f} : (⊤ : M.Sub Unit).endomorphismImage f = ⊥ ↔ f = 0 := by
  refine ⟨fun h ↦ Subtype.ext (LinearMap.ext fun w ↦ ?_), fun h ↦ h ▸ endomorphism_image_zero _⟩
  have hw :=
    subspace_le_iff_mem_imp.1 h.le _ (mem_endomorphism_image_iff.2 ⟨fun _ : Unit ↦ w, mem_subspace_top _, rfl⟩)
  exact congrFun (mem_subspace_bot_iff.1 hw) ()

theorem endomorphism_image_top_eq_pow f :
    (⊤ : M.Sub ι).endomorphismImage f = ((⊤ : M.Sub Unit).endomorphismImage f).pow ι := by
  simpa using endomorphism_image_pow (ι := ι) f ⊤

theorem idempotent_fixes_image_coordinate {e} (he : e * e = e) {x}
    (hx : x ∈ ((⊤ : M.Sub ι).endomorphismImage e).1) i : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := mem_endomorphism_image_iff.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem orthogonal_endomorphism_kills_image {e e'} (h : e * e' = 0) {x}
    (hx : x ∈ ((⊤ : M.Sub ι).endomorphismImage e').1) i : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := mem_endomorphism_image_iff.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

/-- Orthogonal idempotents have disjoint images whose join is the image of their sum. -/
theorem orthogonal_idempotent_images_isCompl {e e' : M.admissibleEndomorphismAlgebra} (he : e * e = e) (hBasisEmbeddingOrPos : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).endomorphismImage (e + e') = (⊤ : M.Sub ι).endomorphismImage e ⊔ (⊤ : M.Sub ι).endomorphismImage e' ∧
      (⊤ : M.Sub ι).endomorphismImage e ⊓ (⊤ : M.Sub ι).endomorphismImage e' = ⊥ := by
  refine ⟨le_antisymm (endomorphism_image_add_le_sup _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine subspace_le_iff_mem_imp.2 fun x hx ↦ ?_
  · exact mem_endomorphism_image_iff.2 ⟨x, mem_subspace_top _, funext fun i ↦ by
      simp [idempotent_fixes_image_coordinate he hx, orthogonal_endomorphism_kills_image h' hx]⟩
  · exact mem_endomorphism_image_iff.2 ⟨x, mem_subspace_top _, funext fun i ↦ by
      simp [idempotent_fixes_image_coordinate hBasisEmbeddingOrPos hx, orthogonal_endomorphism_kills_image h hx]⟩
  · rw [mem_subspace_inf_iff] at hx
    exact mem_subspace_bot_iff.2 (funext fun i ↦
      (idempotent_fixes_image_coordinate he hx.1 i).symm.trans (orthogonal_endomorphism_kills_image h hx.2 i))

theorem inf_endomorphism_kernel_eq_bot {f} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ endomorphismPreimage f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (subspace_le_iff_mem_imp.2 fun x hx ↦ mem_subspace_bot_iff.2 (funext fun i ↦ hf ?_))
  rw [mem_subspace_inf_iff, mem_endomorphism_preimage_iff, mem_subspace_bot_iff] at hx
  simpa using congrFun hx.2 i

/-- A total relation with zero output over zero input is the graph of an admissible endomorphism. -/
theorem exists_admissible_endomorphism_of_graph (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.admissibleEndomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy ↦ by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc hSelectedWitnessEq using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w ↦ c w (.inr ())
      map_add' := fun a b ↦ by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [hSelectedWitnessEq])
      map_smul' := fun r a ↦ by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [hSelectedWitnessEq]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x ↦
    ⟨fun hx ↦ uniq x hx _ (hc _) (hSelectedWitnessEq _).symm, fun hx ↦ by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(hSelectedWitnessEq _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem endomorphism_graph_map_inl_top f : (chosenEndomorphismGraph f).map (reindexMatrix R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (subspace_le_iff_mem_imp.2 fun y _ ↦
    mem_map_reindex_matrix.2 ⟨Sum.elim y fun _ ↦ f.1 (y ()), mem_linear_graph_iff.2 rfl, rfl⟩)

theorem graph_inf_map_inl_eq_sub_kernel f g :
    (chosenEndomorphismGraph f ⊓ chosenEndomorphismGraph g).map (reindexMatrix R Sum.inl) = (⊥ : M.Sub Unit).endomorphismPreimage (f - g) := by
  refine ext fun y ↦ ?_
  rw [mem_map_reindex_matrix, mem_endomorphism_preimage_iff, mem_subspace_bot_iff]
  simp only [mem_subspace_inf_iff, mem_linear_graph_iff]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ ↦ show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy ↦ ⟨Sum.elim y fun _ ↦ f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section RankEstimates
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι : Type} [Fintype ι]

theorem subspace_rank_sup_le_add (A B : M.Sub ι) : subspaceRank (A ⊔ B) ≤ subspaceRank A + subspaceRank B := by
  linarith [subspace_rank_modular A B, subspace_rank_nonneg (A ⊓ B)]

theorem rank_endomorphism_image_le f (S : M.Sub ι) : subspaceRank (M := M) (S.endomorphismImage f) ≤ subspaceRank S := by
  linarith [rank_eq_endomorphism_image_add_kernel f S, subspace_rank_nonneg (S ⊓ endomorphismPreimage f ⊥)]

theorem rank_endomorphism_image_of_injective {f} (hf : Function.Injective f.1) (S : M.Sub ι) :
    subspaceRank (M := M) (S.endomorphismImage f) = subspaceRank S := by
  simpa [inf_endomorphism_kernel_eq_bot hf, subspace_rank_bot] using (rank_eq_endomorphism_image_add_kernel f S).symm

open Sum in
theorem rank_graph_subspace_map_inl {f} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ chosenEndomorphismGraph f) :
    subspaceRank (G.map (reindexMatrix R inl) : M.Sub Unit) = subspaceRank G := by
  have hk : G ⊓ pullbackTensorValuation (reindexMatrix R inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (subspace_le_iff_mem_imp.2 fun x hx ↦ mem_subspace_bot_iff.2 ?_)
    rw [mem_subspace_inf_iff, mem_pullback_reindex_matrix, mem_subspace_bot_iff] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := mem_linear_graph_iff.1 (subspace_le_iff_mem_imp.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [rank_eq_matrix_image_add_kernel (reindexMatrix R inl) G, hk, subspace_rank_bot, add_zero]

theorem endomorphism_graph_rank_eq_unit_rank (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : subspaceRank (M := M) (chosenEndomorphismGraph f) = M.totalValuation := by
  rw [← rank_graph_subspace_map_inl (le_refl (chosenEndomorphismGraph f)), endomorphism_graph_map_inl_top]
  rfl

open Sum in
/-- A relation and its input projection of full unit rank determine an admissible endomorphism. -/
theorem exists_endomorphism_of_full_rank_graph (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : subspaceRank (Γ.map (reindexMatrix R inl) : M.Sub Unit) = M.totalValuation)
    (h₂ : subspaceRank Γ = M.totalValuation) : ∃ f : M.toSubspaceSystem.admissibleEndomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have hKernelCondition : Γ ⊓ pullbackTensorValuation (reindexMatrix R inl) (⊥ : M.Sub Unit) = ⊥ :=
    (eq_of_le_of_rank_ge bot_le (by rw [subspace_rank_bot]; linarith [rank_eq_matrix_image_add_kernel (reindexMatrix R inl) Γ])).symm
  refine exists_admissible_endomorphism_of_graph (M := M.toSubspaceSystem) Γ (fun w ↦ ?_) (fun x hx h0 ↦ ?_)
  · obtain ⟨x, hx, hxw⟩ := mem_map_reindex_matrix.1 (subspace_le_iff_mem_imp.1
      (eq_of_le_of_rank_ge le_top h₁.ge).ge _ (mem_subspace_top fun _ : Unit ↦ w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := subspace_le_iff_mem_imp.1 hKernelCondition.le x
      (mem_subspace_inf_iff.2 ⟨hx, mem_pullback_reindex_matrix.2 (mem_subspace_bot_iff.2 (funext fun _ ↦ h0))⟩)
    exact congrFun (mem_subspace_bot_iff.1 hx') _

theorem graph_dist_eq_rank_image_sub (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : ContinuousValuedLattice.valuationDistance (L := M.Sub (Unit ⊕ Unit)) (chosenEndomorphismGraph f) (chosenEndomorphismGraph g) =
    2 * subspaceRank ((⊤ : M.Sub Unit).endomorphismImage (f - g) : M.Sub Unit) := by
  have hA := graph_inf_map_inl_eq_sub_kernel f g ▸ rank_graph_subspace_map_inl (G := chosenEndomorphismGraph f ⊓ chosenEndomorphismGraph g) inf_le_left
  have hk := rank_eq_endomorphism_image_add_kernel (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : subspaceRank (⊤ : M.Sub Unit) = M.totalValuation := rfl
  rw [ContinuousValuedLattice.valuationDistance, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]
  linarith [subspace_rank_modular (chosenEndomorphismGraph f) (chosenEndomorphismGraph g), endomorphism_graph_rank_eq_unit_rank f, endomorphism_graph_rank_eq_unit_rank g]


theorem exists_limit_of_valuation_cauchy (f : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, subspaceRank (Sub.endomorphismImage (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubspaceSystem.admissibleEndomorphismAlgebra,
      Tendsto (fun n ↦ subspaceRank (Sub.endomorphismImage (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := ContinuousValuedLattice.exists_limit_of_valuation_cauchy (fun n ↦ (chosenEndomorphismGraph (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε ↦ by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn ↦ by simp only [graph_dist_eq_rank_image_sub]; linarith [hN m hm n hn]⟩
  have hm : subspaceRank (⊤ : M.Sub Unit) = M.totalValuation := rfl
  have hd : ∀ n, |M.totalValuation - subspaceRank Γ| ≤ ContinuousValuedLattice.valuationDistance (L := M.Sub (Unit ⊕ Unit)) (chosenEndomorphismGraph (f n)) Γ :=
    fun n ↦ by simpa [lattice_val_eq_subspace_rank, endomorphism_graph_rank_eq_unit_rank] using ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance (chosenEndomorphismGraph (f n)) Γ
  have hd' : ∀ n, M.totalValuation - subspaceRank (Γ.map (reindexMatrix R Sum.inl) : M.Sub Unit) ≤
      ContinuousValuedLattice.valuationDistance (L := M.Sub (Unit ⊕ Unit)) (chosenEndomorphismGraph (f n)) Γ := fun n ↦ by
    have h1 := lattice_dist_matrix_map_le (reindexMatrix R Sum.inl) (chosenEndomorphismGraph (f n)) Γ
    rw [endomorphism_graph_map_inl_top, valuation_distance_eq_sub_of_le le_top] at h1
    linarith
  have e₂ : subspaceRank Γ = M.totalValuation := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : subspaceRank (Γ.map (reindexMatrix R Sum.inl) : M.Sub Unit) = M.totalValuation :=
    le_antisymm (subspace_rank_mono le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := exists_endomorphism_of_full_rank_graph Γ e₁ e₂
  have hChosenGraphEq : chosenEndomorphismGraph g = Γ := ext fun x ↦ by rw [mem_linear_graph_iff, hg]
  exact ⟨g, by simpa [← hChosenGraphEq, graph_dist_eq_rank_image_sub] using hΓ.div_const 2⟩
end RankEstimates

end Shukta.EndomorphismRankCalculus
end
open MeasureTheory
noncomputable section
namespace Shukta.EndomorphismRankCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem

variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : MeasuredLatticeCells Ω (M.Sub Unit))



section MeasurableCellIdempotents
variable {C} {e : Set Ω → M.toSubspaceSystem.admissibleEndomorphismAlgebra} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.endomorphismImage (e E) ⊤ = C.cell E ∧ Sub.endomorphismImage (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he






end MeasurableCellIdempotents

end Shukta.EndomorphismRankCalculus
open scoped NNReal
namespace Shukta.EndomorphismRankCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem MetricCone

variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open ValuedFiltration in
theorem replicate_filtration_joint_measure (x y : M.F) :
    jointSlopeMeasure (replicateFiltration ι x) (replicateFiltration ι y) = (Fintype.card ι : ℝ≥0) • jointSlopeMeasure x y := by
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [replicate_filtration_step, replicate_filtration_step, ← subspace_coordinate_power_inf, lattice_val_eq_subspace_rank, subspace_rank_pow_eq_card_mul, ← lattice_val_eq_subspace_rank, ← joint_slope_real_Ici_prod_Ici]
  simp

theorem replicate_filtration_slope_measure (x : M.F) : (replicateFiltration ι x).slopeMeasure = (Fintype.card ι : ℝ≥0) • x.slopeMeasure := by
  simp only [ValuedFiltration.slopeMeasure, replicate_filtration_joint_measure]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem replicate_filtration_first_moment (x : M.F) : (replicateFiltration ι x).slopeMoment = Fintype.card ι * x.slopeMoment := by
  simp only [ValuedFiltration.slopeMoment, replicate_filtration_slope_measure, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

open ValuedFiltration in
theorem replicate_filtration_convolution (x y : M.F) : replicateFiltration ι (x ⊞₂ y) = replicateFiltration ι x ⊞₂ replicateFiltration ι y := by
  refine (box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) ?_).symm
  · rw [replicate_filtration_step, replicate_filtration_step, replicate_filtration_step, ← subspace_coordinate_power_inf]
    exact subspace_coordinate_power_mono (step_inf_le_box_step_add x y a b)
  · rw [replicate_filtration_first_moment, replicate_filtration_first_moment, replicate_filtration_first_moment, slope_moment_box_add, mul_add]

open ValuedFiltration in
theorem replicate_filtration_zero : replicateFiltration ι (0 : M.F) = 0 := by
  refine eq_of_step_eq_on_dense dense_univ fun a _ ↦ ?_
  rw [replicate_filtration_step, zero_filtration_step, zero_filtration_step]
  split_ifs <;> simp

open ValuedFiltration in
theorem opposite_replicate_filtration {x x' : M.F} (h : IsOppositeFiltration x x') : IsOppositeFiltration (replicateFiltration ι x) (replicateFiltration ι x') := by
  unfold IsOppositeFiltration at *
  rw [← replicate_filtration_convolution, h, replicate_filtration_zero]

theorem replicate_filtration_unit (x : M.F) : replicateFiltration Unit x = x :=
  ValuedFiltration.eq_of_step_eq_on_dense dense_univ fun a _ ↦ by rw [replicate_filtration_step, subspace_pow_unit_eq]

/-- Compatibility with replicated opposite filtrations is characterized uniformly by stability under a set of admissible endomorphisms. -/
theorem exists_endomorphisms_for_compatibility {x x' : M.F} (h : ValuedFiltration.IsOppositeFiltration x x') : ∃ E : Set M.toSubspaceSystem.admissibleEndomorphismAlgebra,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ValuedFiltration.IsSplitElement (replicateFiltration ι x) (replicateFiltration ι x') S ↔ ∀ e ∈ E, S.endomorphismImage e ≤ S := by
  refine ⟨{e | ∃ a, x.slopeMeasure {a} = 0 ∧ e * e = e ∧ endomorphismImage e ⊤ = x.step a ∧
    endomorphismImage (1 - e) ⊤ = x'.step (-a)}, fun ι _ S ↦ ?_⟩
  rw [(opposite_replicate_filtration h).is_split_element_iff_step_decomposition]
  simp only [replicate_filtration_slope_measure, replicate_filtration_step]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [endomorphism_stable_iff_idempotent_split he, endomorphism_image_top_eq_pow, endomorphism_image_top_eq_pow (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.slopeMeasure {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := exists_idempotent_of_isCompl (h.isCompl_steps_of_atomless_level h0)
      have := (endomorphism_stable_iff_idempotent_split he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [endomorphism_image_top_eq_pow, endomorphism_image_top_eq_pow (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y ↦ ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

open ValuedFiltration in
theorem replicated_compatibility_matrix_map {x x' : M.F} (h : IsOppositeFiltration x x') t {S}
    (hS : IsSplitElement (replicateFiltration ι x) (replicateFiltration ι x') S) :
    IsSplitElement (replicateFiltration κ x) (replicateFiltration κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := exists_endomorphisms_for_compatibility h
  refine (hE κ _).2 fun e he ↦ ?_
  rw [endomorphism_image_matrix_map_comm]
  exact subspace_map_mono t ((hE ι S).1 hS e he)

open ValuedFiltration in
theorem replicated_compatibility_matrix_comap {x x' : M.F} (h : IsOppositeFiltration x x') t {S}
    (hS : IsSplitElement (replicateFiltration κ x) (replicateFiltration κ x') S) :
    IsSplitElement (replicateFiltration ι x) (replicateFiltration ι x') (S.pullbackTensorValuation t) := by
  obtain ⟨E, hE⟩ := exists_endomorphisms_for_compatibility h
  refine (hE ι _).2 fun e he ↦ ?_
  have hS' := (hE κ S).1 hS e he
  rw [subspace_le_iff_coe_le]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_endomorphism_image_iff.1 hy
  rw [mem_subspace_pullback] at hz ⊢
  have hc : generated_subspace_action _ t (fun i ↦ e.1 (z i)) = fun k ↦ e.1 (generated_subspace_action _ t z k) := by
    funext k
    simp [generated_subspace_action_apply, map_sum, map_smul]
  rw [hc]
  exact subspace_le_iff_coe_le.1 hS' (mem_endomorphism_image_iff.2 ⟨_, hz, rfl⟩)

open ValuedFiltration in
/-- Compatibility of the generators with opposite filtrations extends to every generated subspace after replication. -/
theorem replicated_compatibility_of_generated {x x' : M.F} (h : IsOppositeFiltration x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, IsSplitElement x x' U)
    {S : M.Sub ι} (hS : IsGeneratedSubspace 𝒰 ι S) : IsSplitElement (replicateFiltration ι x) (replicateFiltration ι x') S := by
  induction hS with
  | @gen U hU => rw [replicate_filtration_unit, replicate_filtration_unit]; exact h𝒰 U hU
  | bot ι => exact (opposite_replicate_filtration h).split_elements_form_closed_sublattice.1
  | inf _ _ ha hb => exact (opposite_replicate_filtration h).split_elements_form_closed_sublattice.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (opposite_replicate_filtration h).split_elements_form_closed_sublattice.2.2.1 ha hb
  | map t _ ha => exact replicated_compatibility_matrix_map h t ha
  | comap t _ hb => exact replicated_compatibility_matrix_comap h t hb

end Shukta.EndomorphismRankCalculus
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι : Type} [Fintype ι]
open MetricCone
open SubspaceSystem in
/-- At an atom-free cutoff of opposite filtrations, an admissible idempotent and its complement have images equal to the two cutoff subspaces. -/
theorem exists_idempotent_of_opposite_steps {x x' : M.F} (h : ValuedFiltration.IsOppositeFiltration x x') a (ha : x.slopeMeasure {a} = 0) :
    ∃ e : M.toSubspaceSystem.admissibleEndomorphismAlgebra, e * e = e ∧ Sub.endomorphismImage e ⊤ = x.step a ∧
      Sub.endomorphismImage (1 - e) ⊤ = x'.step (-a) :=
  exists_idempotent_of_isCompl (h.isCompl_steps_of_atomless_level ha)
theorem is_split_along_iff_pairing_sum_zero {x x' : M.F} (h : ValuedFiltration.IsOppositeFiltration x x') (_hm : x.slopeMoment = 0) S :
    ValuedFiltration.IsSplitElement x x' S ↔
    ∀ a, x.slopeMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.is_split_element_iff_step_decomposition S
/-- Measures an endomorphism by the rank of its image on the full unit-coordinate space. -/
def endomorphismRank f := subspaceRank (SubspaceSystem.Sub.endomorphismImage f (⊤ : M.Sub Unit))
theorem endomorphism_rank_nonneg (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : 0 ≤ endomorphismRank f := ENNReal.toReal_nonneg
theorem endomorphism_rank_eq_zero_iff {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} : endomorphismRank f = 0 ↔ f = 0 := by
  rw [endomorphismRank, ← EndomorphismRankCalculus.endomorphism_image_top_eq_bot_iff]
  exact ⟨fun h ↦ of_not_not fun hSideCondition ↦
    (strictMono_subspace_rank (bot_lt_iff_ne_bot.2 hSideCondition)).ne (subspace_rank_bot.trans h.symm), fun h ↦ by rw [h, subspace_rank_bot]⟩
theorem endomorphism_rank_add_le (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismRank (f + g) ≤ endomorphismRank f + endomorphismRank g :=
  (strictMono_subspace_rank.monotone (SubspaceSystem.Sub.endomorphism_image_add_le_sup f g ⊤)).trans (EndomorphismRankCalculus.subspace_rank_sup_le_add _ _)
theorem endomorphism_rank_neg (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismRank (-f) = endomorphismRank f :=
  congrArg subspaceRank (EndomorphismRankCalculus.endomorphism_image_neg f ⊤)
theorem endomorphism_rank_mul_le_factors (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismRank (f * g) ≤ endomorphismRank f ∧ endomorphismRank (f * g) ≤ endomorphismRank g := by
  refine ⟨strictMono_subspace_rank.monotone (EndomorphismRankCalculus.endomorphism_image_top_mul_le f g), ?_⟩
  rw [endomorphismRank, endomorphismRank, SubspaceSystem.Sub.endomorphism_image_mul]
  exact EndomorphismRankCalculus.rank_endomorphism_image_le f _
theorem endomorphism_rank_add_of_orthogonal {e e' : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (he : e * e = e) (hBasisEmbeddingOrPos : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : endomorphismRank (e + e') = endomorphismRank e + endomorphismRank e' := by
  obtain ⟨hs, hi⟩ := EndomorphismRankCalculus.orthogonal_idempotent_images_isCompl (ι := Unit) he hBasisEmbeddingOrPos h h'
  have hm := subspace_rank_modular (SubspaceSystem.Sub.endomorphismImage e (⊤ : M.Sub Unit)) (SubspaceSystem.Sub.endomorphismImage e' ⊤)
  rw [hi, subspace_rank_bot, add_zero] at hm
  rw [endomorphismRank, hs, hm, endomorphismRank, endomorphismRank]
/-- Every sequence of admissible endomorphisms that is Cauchy in the image-rank metric converges to an admissible endomorphism. -/
theorem exists_endomorphism_rank_limit (f : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, subspaceRank (SubspaceSystem.Sub.endomorphismImage (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubspaceSystem.admissibleEndomorphismAlgebra,
      Tendsto (fun n ↦ subspaceRank (SubspaceSystem.Sub.endomorphismImage (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  EndomorphismRankCalculus.exists_limit_of_valuation_cauchy f h
/-- A family with summable ranks has a limit of finite partial sums in the rank metric. -/
theorem exists_rank_limit_of_summable_family {J} (f : J → M.toSubspaceSystem.admissibleEndomorphismAlgebra) (h : Summable fun j ↦ endomorphismRank (f j)) :
    ∃ g : M.toSubspaceSystem.admissibleEndomorphismAlgebra, Tendsto (fun s : Finset J ↦ endomorphismRank (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.toSubspaceSystem.admissibleEndomorphismAlgebra := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := endomorphismRank, map_zero' := endomorphism_rank_eq_zero_iff.2 rfl, add_le' := endomorphism_rank_add_le, neg' := endomorphism_rank_neg }
  have : CompleteSpace M.toSubspaceSystem.admissibleEndomorphismAlgebra := Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    (exists_endomorphism_rank_limit u fun ε hε ↦ (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn ↦
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg ↦
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem exists_hom_of_endomorphism_unit (f : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) :
    ∃ φ : M.toSubspaceSystem.Hom M.toSubspaceSystem, IsRankPreservingHom φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.endomorphismImage f.1 := by
  obtain ⟨φ, hφ⟩ := SubspaceSystem.exists_hom_of_endomorphism_unit f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w ↦ congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A ↦ by rw [hφ]; exact EndomorphismRankCalculus.rank_endomorphism_image_of_injective hl.injective A, hφ⟩
open ValuedFiltration in
theorem replicated_compatibility_of_generated {x x' : M.F} (h : IsOppositeFiltration x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, IsSplitElement x x' U)
    {S : M.Sub ι} (hS : SubspaceSystem.IsGeneratedSubspace 𝒰 ι S) : IsSplitElement (replicateFiltration ι x) (replicateFiltration ι x') S :=
  EndomorphismRankCalculus.replicated_compatibility_of_generated h h𝒰 hS
theorem replicate_filtration_unit (x : M.F) : replicateFiltration Unit x = x := EndomorphismRankCalculus.replicate_filtration_unit x
end RankedSubspaceSystem

end Shukta
end
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.RankedSubquotientCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι ι' κ J : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
/-- Replicates a matrix action on each slice by taking the Kronecker product with an identity matrix. -/
abbrev matrixWithIdentityFactor (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem matrix_identity_factor_action (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    generated_subspace_action M.W (matrixWithIdentityFactor κ t) x = fun p ↦ generated_subspace_action M.W t (fun i ↦ x (i, p.2)) p.1 := by
  classical
  funext p
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem product_subspace_map_kronecker (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.indexedSubspaceProduct Y).map (matrixWithIdentityFactor J t) = Sub.indexedSubspaceProduct fun j ↦ (Y j).map t := by
  ext x
  simp only [mem_subspace_map, mem_indexed_subspace_product, matrix_identity_factor_action]
  refine ⟨fun ⟨y, hy, e⟩ j ↦ ⟨_, hy j, e ▸ rfl⟩, fun h ↦ ?_⟩
  choose y hy hyx using h
  exact ⟨fun p ↦ y p.2 p.1, hy, funext fun p ↦ congrFun (hyx p.2) p.1⟩

theorem product_subspace_comap_kronecker (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.indexedSubspaceProduct Y).pullbackTensorValuation (matrixWithIdentityFactor J t) = Sub.indexedSubspaceProduct fun j ↦ (Y j).pullbackTensorValuation t := by
  ext x
  simp only [mem_subspace_pullback, mem_indexed_subspace_product, matrix_identity_factor_action]


theorem subspace_pow_sum (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).degree_direct_sum_of_generated (U.pow κ) := by
  ext x
  simp only [mem_subspace_coordinate_power, mem_subspace_direct_sum, Sum.forall]

omit [Fintype ι] in
theorem selector_equiv_mul_symm [DecidableEq ι] (e : ι ≃ κ) : reindexMatrix R e * reindexMatrix R e.symm = 1 := by
  rw [reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id]

theorem subspace_comap_equiv_eq_map_symm (e : ι ≃ κ) (A : M.Sub ι) : A.pullbackTensorValuation (reindexMatrix R e) = A.map (reindexMatrix R e.symm) := by
  classical
  exact (Sub.subspace_map_eq_pullback_inverse (by simpa using selector_equiv_mul_symm (R := R) e.symm) (selector_equiv_mul_symm e) A).symm

theorem subspace_comap_equiv_symm (e : ι ≃ κ) (A : M.Sub ι) :
    (A.pullbackTensorValuation (reindexMatrix R e)).pullbackTensorValuation (reindexMatrix R e.symm) = A := by
  classical
  simp [Sub.subspace_pullback_pullback_eq_mul, selector_equiv_mul_symm]

theorem subspace_comap_equiv_le_iff (e : ι ≃ κ) {A B : M.Sub ι} : A.pullbackTensorValuation (reindexMatrix R e) ≤ B.pullbackTensorValuation (reindexMatrix R e) ↔ A ≤ B :=
  ⟨fun h ↦ by simpa [subspace_comap_equiv_symm] using Sub.subspace_pullback_mono (reindexMatrix R e.symm) h, Sub.subspace_pullback_mono _⟩

/-- Transports an admissible subspace along an equivalence of coordinate types. -/
def reindexSubspace (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.pullbackTensorValuation (reindexMatrix R e)
  invFun B := B.pullbackTensorValuation (reindexMatrix R e.symm)
  left_inv := fun A ↦ subspace_comap_equiv_symm e A
  right_inv := fun B ↦ by simpa using subspace_comap_equiv_symm e.symm B
  map_rel_iff' := subspace_comap_equiv_le_iff e

theorem mem_reindexed_subspace_iff {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (reindexSubspace e A).1 ↔ (fun i ↦ x (e i)) ∈ A.1 :=
  Sub.mem_pullback_reindex_matrix

theorem rel_reindex_subspace (N : RelativeRankSubspaceSystem.{u} R) (e : ι ≃ κ) A B :
    N.rel (reindexSubspace e A) (reindexSubspace e B) = N.rel A B := by
  classical
  simpa [reindexSubspace, subspace_comap_equiv_eq_map_symm] using N.rel_matrix_map_of_left_inverse (selector_equiv_mul_symm e) A B

def up ι [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := reindexSubspace (Equiv.prodPUnit ι).symm
theorem mem_insert_unit_coordinate_iff {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i ↦ x (i, ())) ∈ A.1 := mem_reindexed_subspace_iff
theorem insert_unit_coordinate_eq_product (A : M.Sub ι) : up ι A = Sub.indexedSubspaceProduct fun _ : Unit ↦ A := by
  ext x
  rw [mem_insert_unit_coordinate_iff, mem_indexed_subspace_product]
  exact ⟨fun h _ ↦ h, fun h ↦ h ()⟩
theorem insert_unit_coordinate_pow (U : M.Sub Unit) : up ι (U.pow ι) = U.replicateSubspace ι := by
  ext x
  rw [mem_insert_unit_coordinate_iff, mem_subspace_coordinate_power, Sub.mem_replicate_subspace_iff]
theorem insert_unit_coordinate_matrix_map (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (matrixWithIdentityFactor Unit t) := by
  rw [insert_unit_coordinate_eq_product, insert_unit_coordinate_eq_product, product_subspace_map_kronecker]
theorem insert_unit_coordinate_matrix_comap (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.pullbackTensorValuation t) = (up ι' A).pullbackTensorValuation (matrixWithIdentityFactor Unit t) := by
  rw [insert_unit_coordinate_eq_product, insert_unit_coordinate_eq_product, product_subspace_comap_kronecker]
theorem rel_insert_unit_coordinate (N : RelativeRankSubspaceSystem.{u} R) (A B : N.toSubspaceSystem.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B :=
  rel_reindex_subspace N _ A B

/-- Combines component subspaces into a product with an added unit coordinate. -/
def unitPaddedProduct (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  reindexSubspace ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.indexedSubspaceProduct Y)
theorem mem_unit_padded_product_iff {Y : J → M.Sub ι} {x} : x ∈ (unitPaddedProduct Y).1 ↔ ∀ j, (fun i ↦ x (i, (), j)) ∈ (Y j).1 :=
  mem_reindexed_subspace_iff.trans mem_indexed_subspace_product
theorem unit_padded_product_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : unitPaddedProduct Y ≤ unitPaddedProduct Z :=
  (reindexSubspace _).monotone (Sub.indexed_subspace_product_mono h)
theorem unit_product_pow_eq_replicate (U : J → M.Sub Unit) : (unitPaddedProduct fun j ↦ (U j).pow ι) = (Sub.indexedSubspaceProduct U).replicateSubspace ι := by
  ext x
  simp only [mem_unit_padded_product_iff, Sub.mem_replicate_subspace_iff, mem_subspace_coordinate_power, mem_indexed_subspace_product]
  exact forall_comm
theorem rel_unit_product_eq_sum (N : RelativeRankSubspaceSystem.{u} R) (Y Z : J → N.toSubspaceSystem.Sub ι) :
    N.rel (unitPaddedProduct Y) (unitPaddedProduct Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [unitPaddedProduct, unitPaddedProduct, rel_reindex_subspace, RelativeRankSubspaceSystem.rel_product_eq_sum]
theorem unit_product_map_matrix_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (unitPaddedProduct Y).map (matrixWithIdentityFactor (Unit × J) t) ≤ unitPaddedProduct fun j ↦ (Y j).map t := by
  refine Sub.subspace_le_iff_coe_le.2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  exact mem_unit_padded_product_iff.2 fun j ↦ mem_subspace_map.2 ⟨_, mem_unit_padded_product_iff.1 hx j, by rw [matrix_identity_factor_action]⟩

private theorem matrix_map_pow_le t (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow ι' := by
  refine Sub.subspace_le_iff_coe_le.2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  refine mem_subspace_coordinate_power.2 fun k ↦ ?_
  have e : (fun _ : Unit ↦ generated_subspace_action M.W t x k) = ∑ i, t k i • fun _ : Unit ↦ x i := by
    funext; simp [generated_subspace_action_apply, Finset.sum_apply]
  exact e ▸ U.1.sum_mem fun i _ ↦ U.1.smul_mem _ (mem_subspace_coordinate_power.1 hx i)

theorem matrix_map_clamp_le t S (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.subspace_map_sup]
  exact sup_le_sup
    (le_inf (subspace_map_mono _ inf_le_left) ((subspace_map_mono _ inf_le_right).trans (matrix_map_pow_le t a)))
    (matrix_map_pow_le t b)

theorem direct_sum_clamp_eq_clamp_direct_sum S T (a b : M.Sub Unit) : S.degree_direct_sum_of_generated T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).degree_direct_sum_of_generated (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [subspace_pow_sum, subspace_pow_sum, generated_direct_sum_inf, ← generated_direct_sum_sup]

open RankedSubspaceSystem in
theorem rel_clamp_toReal_eq_rank_sub {N : RankedSubspaceSystem.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = subspaceRank (S ⊓ a) - subspaceRank (S ⊓ b) := by
  have e : S ⊓ a ⊓ b = S ⊓ a ⊓ (S ⊓ b) := by rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [RelativeRankSubspaceSystem.rel_sup_right_eq, RelativeRankSubspaceSystem.rel_eq_of_inf_eq _ e, rel_toReal_eq_rank_sub_of_le (inf_le_inf_left _ h)]

section FourCycleFactorData
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem subquotient_lift_le_replicated_upper (S : (subquotientSystem A B hBA).Sub ι) : subquotientLift S ≤ A.replicateSubspace ι :=
  (subquotient_lift_le_iff.2 le_top).trans_eq subquotient_lift_top
theorem replicated_lower_le_subquotient_lift (S : (subquotientSystem A B hBA).Sub ι) : B.replicateSubspace ι ≤ subquotientLift S :=
  subquotient_lift_bot.symm.trans_le (subquotient_lift_le_iff.2 bot_le)
theorem subquotient_lift_project_of_mem_Icc {X} (h₁ : B.replicateSubspace ι ≤ X) (h₂ : X ≤ A.replicateSubspace ι) :
    subquotientLift (subquotientProject hBA X) = X := by
  rw [subquotient_lift_project_eq_clamp, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_lift_direct_sum_iff {S : (subquotientSystem A B hBA).Sub ι} {T : (subquotientSystem A B hBA).Sub ι'} {x} :
    x ∈ (subquotientLift (S.degree_direct_sum_of_generated T)).1 ↔
      (fun p ↦ x (.inl p.1, p.2)) ∈ (subquotientLift S).1 ∧
        (fun p ↦ x (.inr p.1, p.2)) ∈ (subquotientLift T).1 := by
  refine ⟨fun ⟨h, hS⟩ ↦ ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ ↦
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.mem_subspace_direct_sum.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := Sub.mem_subspace_direct_sum.1 hS
  exact ⟨⟨fun i ↦ h (.inl i), hS'.1⟩, ⟨fun i ↦ h (.inr i), hS'.2⟩⟩
end FourCycleFactorData

theorem lift_unit_subquotient_eq_clamp {a b} (h : b ≤ a) (S : M.Sub ι) :
    subquotientLift (subquotientProject h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [subquotient_lift_project_eq_clamp, OrderIso.map_sup, OrderIso.map_inf, insert_unit_coordinate_pow, insert_unit_coordinate_pow]

end Shukta.RankedSubquotientCalculus
end
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.RankedSubquotientCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub
variable {R : Type} [CommRing R]

theorem is_relative_rank_smul (M : RelativeRankSubspaceSystem.{u} R) (c : ℝ≥0) :
    IsRelativeRank M.toSubspaceSystem fun A B ↦ c * M.rel A B where
  rel_eq_zero_of_le h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  rel_eq_rel_inf_right A B := by rw [M.rel_eq_rel_inf_right]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem iSup_ne_top_of_smul_iSup_ne_top {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' ↦ h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

open ENNReal in
/-- Positive scaling preserves strictness, completeness and finiteness of a ranked system's relative rank. -/
theorem is_finite_complete_rel_rank_smul (M : RankedSubspaceSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily M.toSubspaceSystem (fun A B ↦ c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs ↦ ?_, fun A hA hs ↦ ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (iSup_ne_top_of_smul_iSup_ne_top hc hs)
      exact ⟨B, fun n ↦ by simp [h₁ n], by simpa using Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (iSup_ne_top_of_smul_iSup_ne_top hc hs)
      exact ⟨B, fun n ↦ by simp [h₁ n], by simpa using Tendsto.const_mul h₂ (by simp)⟩
  fin := mul_ne_top coe_ne_top M.fin

section FourCycleFactorData
variable {κ : Type} [Fintype κ]

/-- Pulling relative rank back along the subquotient lift gives a relative rank on the quotient system. -/
theorem is_relative_rank_subquotient (M : RelativeRankSubspaceSystem.{u} R) (A B : M.toSubspaceSystem.Sub κ) (hBA : B ≤ A) :
    IsRelativeRank (subquotientSystem A B hBA) fun S T ↦ M.rel (subquotientLift S) (subquotientLift T) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le (subquotient_lift_le_iff.mpr h)
  rel_eq_rel_inf_right S T := by rw [subquotient_lift_inf, M.rel_eq_rel_inf_right]
  rel_add h₁ h₂ := M.rel_add (subquotient_lift_le_iff.mpr h₁) (subquotient_lift_le_iff.mpr h₂)
  rel_map t S T := by
    rw [subquotient_lift_sup, subquotient_lift_map, sup_assoc, sup_eq_right.mpr (replicated_lower_le_subquotient_lift T), M.rel_map,
      subquotient_lift_comap, ← M.rel_eq_rel_inf_right _ (_ ⊓ A.replicateSubspace _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (subquotient_lift_le_replicated_upper S), M.rel_eq_rel_inf_right]

/-- A bounded subquotient of a complete strict system carries a finite complete relative rank from its ambient lifts. -/
theorem is_finite_complete_rel_rank_subquotient (M : CompleteRelativeRankSystem.{u} R) (A B : M.toSubspaceSystem.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily (subquotientSystem A B hBA) (fun S T ↦ M.rel (subquotientLift S) (subquotientLift T)) h') where
  strict hST := subquotient_lift_le_iff.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs ↦ ?_, fun {ι} _ S hS hs ↦ ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n ↦ subquotientLift (S n)) (fun m n hmn ↦ subquotient_lift_le_iff.mpr (hS hmn)) hs
      have hle n : subquotientLift (S n) ≤ X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (subquotient_lift_le_replicated_upper _))
      have hX : X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι ≤ X :=
        sup_le inf_le_left ((replicated_lower_le_subquotient_lift (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨subquotientProject hBA X, fun n ↦ ?_, ?_⟩ <;> simp only [subquotient_lift_project_eq_clamp]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ ↦ zero_le)
          fun n ↦ le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n ↦ subquotientLift (S n)) (fun m n hmn ↦ subquotient_lift_le_iff.mpr (hS hmn)) hs
      have hle n : X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι ≤ subquotientLift (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (replicated_lower_le_subquotient_lift _)
      have hX : X ≤ X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (subquotient_lift_le_replicated_upper _)))
      refine ⟨subquotientProject hBA X, fun n ↦ ?_, ?_⟩ <;> simp only [subquotient_lift_project_eq_clamp]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ ↦ zero_le)
          fun n ↦ le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.toSubspaceSystem.Sub κ) : reindexSubspace (Equiv.punitProd κ).symm C = C.replicateSubspace Unit := by
      ext x
      rw [mem_reindexed_subspace_iff, Sub.mem_replicate_subspace_iff]
      exact ⟨fun hx _ ↦ hx, fun hx ↦ hx ()⟩
    simpa only [subquotient_lift_top, subquotient_lift_bot, ← e, rel_reindex_subspace]
end FourCycleFactorData

section Pi
variable {J ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → SubspaceSystem.{u} R}





end Comp

variable [Fintype J]



end Pi

end Shukta.RankedSubquotientCalculus
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R]
theorem is_relative_rank_smul (M : RankedSubspaceSystem.{u} R) (c : ℝ≥0) : IsRelativeRank M.toSubspaceSystem fun A B ↦ c * M.rel A B :=
  RankedSubquotientCalculus.is_relative_rank_smul M.toRelativeRankSubspaceSystem c
theorem is_finite_complete_rel_rank_smul (M : RankedSubspaceSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily M.toSubspaceSystem (fun A B ↦ c * M.rel A B) (is_relative_rank_smul M c)) :=
  RankedSubquotientCalculus.is_finite_complete_rel_rank_smul M c hc _
/-- Rescales a ranked system's relative rank by a nonzero nonnegative scalar. -/
def rescaleRank (M : RankedSubspaceSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : RankedSubspaceSystem.{u} R :=
  ofSubspaceFamily (RelativeRankSubspaceSystem.ofSubspaceFamily M.toSubspaceSystem (fun A B ↦ c * M.rel A B) (is_relative_rank_smul M c))
    (is_finite_complete_rel_rank_smul M c hc)
theorem rank_rescaled_system (M : RankedSubspaceSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι} [Fintype ι] (S : M.Sub ι) :
    subspaceRank (M := M.rescaleRank c hc) S = c * subspaceRank S :=
  ENNReal.toReal_mul.trans (congrArg (· * _) (ENNReal.coe_toReal c))
end RankedSubspaceSystem

namespace CompleteRelativeRankSystem
variable {R : Type} [CommRing R] (M : CompleteRelativeRankSystem.{u} R) {κ : Type} [Fintype κ] (A B : M.toSubspaceSystem.Sub κ)
  (hBA : B ≤ A)
open SubspaceSystem in
theorem is_relative_rank_subquotient : IsRelativeRank (subquotientSystem A B hBA) fun S T ↦
    M.rel (⟨quotientLiftSubmodule A B S.1, S.2⟩ : M.toSubspaceSystem.Sub (_ × κ)) ⟨quotientLiftSubmodule A B T.1, T.2⟩ :=
  RankedSubquotientCalculus.is_relative_rank_subquotient M.toRelativeRankSubspaceSystem A B hBA
open SubspaceSystem in
theorem is_finite_complete_rel_rank_subquotient (h : M.rel A B ≠ ∞) : IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily (subquotientSystem A B hBA) (fun S T ↦
    M.rel (⟨quotientLiftSubmodule A B S.1, S.2⟩ : M.toSubspaceSystem.Sub (_ × κ)) ⟨quotientLiftSubmodule A B T.1, T.2⟩)
    (is_relative_rank_subquotient M A B hBA)) :=
  RankedSubquotientCalculus.is_finite_complete_rel_rank_subquotient M A B hBA h _
def subquotientSystem (h : M.rel A B ≠ ∞) : RankedSubspaceSystem.{u} R := RankedSubspaceSystem.ofSubspaceFamily (RelativeRankSubspaceSystem.ofSubspaceFamily (SubspaceSystem.subquotientSystem A B hBA) (fun S T ↦
    M.rel (⟨SubspaceSystem.quotientLiftSubmodule A B S.1, S.2⟩ : M.toSubspaceSystem.Sub (_ × κ)) ⟨SubspaceSystem.quotientLiftSubmodule A B T.1, T.2⟩)
    (is_relative_rank_subquotient M A B hBA))
  (is_finite_complete_rel_rank_subquotient M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.subquotientSystem A B hBA h).Sub ι) := SubspaceSystem.subquotientLift (hBA := hBA) S
def transportData hBA h (X : M.toSubspaceSystem.Sub (ι × κ)) : (M.subquotientSystem A B hBA h).Sub ι :=
  SubspaceSystem.subquotientProject hBA X
theorem subquotient_rel_eq_lift_rel (S T : (M.subquotientSystem A B hBA h).Sub ι) :
    (M.subquotientSystem A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem ranked_lift_le_iff {S T : (M.subquotientSystem A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := SubspaceSystem.subquotient_lift_le_iff
theorem injective_ranked_lift : Function.Injective (lift : (M.subquotientSystem A B hBA h).Sub ι → _) :=
  fun _ _ e ↦ le_antisymm (ranked_lift_le_iff.1 e.le) (ranked_lift_le_iff.1 e.ge)
theorem ranked_lift_inf (S T : (M.subquotientSystem A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T :=
  SubspaceSystem.subquotient_lift_inf S T
theorem ranked_lift_sup (S T : (M.subquotientSystem A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T :=
  SubspaceSystem.subquotient_lift_sup S T
theorem ranked_lift_top : lift (⊤ : (M.subquotientSystem A B hBA h).Sub ι) = A.replicateSubspace ι := SubspaceSystem.subquotient_lift_top
theorem ranked_lift_bot : lift (⊥ : (M.subquotientSystem A B hBA h).Sub ι) = B.replicateSubspace ι := SubspaceSystem.subquotient_lift_bot
open Classical in
theorem ranked_lift_matrix_map (t : Matrix ι' ι R) (S : (M.subquotientSystem A B hBA h).Sub ι) :
    lift (S.map t : (M.subquotientSystem A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.replicateSubspace ι' := SubspaceSystem.subquotient_lift_map t S
open Classical in
theorem ranked_lift_matrix_comap (t : Matrix ι' ι R) (S : (M.subquotientSystem A B hBA h).Sub ι') :
    lift (S.pullbackTensorValuation t : (M.subquotientSystem A B hBA h).Sub ι) =
    (lift S).pullbackTensorValuation (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.replicateSubspace ι :=
  SubspaceSystem.subquotient_lift_comap t S
theorem ranked_lift_project_eq_clamp (X : M.toSubspaceSystem.Sub (ι × κ)) : lift (transportData hBA h X) = X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι :=
  SubspaceSystem.subquotient_lift_project_eq_clamp X
theorem ranked_subquotient_projection_mono {X Y : M.toSubspaceSystem.Sub (ι × κ)} (l : X ≤ Y) : transportData hBA h X ≤ transportData hBA h Y :=
  SubspaceSystem.subquotient_project_mono l
theorem rank_subquotient_eq_lift_rel (S : (M.subquotientSystem A B hBA h).Sub ι) : RankedSubspaceSystem.subspaceRank S = (M.rel (lift S) (B.replicateSubspace ι)).toReal :=
  congrArg (fun X ↦ (M.rel (lift S) X).toReal) ranked_lift_bot
end CompleteRelativeRankSystem

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] (M : RankedSubspaceSystem.{u} R)
/-- A finite descending chain of unit-coordinate subspaces with endpoints top and bottom. -/
structure FiniteSubspaceChain where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
private theorem FiniteSubspaceChain.chain_succ_le_castSucc (C : M.FiniteSubspaceChain) (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti Fin.castSucc_lt_succ.le
open SubspaceSystem in
theorem FiniteSubspaceChain.chain_lower_product_le_upper (C : M.FiniteSubspaceChain) : (Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.succ) ≤
    Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.castSucc := Sub.indexed_subspace_product_mono C.chain_succ_le_castSucc
/-- Specifies the target graded system or the component map into the target of the construction. -/
def FiniteSubspaceChain.gradedTarget (C : M.FiniteSubspaceChain) :=
  M.toCompleteRelativeRankSystem.subquotientSystem (SubspaceSystem.Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.castSucc) (SubspaceSystem.Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.succ)
    C.chain_lower_product_le_upper (relative_rank_ne_top _ _)
/-- Builds the ambient product representative for a subspace by clamping its replicated slices to consecutive chain intervals. -/
private def FiniteSubspaceChain.gradedAmbientRepresentative (C : M.FiniteSubspaceChain) {ι} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  RankedSubquotientCalculus.unitPaddedProduct fun j ↦ S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem FiniteSubspaceChain.lower_product_le_graded_lift (C : M.FiniteSubspaceChain) {ι} [Fintype ι] (S : M.Sub ι) :
    (SubspaceSystem.Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.succ).replicateSubspace ι ≤ C.gradedAmbientRepresentative S := by
  rw [← RankedSubquotientCalculus.unit_product_pow_eq_replicate]
  exact RankedSubquotientCalculus.unit_padded_product_mono fun j ↦ le_sup_right
private theorem FiniteSubspaceChain.graded_lift_le_upper_product (C : M.FiniteSubspaceChain) {ι} [Fintype ι] (S : M.Sub ι) :
    C.gradedAmbientRepresentative S ≤ (SubspaceSystem.Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.castSucc).replicateSubspace ι := by
  rw [← RankedSubquotientCalculus.unit_product_pow_eq_replicate]
  exact RankedSubquotientCalculus.unit_padded_product_mono fun j ↦ sup_le inf_le_right (SubspaceSystem.Sub.subspace_coordinate_power_mono (C.chain_succ_le_castSucc j))
private theorem FiniteSubspaceChain.lift_project_graded_carrier (C : M.FiniteSubspaceChain) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteRelativeRankSystem.lift (CompleteRelativeRankSystem.transportData C.chain_lower_product_le_upper (relative_rank_ne_top _ _) (C.gradedAmbientRepresentative S)) = C.gradedAmbientRepresentative S :=
  RankedSubquotientCalculus.subquotient_lift_project_of_mem_Icc (C.lower_product_le_graded_lift S) (C.graded_lift_le_upper_product S)
open RankedSubquotientCalculus in
private theorem FiniteSubspaceChain.graded_carrier_rel_eq_rank (C : M.FiniteSubspaceChain) {ι} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.gradedAmbientRepresentative S) ((SubspaceSystem.Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.succ).replicateSubspace ι)).toReal = subspaceRank S := by
  rw [FiniteSubspaceChain.gradedAmbientRepresentative, ← unit_product_pow_eq_replicate, rel_unit_product_eq_sum,
    ENNReal.toReal_sum fun j _ ↦ relative_rank_ne_top _ _]
  rw [Finset.sum_congr rfl fun j _ ↦
    rel_clamp_toReal_eq_rank_sub S (SubspaceSystem.Sub.subspace_coordinate_power_mono (C.chain_succ_le_castSucc j)), Finset.sum_sub_distrib]
  have := Fin.sum_univ_succ fun k ↦ subspaceRank (S ⊓ (C.c k).pow ι)
  have := Fin.sum_univ_castSucc fun k ↦ subspaceRank (S ⊓ (C.c k).pow ι)
  simp [C.first, C.last, subspace_rank_bot] at *
  linarith
open SubspaceSystem RankedSubquotientCalculus in
/-- A finite chain yields a top-preserving order map to its associated graded system with preserved ranks and explicit slice membership. -/
theorem FiniteSubspaceChain.exists_rank_preserving_graded_map (C : M.FiniteSubspaceChain) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.gradedTarget.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ quotientLiftSubmodule _ _ (f S).1 ↔ ∀ j, (fun i ↦ x (i, (), j)) ∈
        (S ⊓ Sub.pow ι (C.c j.castSucc) ⊔ Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S ↦ CompleteRelativeRankSystem.transportData (M := M.toCompleteRelativeRankSystem) C.chain_lower_product_le_upper (relative_rank_ne_top _ _) (C.gradedAmbientRepresentative S), fun S T l ↦
    CompleteRelativeRankSystem.ranked_subquotient_projection_mono (unit_padded_product_mono fun j ↦ sup_le_sup_right (inf_le_inf_right _ l) _)⟩,
    fun S ↦ ?_, ?_, fun S x ↦ ?_⟩
  · erw [lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank, CompleteRelativeRankSystem.rank_subquotient_eq_lift_rel, C.lift_project_graded_carrier, C.graded_carrier_rel_eq_rank]
  · apply CompleteRelativeRankSystem.injective_ranked_lift
    erw [C.lift_project_graded_carrier, CompleteRelativeRankSystem.ranked_lift_top, FiniteSubspaceChain.gradedAmbientRepresentative, ← unit_product_pow_eq_replicate]
    simp [Sub.subspace_coordinate_power_mono, C.chain_succ_le_castSucc]
  · exact (Iff.of_eq (congrArg (x ∈ ·.1) (C.lift_project_graded_carrier S))).trans mem_unit_padded_product_iff
/-- Assigns an admissible subspace its image in the chain's associated graded system by a rank-preserving order map. -/
def FiniteSubspaceChain.associatedGradedSubspace (C : M.FiniteSubspaceChain) ι [Fintype ι] :=
  (C.exists_rank_preserving_graded_map ι).choose
/-- Transports every step of a filtration to the associated graded system of the finite chain. -/
def FiniteSubspaceChain.associatedGradedFiltration (C : M.FiniteSubspaceChain) (x : M.F) : C.gradedTarget.F :=
  ValuedFiltration.mapValuationPreserving (C.associatedGradedSubspace Unit) (C.exists_rank_preserving_graded_map Unit).choose_spec.1
    (C.exists_rank_preserving_graded_map Unit).choose_spec.2.1 x
theorem FiniteSubspaceChain.mem_lift_graded_subspace_iff (C : M.FiniteSubspaceChain) {ι} [Fintype ι] S
    x :
    x ∈ (CompleteRelativeRankSystem.lift (C.associatedGradedSubspace ι S)).1 ↔ ∀ j, (fun i ↦ x (i, (), j)) ∈
      (S ⊓ SubspaceSystem.Sub.pow ι (C.c j.castSucc) ⊔ SubspaceSystem.Sub.pow ι (C.c j.succ)).1 :=
  (C.exists_rank_preserving_graded_map ι).choose_spec.2.2 S x
private theorem FiniteSubspaceChain.lift_graded_subspace_eq_product (C : M.FiniteSubspaceChain) {ι} [Fintype ι] (S : M.Sub ι) :
    CompleteRelativeRankSystem.lift (C.associatedGradedSubspace ι S) = C.gradedAmbientRepresentative S :=
  SubspaceSystem.Sub.ext fun x ↦ (C.mem_lift_graded_subspace_iff S x).trans RankedSubquotientCalculus.mem_unit_padded_product_iff.symm
theorem FiniteSubspaceChain.graded_subspace_map_le (C : M.FiniteSubspaceChain) {ι κ : Type} [Fintype ι] [Fintype κ] t
    (A : M.Sub ι) :
    (C.associatedGradedSubspace ι A).map t ≤ C.associatedGradedSubspace κ (A.map t) := by
  refine CompleteRelativeRankSystem.ranked_lift_le_iff.1 ?_
  erw [CompleteRelativeRankSystem.ranked_lift_matrix_map, C.lift_graded_subspace_eq_product, C.lift_graded_subspace_eq_product]
  exact sup_le ((RankedSubquotientCalculus.unit_product_map_matrix_le t _).trans (RankedSubquotientCalculus.unit_padded_product_mono fun j ↦
    RankedSubquotientCalculus.matrix_map_clamp_le t A _ _)) (C.lower_product_le_graded_lift _)
theorem FiniteSubspaceChain.graded_subspace_comap_le (C : M.FiniteSubspaceChain) {ι κ : Type} [Fintype ι] [Fintype κ]
    t (B : M.Sub κ) :
    C.associatedGradedSubspace ι (B.pullbackTensorValuation t) ≤ (C.associatedGradedSubspace κ B).pullbackTensorValuation t := by
  refine CompleteRelativeRankSystem.ranked_lift_le_iff.1 ?_
  erw [CompleteRelativeRankSystem.ranked_lift_matrix_comap, C.lift_graded_subspace_eq_product, C.lift_graded_subspace_eq_product]
  refine le_inf ((SubspaceSystem.Sub.galoisConnection_subspace_map_pullback _).le_u ((RankedSubquotientCalculus.unit_product_map_matrix_le t _).trans
    (RankedSubquotientCalculus.unit_padded_product_mono fun j ↦ (RankedSubquotientCalculus.matrix_map_clamp_le t _ _ _).trans
      (sup_le_sup_right (inf_le_inf_right _ ((SubspaceSystem.Sub.galoisConnection_subspace_map_pullback t).l_u_le B)) _))))
    (C.graded_lift_le_upper_product _)
theorem FiniteSubspaceChain.graded_subspace_direct_sum (C : M.FiniteSubspaceChain) {ι κ} [Fintype ι] [Fintype κ] A
    (B : M.Sub κ) :
    C.associatedGradedSubspace (ι ⊕ κ) (A.degree_direct_sum_of_generated B) = (C.associatedGradedSubspace ι A).degree_direct_sum_of_generated (C.associatedGradedSubspace κ B) := by
  refine CompleteRelativeRankSystem.injective_ranked_lift (SubspaceSystem.Sub.ext fun x ↦ (C.mem_lift_graded_subspace_iff _ x).trans ?_)
  erw [RankedSubquotientCalculus.mem_lift_direct_sum_iff, C.mem_lift_graded_subspace_iff, C.mem_lift_graded_subspace_iff]
  simp only [RankedSubquotientCalculus.direct_sum_clamp_eq_clamp_direct_sum, SubspaceSystem.Sub.mem_subspace_direct_sum, forall_and]
end RankedSubspaceSystem

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R]
open MetricCone
/-- Provides rank-preserving order maps compatible with top, direct sums and one-sided matrix image and preimage inequalities. -/
structure RankPreservingSubspaceMorphism (M N : RankedSubspaceSystem.{u} R) where
  gradedTarget : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  preserves_subspace_rank : ∀ ι [Fintype ι] (A : M.Sub ι), subspaceRank (gradedTarget ι A) = subspaceRank A
  image_top_eq_top : ∀ ι [Fintype ι], gradedTarget ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    (gradedTarget ι A).map t ≤ gradedTarget κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    gradedTarget ι (B.pullbackTensorValuation t) ≤ (gradedTarget κ B).pullbackTensorValuation t
  image_direct_sum_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    gradedTarget (ι ⊕ κ) (A.degree_direct_sum_of_generated B) = (gradedTarget ι A).degree_direct_sum_of_generated (gradedTarget κ B)
def RankPreservingSubspaceMorphism.actOnFiltration2 {M N : RankedSubspaceSystem.{u} R} (d : RankPreservingSubspaceMorphism M N) (x : M.F) : N.F :=
  ValuedFiltration.mapValuationPreserving (d.gradedTarget Unit) (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) x
/-- Records a compatible opposite filtration and identifies distances in the model with limiting distances after convolution along the original direction. -/
structure IsAsymptoticFiltrationModel {M N : RankedSubspaceSystem.{u} R} (d : RankPreservingSubspaceMorphism M N) (V : M.F) (V' : N.F) : Prop where
  opposite_pairs : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 V) V'
  pairwise_split : ∀ x, ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 V) V' (d.actOnFiltration2 x)
  cone_pairing_eq_joint_moment : ∀ x, conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 V) = conePairing x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 ↦ dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
    (𝓝 (dist (d.actOnFiltration2 x) (d.actOnFiltration2 y)))
/-- Bundles the induced order maps and their rank, top, matrix and direct-sum compatibility laws. -/
def FiniteSubspaceChain.inducedRankedMorphism {M : RankedSubspaceSystem.{u} R} (C : M.FiniteSubspaceChain) : RankPreservingSubspaceMorphism M C.gradedTarget where
  gradedTarget ι _ := C.associatedGradedSubspace ι
  preserves_subspace_rank ι _ := fun A ↦
    (lattice_val_eq_subspace_rank _).symm.trans (((C.exists_rank_preserving_graded_map ι).choose_spec.1 A).trans (lattice_val_eq_subspace_rank A))
  image_top_eq_top ι _ := (C.exists_rank_preserving_graded_map ι).choose_spec.2.1
  map_le := C.graded_subspace_map_le
  le_comap := C.graded_subspace_comap_le
  image_direct_sum_eq := C.graded_subspace_direct_sum
theorem FiniteSubspaceChain.induced_morphism_filtration_eq {M : RankedSubspaceSystem.{u} R} (C : M.FiniteSubspaceChain) (x : M.F) : 
    C.inducedRankedMorphism.actOnFiltration2 x = C.associatedGradedFiltration x := rfl
def RankPreservingSubspaceMorphism.comp {M N P : RankedSubspaceSystem.{u} R} (e : RankPreservingSubspaceMorphism N P) (d : RankPreservingSubspaceMorphism M N) : RankPreservingSubspaceMorphism M P where
  gradedTarget ι _ := (e.gradedTarget ι).comp (d.gradedTarget ι)
  preserves_subspace_rank ι _ A := (e.preserves_subspace_rank ι _).trans (d.preserves_subspace_rank ι A)
  image_top_eq_top ι _ := (congrArg (e.gradedTarget ι) (d.image_top_eq_top ι)).trans (e.image_top_eq_top ι)
  map_le t A := (e.map_le t _).trans ((e.gradedTarget _).monotone (d.map_le t A))
  le_comap t B := ((e.gradedTarget _).monotone (d.le_comap t B)).trans (e.le_comap t _)
  image_direct_sum_eq A B := (congrArg (e.gradedTarget _) (d.image_direct_sum_eq A B)).trans (e.image_direct_sum_eq _ _)
theorem RankPreservingSubspaceMorphism.filtration_action_comp {M N P : RankedSubspaceSystem.{u} R} (e : RankPreservingSubspaceMorphism N P) (d : RankPreservingSubspaceMorphism M N) (x : M.F) :
    (e.comp d).actOnFiltration2 x = e.actOnFiltration2 (d.actOnFiltration2 x) := rfl
/-- States that the subspace maps intertwine the source and target group actions in every finite coordinate type. -/
def RankPreservingSubspaceMorphism.IsEquivariantSubspaceMap {M N : RankedSubspaceSystem.{u} R} (d : RankPreservingSubspaceMorphism M N) {G : Type} [Group G] (a : SubspaceSystemAction G M)
    (b : SubspaceSystemAction G N) :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.gradedTarget ι ((a.hom g).app ι A) = (b.hom g).app ι (d.gradedTarget ι A)

/-- Forms the ranked subquotient between two comparable unit-coordinate subspaces. -/
def unitSubquotientSystem (M : RankedSubspaceSystem.{u} R) (b a : M.Sub Unit) (h : b ≤ a) :=
  M.toCompleteRelativeRankSystem.subquotientSystem a b h (relative_rank_ne_top _ _)
/-- Projects a subspace to the unit-endpoint subquotient after clamping it to the replicated interval. -/
def unitSubquotientProjection {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) ι [Fintype ι] :
    M.Sub ι →o (M.unitSubquotientSystem b a h).Sub ι where
  toFun S := CompleteRelativeRankSystem.transportData h (relative_rank_ne_top _ _) (S.pullbackTensorValuation (reindexMatrix R fun i ↦ (i, ())))
  monotone' _ _ l := CompleteRelativeRankSystem.ranked_subquotient_projection_mono ((SubspaceSystem.Sub.galoisConnection_subspace_map_pullback _).monotone_u l)
private theorem lift_unit_subquotient_projection {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι} [Fintype ι]
    (S : M.Sub ι) : CompleteRelativeRankSystem.lift (unitSubquotientProjection h ι S) = RankedSubquotientCalculus.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  RankedSubquotientCalculus.lift_unit_subquotient_eq_clamp h S
theorem rank_unit_subquotient_projection {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι} [Fintype ι]
    S :
    subspaceRank (unitSubquotientProjection h ι S) = subspaceRank (S ⊓ a.pow ι) - subspaceRank (S ⊓ b.pow ι) := by
  erw [CompleteRelativeRankSystem.rank_subquotient_eq_lift_rel, lift_unit_subquotient_projection, ← RankedSubquotientCalculus.insert_unit_coordinate_pow, RankedSubquotientCalculus.rel_insert_unit_coordinate,
    RankedSubquotientCalculus.rel_clamp_toReal_eq_rank_sub S (SubspaceSystem.Sub.subspace_coordinate_power_mono h)]
theorem val_subquotient_projection_sub_le {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) S T (l : T ≤ S) :
    val (unitSubquotientProjection h Unit S) - val (unitSubquotientProjection h Unit T) ≤ 1 * (val S - val T) := by
  simp only [lattice_val_eq_subspace_rank, rank_unit_subquotient_projection, one_mul]
  have h1 := subspace_rank_modular T (S ⊓ a.pow Unit)
  rw [← inf_assoc, inf_eq_left.2 l] at h1
  linarith [strictMono_subspace_rank.monotone (sup_le l inf_le_left : T ⊔ S ⊓ a.pow Unit ≤ S),
    strictMono_subspace_rank.monotone (inf_le_inf_right (b.pow Unit) l)]
theorem unit_subquotient_projection_top {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) ι [Fintype ι] :
    unitSubquotientProjection h ι ⊤ = ⊤ :=
  CompleteRelativeRankSystem.injective_ranked_lift (by
    erw [lift_unit_subquotient_projection, CompleteRelativeRankSystem.ranked_lift_top, top_inf_eq, sup_eq_left.2 (SubspaceSystem.Sub.subspace_coordinate_power_mono h),
      RankedSubquotientCalculus.insert_unit_coordinate_pow])
theorem unit_subquotient_projection_bot {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) ι [Fintype ι] :
    unitSubquotientProjection h ι ⊥ = ⊥ :=
  CompleteRelativeRankSystem.injective_ranked_lift (by
    erw [lift_unit_subquotient_projection, CompleteRelativeRankSystem.ranked_lift_bot, bot_inf_eq, bot_sup_eq, RankedSubquotientCalculus.insert_unit_coordinate_pow])
/-- Projects every step of a filtration to the ranked subquotient between two unit-coordinate subspaces. -/
def projectFiltrationToSubquotient {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.unitSubquotientSystem b a h).F :=
  ValuedFiltration.mapValuationControlled (unitSubquotientProjection h Unit) 1 (val_subquotient_projection_sub_le h) (unit_subquotient_projection_top h Unit) (unit_subquotient_projection_bot h Unit) x
end RankedSubspaceSystem

end Shukta
end
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.RankedSubquotientCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section UnitSubquotient
variable {b a : M.Sub Unit} {h : b ≤ a}

def strictThresholdStep (T : (M.unitSubquotientSystem b a h).Sub ι) : M.Sub ι := (up ι).symm (CompleteRelativeRankSystem.lift T)

theorem insert_unit_coordinate_eq_ranked_lift (T : (M.unitSubquotientSystem b a h).Sub ι) : up ι (strictThresholdStep T) = CompleteRelativeRankSystem.lift T :=
  (up ι).apply_symm_apply _

theorem lifted_subspace_le_iff {S T : (M.unitSubquotientSystem b a h).Sub ι} : strictThresholdStep S ≤ strictThresholdStep T ↔ S ≤ T :=
  (up ι).symm.le_iff_le.trans CompleteRelativeRankSystem.ranked_lift_le_iff

theorem injective_lifted_subspace : Function.Injective (strictThresholdStep : (M.unitSubquotientSystem b a h).Sub ι → M.Sub ι) :=
  fun _ _ e ↦ le_antisymm (lifted_subspace_le_iff.1 e.le) (lifted_subspace_le_iff.1 e.ge)

theorem lift_unit_projection_eq_clamp (S : M.Sub ι) : strictThresholdStep (unitSubquotientProjection h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show (up ι).symm (subquotientLift (subquotientProject h (up ι S))) = _
  rw [lift_unit_subquotient_eq_clamp, OrderIso.symm_apply_apply]

theorem lifted_subspace_inf (S T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep (S ⊓ T) = strictThresholdStep S ⊓ strictThresholdStep T := by
  show (up ι).symm (CompleteRelativeRankSystem.lift (S ⊓ T)) = _
  exact (congrArg _ (CompleteRelativeRankSystem.ranked_lift_inf S T)).trans (OrderIso.map_inf _ _ _)

theorem lifted_subspace_sup (S T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep (S ⊔ T) = strictThresholdStep S ⊔ strictThresholdStep T := by
  show (up ι).symm (CompleteRelativeRankSystem.lift (S ⊔ T)) = _
  exact (congrArg _ (CompleteRelativeRankSystem.ranked_lift_sup S T)).trans (OrderIso.map_sup _ _ _)

theorem lift_map_eq_map_sup_bot (t : Matrix κ ι R) (S : (M.unitSubquotientSystem b a h).Sub ι) :
    strictThresholdStep (S.map t : (M.unitSubquotientSystem b a h).Sub κ) = (strictThresholdStep S).map t ⊔ b.pow κ := by
  rw [strictThresholdStep, OrderIso.symm_apply_eq, OrderIso.map_sup, insert_unit_coordinate_matrix_map, insert_unit_coordinate_eq_ranked_lift, insert_unit_coordinate_pow]
  exact CompleteRelativeRankSystem.ranked_lift_matrix_map t S


theorem lower_le_lifted_subspace (T : (M.unitSubquotientSystem b a h).Sub ι) : b.pow ι ≤ strictThresholdStep T := by
  rw [strictThresholdStep, OrderIso.le_symm_apply, insert_unit_coordinate_pow]; exact replicated_lower_le_subquotient_lift T

theorem lifted_subspace_le_upper (T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep T ≤ a.pow ι := by
  rw [strictThresholdStep, OrderIso.symm_apply_le, insert_unit_coordinate_pow]; exact subquotient_lift_le_replicated_upper T

theorem lift_unit_projection_of_mem_Icc {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    strictThresholdStep (unitSubquotientProjection h ι S) = S := by
  rw [lift_unit_projection_eq_clamp, inf_eq_left.2 h₂, sup_eq_left.2 h₁]

theorem unit_projection_lift_eq (T : (M.unitSubquotientSystem b a h).Sub ι) : unitSubquotientProjection h ι (strictThresholdStep T) = T :=
  injective_lifted_subspace (lift_unit_projection_of_mem_Icc (lower_le_lifted_subspace T) (lifted_subspace_le_upper T))

theorem lift_unit_interval_projection (c : Set.Icc b a) : strictThresholdStep (unitSubquotientProjection h Unit c.1) = c.1 :=
  lift_unit_projection_of_mem_Icc ((subspace_pow_unit_eq b).le.trans c.2.1) (c.2.2.trans (subspace_pow_unit_eq a).ge)

theorem unit_projection_le_iff_of_mem_Icc {c d : Set.Icc b a} : unitSubquotientProjection h Unit c.1 ≤ unitSubquotientProjection h Unit d.1 ↔ c ≤ d := by
  rw [← lifted_subspace_le_iff, lift_unit_interval_projection, lift_unit_interval_projection]; rfl

/-- Identifies the interval between two unit subspaces with the unit subspaces of their ranked subquotient. -/
def unitSubquotientOrderIso (h : b ≤ a) : Set.Icc b a ≃o (M.unitSubquotientSystem b a h).Sub Unit where
  toFun c := unitSubquotientProjection h Unit c.1
  invFun T := ⟨strictThresholdStep T, (subspace_pow_unit_eq b).ge.trans (lower_le_lifted_subspace T),
    (lifted_subspace_le_upper T).trans (subspace_pow_unit_eq a).le⟩
  left_inv c := Subtype.ext (lift_unit_interval_projection c)
  right_inv := unit_projection_lift_eq
  map_rel_iff' := unit_projection_le_iff_of_mem_Icc

theorem unit_interval_order_iso_preserves_val [Fact (b ≤ a)] (c : Set.Icc b a) : val (unitSubquotientOrderIso h c) = val c := by
  show val (unitSubquotientProjection h Unit c.1) = _
  rw [lattice_val_eq_subspace_rank, rank_unit_subquotient_projection, subspace_pow_unit_eq, subspace_pow_unit_eq, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1,
    NormalizedCompleteValuedLattice.val_Icc_eq_sub_val_lower, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]

theorem unit_order_iso_clamp_eq_projection [Fact (b ≤ a)] (S : M.Sub Unit) :
    unitSubquotientOrderIso h (ValuedFiltration.intervalProjection b a S) = unitSubquotientProjection h Unit S := by
  apply injective_lifted_subspace
  show strictThresholdStep (unitSubquotientProjection h Unit (S ⊓ a ⊔ b)) = _
  rw [lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, subspace_pow_unit_eq, subspace_pow_unit_eq, 
    inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

/-- Projecting a filtration to the subquotient is equivalent to clamping it to the interval and transporting it through the order isomorphism. -/
theorem project_filtration_eq_interval_transport [Fact (b ≤ a)] (x : M.F) : projectFiltrationToSubquotient h x =
    ValuedFiltration.mapValuationPreserving ⟨unitSubquotientOrderIso h, (unitSubquotientOrderIso h).monotone⟩ unit_interval_order_iso_preserves_val (unitSubquotientOrderIso h).map_top (ValuedFiltration.transportData b a x) :=
  ValuedFiltration.eq_of_step_eq_on_dense dense_univ fun c _ ↦ by
    simp only [projectFiltrationToSubquotient, ValuedFiltration.transportData, ValuedFiltration.step_map_valuation_preserving, ValuedFiltration.step_map_valuation_controlled]
    exact (unit_order_iso_clamp_eq_projection _).symm
end UnitSubquotient

end Shukta.RankedSubquotientCalculus
namespace Shukta
universe u
open SubspaceSystem SubspaceSystem.Sub

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_reindex_subspace (e : κ ≃ ι) X : subspaceRank (M := M) (X.pullbackTensorValuation (reindexMatrix R e)) = subspaceRank X := by
  have hbot : pullbackTensorValuation (M := M.toSubspaceSystem) (reindexMatrix R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [mem_pullback_reindex_matrix, coe_subspace_bot, Submodule.mem_bot]
    refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : map (M := M.toSubspaceSystem) (reindexMatrix R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [mem_map_reindex_matrix, coe_subspace_top, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [rank_eq_matrix_image_add_kernel (reindexMatrix R e), map_pullback_eq_range_inf, htop, top_inf_eq, hbot, inf_bot_eq, subspace_rank_bot, add_zero]

omit [Fintype κ] in
theorem mem_subspace_iInf_of_finite [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact mem_subspace_finset_inf_iff.trans (by simp)

theorem rank_matrix_map_of_trivial_kernel {t : Matrix κ ι R} (h : pullbackTensorValuation (M := M.toSubspaceSystem) t ⊥ = ⊥)
    A : subspaceRank (M := M) (A.map t) = subspaceRank A := by
  rw [rank_eq_matrix_image_add_kernel t A, h, inf_bot_eq, subspace_rank_bot, add_zero]

end RankedSubspaceSystem
end Shukta
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace AssociatedGradedCalculus
open SubspaceSystem SubspaceSystem.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]



section DigitBlock
variable {M N : SubspaceSystem.{u} R}
def unitPaddedProduct (Y : J → M.Sub ι) :=
  (Sub.indexedSubspaceProduct Y).pullbackTensorValuation (reindexMatrix R fun p : ι × J ↦ (p.1, (), p.2))

theorem mem_unit_padded_product_iff {Y : J → M.Sub ι} {x} :
    x ∈ (unitPaddedProduct Y).1 ↔ ∀ j, (fun i ↦ x (i, (), j)) ∈ (Y j).1 :=
  Sub.mem_pullback_reindex_matrix.trans Sub.mem_indexed_subspace_product

private theorem unit_padded_product_eq_reindex_map (Y : J → M.Sub ι) :
    unitPaddedProduct Y = (Sub.indexedSubspaceProduct Y).map (reindexMatrix R fun q : ι × Unit × J ↦ (q.1, q.2.2)) := by
  classical
  exact (Sub.subspace_map_eq_pullback_inverse ((reindex_matrix_mul _ _).trans reindex_matrix_id) ((reindex_matrix_mul _ _).trans reindex_matrix_id) _).symm


theorem unit_padded_product_inf (Y Z : J → M.Sub ι) : unitPaddedProduct (fun j ↦ Y j ⊓ Z j) = unitPaddedProduct Y ⊓ unitPaddedProduct Z := by
  simp only [unitPaddedProduct, Sub.indexed_subspace_product_inf, Sub.subspace_pullback_inf]

theorem unit_padded_product_sup (Y Z : J → M.Sub ι) : unitPaddedProduct (fun j ↦ Y j ⊔ Z j) = unitPaddedProduct Y ⊔ unitPaddedProduct Z := by
  simp only [unit_padded_product_eq_reindex_map, Sub.indexed_subspace_product_sup, Sub.subspace_map_sup]

open Sub in
theorem replicate_product_eq_unit_padded_pow (U : J → M.Sub Unit) : (indexedSubspaceProduct U).replicateSubspace ι = unitPaddedProduct fun j ↦ (U j).pow ι := by
  ext x
  simp only [mem_replicate_subspace_iff, mem_indexed_subspace_product, mem_unit_padded_product_iff, mem_subspace_coordinate_power]
  exact forall_comm



theorem hom_app_unit_padded_product (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (unitPaddedProduct Y) = unitPaddedProduct fun j ↦ φ.app ι (Y j) := by
  simp only [unitPaddedProduct, φ.app_pullback_eq, Hom.subspace_hom_app_indexed_product]

def limitComparison (X : M.Sub (ι × Unit)) := X.pullbackTensorValuation (reindexMatrix R Prod.fst)

theorem mem_drop_unit_coordinate_iff {X : M.Sub (ι × Unit)} {x} :
    x ∈ (limitComparison X).1 ↔ (fun p : ι × Unit ↦ x p.1) ∈ X.1 := Sub.mem_pullback_reindex_matrix

private theorem drop_unit_coordinate_eq_slice_map (X : M.Sub (ι × Unit)) :
    limitComparison X = X.map (reindexMatrix R fun i : ι ↦ (i, ())) := by
  classical
  exact (Sub.subspace_map_eq_pullback_inverse ((reindex_matrix_mul _ _).trans reindex_matrix_id) ((reindex_matrix_mul _ _).trans reindex_matrix_id) _).symm


theorem drop_unit_coordinate_inf (X Y : M.Sub (ι × Unit)) : limitComparison (X ⊓ Y) = limitComparison X ⊓ limitComparison Y := Sub.subspace_pullback_inf _ _ _

theorem drop_unit_coordinate_sup (X Y : M.Sub (ι × Unit)) : limitComparison (X ⊔ Y) = limitComparison X ⊔ limitComparison Y := by
  simp only [drop_unit_coordinate_eq_slice_map, Sub.subspace_map_sup]

theorem drop_unit_coordinate_replicate (U : M.Sub Unit) : limitComparison (U.replicateSubspace ι) = U.pow ι := by
  ext x
  simp only [mem_drop_unit_coordinate_iff, Sub.mem_replicate_subspace_iff, Sub.mem_subspace_coordinate_power]

theorem drop_insert_unit_coordinate (S : M.Sub ι) : limitComparison (S.pullbackTensorValuation (reindexMatrix R fun i ↦ (i, ()))) = S := by
  ext
  exact mem_drop_unit_coordinate_iff.trans Sub.mem_pullback_reindex_matrix



end DigitBlock

section RankEstimates
open RankedSubspaceSystem
variable {M : RankedSubspaceSystem.{u} R}

theorem rank_unit_padded_product (Y : J → M.Sub ι) : subspaceRank (M := M) (unitPaddedProduct Y) = ∑ j, subspaceRank (Y j) :=
  (rank_reindex_subspace (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (subspace_rank_product_eq_sum Y)

theorem rank_limit_of_antitone_subspaces (X : M.Sub (ι × Unit)) : subspaceRank (M := M) (limitComparison X) = subspaceRank X :=
  rank_reindex_subspace (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem replicated_lower_le_ranked_lift (S : (M.toCompleteRelativeRankSystem.subquotientSystem A B hBA h).Sub ι) : B.replicateSubspace ι ≤ CompleteRelativeRankSystem.lift S :=
  CompleteRelativeRankSystem.ranked_lift_bot.ge.trans (CompleteRelativeRankSystem.ranked_lift_le_iff.2 bot_le)




theorem rank_lift_sub_rank_lower (S : (M.toCompleteRelativeRankSystem.subquotientSystem A B hBA h).Sub ι) :
    subspaceRank S = subspaceRank (M := M) (CompleteRelativeRankSystem.lift S) - subspaceRank (M := M) (B.replicateSubspace ι) := by
  rw [CompleteRelativeRankSystem.rank_subquotient_eq_lift_rel, rel_toReal_eq_rank_sub_of_le (replicated_lower_le_ranked_lift S)]
end RankEstimates
end AssociatedGradedCalculus

end Shukta
end
end
end
