module

public import RankedSubspace.ClosedCorrespondence
public import RankedSubspace.IndependentSublattices
public import Filtration.Partition.EntropyInputs
public import RankedSubspace.ConstraintRealization

/-! Realizes abstract shift profiles in regular shifted lattices and develops relative-rank formulas for their generators and quotient towers. -/

section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal Shukta.SubspaceEMetric
noncomputable section
universe u

namespace Shukta.ShiftedLatticeCompletion
open SubspaceSystem SubspaceSystem.Sub
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : SubspaceSystem.{u} R}

theorem coordinate_pow_eq_sup_maps (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (coordinateSelectorMatrix R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [subspace_pow_unit_eq] using matrix_map_pow_le (coordinateSelectorMatrix R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.pullbackTensorValuation (coordinateSelectorMatrix R fun _ : Unit => j) :=
    fun x hx => mem_subspace_finset_inf_iff.2 fun j _ => mem_selector_comap_iff.2 (mem_subspace_coordinate_power.1 hx j)
  exact h.trans (inf_comap_le_of_sum_matrix_products _ _ (sum_singleton_selector_gram R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (coordinateSelectorMatrix R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem direct_sum_eq_sup_row_embeddings [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.degree_direct_sum_of_generated B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← matrix_map_direct_sum_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, subspace_map_one]

theorem matrix_sup_sup_compat (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (matrixSupSubspace v fun i => U i ⊔ V i) = matrixSupSubspace v U ⊔ matrixSupSubspace v V := by
  simp only [matrixSupSubspace, localFiltrationBoxDefect, subspace_map_sup]
  rw [← Finset.sup_sup]
  rfl

theorem vector_image_le_coordinate_pow (v : ι → R) (U : M.Sub Unit) : U.localFiltrationBoxDefect v ≤ U.pow ι := by
  have h := matrix_map_pow_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [subspace_pow_unit_eq] at h

theorem matrix_sup_from_cols_eq_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    matrixSupSubspace (Matrix.fromCols v v') (Sum.elim U U') = matrixSupSubspace v U ⊔ matrixSupSubspace v' U' := by
  simp only [matrixSupSubspace, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_sup_const_of_split_surjective {v : Matrix ι κ R} (h : IsSplitSurjective v) (V : M.Sub Unit) : matrixSupSubspace v (fun _ => V) =
    V.pow ι := by
  have e : Sub.indexedSubspaceProduct (fun _ : κ => V) = V.pow (Unit × κ) := subspace_eq_of_mem_iff fun x => by
    rw [mem_indexed_subspace_product, mem_subspace_coordinate_power, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [subspace_restrict_le, e]
  refine pow_map_eq_of_splitSurjective ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

theorem comp_sum_elim_eq {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

theorem matrix_one_split_surjective [DecidableEq ι] : IsSplitSurjective (1 : Matrix ι ι R) :=
  isSplitSurjective_iff_mul_eq_one.2 ⟨1, mul_one _⟩
end PP


variable {N : ShiftedLatticeSystem.{u} R}






theorem shift_zero_eq_self (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

/-- Returns the shifted base power together with its membership in the shifted lattice. -/
def shiftedBaseLatticePoint (N : ShiftedLatticeSystem.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩

@[simp] theorem coe_shifted_base_lattice_point (φ : ℝ) : (shiftedBaseLatticePoint N φ ι).1 = N.shiftedBasePow φ ι := rfl

theorem shifted_base_pow_mem_lattice (φ : ℝ) : N.shiftedBasePow φ ι ∈ N.L ι := (shiftedBaseLatticePoint N φ ι).2



theorem shifted_base_pow_antitone : Antitone fun φ => N.shiftedBasePow φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.base_pow_mem_lattice ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.base_pow_mem_lattice ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.base_pow_le_shift_and_rel _ ι (sub_nonneg.2 h)).1

theorem map_shifted_base_pow_le (t : Matrix κ ι R) (φ : ℝ) : (N.shiftedBasePow φ ι).map t ≤ N.shiftedBasePow φ κ := by
  have h := N.shift_map_sup_eq (-φ) t ⟨_, N.base_pow_mem_lattice ι⟩ ⟨_, N.base_pow_mem_lattice κ⟩
  simp only [sup_eq_right.2 (matrix_map_pow_le t N.o)] at h
  delta ShiftedLatticeSystem.shiftedBasePow
  rw [h]
  exact le_sup_left

theorem shifted_base_pow_unit_pow (φ : ℝ) : (N.shiftedBasePow φ Unit).pow ι = N.shiftedBasePow φ ι := by
  refine le_antisymm ?_ fun x hx => mem_subspace_coordinate_power.2 fun j => ?_
  · rw [coordinate_pow_eq_sup_maps]
    exact Finset.sup_le fun j _ => map_shifted_base_pow_le _ φ
  · have := map_shifted_base_pow_le (coordinateSelectorMatrix R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [selector_matrix_action_apply] at this

theorem shift_sup_shifted_base_pow (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shiftedBaseLatticePoint N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shiftedBasePow (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, shiftedBaseLatticePoint, ← N.shift_add, show s + -φ = -(φ - s) by ring, ShiftedLatticeSystem.shiftedBasePow]

end Shukta.ShiftedLatticeCompletion

namespace Shukta.FiniteProfileRealization
open SubspaceSystem SubspaceSystem.Sub ShiftedLatticeCompletion

section Span
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]


theorem hom_app_matrix_sup {N : SubspaceSystem.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (matrixSupSubspace v U) = matrixSupSubspace v fun i => ψ.app Unit (U i) := by
  simp only [matrixSupSubspace, Hom.subspace_hom_app_finset_sup, Hom.subspace_hom_app_vector_image]

variable {I : Type} {N : I → SubspaceSystem.{u} R}

theorem matrix_sup_assemble_subspaces (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    matrixSupSubspace v (fun i => assembleSubspaces fun p => U p i) = assembleSubspaces fun p => matrixSupSubspace v (U p) := by
  simp only [matrixSupSubspace, localFiltrationBoxDefect, ← assemble_subspaces_matrix_map]
  exact (map_finset_sup (⟨⟨assembleSubspaces, assemble_subspaces_sup⟩, assemble_subspaces_bot⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg assembleSubspaces (funext fun p => Finset.sup_apply _ _ p))

theorem pow_assemble_subspaces (V : ∀ p, (N p).Sub Unit) : (assembleSubspaces V).pow ρ = assembleSubspaces fun p => (V p).pow ρ := by
  simp only [subspace_pow_eq_inf_pullbacks, ← assemble_subspaces_matrix_comap]
  exact (map_finset_inf (⟨⟨assembleSubspaces, assemble_subspaces_inf⟩, assemble_subspaces_top⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg assembleSubspaces (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)


/-- Realizes a finite family of profile ranks as relative ranks against the corresponding shifted base levels. -/
theorem exists_int_relative_rank_realization (𝓛 : Finset T) (n : ℝ) : ∃ (M : RankedSubspaceSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (matrixSupSubspace v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, -, hlg⟩ := (finsetExtendedMatrixRank τ 𝓛 n).exists_relative_rank_realization
  have hlg : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, BoundedLevel 𝓛 (l i)) →
      RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace v fun i => U (l i)) = τ.r n v l := fun v l hLevelsNonempty hl => by
    have h := hlg (fun i => (l i : WithTop T)) v
    rw [← Finset.sup_univ_eq_iSup] at h
    rw [matrixSupSubspace, h, ← extended_rank_eq_of_bounded_labels τ 𝓛 n hLevelsNonempty hl v]
    rfl
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← matrix_sup_const_of_split_surjective (matrix_one_split_surjective (ι := ρ)), ← matrix_sup_from_cols_eq_sup, ← τ.rank_fromCols_one_shift_eq φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : RankedSubspaceSystem.subspaceRank (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.rank_empty_cols_eq_zero φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [matrixSupSubspace, hr, RankedSubspaceSystem.subspace_rank_pow_eq_card_mul] using h
  simp only [RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ContinuousValuedLattice.rel_eq_val_sup_sub, RankedSubspaceSystem.lattice_val_eq_subspace_rank, key v l hl, RankedSubspaceSystem.subspace_rank_pow_eq_card_mul, hw1,
    add_sub_cancel_right]

end Shukta.FiniteProfileRealization

namespace Shukta
open SubspaceSystem SubspaceSystem.Sub PositiveSubspaceTerm ShiftedLatticeCompletion

/-- A family of generators with shifts that preserve relative rank and move the base by the prescribed amount. -/
structure IsometricShiftGenerators {R : Type} [CommRing R] (M : CompleteRelativeRankSystem.{u} R) (A : Type) where
  U : A → M.toSubspaceSystem.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, IsIsometricGeneratorPair U (U ∘ σ s)
  generator_shift_add : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  generator_shift_zero : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  rel_shifted_origin : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace IsometricShiftGenerators
variable {R : Type} [CommRing R] {M : CompleteRelativeRankSystem.{u} R} {A : Type} (X : IsometricShiftGenerators M A) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toSubspaceSystem.Sub ι) where
  carrier := valuationClosure X.U ι
  supClosed' _ h _ h' := evalGraphClosure_sup h h'
  infClosed' _ h _ h' := evalGraphClosure_inf h h'

/-- Applies the real shift to a member of the lattice generated by the given family. -/
def shiftAction (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_image_of_isometric_pair S.2).choose,
    snd_mem_evalClosure_of_comp ((X.isom s).exists_image_of_isometric_pair S.2).choose_spec⟩

theorem shift_action_mem_graph (s : ℝ) (S : X.L ι) :
    (S.1, (X.shiftAction s S).1) ∈ chosenEndomorphismGraph X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).exists_image_of_isometric_pair S.2).choose_spec
theorem shift_action_eq_of_graph {s : ℝ} {S : X.L ι} {S' : M.toSubspaceSystem.Sub ι}
    (h : (S.1, S') ∈ chosenEndomorphismGraph X.U (X.U ∘ X.σ s) ι) :
    (X.shiftAction s S).1 = S' :=
  (X.isom s).eq_of_same_limit_data (X.shift_action_mem_graph s S) h
theorem shift_action_add (s t : ℝ) (S : X.L ι) :
    X.shiftAction (s + t) S = X.shiftAction s (X.shiftAction t S) := by
  have h := (X.isom s).evalGraphClosure_comp_reindex (X.shift_action_mem_graph t S) (X.shift_action_mem_graph s _)
  exact Subtype.ext (X.shift_action_eq_of_graph (by simpa only [Function.comp_def, X.generator_shift_add] using h))
theorem shift_action_zero (S : X.L ι) : X.shiftAction 0 S = S :=
  Subtype.ext (X.shift_action_eq_of_graph (by simp only [Function.comp_def, X.generator_shift_zero]; exact S.2))
def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.shiftAction s
  invFun := X.shiftAction (-s)
  left_inv S := by rw [← shift_action_add, neg_add_cancel, shift_action_zero]
  right_inv S := by rw [← shift_action_add, add_neg_cancel, shift_action_zero]
  map_rel_iff' := (X.isom s).app_le_app_iff_of_order_reflecting (X.shift_action_mem_graph s _) (X.shift_action_mem_graph s _)

theorem shift_action_apply_pow (s : ℝ) (a : A) :
    (X.shiftAction s ⟨(X.U a).pow ι, pow_mem_evalGraphClosure a⟩).1 = (X.U (X.σ s a)).pow ι :=
  X.shift_action_eq_of_graph (pow_mem_evalGraphClosure a)
/-- Builds a shifted lattice system from isometric shift generators and their closed evaluation lattices. -/
def toShiftedLatticeSystemOfGenerators : ShiftedLatticeSystem.{u} R where
  toCompleteRelativeRankSystem := M
  o := X.U X.o
  L := X.L
  base_pow_mem_lattice _ _ := pow_mem_evalGraphClosure X.o
  fin _ hS := by
    obtain ⟨e, he⟩ := exists_term_edist_lt_of_closure hS one_pos
    have h₁ := positiveTerm_rel_ne_top (V := fun _ => X.U X.o) (fun a => (X.fin a).1) e
    have h₂ := positiveTerm_rel_ne_top (U := fun _ => X.U X.o) (fun a => (X.fin a).2) e
    rw [positiveTerm_eval_const_eq_pow] at h₁ h₂
    exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(le_self_add.trans_lt he).ne_top, h₁⟩) (M.rel_triangle_bound _ _ _),
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, (le_add_self.trans_lt he).ne_top⟩) (M.rel_triangle_bound _ _ _)⟩
  inf_comap_mem_lattice t _ h _ h' := evalGraphClosure_inf_comap t h h'
  map_sup_mem_lattice t _ h _ h' := evalGraphClosure_map_sup t h h'
  map_mem' _ s scalarExtensionGaloisAction :=
    ⟨fun _ h => evalGraphClosure_map_of_splitSurj (isSplitSurjective_iff_mul_eq_one.2 ⟨s, scalarExtensionGaloisAction⟩) h, fun _ h => evalGraphClosure_comap_of_right_inv scalarExtensionGaloisAction h⟩
  directSum_mem_lattice _ h _ h' := evalGraphClosure_directSum h h'
  closed _ _ h hlim := isClosed_evalClosure.mem_of_tendsto (SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.shift_action_add s t
  rel_shift_invariant s _ _ S T := (X.isom s).isometric_pair_rel_eq (X.shift_action_mem_graph s S) (X.shift_action_mem_graph s T)
  base_pow_le_shift_and_rel s _ _ hs :=
    ⟨le_of_mem_evalGraphClosure_le (X.chain s hs) (X.shift_action_mem_graph s ⟨_, pow_mem_evalGraphClosure X.o⟩),
      (congrArg (M.rel · _) (X.shift_action_apply_pow s X.o)).trans (by rw [M.rel_pow_eq_fintype_card_mul, X.rel_shifted_origin s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm])⟩
  shift_map_sup_eq s _ _ _ _ t S B :=
    X.shift_action_eq_of_graph (evalGraphClosure_map_sup t (X.shift_action_mem_graph s S) (X.shift_action_mem_graph s B))
  shift_inf_comap_eq s _ _ _ _ t S B :=
    X.shift_action_eq_of_graph (evalGraphClosure_inf_comap t (X.shift_action_mem_graph s S) (X.shift_action_mem_graph s B))
  shift_map_and_comap_of_right_inv r _ _ _ _ _ _ s scalarExtensionGaloisAction S :=
    ⟨X.shift_action_eq_of_graph (evalGraphClosure_map_of_splitSurj (isSplitSurjective_iff_mul_eq_one.2 ⟨s, scalarExtensionGaloisAction⟩) (X.shift_action_mem_graph r S)),
      X.shift_action_eq_of_graph (evalGraphClosure_comap_of_right_inv scalarExtensionGaloisAction (X.shift_action_mem_graph r S))⟩
  shift_directSum_eq r _ _ _ _ S B :=
    X.shift_action_eq_of_graph (evalGraphClosure_directSum (X.shift_action_mem_graph r S) (X.shift_action_mem_graph r B))

theorem shifted_base_pow_eq_generator_pow (φ : ℝ) (ι : Type) [Fintype ι] : X.toShiftedLatticeSystemOfGenerators.shiftedBasePow φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.shift_action_apply_pow (-φ) X.o
theorem gen : X.toShiftedLatticeSystemOfGenerators.DigitFiltrationRelations X.U :=
  ⟨fun a => eval_mem_evalGraphClosure (PositiveSubspaceTerm.gen a), fun _ _ _ hS _ hε => exists_term_edist_lt_of_closure hS hε⟩
/-- One-sided rank convergence on generators implies convergence of the two relative rank errors for any generated lattice member. -/
theorem tendsto_rel_pow_of_generator_bounds {α : Type} {l : Filter α} {V V' : α → M.toSubspaceSystem.Sub Unit}
    (h : ∀ a, M.IsReductionCompatible l (fun _ => X.U a) V) (h' : ∀ a, M.IsReductionCompatible l V' fun _ => X.U a) {S : M.toSubspaceSystem.Sub ι}
    (hS : S ∈ X.L ι) :
    Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := exists_term_edist_lt_of_closure hS (ENNReal.half_pos hε.ne')
  have h₁ := positiveTerm_relTendsto_of_gens (U := fun _ => X.U) (V := fun x _ => V x) h e
  have h₂ := positiveTerm_relTendsto_of_gens (U := fun x _ => V' x) (V := fun _ => X.U) h' e
  simp only [positiveTerm_eval_const_eq_pow] at h₁ h₂
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (by simpa using h₁.add h₂) _
    (ENNReal.half_pos hε.ne')] with x hx
  refine le_trans ?_ ((add_le_add he.le hx).trans_eq (ENNReal.add_halves ε))
  exact (add_le_add (M.rel_triangle_bound _ (e.eval X.U) _)
    (M.rel_triangle_bound _ (e.eval X.U) _)).trans_eq (by rw [SubspaceEMetric.edist_eq_rel_add_rel]; ring)
theorem prime_gap_nonneg_on_test_tensors (h : ∀ a, M.IsReductionCompatible atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.IsReductionCompatible atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.toShiftedLatticeSystemOfGenerators.IsRegularShiftedSystem :=
  ⟨fun s hs ι _ A => le_of_mem_evalGraphClosure_le (X.chain s hs) (X.shift_action_mem_graph s A),
    fun A hA => by simp only [X.shifted_base_pow_eq_generator_pow, neg_neg]; exact X.tendsto_rel_pow_of_generator_bounds h h' hA⟩
end IsometricShiftGenerators

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)


/-- Every abstract shift profile admits a preliminary realization. -/
theorem nonempty_pre_realization : Nonempty τ.PreRealization := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => FiniteProfileRealization.exists_int_relative_rank_realization τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have has_nontrivial_field_element : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := RankedSubspaceSystem.exists_strict_ultrafilter_quotient 𝒰 (fun i => (M i).toRelativeRankSubspaceSystem)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (has_nontrivial_field_element (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (SubspaceSystem.assembleSubspaces fun i => U i t),
    fun a b h => ψ.mono (SubspaceSystem.assembled_subspaces_le_iff.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← FiniteProfileRealization.hom_app_matrix_sup ψ v (fun k => SubspaceSystem.assembleSubspaces fun i => U i (l k)), FiniteProfileRealization.matrix_sup_assemble_subspaces, ← ψ.subspace_hom_app_pow,
    FiniteProfileRealization.pow_assemble_subspaces]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (has_nontrivial_field_element (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
variable {τ}

/-- Shifts the profile level and subtracts the same displacement from its real parameter. -/
def shiftLevelPair (τ : AbstractShiftProfile T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace PreRealization
variable (R : τ.PreRealization) {ρ κ : Type} [Fintype ρ] [Fintype κ]

/-- Returns the subspace represented by the origin shifted by the negative of the parameter. -/
def shiftedReference (φ : ℝ) : R.N.toSubspaceSystem.Sub Unit := R.U (τ.sh (-φ) τ.o)
/-- Joins the realized profile level with the shifted reference subspace at the given parameter. -/
def boundedLevelSubspace (p : T × ℝ) : R.N.toSubspaceSystem.Sub Unit := R.U p.1 ⊔ R.shiftedReference p.2

theorem realization_generator_shift_add (ϑ shiftDelta : ℝ) (l : T) : R.U (τ.sh shiftDelta (τ.sh ϑ l)) = R.U (τ.sh (ϑ + shiftDelta) l) :=
  le_antisymm (R.mono (τ.shift_add_equiv ϑ shiftDelta l).1) (R.mono (τ.shift_add_equiv ϑ shiftDelta l).2)

theorem realization_generator_shift_zero (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.shift_zero_le l)) (R.mono (τ.le_shift_of_nonneg2 0 le_rfl l))

theorem shifted_reference_sub_eq (φ ϑ : ℝ) : R.shiftedReference (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [R.realization_generator_shift_add, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem shifted_reference_antitone : Antitone R.shiftedReference := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.shifted_reference_sub_eq]
  exact R.mono (τ.le_shift_of_nonneg2 _ (sub_nonneg.2 h) _)


theorem bounded_level_subspace_shift_origin (ϑ : ℝ) : R.boundedLevelSubspace (τ.shiftLevelPair ϑ (τ.o, 0)) = R.shiftedReference (-ϑ) := by
  simp [boundedLevelSubspace, shiftLevelPair, shiftedReference]

theorem bounded_level_subspace_origin : R.boundedLevelSubspace (τ.o, 0) = R.shiftedReference 0 := by
  simp [boundedLevelSubspace, shiftedReference, realization_generator_shift_zero]

theorem rel_eq_iSup_truncate {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (matrixSupSubspace v (fun i => R.U (l i)) ⊔ (R.shiftedReference φ).pow ρ) ((R.shiftedReference φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have statusFlagWeight := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.rank_fromCols_one_shift_eq φ φ' h v l, comp_sum_elim_eq, matrix_sup_from_cols_eq_sup, matrix_sup_const_of_split_surjective matrix_one_split_surjective] at statusFlagWeight

theorem rel_shifted_reference {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.shiftedReference φ) (R.shiftedReference φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [τ.rank_empty_cols_eq_zero, matrixSupSubspace, subspace_pow_unit_eq] using R.rel_eq_iSup_truncate h (0 : Matrix Unit Empty ℤ) Empty.elim

theorem rel_shifted_reference_ne_top (φ φ' : ℝ) : R.N.rel (R.shiftedReference φ) (R.shiftedReference φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.rel_shifted_reference h]
  · simp [R.N.rel_eq_zero_of_le (R.shifted_reference_antitone h)]

theorem toReal_rel_shift_eq (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.shiftedReference φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : IsSplitSurjective (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [matrix_sup_const_of_split_surjective ho, subspace_pow_unit_eq, subspace_pow_unit_eq] at h

/-- Relative rank against a shifted reference power is computed by the profile rank on the concatenated level lists. -/
theorem rel_matrix_sup_shifted_level_pairs (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (matrixSupSubspace v fun i => R.boundedLevelSubspace (τ.shiftLevelPair ϑ (a i))) ((R.shiftedReference (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have statusFlagWeight := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.rank_shift_invariance, comp_sum_elim_eq (fun x => R.U (τ.sh ϑ x)), matrix_sup_from_cols_eq_sup, ← matrix_sup_sup_compat] at statusFlagWeight
  simp only [← R.shifted_reference_sub_eq] at statusFlagWeight
  exact statusFlagWeight

theorem eventually_shifted_reference_le_join (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.shiftedReference (φ - ϑ) ≤ R.boundedLevelSubspace (τ.shiftLevelPair ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.shifted_reference_antitone (sub_le_sub_right h ϑ))

/-- Computes the relative rank of the mapped product of shifted generators by duplicating the matrix columns. -/
private theorem rel_mapped_product_shifted_reference (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.indexedSubspaceProduct fun j => R.boundedLevelSubspace (τ.shiftLevelPair ϑ (a j))).map t) ((R.shiftedReference (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  subspace_restrict_le (M := R.N.toSubspaceSystem) (fun j i => t j ((), i)) _ ▸ R.rel_matrix_sup_shifted_level_pairs ϑ φ _ a

/-- Each positive subspace term has an eventually finite relative rank profile that is independent of the common shift. -/
theorem exists_eventual_term_rel_profile (e : PositiveSubspaceTerm ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.boundedLevelSubspace ∘ τ.shiftLevelPair ϑ)) ((R.shiftedReference (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.exists_fin_subspace_presentation
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.eventually_shifted_reference_le_join ϑ (a j)] with φ hφ
  have hV : (R.shiftedReference (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.indexedSubspaceProduct fun j => R.boundedLevelSubspace (τ.shiftLevelPair ϑ (a j)) :=
    fun x hx => mem_indexed_subspace_product.2 fun j => hφ j (mem_subspace_coordinate_power.1 hx ((), j))
  have h := R.N.rel_fromRows_pow_eq_add hkp hV
  rw [rel_mapped_product_shifted_reference R, rel_mapped_product_shifted_reference R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem bounded_level_subspace_shift_zero (p : T × ℝ) : R.boundedLevelSubspace (τ.shiftLevelPair 0 p) = R.boundedLevelSubspace p := by
  simp [boundedLevelSubspace, shiftLevelPair, realization_generator_shift_zero]

/-- Uses joins of realized levels with shifted origins to construct isometric shift generators. -/
def toIsometricShiftGenerators : IsometricShiftGenerators R.N (T × ℝ) where
  U := R.boundedLevelSubspace
  o := (τ.o, 0)
  σ := τ.shiftLevelPair
  isom s _ _ e e' := by
    classical
    obtain ⟨c, hc⟩ := R.exists_eventual_term_rel_profile e
    obtain ⟨d, hd⟩ := R.exists_eventual_term_rel_profile (.infComapTerm 1 e e')
    have key : ∀ s, ∀ᶠ φ in atTop,
        R.N.rel (e.eval (R.boundedLevelSubspace ∘ τ.shiftLevelPair s)) (e'.eval (R.boundedLevelSubspace ∘ τ.shiftLevelPair s)) = c φ - d φ := fun s => by
      filter_upwards [hc s, hd s, PositiveSubspaceTerm.eventually_pow_le_positiveTerm_eval (V := fun φ => R.shiftedReference (φ - s))
        (U := fun _ => R.boundedLevelSubspace ∘ τ.shiftLevelPair s) (fun p => R.eventually_shifted_reference_le_join s p) (.infComapTerm 1 e e')]
        with φ hc' hd' hle
      simp only [PositiveSubspaceTerm.eval, subspace_pullback_one] at hd' hle
      have h := R.N.rel_add hle inf_le_left
      rw [hc'.2, hd'.2] at h
      rw [← R.N.rel_eq_rel_inf_right, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
    obtain ⟨φ, h, h'⟩ := ((key s).and (key 0)).exists
    simpa only [Function.comp_def, R.bounded_level_subspace_shift_zero] using h.trans h'.symm
  generator_shift_add s t p := by
    simp only [boundedLevelSubspace, shiftLevelPair, R.realization_generator_shift_add, sub_sub, add_comm t s]
  generator_shift_zero := R.bounded_level_subspace_shift_zero
  fin p := by
    rw [R.bounded_level_subspace_origin, boundedLevelSubspace]
    exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(R.toReal_rel_shift_eq _ _).trans_ne ENNReal.ofReal_ne_top, R.rel_shifted_reference_ne_top p.2 0⟩)
      (by simpa only [sup_idem] using R.N.rel_sup_sup_le_add (R.U p.1) (R.shiftedReference 0) (R.shiftedReference p.2) (R.shiftedReference 0)),
      ne_top_of_le_ne_top (R.rel_shifted_reference_ne_top 0 p.2) (R.N.rel_le_rel_of_right_ge _ le_sup_right)⟩
  chain s hs p := sup_le_sup (R.mono (τ.le_shift_of_nonneg2 s hs p.1)) (R.shifted_reference_antitone (sub_le_self _ hs))
  rel_shifted_origin s hs := by
    rw [R.bounded_level_subspace_shift_origin, R.bounded_level_subspace_origin, R.rel_shifted_reference (neg_nonpos.2 hs), zero_sub, neg_neg]

abbrev sys := R.toIsometricShiftGenerators.toShiftedLatticeSystemOfGenerators

theorem tendsto_rel_bounded_level_to_large_base (p : T × ℝ) : R.N.IsReductionCompatible atTop (fun _ => R.boundedLevelSubspace p) fun φ : ℝ => R.shiftedReference (-φ) := by
  refine RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_of_le_tendsto_zero
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.tendsto_unit_rank_atBot_zero p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.rel_sup_sup_le_add (R.U p.1) (R.shiftedReference (-φ)) (R.shiftedReference p.2) (R.shiftedReference (-φ))
    rwa [sup_idem, R.N.rel_eq_zero_of_le (R.shifted_reference_antitone (neg_le.1 h)), add_zero, R.toReal_rel_shift_eq] at h'

theorem prime_gap_nonneg_on_test_tensors : R.sys.IsRegularShiftedSystem := by
  refine R.toIsometricShiftGenerators.prime_gap_nonneg_on_test_tensors (fun p => (R.tendsto_rel_bounded_level_to_large_base p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.bounded_level_subspace_shift_origin φ).ge)) fun p => RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.bounded_level_subspace_shift_origin _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.shifted_reference_antitone h))

theorem shifted_base_pow_eq_generator_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.sys.shiftedBasePow φ ρ = (R.shiftedReference φ).pow ρ := by
  rw [IsometricShiftGenerators.shifted_base_pow_eq_generator_pow]
  exact congrArg _ ((R.bounded_level_subspace_shift_origin _).trans (by rw [neg_neg]))

end PreRealization

/-- Every abstract shift profile admits a lattice realization, which can be constructed from a preliminary realization. -/
theorem PreRealization.nonempty_lattice_realization {τ : AbstractShiftProfile T} (R : τ.PreRealization) : Nonempty τ.LatticeRealization := by
  have hO (φ : ℝ) : R.sys.shiftedBasePow φ Unit = R.shiftedReference φ := by rw [R.shifted_base_pow_eq_generator_pow, subspace_pow_unit_eq]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.sys.shiftedBasePow p.2 Unit) = R.toIsometricShiftGenerators.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.sys.DigitFiltrationRelations fun p : T × ℝ => R.U p.1 ⊔ R.sys.shiftedBasePow p.2 Unit :=
    hatom ▸ R.toIsometricShiftGenerators.gen
  exact ⟨{
    N := R.sys
    prime_gap_nonneg_on_test_tensors := R.prime_gap_nonneg_on_test_tensors
    U := R.U
    mono := R.mono
    eval_base_eq := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.sys.L Unit) = ⟨_, R.toIsometricShiftGenerators.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact R.toIsometricShiftGenerators.shift_action_eq_of_graph (eval_mem_evalGraphClosure (PositiveSubspaceTerm.gen (l, φ)))
    value := fun φ ρ κ _ _ v l => by
      classical
      rw [R.shifted_base_pow_eq_generator_pow]
      have hO' : R.boundedLevelSubspace (τ.sh (-φ) τ.o, φ) = R.shiftedReference φ := sup_idem _
      have hA : matrixSupSubspace v (fun i => R.U (l i)) ⊔ (R.shiftedReference φ).pow ρ ∈ R.sys.L ρ := by
        have e := matrix_sup_from_cols_eq_sup (M := R.N.toSubspaceSystem) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.shiftedReference φ)
            fun _ => R.shiftedReference φ
        rw [matrix_sup_const_of_split_surjective matrix_one_split_surjective, matrix_sup_sup_compat, sup_assoc, sup_eq_right.2 (show matrixSupSubspace v _ ≤ _ from Finset.sup_le fun i _ => vector_image_le_coordinate_pow _ _)]
            at e
        rw [← e]
        exact R.sys.matrixSupSubspace_mem_lattice (isSplitSurjective_fromCols_one v)
          (Sum.rec (fun i => R.toIsometricShiftGenerators.gen.1 (l i, φ)) fun _ => hO' ▸ R.toIsometricShiftGenerators.gen.1 _)
      have hB : (R.shiftedReference φ).pow ρ ∈ R.sys.L ρ := R.shifted_base_pow_eq_generator_pow φ ρ ▸ shifted_base_pow_mem_lattice (N := R.sys) φ
      have hComputedEstimate : R.sys.integerMatrixDegreeDefect ((R.shiftedReference φ).pow ρ) = -φ * Fintype.card ρ := by
        rw [← R.shifted_base_pow_eq_generator_pow, ShiftedLatticeSystem.shiftedBasePow, ShiftedLatticeSystem.valuation_shift_eq_add_mul_rank, ShiftedLatticeSystem.defect_base_pow_eq_zero, zero_add]
      have h := ShiftedLatticeSystem.defect_sub_eq_rel_sub_rel ⟨_, hA⟩ ⟨_, hB⟩
      dsimp only at h
      erw [R.rel_eq_iSup_truncate le_rfl, R.N.rel_eq_zero_of_le le_sup_right, sub_self, mul_zero, add_zero,
        ENNReal.toReal_ofReal (FiniteProfileRealization.profile_rank_nonneg τ φ v l), ENNReal.toReal_zero, hComputedEstimate] at h
      linear_combination (norm := ring1!) h }⟩

variable (τ) in
theorem nonempty_lattice_realization : Nonempty τ.LatticeRealization :=
  τ.nonempty_pre_realization.elim fun R => R.nonempty_lattice_realization
end AbstractShiftProfile

end Shukta

namespace Shukta.ShiftedLatticeCompletion
open SubspaceSystem SubspaceSystem.Sub
section
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def integerMatrixKernelPart (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

/-- The product of the ambient modules modulo the corresponding members of the defining tower. -/
abbrev QuotientProduct : Type u := ∀ q, M.W ⧸ integerMatrixKernelPart P q

def limitComparison (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → QuotientProduct P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotient_projection_surjective : Function.Surjective (limitComparison P ι) := fun x => by
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (integerMatrixKernelPart P q) (x k q)
  exact ⟨fun q k => y k q, funext₂ hy⟩

/-- The image of the product of a subspace tower under the coordinatewise quotient map. -/
def quotientTowerImage (A : ℕ → M.Sub ι) : Submodule R (ι → QuotientProduct P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (limitComparison P ι)

theorem mem_quotient_tower_image_of_forall {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : limitComparison P ι y ∈ quotientTowerImage P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

theorem quotient_projection_matrix_action (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    generated_subspace_action (QuotientProduct P) t (limitComparison P ι y) = limitComparison P κ fun q => generated_subspace_action M.W t (y q) := by
  funext k q
  simp [limitComparison, generated_subspace_action_apply, ← Submodule.mkQ_apply, map_sum]

theorem quotient_projection_eq_iff_sub_mem {y z : ℕ → ι → M.W} : limitComparison P ι y = limitComparison P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => mem_subspace_coordinate_power.2 fun k => (Submodule.Quotient.eq (integerMatrixKernelPart P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (integerMatrixKernelPart P q)).2 (mem_subspace_coordinate_power.1 (h q) k)⟩

theorem mem_quotient_tower_image_iff {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    limitComparison P ι y ∈ quotientTowerImage P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (quotient_projection_eq_iff_sub_mem P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((quotient_projection_eq_iff_sub_mem P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem quotient_tower_image_le_iff {A B : ℕ → M.Sub ι} : quotientTowerImage P A ≤ quotientTowerImage P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (mem_quotient_tower_image_iff P).1 (h (mem_quotient_tower_image_of_forall P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (mem_quotient_tower_image_iff P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)


theorem quotient_tower_image_bot : quotientTowerImage P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [quotientTowerImage]

theorem quotient_tower_image_sup (A B : ℕ → M.Sub ι) : quotientTowerImage P (fun q => A q ⊔ B q) = quotientTowerImage P A ⊔ quotientTowerImage P B := by
  refine le_antisymm ?_ (sup_le ((quotient_tower_image_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)
    ((quotient_tower_image_le_iff P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl : a + b = y := funext e
  rw [map_add]
  exact Submodule.add_mem_sup (mem_quotient_tower_image_of_forall P ha) (mem_quotient_tower_image_of_forall P hb)

theorem quotient_tower_image_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    quotientTowerImage P (fun q => (A q).map t) = (quotientTowerImage P A).map (generated_subspace_action (QuotientProduct P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => mem_subspace_map.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← quotient_projection_matrix_action]
    exact Submodule.mem_map_of_mem (mem_quotient_tower_image_of_forall P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [quotient_projection_matrix_action]
    exact mem_quotient_tower_image_of_forall P fun q => mem_subspace_map.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

/-- A decreasing subspace tower whose terms contain the corresponding powers of the base tower. -/
structure IsSaturatedAntitoneTower (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem IsSaturatedAntitoneTower.sup_base_eq (hA : IsSaturatedAntitoneTower P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem IsSaturatedAntitoneTower.meet_closed (hA : IsSaturatedAntitoneTower P A) (hB : IsSaturatedAntitoneTower P B) : IsSaturatedAntitoneTower P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem IsSaturatedAntitoneTower.pullbackTensorValuation (t : Matrix κ ι R) (hC : IsSaturatedAntitoneTower P C) : IsSaturatedAntitoneTower P fun q => (C q).pullbackTensorValuation t :=
  ⟨fun _ _ h => subspace_pullback_mono t (hC.anti h), fun q => subspace_map_le_iff_le_pullback.1 ((matrix_map_pow_le t _).trans (hC.ge q))⟩
theorem is_saturated_tower_sup_base (hP : Antitone P) (hA : Antitone A) : IsSaturatedAntitoneTower P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (subspace_coordinate_power_mono (hP h)), fun _ => le_sup_right⟩

private theorem quotient_image_le_iff_of_saturated (hB : IsSaturatedAntitoneTower P B) : quotientTowerImage P A ≤ quotientTowerImage P B ↔ ∀ q, A q ≤ B q := by
  simp only [quotient_tower_image_le_iff, hB.sup_base_eq]

private theorem mem_quotient_image_iff_of_saturated (hA : IsSaturatedAntitoneTower P A) {y : ℕ → ι → M.W} : limitComparison P ι y ∈ quotientTowerImage P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp only [mem_quotient_tower_image_iff, hA.sup_base_eq]

theorem quotient_tower_image_inf (hA : IsSaturatedAntitoneTower P A) (hB : IsSaturatedAntitoneTower P B) :
    quotientTowerImage P (fun q => A q ⊓ B q) = quotientTowerImage P A ⊓ quotientTowerImage P B := by
  refine le_antisymm (le_inf ((quotient_image_le_iff_of_saturated hA).2 fun _ => inf_le_left)
    ((quotient_image_le_iff_of_saturated hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := quotient_projection_surjective P x
  exact mem_quotient_tower_image_of_forall P fun q => Submodule.mem_inf.2 ⟨(mem_quotient_image_iff_of_saturated hA).1 h₁ q, (mem_quotient_image_iff_of_saturated hB).1 h₂ q⟩

/-- For a decreasing tower containing the base powers, the quotient image of the tower of preimages equals the preimage of its quotient image. -/
theorem quotient_tower_image_comap (t : Matrix κ ι R) (hC : IsSaturatedAntitoneTower P C) :
    quotientTowerImage P (fun q => (C q).pullbackTensorValuation t) = (quotientTowerImage P C).comap (generated_subspace_action (QuotientProduct P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, quotient_projection_matrix_action]
    exact mem_quotient_tower_image_of_forall P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := quotient_projection_surjective P x
    rw [Submodule.mem_comap, quotient_projection_matrix_action, mem_quotient_image_iff_of_saturated hC] at hx
    exact mem_quotient_tower_image_of_forall P hx

variable (P) in
/-- The submodules of the product of quotients represented by decreasing sequences of subspaces. -/
def presentedSubspaces (ι : Type) : Set (Submodule R (ι → QuotientProduct P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ quotientTowerImage P A = S}

/-- Every presented subspace for a decreasing base tower has a decreasing representative containing the base powers. -/
theorem exists_saturated_quotient_tower (hP : Antitone P) {S : Submodule R (ι → QuotientProduct P)} (h : S ∈ presentedSubspaces P ι) :
    ∃ A, IsSaturatedAntitoneTower P A ∧ quotientTowerImage P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, is_saturated_tower_sup_base hP fun _ _ h => hA h, le_antisymm ((quotient_tower_image_le_iff P).2 fun _ => le_rfl) ((quotient_tower_image_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)⟩

theorem realized_subspaces_closed (hP : Antitone P) : IsSubspaceSystemFamily R (QuotientProduct P) (presentedSubspaces P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, quotient_tower_image_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := exists_saturated_quotient_tower hP hS
    obtain ⟨B, hB, rfl⟩ := exists_saturated_quotient_tower hP hT
    exact ⟨_, fun _ _ h => (hA.meet_closed hB).anti h, quotient_tower_image_inf hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), quotient_tower_image_sup P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => subspace_map_mono t (hA h), quotient_tower_image_map P t A⟩
  matrix_preimage_mem t _ hS := by
    obtain ⟨C, hC, rfl⟩ := exists_saturated_quotient_tower hP hS
    exact ⟨_, fun _ _ h => (hC.pullbackTensorValuation t).anti h, quotient_tower_image_comap t hC⟩

abbrev presentedSubspaceSystem (hP : Antitone P) : SubspaceSystem.{u} R := SubspaceSystem.ofSubspaceFamily (QuotientProduct P) (presentedSubspaces P) (realized_subspaces_closed hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (presentedSubspaceSystem hP).Sub ι := ⟨quotientTowerImage P A, A, hA, rfl⟩

def tow (S : (presentedSubspaceSystem hP).Sub ι) : ℕ → M.Sub ι := (exists_saturated_quotient_tower hP S.2).choose

theorem tow_is_saturated_antitone (S : (presentedSubspaceSystem hP).Sub ι) : IsSaturatedAntitoneTower P (tow hP S) := (exists_saturated_quotient_tower hP S.2).choose_spec.1
theorem quotient_tower_image_tow (S : (presentedSubspaceSystem hP).Sub ι) : quotientTowerImage P (tow hP S) = S.1 := (exists_saturated_quotient_tower hP S.2).choose_spec.2
theorem tow_eq_sup_base_of_representation {S : (presentedSubspaceSystem hP).Sub ι} (h : quotientTowerImage P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := tow_is_saturated_antitone hP S
  exact le_antisymm ((quotient_tower_image_le_iff P).1 ((quotient_tower_image_tow hP S).trans h.symm).le q)
    (sup_le ((quotient_image_le_iff_of_saturated hT).1 (h.trans (quotient_tower_image_tow hP S).symm).le q) (hT.ge q))
theorem tow_mono {S T : (presentedSubspaceSystem hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q :=
  (quotient_image_le_iff_of_saturated (tow_is_saturated_antitone hP T)).1 (by rwa [quotient_tower_image_tow, quotient_tower_image_tow]) q
private theorem tow_eq_of_saturated_representation (hA : IsSaturatedAntitoneTower P A) {S : (presentedSubspaceSystem hP).Sub ι} (h : quotientTowerImage P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (tow_eq_sup_base_of_representation hP h q).trans (hA.sup_base_eq q)
theorem tow_inf_eq (S T : (presentedSubspaceSystem hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  tow_eq_of_saturated_representation hP ((tow_is_saturated_antitone hP S).meet_closed (tow_is_saturated_antitone hP T))
    (by rw [quotient_tower_image_inf (tow_is_saturated_antitone hP S) (tow_is_saturated_antitone hP T), quotient_tower_image_tow, quotient_tower_image_tow]; rfl) q
theorem tow_pullback_eq (t : Matrix κ ι R) (T : (presentedSubspaceSystem hP).Sub κ) (q : ℕ) :
    tow hP (T.pullbackTensorValuation t) q = (tow hP T q).pullbackTensorValuation t :=
  tow_eq_of_saturated_representation hP ((tow_is_saturated_antitone hP T).pullbackTensorValuation t) (by rw [quotient_tower_image_comap t (tow_is_saturated_antitone hP T), quotient_tower_image_tow]; rfl) q
theorem tow_map_sup_eq (t : Matrix κ ι R) (S : (presentedSubspaceSystem hP).Sub ι) (T : (presentedSubspaceSystem hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_eq_sup_base_of_representation hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [quotient_tower_image_sup, quotient_tower_image_map, quotient_tower_image_tow, quotient_tower_image_tow]; rfl) q,
    sup_assoc, (tow_is_saturated_antitone hP T).sup_base_eq]

end

section
variable {R : Type} [CommRing R] {M : RelativeRankSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]


variable (M) in
def presentationRank (A B : ℕ → M.toSubspaceSystem.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toSubspaceSystem.Sub ι}

theorem presentation_rank_zero_of_cofinal_le (h : ∀ q, ∃ q', A q' ≤ B q) : presentationRank M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.rel_eq_zero_of_le hq).le)

theorem presentation_rank_eq_of_tail_rel_eq {A' B' : ℕ → M.toSubspaceSystem.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : presentationRank M A B = presentationRank M A' B' :=
  iSup_congr fun q => by
    rw [← Antitone.iInf_nat_add (fun _ _ h => M.rel_le_rel_of_left_le (hA h) (B q)) q, ← Antitone.iInf_nat_add (fun _ _ h => M.rel_le_rel_of_left_le (hA' h) (B' q)) q]
    exact iInf_congr fun n => h _ _ (Nat.le_add_left q n)


theorem add_eq_of_ordered_indices (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : presentationRank M A C = presentationRank M A B + presentationRank M B C := by
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (presentationRank M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
          (iInf_mono fun n => M.rel_triangle_bound _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
            add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
      _ = presentationRank M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
      _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q
  unfold presentationRank
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.rel_le_rel_of_right_ge (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.rel_le_rel_of_right_ge (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.rel_eq_rel_inf_right _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.rel_eq_rel_inf_right]
    congr 1
    exact M.rel_eq_of_inf_eq (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.rel_le_rel_of_left_le (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.rel_le_rel_of_left_le (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.toSubspaceSystem.Sub Unit} (hP : Antitone P)

theorem is_relative_rank_of_rank_function : IsRelativeRank (presentedSubspaceSystem hP) fun S T => presentationRank M (tow hP S) (tow hP T) where
  rel_eq_zero_of_le h := presentation_rank_zero_of_cofinal_le fun q => ⟨q, tow_mono hP h q⟩
  rel_eq_rel_inf_right S T := by
    have hS := (tow_is_saturated_antitone hP S).anti
    rw [funext (tow_inf_eq hP S T)]
    exact presentation_rank_eq_of_tail_rel_eq hS hS fun q q' h => M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := add_eq_of_ordered_indices (tow_is_saturated_antitone hP _).anti (tow_is_saturated_antitone hP _).anti (tow_is_saturated_antitone hP _).anti
    (tow_mono hP hCB) (tow_mono hP hBA)
  rel_map t S T := by
    have hS := (tow_is_saturated_antitone hP S).anti
    have hT := (tow_is_saturated_antitone hP T).anti
    rw [funext (tow_map_sup_eq hP t S T), funext (tow_pullback_eq hP t T)]
    refine (presentation_rank_eq_of_tail_rel_eq hS (fun _ _ h => sup_le_sup (subspace_map_mono t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.rel_sup_right_eq, ← M.rel_sup_eq_of_le (hT h), sup_comm]

variable (M P) in
structure IsDegreeRealization where
  N : CompleteRelativeRankSystem.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toSubspaceSystem.Sub ι) → N.toSubspaceSystem.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubspaceSystem.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = presentationRank M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toSubspaceSystem.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubspaceSystem.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toSubspaceSystem.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubspaceSystem.Sub ι}, IsSaturatedAntitoneTower P A → IsSaturatedAntitoneTower P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toSubspaceSystem.Sub κ}, IsSaturatedAntitoneTower P B →
    lim (fun q => (B q).pullbackTensorValuation t) = (lim B).pullbackTensorValuation t

open Classical in
def mk' (A : ℕ → M.toSubspaceSystem.Sub ι) : (presentedSubspaceSystem hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem mk_prime_val_of_antitone (hA : Antitone A) : (mk' hP A).1 = quotientTowerImage P A := by
  simp only [mk', hA, dite_true]
  rfl

private theorem mk_prime_eq_of_image_eq {S : (presentedSubspaceSystem hP).Sub ι} (hA : Antitone A) (h : quotientTowerImage P A = S.1) : mk' hP A = S :=
  Subtype.ext ((mk_prime_val_of_antitone hP hA).trans h)

include hP in
theorem scalar_extension_comparison : Nonempty (IsDegreeRealization M P) := by
  obtain ⟨N, φ, hφ⟩ := (RelativeRankSubspaceSystem.ofSubspaceFamily (presentedSubspaceSystem hP) _ (is_relative_rank_of_rank_function hP)).exists_relative_rank_completion
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show presentationRank M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (tow_eq_sup_base_of_representation hP (mk_prime_val_of_antitone hP hA).symm), funext (tow_eq_sup_base_of_representation hP (mk_prime_val_of_antitone hP hB).symm)]
    refine presentation_rank_eq_of_tail_rel_eq (is_saturated_tower_sup_base hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.rel_sup_eq_of_le ((subspace_coordinate_power_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [mk_prime_eq_of_image_eq (S := ⊥) hP antitone_const (quotient_tower_image_bot P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [mk_prime_eq_of_image_eq (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [quotient_tower_image_sup, ← mk_prime_val_of_antitone hP hA, ← mk_prime_val_of_antitone hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [mk_prime_eq_of_image_eq (S := (mk' hP A).map t) hP (fun _ _ h => subspace_map_mono t (hA h))
      (by rw [quotient_tower_image_map, ← mk_prime_val_of_antitone hP hA]; rfl), φ.app_map_eq]
  · intro ι _ A B hA hB
    rw [mk_prime_eq_of_image_eq (S := mk' hP A ⊓ mk' hP B) hP (hA.meet_closed hB).anti
      (by rw [quotient_tower_image_inf hA hB, ← mk_prime_val_of_antitone hP hA.anti, ← mk_prime_val_of_antitone hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [mk_prime_eq_of_image_eq (S := (mk' hP B).pullbackTensorValuation t) hP (hB.pullbackTensorValuation t).anti
      (by rw [quotient_tower_image_comap t hB, ← mk_prime_val_of_antitone hP hB.anti]; rfl), φ.app_pullback_eq]

namespace IsDegreeRealization
variable (r : IsDegreeRealization M P)

theorem lim_le_of_rel_tendsto_zero (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem rel_tendsto_zero_of_lim_le (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.rel_le_rel_of_left_le (hA h) _

theorem lim_le_of_eventual_containment (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (presentation_rank_zero_of_cofinal_le h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_le_of_eventual_containment hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem lim_eq_of_eventually_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.lim_le_of_eventual_containment hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.lim_le_of_eventual_containment hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem sup_base_eq (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_le_of_eventual_containment (is_saturated_tower_sup_base hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (is_saturated_tower_sup_base hP hA).anti fun _ => le_sup_left)
end IsDegreeRealization

end

section
variable {R : Type} [CommRing R] {N : ShiftedLatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
/-- The sequence of base subspaces at nonnegative integer shifts. -/
def baseTower (q : ℕ) : N.toSubspaceSystem.Sub Unit := N.shiftedBasePow q Unit

theorem base_tower_antitone : Antitone (baseTower N) := fun _ _ hpq => shifted_base_pow_antitone (Nat.cast_le.2 hpq)

@[simp] theorem base_tower_pow (q : ℕ) : (baseTower N q).pow ι = N.shiftedBasePow q ι := shifted_base_pow_unit_pow _

def HasIntegrableWeightedTail (B : N.toSubspaceSystem.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.shiftedBasePow q ι) B) atTop (𝓝 0)

theorem base_rel_tendsto_zero_of_regular (h : N.IsRegularShiftedSystem) {B : N.toSubspaceSystem.Sub ι} (hB : B ∈ N.L ι) : HasIntegrableWeightedTail B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun _ => le_add_self

theorem HasIntegrableWeightedTail.pullbackTensorValuation {B : N.toSubspaceSystem.Sub κ} (hB : HasIntegrableWeightedTail B) (t : Matrix κ ι R) : HasIntegrableWeightedTail (B.pullbackTensorValuation t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le) fun q => ?_
  dsimp only
  rw [← N.rel_map, N.rel_sup_right_eq]
  exact N.rel_le_rel_of_left_le (map_shifted_base_pow_le t _) B

theorem HasIntegrableWeightedTail.tendsto_of_approximation {B : N.toSubspaceSystem.Sub ι} (hB : HasIntegrableWeightedTail B) : N.IsReductionCompatible atTop (fun q : ℕ => B ⊔ N.shiftedBasePow q ι) fun _ => B :=
  (RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (.of_forall fun _ => le_rfl)).relTendsto_sup_left (show N.IsReductionCompatible atTop (fun q : ℕ => N.shiftedBasePow q ι) _ from hB)

variable (r : IsDegreeRealization N.toRelativeRankSubspaceSystem (baseTower N)) {A B : N.toSubspaceSystem.Sub ι} {C : N.toSubspaceSystem.Sub κ}

def pairCopyEmbed (A : N.toSubspaceSystem.Sub ι) : r.N.toSubspaceSystem.Sub ι := r.lim fun _ => A


theorem pair_copy_embed_sup (A B : N.toSubspaceSystem.Sub ι) : pairCopyEmbed r (A ⊔ B) = pairCopyEmbed r A ⊔ pairCopyEmbed r B :=
    r.sup antitone_const antitone_const

theorem pair_copy_embed_map (t : Matrix κ ι R) (A : N.toSubspaceSystem.Sub ι) : pairCopyEmbed r (A.map t) = (pairCopyEmbed r A).map t :=
    r.map t antitone_const

theorem pair_copy_embed_mono (h : A ≤ B) : pairCopyEmbed r A ≤ pairCopyEmbed r B := r.mono antitone_const antitone_const fun _ => h

private theorem pair_copy_embed_finset_sup {J : Type} (s : Finset J) (f : J → N.toSubspaceSystem.Sub ι) :
    pairCopyEmbed r (s.sup f) = s.sup fun j => pairCopyEmbed r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact r.bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, pair_copy_embed_sup, ih]

theorem pair_copy_embed_pow (U : N.toSubspaceSystem.Sub Unit) : pairCopyEmbed r (U.pow ι) = (pairCopyEmbed r U).pow ι := by
  rw [coordinate_pow_eq_sup_maps, coordinate_pow_eq_sup_maps, pair_copy_embed_finset_sup]
  simp only [pair_copy_embed_map]

theorem pair_copy_embed_direct_sum (A : N.toSubspaceSystem.Sub ι) (C : N.toSubspaceSystem.Sub κ) : pairCopyEmbed r (A.degree_direct_sum_of_generated C) =
    (pairCopyEmbed r A).degree_direct_sum_of_generated (pairCopyEmbed r C) := by
  classical
  rw [direct_sum_eq_sup_row_embeddings, direct_sum_eq_sup_row_embeddings, pair_copy_embed_sup, pair_copy_embed_map, pair_copy_embed_map]

theorem const_sup_base_is_saturated_tower (A : N.toSubspaceSystem.Sub ι) : IsSaturatedAntitoneTower (baseTower N) fun q => A ⊔ (baseTower N q).pow ι :=
  is_saturated_tower_sup_base base_tower_antitone antitone_const

theorem pair_copy_embed_eq_lim_sup_base (A : N.toSubspaceSystem.Sub ι) : pairCopyEmbed r A = r.lim fun q => A ⊔ (baseTower N q).pow ι :=
  (r.sup_base_eq base_tower_antitone antitone_const).symm

theorem pair_copy_embed_rel_eq (A : N.toSubspaceSystem.Sub ι) (hB : HasIntegrableWeightedTail B) : r.N.rel (pairCopyEmbed r A) (pairCopyEmbed r B) = N.rel A B := by
  simp only [pairCopyEmbed]
  rw [r.rel antitone_const antitone_const, presentationRank]
  simp only [iInf_const, base_tower_pow]
  set S := ⨆ q : ℕ, N.rel A (B ⊔ N.shiftedBasePow q ι)
  refine le_antisymm (iSup_le fun _ => N.rel_le_rel_of_right_ge A le_sup_left) ?_
  have lim : Tendsto (fun q : ℕ => S + N.rel (B ⊔ N.shiftedBasePow q ι) B) atTop (𝓝 S) := by
    simpa only [add_zero] using (show Tendsto (fun q : ℕ => N.rel (B ⊔ N.shiftedBasePow q ι) B) atTop (𝓝 0) from hB.tendsto_of_approximation).const_add S
  exact ge_of_tendsto' lim fun q => (N.rel_triangle_bound A (B ⊔ N.shiftedBasePow q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.shiftedBasePow q ι)) q) le_rfl)

theorem pair_copy_embed_le_iff (hB : HasIntegrableWeightedTail B) : pairCopyEmbed r A ≤ pairCopyEmbed r B ↔ A ≤ B :=
  ⟨fun hle => N.strict (by rw [← pair_copy_embed_rel_eq r A hB]; exact r.N.rel_eq_zero_of_le hle), pair_copy_embed_mono r⟩

theorem pair_copy_embed_inf (hA : HasIntegrableWeightedTail A) (hB : HasIntegrableWeightedTail B) : pairCopyEmbed r (A ⊓ B) = pairCopyEmbed r A ⊓ pairCopyEmbed r B := by
  refine le_antisymm (le_inf (pair_copy_embed_mono r inf_le_left) (pair_copy_embed_mono r inf_le_right)) ?_
  have hT := (const_sup_base_is_saturated_tower A).meet_closed (const_sup_base_is_saturated_tower B)
  rw [pair_copy_embed_eq_lim_sup_base r A, pair_copy_embed_eq_lim_sup_base r B, ← r.inf (const_sup_base_is_saturated_tower A) (const_sup_base_is_saturated_tower B)]
  refine r.lim_le_of_rel_tendsto_zero hT.anti antitone_const fun q => ?_
  simp only [base_tower_pow]
  exact (hA.tendsto_of_approximation.meet_closed hB.tendsto_of_approximation).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem pair_copy_embed_comap (t : Matrix κ ι R) (hC : HasIntegrableWeightedTail C) : pairCopyEmbed r (C.pullbackTensorValuation t) = (pairCopyEmbed r C).pullbackTensorValuation t := by
  have hT := (const_sup_base_is_saturated_tower C).pullbackTensorValuation t
  rw [pair_copy_embed_eq_lim_sup_base r C, ← r.comap t (const_sup_base_is_saturated_tower C)]
  refine le_antisymm (r.mono antitone_const hT.anti fun _ => subspace_pullback_mono t le_sup_left) ?_
  refine r.lim_le_of_rel_tendsto_zero hT.anti antitone_const fun q => ?_
  simp only [base_tower_pow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC.tendsto_of_approximation (fun _ => zero_le) fun q' => ?_
  dsimp only
  refine (N.rel_le_rel_of_right_ge _ le_sup_left).trans ?_
  rw [← N.rel_map]
  exact N.rel_le_rel_of_left_le (sup_le (matrix_map_comap_le t _) le_sup_left) _

variable (h : N.IsRegularShiftedSystem)
include h

/-- For members of a regular shifted lattice, the realization embedding preserves intersection with a matrix preimage. -/
theorem pair_copy_embed_inf_comap (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    pairCopyEmbed r (A ⊓ C.pullbackTensorValuation t) = pairCopyEmbed r A ⊓ (pairCopyEmbed r C).pullbackTensorValuation t := by
  rw [pair_copy_embed_inf r (base_rel_tendsto_zero_of_regular h hA) ((base_rel_tendsto_zero_of_regular h hC).pullbackTensorValuation t), pair_copy_embed_comap r t (base_rel_tendsto_zero_of_regular h hC)]



/-- The sublattice obtained by embedding the members of the original shifted lattice in the realization. -/
def embeddedLattice (ι : Type) [Fintype ι] : Sublattice (r.N.toSubspaceSystem.Sub ι) :=
  ⟨pairCopyEmbed r '' (N.L ι : Set (N.toSubspaceSystem.Sub ι)), by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, (N.L ι).sup_mem hA hB, pair_copy_embed_sup r A B⟩, by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, (N.L ι).inf_mem hA hB, pair_copy_embed_inf r (base_rel_tendsto_zero_of_regular h hA) (base_rel_tendsto_zero_of_regular h hB)⟩⟩

theorem pair_copy_embed_mem_lattice (hA : A ∈ N.L ι) : pairCopyEmbed r A ∈ embeddedLattice r h ι := ⟨A, hA, rfl⟩


/-- The order isomorphism from the original lattice onto its image under the constant-tower embedding. -/
def embeddedLatticeIso (ι : Type) [Fintype ι] : N.L ι ≃o embeddedLattice r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun A : N.L ι => (⟨_, pair_copy_embed_mem_lattice r h A.2⟩ : embeddedLattice r h ι))
    fun _ B => pair_copy_embed_le_iff r (base_rel_tendsto_zero_of_regular h B.2)) (by rintro ⟨_, A, hA, rfl⟩; exact ⟨⟨A, hA⟩, rfl⟩)

@[simp] theorem coe_embedded_lattice_iso (A : N.L ι) : (embeddedLatticeIso r h ι A).1 = pairCopyEmbed r A.1 := rfl

/-- Transports the real shift through the order isomorphism to the embedded lattice. -/
def transportedShift (s : ℝ) (ι : Type) [Fintype ι] : embeddedLattice r h ι ≃o embeddedLattice r h ι :=
  ((embeddedLatticeIso r h ι).symm.trans (N.shift s ι)).trans (embeddedLatticeIso r h ι)

theorem transported_shift_apply_iso (s : ℝ) (A : N.L ι) : transportedShift r h s ι (embeddedLatticeIso r h ι A) =
    embeddedLatticeIso r h ι (N.shift s ι A) := by
  rw [transportedShift, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem coe_transported_shift_of_repr (s : ℝ) {S : embeddedLattice r h ι} (A : N.L ι) (e : S.1 = pairCopyEmbed r A.1) :
    (transportedShift r h s ι S).1 = pairCopyEmbed r (N.shift s ι A).1 := by
  obtain rfl : S = embeddedLatticeIso r h ι A := Subtype.ext e
  rw [transported_shift_apply_iso, coe_embedded_lattice_iso]

/-- The embedded lattice is closed under sequential limits for the symmetric relative rank distance. -/
theorem mem_embedded_lattice_of_rel_tendsto (S : ℕ → r.N.toSubspaceSystem.Sub ι) (T : r.N.toSubspaceSystem.Sub ι) (hS : ∀ n, S n ∈ embeddedLattice r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ embeddedLattice r h ι := by
  have hS' : ∀ n, ∃ A ∈ N.L ι, pairCopyEmbed r A = S n := hS
  choose a ha e using hS'
  rw [← SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero] at lim
  obtain ⟨B, hB⟩ := N.complete.exists_limit_of_valuation_cauchy a fun ε hε => (EMetric.cauchySeq_iff.1 lim.cauchySeq ε hε).imp fun k hk m hm n hn => by
    rw [← pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (ha n)), e, e]
    exact le_self_add.trans (hk m hm n hn).le
  have hB' := N.closed a B ha hB
  refine ⟨B, hB', tendsto_nhds_unique (SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.2 (hB.congr fun n => ?_)) lim⟩
  rw [← e, pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h hB'), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (ha n))]

def norm : ShiftedLatticeSystem.{u} R where
  toCompleteRelativeRankSystem := r.N
  o := pairCopyEmbed r N.o
  L ι _ := embeddedLattice r h ι
  base_pow_mem_lattice ι _ := ⟨_, N.base_pow_mem_lattice ι, pair_copy_embed_pow r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← pair_copy_embed_pow, pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h hA), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (N.base_pow_mem_lattice ι))]
    exact N.fin A hA
  inf_comap_mem_lattice t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_mem_lattice t A hA B hB, pair_copy_embed_inf_comap r h t hA hB⟩
  map_sup_mem_lattice t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem_lattice t A hA B hB, by rw [pair_copy_embed_sup, pair_copy_embed_map]⟩
  map_mem' t s scalarExtensionGaloisAction := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s scalarExtensionGaloisAction).1 A hA, pair_copy_embed_map r t A⟩,
      ⟨_, (N.map_mem' t s scalarExtensionGaloisAction).2 A hA, pair_copy_embed_comap r s (base_rel_tendsto_zero_of_regular h hA)⟩]
  directSum_mem_lattice := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.directSum_mem_lattice A hA B hB, pair_copy_embed_direct_sum r A B⟩
  closed := mem_embedded_lattice_of_rel_tendsto r h
  shift s ι _ := transportedShift r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    rw [transported_shift_apply_iso, transported_shift_apply_iso, transported_shift_apply_iso, N.shift_add]
  rel_shift_invariant s ι _ S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h ι).surjective T
    simp only [transported_shift_apply_iso, coe_embedded_lattice_iso]
    rw [pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h B.2), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (N.shift s ι B).2), N.rel_shift_invariant]
  base_pow_le_shift_and_rel s ι _ hs := by
    rw [coe_transported_shift_of_repr r h s ⟨_, N.base_pow_mem_lattice ι⟩ (pair_copy_embed_pow r N.o).symm, ← pair_copy_embed_pow,
        pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (N.base_pow_mem_lattice ι))]
    exact ⟨pair_copy_embed_mono r (N.base_pow_le_shift_and_rel s ι hs).1, (N.base_pow_le_shift_and_rel s ι hs).2⟩
  shift_map_sup_eq s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h κ).surjective T
    rw [coe_transported_shift_of_repr r h s ⟨_, N.map_sup_mem_lattice t A.1 A.2 B.1 B.2⟩
        (by dsimp only; rw [pair_copy_embed_sup, pair_copy_embed_map]; rfl), N.shift_map_sup_eq,
      pair_copy_embed_sup, pair_copy_embed_map, transported_shift_apply_iso, transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]
  shift_inf_comap_eq s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h κ).surjective T
    rw [coe_transported_shift_of_repr r h s ⟨_, N.inf_comap_mem_lattice t A.1 A.2 B.1 B.2⟩ (pair_copy_embed_inf_comap r h t A.2 B.2).symm,
        N.shift_inf_comap_eq,
      pair_copy_embed_inf_comap r h t (N.shift s ι A).2 (N.shift s κ B).2, transported_shift_apply_iso, transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]
  shift_map_and_comap_of_right_inv s ι κ _ _ _ t t' hSuccessiveOrder S := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    rw [coe_transported_shift_of_repr r h s ⟨_, (N.map_mem' t t' hSuccessiveOrder).1 A.1 A.2⟩ (pair_copy_embed_map r t A.1).symm,
      coe_transported_shift_of_repr r h s ⟨_, (N.map_mem' t t' hSuccessiveOrder).2 A.1 A.2⟩ (pair_copy_embed_comap r t' (base_rel_tendsto_zero_of_regular h A.2)).symm,
      (N.shift_map_and_comap_of_right_inv s t t' hSuccessiveOrder A).1, (N.shift_map_and_comap_of_right_inv s t t' hSuccessiveOrder A).2, pair_copy_embed_map,
      pair_copy_embed_comap r t' (base_rel_tendsto_zero_of_regular h (N.shift s ι A).2), transported_shift_apply_iso, coe_embedded_lattice_iso]
    exact ⟨rfl, rfl⟩
  shift_directSum_eq s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h κ).surjective T
    rw [coe_transported_shift_of_repr r h s ⟨_, N.directSum_mem_lattice A.1 A.2 B.1 B.2⟩ (pair_copy_embed_direct_sum r A.1 B.1).symm,
        N.shift_directSum_eq, pair_copy_embed_direct_sum,
      transported_shift_apply_iso, transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]

/-- The shifted system isomorphism from a regular lattice system to its normalized image in the realization. -/
def normalizationIso : N.ShiftedSystemIso (norm r h) where
  e ι _ := embeddedLatticeIso r h ι
  rel _ _ _ B := pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h B.2)
  o _ _ := Subtype.ext (pair_copy_embed_pow r N.o)
  shift s _ _ A := (transported_shift_apply_iso r h s A).symm
  map t A _ _ := pair_copy_embed_map r t A.1
  inf_comap_mem_closed t A B := pair_copy_embed_inf_comap r h t A.2 B.2
  degree_direct_sum_of_generated A B := pair_copy_embed_direct_sum r A.1 B.1

end

variable {N : ShiftedLatticeSystem.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]


variable (N ι) in
/-- A decreasing sequence in the shifted lattice that contains the shifted base at every integer level. -/
structure SaturatedLatticeTower where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftedBaseLatticePoint N q ι ≤ a q

namespace SaturatedLatticeTower
variable (A B : SaturatedLatticeTower N ι) (C : SaturatedLatticeTower N κ)

theorem lattice_tower_is_saturated : IsSaturatedAntitoneTower (baseTower N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (base_tower_pow q).le.trans (A.ge q)⟩

/-- Joins each entry of a decreasing lattice tower with the corresponding shifted base. -/
def adjoinBaseToTower (a : ℕ → N.L ι) (h : Antitone a) : SaturatedLatticeTower N ι where
  a q := a q ⊔ shiftedBaseLatticePoint N q ι
  anti _ _ hq := sup_le_sup (h hq) (shifted_base_pow_antitone (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def bottomStep : SaturatedLatticeTower N ι := ⟨fun q => shiftedBaseLatticePoint N q ι, fun _ _ hq => shifted_base_pow_antitone (Nat.cast_le.2 hq), fun _ => le_rfl⟩

/-- Joins every entry of a saturated lattice tower with a fixed lattice element. -/
def supConstTower (D : N.L ι) : SaturatedLatticeTower N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

/-- Bundles a saturated subspace tower whose entries all lie in the shifted lattice. -/
def ofSaturatedSubspaceTower {s : ℕ → N.toSubspaceSystem.Sub ι} (hs : IsSaturatedAntitoneTower (baseTower N) s) (mem : ∀ q, s q ∈ N.L ι) : SaturatedLatticeTower N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((base_tower_pow q).ge.trans (hs.ge q))⟩


/-- Forms the pointwise join of a matrix image tower with a target tower. -/
def mapSupTower (t : Matrix κ ι ℤ) : SaturatedLatticeTower N κ :=
  ofSaturatedSubspaceTower ⟨fun _ _ h => sup_le_sup (subspace_map_mono t (A.lattice_tower_is_saturated.anti h)) (C.lattice_tower_is_saturated.anti h), fun q => le_sup_of_le_right (C.lattice_tower_is_saturated.ge q)⟩ fun q => N.map_sup_mem_lattice t _ (A.a q).2 _ (C.a q).2

def infComapTerm (t : Matrix κ ι ℤ) : SaturatedLatticeTower N ι :=
  ofSaturatedSubspaceTower (A.lattice_tower_is_saturated.meet_closed (C.lattice_tower_is_saturated.pullbackTensorValuation t)) fun q => N.inf_comap_mem_lattice t _ (A.a q).2 _ (C.a q).2

variable (r : IsDegreeRealization N.toRelativeRankSubspaceSystem (baseTower N))

def filtrationUltralimit : r.N.toSubspaceSystem.Sub ι := r.lim fun q => (A.a q).1

theorem realize_tower_adjoin_base (a : ℕ → N.L ι) (h : Antitone a) : (adjoinBaseToTower a h).filtrationUltralimit r = r.lim fun q => (a q).1 := by
  have e := IsDegreeRealization.sup_base_eq base_tower_antitone r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [base_tower_pow] at e
  exact e

theorem realize_base_tower_eq_bot : (bottomStep : SaturatedLatticeTower N ι).filtrationUltralimit r = ⊥ := by
  have e := IsDegreeRealization.sup_base_eq base_tower_antitone r (A := fun _ => (⊥ : N.toSubspaceSystem.Sub ι)) antitone_const
  simp only [bot_sup_eq, base_tower_pow, r.bot] at e
  exact e

theorem realize_tower_sup_const (D : N.L ι) : (A.supConstTower D).filtrationUltralimit r = A.filtrationUltralimit r ⊔ pairCopyEmbed r D.1 :=
  r.sup A.lattice_tower_is_saturated.anti antitone_const


theorem realize_map_sup_tower (t : Matrix κ ι ℤ) : (A.mapSupTower C t).filtrationUltralimit r = (A.filtrationUltralimit r).map t ⊔ C.filtrationUltralimit r :=
  (r.sup (fun _ _ h => subspace_map_mono t (A.lattice_tower_is_saturated.anti h)) C.lattice_tower_is_saturated.anti).trans
    (congrArg (· ⊔ C.filtrationUltralimit r) (r.map t A.lattice_tower_is_saturated.anti))

theorem realize_inf_comap_tower (t : Matrix κ ι ℤ) : (A.infComapTerm C t).filtrationUltralimit r = A.filtrationUltralimit r ⊓ (C.filtrationUltralimit r).pullbackTensorValuation t :=
  (r.inf A.lattice_tower_is_saturated (C.lattice_tower_is_saturated.pullbackTensorValuation t)).trans (congrArg (A.filtrationUltralimit r ⊓ ·) (r.comap t C.lattice_tower_is_saturated))

theorem shift_tower_antitone (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

/-- Realizes the sequence obtained by applying the same real shift to each tower entry. -/
def realizeShiftedTower (s : ℝ) : r.N.toSubspaceSystem.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem shifted_tower_realization_mono (s : ℝ) (h : A.filtrationUltralimit r ≤ B.filtrationUltralimit r) : A.realizeShiftedTower r s ≤ B.realizeShiftedTower r s := by
  refine r.lim_le_of_rel_tendsto_zero (A.shift_tower_antitone s) (B.shift_tower_antitone s) fun q => ?_
  have t := r.rel_tendsto_zero_of_lim_le A.lattice_tower_is_saturated.anti B.lattice_tower_is_saturated.anti h q
  rw [B.lattice_tower_is_saturated.sup_base_eq q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (N.rel_le_rel_of_right_ge _ le_sup_left).trans (N.rel_shift_invariant s ι _ _).le

/-- Joining a realized tower with an embedded lattice member gives another embedded lattice member. -/
theorem exists_lattice_sup_representative (D : N.L ι) : ∃ b ∈ N.L ι, pairCopyEmbed r b = A.filtrationUltralimit r ⊔ pairCopyEmbed r D.1 := by
  have anti := (A.supConstTower D).lattice_tower_is_saturated.anti
  have ha := fun n => ((A.supConstTower D).a n).2
  obtain ⟨b, h0, lim⟩ := N.complete.down _ anti (ne_top_of_le_ne_top (ShiftedLatticeSystem.relative_rank_ne_top ⟨_, ha 0⟩ D)
    (iSup_le fun n => N.rel_le_rel_of_right_ge _ (Subtype.coe_le_coe.2 le_sup_right)))
  refine ⟨b, N.closed _ b ha (by simpa only [h0, add_zero] using lim), (le_antisymm (r.mono antitone_const anti fun n => N.strict (h0 n))
    (r.lim_le_of_rel_tendsto_zero anti antitone_const fun q => ?_)).trans (A.realize_tower_sup_const r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => N.rel_le_rel_of_right_ge _ le_sup_left

/-- The relative rank between realized towers is the supremum of the ranks against integer truncations of the target. -/
theorem rel_eq_iSup_of_target_truncations : r.N.rel (A.filtrationUltralimit r) (B.filtrationUltralimit r) = ⨆ φ : ℕ, r.N.rel (A.filtrationUltralimit r) (B.filtrationUltralimit r ⊔ pairCopyEmbed r (N.shiftedBasePow φ ι)) := by
  refine le_antisymm ((r.rel A.lattice_tower_is_saturated.anti B.lattice_tower_is_saturated.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => r.N.rel_le_rel_of_right_ge _ le_sup_left)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.shiftedBasePow q ι := fun _ _ h => sup_le_sup_right (B.lattice_tower_is_saturated.anti h) _
  have e : B.filtrationUltralimit r ⊔ pairCopyEmbed r (N.shiftedBasePow q ι) = r.lim fun q' => (B.a q').1 ⊔ N.shiftedBasePow q ι :=
    (r.sup B.lattice_tower_is_saturated.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.lattice_tower_is_saturated.anti hB).symm
  beta_reduce
  rw [base_tower_pow, sup_assoc, sup_idem]
end SaturatedLatticeTower

variable (r : IsDegreeRealization N.toRelativeRankSubspaceSystem (baseTower N))



def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toSubspaceSystem.Sub ι) :=
  ⟨Set.range fun A : SaturatedLatticeTower N ι => A.filtrationUltralimit r, by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨SaturatedLatticeTower.adjoinBaseToTower (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
      (SaturatedLatticeTower.realize_tower_adjoin_base r _ _).trans (r.sup A.lattice_tower_is_saturated.anti B.lattice_tower_is_saturated.anti)⟩, by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
      r.inf A.lattice_tower_is_saturated B.lattice_tower_is_saturated⟩⟩

private theorem pair_copy_embed_mem_completed_lattice (D : N.L ι) : pairCopyEmbed r D.1 ∈ imC r ι :=
  ⟨_, SaturatedLatticeTower.realize_tower_adjoin_base r (fun _ => D) antitone_const⟩

theorem completed_lattice_map_mem (t : Matrix κ ι ℤ) {S : r.N.toSubspaceSystem.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.mapSupTower SaturatedLatticeTower.bottomStep t, (A.realize_map_sup_tower _ r t).trans (by rw [SaturatedLatticeTower.realize_base_tower_eq_bot, sup_bot_eq])⟩

open Classical in
def approx_tensor_pow (t : ℝ) (S : r.N.toSubspaceSystem.Sub ι) : r.N.toSubspaceSystem.Sub ι :=
  if h : ∃ A : SaturatedLatticeTower N ι, A.filtrationUltralimit r = S then h.choose.realizeShiftedTower r (-t) else S

theorem approx_tensor_pow_realized_tower (t : ℝ) (A : SaturatedLatticeTower N ι) : approx_tensor_pow r t (A.filtrationUltralimit r) = A.realizeShiftedTower r (-t) := by
  have h : ∃ B : SaturatedLatticeTower N ι, B.filtrationUltralimit r = A.filtrationUltralimit r := ⟨A, rfl⟩
  simp only [approx_tensor_pow, h, ↓reduceDIte]
  exact le_antisymm (SaturatedLatticeTower.shifted_tower_realization_mono r _ h.choose_spec.le) (SaturatedLatticeTower.shifted_tower_realization_mono r _ h.choose_spec.ge)

private theorem lim_shifted_base_tail_eq_bot (c : ℝ) : r.lim (fun q : ℕ => N.shiftedBasePow (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.lim_le_of_eventual_containment (fun _ _ h => shifted_base_pow_antitone (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, base_tower_pow]
  exact shifted_base_pow_antitone (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem approx_tensor_pow_pair_copy_embed (t : ℝ) (A : N.L ι) : approx_tensor_pow r t (pairCopyEmbed r A.1) = pairCopyEmbed r (N.shift (-t) ι A).1 := by
  have e : pairCopyEmbed r A.1 = (SaturatedLatticeTower.adjoinBaseToTower (fun _ => A) antitone_const).filtrationUltralimit r := (SaturatedLatticeTower.realize_tower_adjoin_base r _ _).symm
  rw [e, approx_tensor_pow_realized_tower]
  refine (congrArg r.lim (funext fun q => shift_sup_shifted_base_pow (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => shifted_base_pow_antitone (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [lim_shifted_base_tail_eq_bot, sup_bot_eq]
  rfl

theorem action_fixes_shift_base_pow (φ : ℝ) : approx_tensor_pow r φ ((pairCopyEmbed r N.o).pow ι) = pairCopyEmbed r (N.shiftedBasePow φ ι) := by
  rw [← pair_copy_embed_pow]
  exact approx_tensor_pow_pair_copy_embed r φ ⟨_, N.base_pow_mem_lattice ι⟩

theorem shift_sup_base_eq (t φ : ℝ) (A : SaturatedLatticeTower N ι) :
    approx_tensor_pow r t (A.filtrationUltralimit r) ⊔ pairCopyEmbed r (N.shiftedBasePow φ ι) = approx_tensor_pow r t (A.filtrationUltralimit r ⊔ pairCopyEmbed r (N.shiftedBasePow (φ - t) ι)) := by
  have e := A.realize_tower_sup_const r (shiftedBaseLatticePoint N (φ - t) ι)
  rw [coe_shifted_base_lattice_point] at e
  rw [← e, approx_tensor_pow_realized_tower, approx_tensor_pow_realized_tower]
  refine (r.sup (A.shift_tower_antitone (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (shift_sup_shifted_base_pow (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.IsRegularShiftedSystem)
include h

/-- A compatible sequence of lattice truncations determines a closed subspace with those truncations. -/
theorem exists_from_compatible_truncations (S : ℕ → r.N.toSubspaceSystem.Sub ι) (hS : ∀ n, S n ∈ embeddedLattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ pairCopyEmbed r (N.shiftedBasePow n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ pairCopyEmbed r (N.shiftedBasePow n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.shiftedBasePow n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (shifted_base_pow_mem_lattice (n : ℝ))
    have e' : pairCopyEmbed r (D n) = pairCopyEmbed r (D (n + 1) ⊔ N.shiftedBasePow n ι) := by rw [pair_copy_embed_sup, e, e]; exact step n
    exact le_antisymm ((pair_copy_embed_le_iff r (base_rel_tendsto_zero_of_regular h m)).1 e'.le) ((pair_copy_embed_le_iff r (base_rel_tendsto_zero_of_regular h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.shiftedBasePow n ι ≤ D n := fun n => le_sup_right.trans (key n).ge
  have anti : Antitone D := antitone_nat_of_succ_le fun n => le_sup_left.trans (key n).ge
  refine ⟨(SaturatedLatticeTower.ofSaturatedSubspaceTower (s := D) ⟨anti, fun q => (base_tower_pow q).trans_le (ge q)⟩ hD).filtrationUltralimit r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.shiftedBasePow n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (shifted_base_pow_antitone (Nat.cast_le.2 hq) : N.shiftedBasePow q ι ≤ N.shiftedBasePow n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.lim_eq_of_eventually_eq (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def closeGeneratedSubspaces : ClosedSubspaceSystem where
  toShiftedLatticeSystem := norm r h
  C ι _ := imC r ι
  lattice_le_closed ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact pair_copy_embed_mem_completed_lattice r ⟨D, hD⟩
  bot_mem' ι _ := ⟨SaturatedLatticeTower.bottomStep, SaturatedLatticeTower.realize_base_tower_eq_bot r⟩
  map_mem_closed t _ := completed_lattice_map_mem r t
  inf_comap_mem_closed t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.infComapTerm B t, A.realize_inf_comap_tower B r t⟩
  directSum_mem_closed S hS T hT := by
    classical
    rw [direct_sum_eq_sup_row_embeddings]
    exact (imC r _).sup_mem (completed_lattice_map_mem r _ hS) (completed_lattice_map_mem r _ hT)
  approx_tensor_pow t _ _ := approx_tensor_pow r t
  shift_mem_closed t ι _ := by
    rintro _ ⟨A, rfl⟩
    show approx_tensor_pow r t (A.filtrationUltralimit r) ∈ imC r ι
    rw [approx_tensor_pow_realized_tower]
    exact ⟨_, SaturatedLatticeTower.realize_tower_adjoin_base r _ (A.shift_tower_antitone (-t))⟩
  shift_eq_lattice_shift_neg t ι _ S := by
    obtain ⟨D, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    show approx_tensor_pow r t (embeddedLatticeIso r h ι D).1 = (transportedShift r h (-t) ι (embeddedLatticeIso r h ι D)).1
    rw [transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]
    exact approx_tensor_pow_pair_copy_embed r t D
  shift_le_self_of_nonneg t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show approx_tensor_pow r t (A.filtrationUltralimit r) ≤ A.filtrationUltralimit r
    rw [approx_tensor_pow_realized_tower]
    exact r.mono (A.shift_tower_antitone _) A.lattice_tower_is_saturated.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, shift_zero_eq_self])
  shift_sup_base_eq t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [action_fixes_shift_base_pow, action_fixes_shift_base_pow]
    exact shift_sup_base_eq r t φ A
  truncateAtLevel_mem_lattice φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_lattice_sup_representative r (shiftedBaseLatticePoint N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (action_fixes_shift_base_pow r φ).symm)⟩
  rel_eq_iSup_truncate := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.filtrationUltralimit r) (B.filtrationUltralimit r) = ⨆ φ : ℕ, r.N.rel (A.filtrationUltralimit r ⊔ B.filtrationUltralimit r ⊔ approx_tensor_pow r φ ((pairCopyEmbed r N.o).pow ι))
      (B.filtrationUltralimit r ⊔ approx_tensor_pow r φ ((pairCopyEmbed r N.o).pow ι))
    refine (A.rel_eq_iSup_of_target_truncations B r).trans (iSup_congr fun φ => ?_)
    rw [action_fixes_shift_base_pow, sup_assoc, RelativeRankSubspaceSystem.rel_sup_right_eq]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [action_fixes_shift_base_pow] at step ⊢
    exact exists_from_compatible_truncations r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [action_fixes_shift_base_pow, action_fixes_shift_base_pow, pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (shifted_base_pow_mem_lattice _)), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h hD)]

end Shukta.ShiftedLatticeCompletion

namespace Shukta.ShiftedLatticeSystem.ShiftedSystemIso
open SubspaceSystem SubspaceSystem.Sub ShiftedLatticeCompletion
variable {R : Type} [CommRing R] {N N' : ShiftedLatticeSystem.{u} R} (e : N.ShiftedSystemIso N') {ι κ : Type} [Fintype ι] [Fintype κ]

def ClosedCorrespondence (A : N.toSubspaceSystem.Sub ι) (A' : N'.toSubspaceSystem.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem closed_correspondence_shifted_base (φ : ℝ) : e.ClosedCorrespondence (N.shiftedBasePow φ ι) (N'.shiftedBasePow φ ι) :=
  ⟨shifted_base_pow_mem_lattice φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem correspondence_base_pow : e.ClosedCorrespondence (N.o.pow ι) (N'.o.pow ι) := ⟨N.base_pow_mem_lattice ι, congrArg Subtype.val (e.o ι)⟩

namespace ClosedCorrespondence
variable {e} {A B : N.toSubspaceSystem.Sub ι} {A' B' : N'.toSubspaceSystem.Sub ι} {C : N.toSubspaceSystem.Sub κ} {C' : N'.toSubspaceSystem.Sub κ}

theorem stepBoxUnion_mem_sublattice (h : e.ClosedCorrespondence A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem eq_of_same_limit_data (h : e.ClosedCorrespondence A A') (h' : e.ClosedCorrespondence A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.ClosedCorrespondence A A') (hB : e.ClosedCorrespondence B B') : N'.rel A' B' = N.rel A B :=
  hA.2 ▸ hB.2 ▸ e.rel ι _ _
theorem integerMatrixDegreeDefect (hA : e.ClosedCorrespondence A A') : N'.integerMatrixDegreeDefect A' = N.integerMatrixDegreeDefect A := by
  simp only [ShiftedLatticeSystem.integerMatrixDegreeDefect, hA.rel (correspondence_base_pow e), (correspondence_base_pow e).rel hA]
theorem mono (hA : e.ClosedCorrespondence A A') (hB : e.ClosedCorrespondence B B') (h : A ≤ B) : A' ≤ B' :=
  hA.2 ▸ hB.2 ▸ (e.e ι).monotone (show (⟨A, hA.1⟩ : N.L ι) ≤ ⟨B, hB.1⟩ from h)
theorem join_closed (hA : e.ClosedCorrespondence A A') (hB : e.ClosedCorrespondence B B') : e.ClosedCorrespondence (A ⊔ B) (A' ⊔ B') :=
  hA.2 ▸ hB.2 ▸ ⟨(N.L ι).sup_mem hA.1 hB.1, congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩
theorem inf_comap_mem_closed (t : Matrix κ ι R) (hA : e.ClosedCorrespondence A A') (hC : e.ClosedCorrespondence C C') :
    e.ClosedCorrespondence (A ⊓ C.pullbackTensorValuation t) (A' ⊓ C'.pullbackTensorValuation t) :=
  hA.2 ▸ hC.2 ▸ ⟨_, e.inf_comap_mem_closed t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩
theorem degree_direct_sum_of_generated (hA : e.ClosedCorrespondence A A') (hC : e.ClosedCorrespondence C C') : e.ClosedCorrespondence (A.degree_direct_sum_of_generated C) (A'.degree_direct_sum_of_generated C') :=
  hA.2 ▸ hC.2 ▸ ⟨_, e.degree_direct_sum_of_generated ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩
theorem map {t : Matrix κ ι R} (ht : IsSplitSurjective t) (hA : e.ClosedCorrespondence A A') : e.ClosedCorrespondence (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := isSplitSurjective_iff_mul_eq_one.1 ht
  exact hA.2 ▸ ⟨_, e.map t ⟨A, hA.1⟩ ((N.map_mem' t s hs).1 A hA.1) ht⟩

theorem subspace_map_sup (t : Matrix κ ι R) (hA : e.ClosedCorrespondence A A') (hC : e.ClosedCorrespondence C C') :
    e.ClosedCorrespondence (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : SubspaceSystem.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.degree_direct_sum_of_generated Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    simp [direct_sum_eq_sup_row_embeddings, SubspaceSystem.Sub.subspace_map_sup, subspace_map_map_eq_mul, Matrix.fromCols_mul_fromRows]
  simpa only [key] using map (isSplitSurjective_fromCols_one t) (degree_direct_sum_of_generated hA hC)

theorem matrix_sup_sup_compat (v : Matrix ι κ R) {U : κ → N.toSubspaceSystem.Sub Unit} {U' : κ → N'.toSubspaceSystem.Sub Unit}
    (hU : ∀ i, e.ClosedCorrespondence (U i) (U' i)) (hA : e.ClosedCorrespondence A A') : e.ClosedCorrespondence (matrixSupSubspace v U ⊔ A) (matrixSupSubspace v U' ⊔ A') := by
  classical
  delta matrixSupSubspace
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on generalizing A A' with
  | empty => simpa using hA
  | insert i s _ ih =>
    simp only [Finset.sup_insert, sup_assoc]
    exact subspace_map_sup _ (hU i) (ih hA)

theorem shift (s : ℝ) (hA : e.ClosedCorrespondence A A') :
    e.ClosedCorrespondence (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.stepBoxUnion_mem_sublattice⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.toSubspaceSystem.Sub Unit} {U' : T → N'.toSubspaceSystem.Sub Unit}
    (hU : ∀ a, e.ClosedCorrespondence (U a) (U' a)) (x : PositiveSubspaceTerm R T ι) : e.ClosedCorrespondence (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | degree_direct_sum_of_generated x x' ih ih' => exact ih.degree_direct_sum_of_generated ih'
  | map t ht x ih => exact ih.map ht
  | infComapTerm t x x' ih ih' => exact ih.inf_comap_mem_closed t ih'
end ClosedCorrespondence

theorem gen {T : Type} {U : T → N.toSubspaceSystem.Sub Unit} {U' : T → N'.toSubspaceSystem.Sub Unit}
    (hU : ∀ a, e.ClosedCorrespondence (U a) (U' a)) (h : N.DigitFiltrationRelations U) : N'.DigitFiltrationRelations U' := by
  refine ⟨fun a => (hU a).stepBoxUnion_mem_sublattice, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.ClosedCorrespondence A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (ClosedCorrespondence.eval hU x), (ClosedCorrespondence.eval hU x).rel hA]⟩

end Shukta.ShiftedLatticeSystem.ShiftedSystemIso
end
end
end
