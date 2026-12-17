module

public import Shukta.Filtration.MeasuredFiltrationCells
import Shukta.Filtration.FiltrationConvolution

/-! Constructs ranked subspace prerealizations from finite matrix constraint derivations and proves relative rank formulas and rank preservation for associated graded maps. -/

section
section
@[expose] public section

noncomputable section
universe u
namespace Shukta.SubspaceCongruenceQuotient
open SubspaceSystem Function Set

variable {R : Type} [CommRing R]

/-- Represents a formal output coordinate obtained by applying a subspace relation to a finite family of previously constructed terms. -/
inductive ConstraintTerm (M : SubspaceSystem.{u} R)
  | formalOutput (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → ConstraintTerm M) (j : Fin m)

/-- Records a subspace relation, the input terms it constrains and the number of output coordinates. -/
structure ConstraintNode (M : SubspaceSystem.{u} R) where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → ConstraintTerm M

variable {M : SubspaceSystem.{u} R}

def ConstraintTerm.depth : ConstraintTerm M → ℕ
  | .formalOutput _ _ _ x _ => (Finset.univ.sup fun i ↦ (x i).depth) + 1

/-- Recovers a formal term's generating constraint node by forgetting the selected output index. -/
def ConstraintTerm.constraintNode : ConstraintTerm M → ConstraintNode M
  | .formalOutput n m T x _ => ⟨n, m, T, x⟩

namespace ConstraintNode
variable (g : ConstraintNode M)

/-- Constructs a formal term by selecting an output coordinate of a constraint node. -/
def formalOutput (j : Fin g.m) := ConstraintTerm.formalOutput _ _ g.T g.x j

def depth := Finset.univ.sup fun i ↦ (g.x i).depth

/-- Constructs a coordinate projection or pulls back the defining relation along the selected coordinates. -/
def constraintProjection := pull (Sum.elim g.x g.formalOutput) g.T

def pre := pull g.x (g.T.map (reindexMatrix R Sum.inl))

@[simp] theorem constraint_node_of_output (j : Fin g.m) : (g.formalOutput j).constraintNode = g := rfl

theorem injective_formal_output : Injective g.formalOutput := fun _ _ h => by cases h
                                                                              rfl

/-- Selects the coordinates outside the distinguished part of the construction. -/
def externalCoordinates := {a : ConstraintTerm M | a.constraintNode ≠ g}

variable {g} {h : ConstraintNode M}

theorem input_range_subset_external_coordinates (hd : h.depth ≤ g.depth) : range h.x ⊆ g.externalCoordinates := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  have : (h.x i).constraintNode.depth + 1 = (h.x i).depth := by cases h.x i
                                                                rfl
  exact (hd.trans_lt (e ▸ this.trans_le (Finset.le_sup (f := fun i ↦ (h.x i).depth) (Finset.mem_univ i)))).false

end ConstraintNode

variable (c : M.SubspacePreorder)

def conj (G : Finset (ConstraintNode M)) := G.inf ConstraintNode.constraintProjection

def IsDiscriminantCoprimePrime (G : Finset (ConstraintNode M)) :=
  ∀ g ∈ G, Le c (conj (G.filter fun h ↦ h.depth < g.depth)) g.pre

variable {c} {G H : Finset (ConstraintNode M)} {A B : Submodule R (ConstraintTerm M → M.W)}

open Finset in
theorem IsDiscriminantCoprimePrime.insert_min_preserves_threshold_weights [DecidableEq (ConstraintNode M)] (hG : IsDiscriminantCoprimePrime c G) {g : ConstraintNode M}
    (hg : Le c (conj (G.filter fun h ↦ h.depth < g.depth)) g.pre) : IsDiscriminantCoprimePrime c (insert g G) := fun k hk ↦ by
  have hs := inf_mono (f := ConstraintNode.constraintProjection) (filter_subset_filter (·.depth < k.depth) (subset_insert g G))
  rcases mem_insert.1 hk with rfl | hk
  exacts [hg.congr_le_of_left_le hs, (hG k hk).congr_le_of_left_le hs]

open Finset in
/-- A subfamily remains valid when every retained constraint has depth at most every discarded constraint. -/
theorem IsDiscriminantCoprimePrime.valid_constraints_of_depth_closed_subset (hG : IsDiscriminantCoprimePrime c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : IsDiscriminantCoprimePrime c H := fun g hg ↦
  (hG g (hHG hg)).congr_le_of_left_le (inf_mono fun k hk ↦
    let ⟨hk, hlt⟩ := mem_filter.1 hk; mem_filter.2 ⟨by_contra fun h ↦ not_le.2 hlt (hd k hk h g hg), hlt⟩)

open Finset in
/-- A conclusion supported away from discarded nodes survives restriction to a valid initial family in depth. -/
theorem IsDiscriminantCoprimePrime.congr_le_of_discarding_deep_constraints (hG : IsDiscriminantCoprimePrime c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → IsFinitelySupportedSubspace M g.externalCoordinates A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
    grind
  | succ n ih =>
    obtain ⟨g, hg, hmax⟩ := exists_max_image (G \ H) ConstraintNode.depth (card_pos.1 (by omega))
    obtain ⟨hgG, hgH⟩ := mem_sdiff.1 hg
    have hD : ∀ k ∈ G, k.depth ≤ g.depth := by grind
    have hC : IsFinitelySupportedSubspace M g.externalCoordinates (conj (G.erase g)) :=
      finitely_supported_finset_inf _ fun k hk ↦ finitely_supported_pullback_of_range (by
        rintro _ ⟨i | j, rfl⟩
        exacts [ConstraintNode.input_range_subset_external_coordinates (hD k (mem_of_mem_erase hk)) ⟨i, rfl⟩, ne_of_mem_erase hk]) _
    refine ih (hG.valid_constraints_of_depth_closed_subset (erase_subset _ _) fun k hk hk' l hl ↦ ?_)
      (subset_erase.2 ⟨hHG, hgH⟩) (fun k hk ↦ hd k (mem_of_mem_erase hk)) (fun k hk ↦ hA k (mem_of_mem_erase hk))
      ((hC.le_self_of_finitely_supported.meet_closed ((hG g hgG).congr_le_of_left_le (inf_mono fun k hk ↦
        let ⟨hk, hlt⟩ := mem_filter.1 hk; mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩))).trans
        (Le.elim hC (hA g hgG hgH) (ConstraintNode.input_range_subset_external_coordinates le_rfl) g.injective_formal_output
          (fun _ h ↦ h rfl) (h.congr_le_of_left_le (by rw [inf_comm, conj, conj, ← inf_insert, insert_erase hgG]) :
            Le c (conj (G.erase g) ⊓ g.constraintProjection) A))) ?_
    · simp_all
    grind

/-- States that a subspace follows from a finite valid family of constraints under the system congruence. -/
def IsDerivableSubspace (c : M.SubspacePreorder) (A : Submodule R (ConstraintTerm M → M.W)) :=
  ∃ G, IsDiscriminantCoprimePrime c G ∧ Le c (conj G) A

theorem derivable_subspace_top : IsDerivableSubspace c ⊤ :=
  ⟨∅, by simp [IsDiscriminantCoprimePrime], congr_le_top⟩

theorem IsDerivableSubspace.mono (h : IsDerivableSubspace c A) (hAB : A ≤ B) : IsDerivableSubspace c B :=
  h.imp fun _ ↦ And.imp_right (·.congr_le_of_right_le hAB)

open Finset in
theorem IsDerivableSubspace.meet_closed : IsDerivableSubspace c A → IsDerivableSubspace c B → IsDerivableSubspace c (A ⊓ B) := by
  classical
  rintro ⟨G, hG, h⟩ ⟨H, hH, h'⟩
  refine ⟨G ∪ H, fun g hg ↦ ?_, (h.congr_le_of_left_le (inf_mono subset_union_left)).meet_closed
    (h'.congr_le_of_left_le (inf_mono subset_union_right))⟩
  rcases mem_union.1 hg with hg | hg
  exacts [(hG g hg).congr_le_of_left_le (inf_mono (filter_subset_filter _ subset_union_left)),
    (hH g hg).congr_le_of_left_le (inf_mono (filter_subset_filter _ subset_union_right))]

open Finset in
theorem IsDerivableSubspace.constraintProjection {g : ConstraintNode M} : IsDerivableSubspace c g.pre → IsDerivableSubspace c g.constraintProjection := by
  classical
  rintro ⟨G, hG, hle⟩
  set F := G.filter fun k ↦ k.depth < g.depth
  have hD : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := by aesop
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := by grind
  refine ⟨insert g F, (hG.valid_constraints_of_depth_closed_subset (filter_subset _ _) hd).insert_min_preserves_threshold_weights ?_,
    (finitely_supported_pullback_of_range subset_rfl _).le_self_of_finitely_supported.congr_le_of_left_le (inf_le (mem_insert_self _ _))⟩
  simpa only [filter_filter, and_self, ConstraintNode.pre] using hG.congr_le_of_discarding_deep_constraints (filter_subset _ _) hd
    (fun k hk h ↦ finitely_supported_pullback_of_range (ConstraintNode.input_range_subset_external_coordinates (hD k hk h)) _) hle

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Every finite relation on specified input terms can be represented by a node with distinct formal outputs and the prescribed input projection. -/
theorem exists_node_realizing_relation {n : ℕ} (x : Fin n → ConstraintTerm M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : ConstraintNode M) (y : ι → ConstraintTerm M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.formalOutput ∧ g.constraintProjection = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (reindexMatrix R Sum.inl)) :=
  let e := Fintype.equivFin ι
  let g : ConstraintNode M := ⟨n, _, T.pullbackTensorValuation (reindexMatrix R (Sum.map id e)), x⟩
  ⟨g, g.formalOutput ∘ e, rfl, g.injective_formal_output.comp e.injective, range_comp_subset_range _ _,
    (pullback_comp_index_map _ _ _).symm.trans (congrArg (pull · T) Sum.elim_comp_map),
    (congrArg (pull x) (map_sum_inl_comap_sum_map id e.injective T)).trans (pullback_comp_index_map x id _).symm⟩

/-- Collects finitely supported coefficient families whose evaluation constraints are derivable under the given congruence. -/
def derivableCoefficientSubmodule (c : M.SubspacePreorder) {α : Type} (S : M.Sub α) : Submodule R (α → ConstraintTerm M →₀ R) where
  carrier := {v | IsDerivableSubspace c (subtractProfiles v S)}
  zero_mem' := derivable_subspace_top.mono fun ω _ ↦ by simp [mem_eval_pullback_iff, eval_zero_coeff]
  add_mem' h h' := (h.meet_closed h').mono fun ω ⟨h1, h2⟩ ↦ by
    rw [mem_eval_pullback_iff, eval_coeff_add]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 ↦ by
    rw [mem_eval_pullback_iff, eval_coeff_smul]
    exact S.1.smul_mem r h1

theorem mem_derivable_coefficients_iff {α} {S : M.Sub α} {v} :
    v ∈ derivableCoefficientSubmodule c S ↔ IsDerivableSubspace c (subtractProfiles v S) := Iff.rfl

theorem derivable_coeff_inf (A B : M.Sub ι) : derivableCoefficientSubmodule c (A ⊓ B) = derivableCoefficientSubmodule c A ⊓ derivableCoefficientSubmodule c B := by
  ext v
  simp [mem_derivable_coefficients_iff, subtractProfiles, Sub.coe_subspace_inf, Submodule.comap_inf]
  exact ⟨fun h ↦ ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h ↦ h.1.meet_closed h.2⟩

theorem derivable_coeff_matrix_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    derivableCoefficientSubmodule c (B.pullbackTensorValuation t) = (derivableCoefficientSubmodule c B).comap (generated_subspace_action _ t) := by
  ext
  simp [mem_derivable_coefficients_iff, eval_pullback_matrix_action]

theorem submodule_sup_eq_sum_matrix_image {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (degree_direct_sum_of_generated A B).map (generated_subspace_action W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp [Submodule.mem_map, Submodule.mem_sup, generated_action_fromCols_apply, generated_subspace_action_one_apply]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩, fun ⟨_, ⟨ha, hb⟩, h⟩ ↦ ⟨_, ha, _, hb, h⟩⟩

namespace SubspacePrerealization
variable (c)

theorem monotone_prerealization {A B : M.Sub ι} (h : A ≤ B) : derivableCoefficientSubmodule c A ≤ derivableCoefficientSubmodule c B :=
  inf_eq_left.mp (by rw [← derivable_coeff_inf, inf_eq_left.mpr h])

theorem prerealization_top : derivableCoefficientSubmodule c (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.subspace_pullback_zero (⊥ : M.Sub Unit), derivable_coeff_matrix_comap, generated_subspace_action_zero, Submodule.comap_zero]

def integerMatrixKernelPart := (derivableCoefficientSubmodule c (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ ↦ LinearMap.id)

theorem mem_prerealization_bot_iff {v : ι → _} : v ∈ derivableCoefficientSubmodule c (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ integerMatrixKernelPart c := by
  have hi := map_finset_inf (ι := ι) (⟨⟨_, derivable_coeff_inf⟩, prerealization_top c⟩ : InfTopHom (M.Sub ι) _)
  rw [← Sub.subspace_coordinate_power_bot (ι := ι), Sub.subspace_pow_eq_inf_pullbacks]
  refine (congrArg (v ∈ ·) (hi _ _)).to_iff.trans ?_
  simp [Finset.inf_eq_iInf, Finset.mem_univ, forall_const, derivable_coeff_matrix_comap, Submodule.mem_comap, reindex_matrix_action_apply]
  rfl

def q (α : Type) := (integerMatrixKernelPart c).mkQ.compLeft α

theorem ker_coordinate_quotient_eq_psi_bot : LinearMap.ker (q c ι) = derivableCoefficientSubmodule c (⊥ : M.Sub ι) := by
  ext v
  simp [q, mem_prerealization_bot_iff, funext_iff]

theorem coordinate_quotient_matrix_action (t : Matrix κ ι R) : q c κ ∘ₗ generated_subspace_action _ t = generated_subspace_action _ t ∘ₗ q c ι :=
  LinearMap.ext fun v ↦ funext fun k ↦ by simp [q, generated_subspace_action_apply]

def φ {α : Type} (A : M.Sub α) := (derivableCoefficientSubmodule c A).map (q c α)

theorem realization_comap_coordinate_quotient (A : M.Sub ι) : (φ c A).comap (q c ι) = derivableCoefficientSubmodule c A := by
  rw [φ, Submodule.comap_map_eq, ker_coordinate_quotient_eq_psi_bot, sup_eq_left.mpr (monotone_prerealization c bot_le)]

theorem realization_bot : φ c (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr (ker_coordinate_quotient_eq_psi_bot c).ge)

theorem realization_inf (A B : M.Sub ι) : φ c (A ⊓ B) = φ c A ⊓ φ c B :=
  Submodule.comap_injective_of_surjective (f := q c ι) (Submodule.mkQ_surjective _ |>.comp_left) (by simp [realization_comap_coordinate_quotient, derivable_coeff_inf])

open Submodule in
theorem realization_matrix_comap (t : Matrix κ ι R) (B : M.Sub κ) : φ c (B.pullbackTensorValuation t) = (φ c B).comap (generated_subspace_action _ t) :=
  comap_injective_of_surjective (f := q c ι) (Submodule.mkQ_surjective _ |>.comp_left) (by
    rw [realization_comap_coordinate_quotient, ← comap_comp, ← coordinate_quotient_matrix_action, comap_comp,
      realization_comap_coordinate_quotient, derivable_coeff_matrix_comap])

theorem realization_matrix_map (t : Matrix κ ι R) (A : M.Sub ι) : φ c (A.map t) = (φ c A).map (generated_subspace_action _ t) := by
  refine le_antisymm ?_ ?_
  swap
  · rw [Submodule.map_le_iff_le_comap, ← realization_matrix_comap]
    exact Submodule.map_mono (monotone_prerealization c (Sub.subspace_map_le_iff_le_pullback.mp le_rfl))
  unfold φ
  rw [← Submodule.map_comp, ← coordinate_quotient_matrix_action, Submodule.map_comp, Submodule.map_le_iff_le_comap,
    Submodule.comap_map_eq, ker_coordinate_quotient_eq_psi_bot]
  intro v hv
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_of_finitely_supported_rows v
  let T := A.pullbackTensorValuation (reindexMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).pullbackTensorValuation (t * reindexMatrix R Sum.inr - V * reindexMatrix R Sum.inl)
  have key : ∀ z, z ∈ T.1 ↔ z ∘ Sum.inr ∈ A.1 ∧ generated_subspace_action M.W t (z ∘ Sum.inr) = generated_subspace_action M.W V (z ∘ Sum.inl) := fun z ↦ by
    simp only [T, Sub.coe_subspace_inf, Submodule.mem_inf, Sub.mem_subspace_pullback, Sub.coe_subspace_bot, Submodule.mem_bot, generated_subspace_action_sub_apply, sub_eq_zero]
    rw [← reindex_matrix_action_apply (R := R) Sum.inr z, ← reindex_matrix_action_apply (R := R) Sum.inl z, generated_action_apply_apply_eq_mul,
      generated_action_apply_apply_eq_mul]
    rfl
  obtain ⟨g, y, -, -, -, hg', hpre⟩ := exists_node_realizing_relation x T
  have hg : IsDerivableSubspace c g.constraintProjection := IsDerivableSubspace.constraintProjection <| hpre ▸ IsDerivableSubspace.mono hv fun ω hω ↦ by
    rw [mem_eval_pullback_iff, eval_matrix_action_comm, eval_coordinate_basis_vectors, Sub.mem_subspace_map] at hω
    obtain ⟨a, ha, h⟩ := hω
    exact Sub.mem_map_reindex_matrix.2 ⟨Sum.elim (ω ∘ x) a, (key _).2 ⟨ha, h⟩, rfl⟩
  rw [hg'] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨coordinateBasisVectors R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, mem_derivable_coefficients_iff, eval_pullback_basis_eq_pull]
    exact hg.mono fun ω hω ↦ ((key _).1 hω).1
  · refine hg.mono fun ω hω ↦ ?_
    simpa [mem_eval_pullback_iff, eval_coeff_sub, eval_matrix_action_comm, eval_coordinate_basis_vectors, sub_eq_zero, comp_assoc] using
      ((key _).1 (mem_coordinate_pullback_iff.1 hω)).2.symm

theorem realization_sup (A B : M.Sub ι) : φ c (A ⊔ B) = φ c A ⊔ φ c B := by
  classical
  rw [show A ⊔ B = (A.degree_direct_sum_of_generated B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) from Subtype.ext (submodule_sup_eq_sum_matrix_image A.1 B.1),
    realization_matrix_map, Sub.subspace_direct_sum_eq_inf_pullbacks, realization_inf, realization_matrix_comap, realization_matrix_comap,
    reindex_matrix_action_eq_funLeft, reindex_matrix_action_eq_funLeft, submodule_sup_eq_sum_matrix_image]
  rfl

/-- The specified submodules are closed under the operations of a subspace system. -/
theorem realized_subspaces_closed : IsSubspaceSystemFamily R _ fun α ↦ range fun A ↦ φ c A := {
  bot_mem := fun _ _ ↦ ⟨⊥, realization_bot c⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨A ⊓ B, hA ▸ hB ▸ realization_inf c A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨A ⊔ B, hA ▸ hB ▸ realization_sup c A B⟩
  map_mem := fun t _ ⟨A, hA⟩ ↦ ⟨A.map t, hA ▸ realization_matrix_map c t A⟩
  matrix_preimage_mem := fun t _ ⟨B, hB⟩ ↦ ⟨B.pullbackTensorValuation t, hB ▸ realization_matrix_comap c t B⟩ }

def hom : M.Hom (ofSubspaceFamily _ _ (realized_subspaces_closed c)) where
  app _ _ :=
    { toFun A := ⟨φ c A, A, rfl⟩
      map_sup' A B := Subtype.ext (realization_sup c A B)
      map_inf' A B := Subtype.ext (realization_inf c A B)
      map_top' := Subtype.ext (show φ c ⊤ = ⊤ by
        rw [φ, prerealization_top, Submodule.map_top, LinearMap.range_eq_top.mpr ((Submodule.mkQ_surjective (integerMatrixKernelPart c)).comp_left)])
      map_bot' := Subtype.ext (realization_bot c) }
  app_map_eq t A := Subtype.ext (realization_matrix_map c t A)
  app_pullback_eq t B := Subtype.ext (realization_matrix_comap c t B)

end SubspacePrerealization

end Shukta.SubspaceCongruenceQuotient

namespace Shukta.SubspaceSystem
open SubspaceCongruenceQuotient SubspacePrerealization
variable {R : Type} [CommRing R]
theorem exists_surjective_congruence_quotient (M : SubspaceSystem.{u} R) (c : M.SubspacePreorder) : ∃ (N : SubspaceSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  by
    classical
    refine ⟨_, hom c, fun _ _ ⟨_, A, h⟩ ↦ ⟨A, Subtype.ext h⟩, fun ι _ A B ↦ ?_⟩
    refine (show φ c A ≤ φ c B ↔ derivableCoefficientSubmodule c A ≤ derivableCoefficientSubmodule c B from
      ⟨fun h ↦ by simpa only [realization_comap_coordinate_quotient] using Submodule.comap_mono (f := q c _) h, Submodule.map_mono⟩).trans ?_
    obtain ⟨g, y, hn, hy, hyg, hg', -⟩ := exists_node_realizing_relation Fin.elim0 (A.pullbackTensorValuation (reindexMatrix R Sum.inr))
    have hA : pull y A = g.constraintProjection := by rw [hg', ← pullback_comp_index_map, Sum.elim_comp_inr]
    have h0 : ⊤ ≤ g.pre := fun ω _ ↦ mem_coordinate_pullback_iff.2 ((funext fun i ↦ (Fin.cast hn i).elim0 : 0 = ω ∘ g.x) ▸ zero_mem _)
    refine ⟨fun h ↦ Le.congr hy ?_, fun h v hv ↦ Exists.imp (fun _ ↦ And.imp_right (·.trans (congr_le_eval_pullback v h))) hv⟩
    obtain ⟨G, hG, hle⟩ : IsDerivableSubspace c (pull y B) :=
      eval_pullback_basis_eq_pull y B ▸ h (mem_derivable_coefficients_iff.2 (by rw [eval_pullback_basis_eq_pull, hA]
                                                                                exact (derivable_subspace_top.mono h0).constraintProjection))
    have := (hG.insert_min_preserves_threshold_weights (congr_le_top.congr_le_of_right_le h0)).congr_le_of_discarding_deep_constraints
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      (fun _ _ _ l hl ↦ Finset.mem_singleton.1 hl ▸ Finset.sup_le fun i _ => (Fin.cast hn i).elim0)
      (fun k _ hk => (finitely_supported_pullback_of_range hyg B).mono (by rintro _ ⟨j, rfl⟩ e
                                                                           simp_all))
      (hle.congr_le_of_left_le (Finset.inf_mono (Finset.subset_insert _ _)))
    rw [hA]
    rwa [conj, Finset.inf_singleton] at this
end Shukta.SubspaceSystem

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace Shukta

/-- Equips a subspace system with an extended nonnegative relative rank satisfying the lattice and matrix laws. -/
structure RelativeRankSubspaceSystem (R : Type) [CommRing R] extends SubspaceSystem.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toSubspaceSystem.Sub ι → toSubspaceSystem.Sub ι → ℝ≥0∞
  rel_eq_zero_of_le : ∀ {ι} [Fintype ι] {A B : toSubspaceSystem.Sub ι}, A ≤ B → rel A B = 0
  rel_eq_rel_inf_right : ∀ {ι} [Fintype ι] (A B : toSubspaceSystem.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toSubspaceSystem.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toSubspaceSystem.Sub ι) (B : toSubspaceSystem.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.pullbackTensorValuation t)

/-- Provides relative-rank limits for monotone and antitone sequences with finite total relative rank. -/
structure RelativeRankSubspaceSystem.IsRelRankComplete {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n ↦ M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n ↦ M.rel (A n) B) atTop (𝓝 0)

/-- Equips a subspace system with a relative rank that detects order and admits bounded monotone limits. -/
structure CompleteRelativeRankSystem (R : Type) [CommRing R] extends RelativeRankSubspaceSystem.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toSubspaceSystem.Sub ι}, rel A B = 0 → A ≤ B
  complete : toRelativeRankSubspaceSystem.IsRelRankComplete

structure RankedSubspaceSystem (R : Type) [CommRing R] extends CompleteRelativeRankSystem.{u} R where
  fin : rel (⊤ : toSubspaceSystem.Sub Unit) ⊥ ≠ ∞

/-- States that an extended nonnegative relative rank satisfies the order, meet, additivity and matrix compatibility laws. -/
structure IsRelativeRank {R : Type} [CommRing R] (M : SubspaceSystem.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  rel_eq_zero_of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  rel_eq_rel_inf_right : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.pullbackTensorValuation t)
@[reducible] def RelativeRankSubspaceSystem.ofSubspaceFamily {R : Type} [CommRing R] (M : SubspaceSystem.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : IsRelativeRank M rel) :
    RelativeRankSubspaceSystem.{u} R where
  toSubspaceSystem := M
  rel := rel
  rel_eq_zero_of_le := h.rel_eq_zero_of_le
  rel_eq_rel_inf_right := h.rel_eq_rel_inf_right
  rel_add := h.rel_add
  rel_map := h.rel_map
/-- Requires a relative rank to detect order, admit bounded monotone limits and have finite unit-coordinate rank. -/
structure IsFiniteCompleteRelativeRank {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toSubspaceSystem.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.IsRelRankComplete
  fin : M.rel (⊤ : M.toSubspaceSystem.Sub Unit) ⊥ ≠ ∞
@[reducible] def RankedSubspaceSystem.ofSubspaceFamily {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) (h : IsFiniteCompleteRelativeRank M) :
    RankedSubspaceSystem.{u} R where
  toRelativeRankSubspaceSystem := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

/-- A matrix with a single unit entry in each row acts by the associated coordinate selection. -/
theorem matrix_action_eq_coordinate_select (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : generated_subspace_action W t x = fun k ↦ x (f k) := by
  funext k
  rw [generated_subspace_action_apply, Fintype.sum_eq_single (f k) fun i hi ↦ by simp_all, h₁, one_smul]

end act

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem subspace_eq_of_mem_iff {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := ext h

theorem subspace_le_iff_mem_imp {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem mem_subspace_top (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := Submodule.mem_top

theorem mem_subspace_bot_iff {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := by simp

theorem mem_subspace_inf_iff {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem mem_subspace_sup_iff {A B : M.Sub ι} {x : ι → M.W} :
    x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup

theorem matrix_map_le_iff_le_comap {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.pullbackTensorValuation t :=
  subspace_map_le_iff_le_pullback

theorem matrix_comap_unit_smul {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.pullbackTensorValuation (c • t) = B.pullbackTensorValuation t :=
  ext fun x ↦ by rw [mem_subspace_pullback, mem_subspace_pullback, generated_subspace_action_smul_apply, Submodule.smul_mem_iff_of_isUnit _ hc]

theorem matrix_map_unit_smul {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t :=
  (galoisConnection_subspace_map_pullback _).l_unique (galoisConnection_subspace_map_pullback t) (matrix_comap_unit_smul hc t)

omit [Fintype ι] in
theorem subspace_eq_of_isEmpty_index [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  Sub.ext fun x => by rw [Subsingleton.elim x 0]
                      simp

end SubspaceSystem.Sub

open Classical in
/-- Builds a matrix with a single unit entry in each row at the selected input coordinate. -/
def coordinateSelectorMatrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i ↦ if i = f k then 1 else 0
theorem selector_matrix_mul_eq_submatrix {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    coordinateSelectorMatrix R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [coordinateSelectorMatrix, Matrix.mul_apply]
theorem selector_mul_transpose_of_injective {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : coordinateSelectorMatrix R f * (coordinateSelectorMatrix R f).transpose = 1 := by
  ext k k'
  simp [selector_matrix_mul_eq_submatrix, coordinateSelectorMatrix, Matrix.one_apply, hf.eq_iff]
theorem sum_slice_selector_gram (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (coordinateSelectorMatrix R fun i : ι ↦ (i, j)).transpose * coordinateSelectorMatrix R (fun i : ι ↦ (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateSelectorMatrix, Matrix.one_apply, ite_and]
theorem sum_singleton_selector_gram (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (coordinateSelectorMatrix R fun _ : Unit ↦ j).transpose * coordinateSelectorMatrix R (fun _ : Unit ↦ j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateSelectorMatrix, Matrix.one_apply]

section SubspaceSystemAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem selector_matrix_action_apply (f : κ → ι) (x : ι → W) : generated_subspace_action W (coordinateSelectorMatrix R f) x = fun k ↦ x (f k) :=
  reindex_matrix_action_apply f x
end SubspaceSystemAction

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_subspace_finset_inf_iff {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp_all

theorem matrix_map_comap_le (t : Matrix κ ι R) (B : M.Sub κ) : (B.pullbackTensorValuation t).map t ≤ B :=
  (galoisConnection_subspace_map_pullback t).l_u_le B
theorem le_matrix_comap_map (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).pullbackTensorValuation t :=
  (galoisConnection_subspace_map_pullback t).le_u_l A
theorem matrix_map_inf_le (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (subspace_map_mono t inf_le_left) (subspace_map_mono t inf_le_right)
theorem matrix_map_smul_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_subspace_map.2 ⟨c • x, A.1.smul_mem c hx, by rw [generated_subspace_action_smul_apply, map_smul]⟩
theorem matrix_comap_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    pullbackTensorValuation t (⊥ : M.Sub κ) = ⊥ :=
  eq_bot_iff.2 fun x hx ↦ show x = 0 by rw [← generated_subspace_action_one_apply (R := R) (W := M.W) x, ← h, generated_subspace_action_mul, hx, map_zero]
/-- A matrix with a left inverse sends a subspace to the intersection of its inverse preimage and the projection kernel defining the matrix range. -/
theorem matrix_map_eq_two_comaps [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = pullbackTensorValuation (1 - t * s) ⊥ ⊓ A.pullbackTensorValuation s := by
  refine ext fun y ↦ ?_
  rw [mem_subspace_inf_iff, mem_subspace_pullback, mem_subspace_pullback, mem_subspace_bot_iff, mem_subspace_map, generated_subspace_action_sub_apply, generated_subspace_action_one_apply, generated_subspace_action_mul, sub_eq_zero]
  refine ⟨?_, fun ⟨e, hs⟩ ↦ ⟨_, hs, e.symm⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [generated_action_apply_apply_eq_mul s, h, generated_subspace_action_one_apply]
  simp_all

theorem mem_selector_comap_iff {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.pullbackTensorValuation (coordinateSelectorMatrix R f)).1 ↔ (fun k ↦ x (f k)) ∈ B.1 :=
  mem_pullback_reindex_matrix

theorem matrix_map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  rw [mem_subspace_coordinate_power] at hx ⊢
  intro k
  convert U.1.sum_mem (t := .univ) fun i _ ↦ U.1.smul_mem (t k i) (hx i) using 1
  aesop
theorem matrix_map_pow_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  (matrix_map_pow_le t U).antisymm (by simpa only [subspace_map_map_eq_mul, h, subspace_map_one] using subspace_map_mono t (matrix_map_pow_le s U))
theorem subspace_pow_unit_eq (U : M.Sub Unit) : pow Unit U = U :=
  ext fun _ ↦ mem_subspace_coordinate_power.trans ⟨fun h ↦ h (), fun h _ ↦ h⟩
theorem matrix_map_direct_sum_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.degree_direct_sum_of_generated A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).degree_direct_sum_of_generated (A'.map t') := ext fun y ↦ by
  simp [mem_subspace_map, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply, add_zero, zero_add]
  exact ⟨fun ⟨x, ⟨hl, hr⟩, h⟩ ↦ h ▸ ⟨⟨_, hl, rfl⟩, _, hr, rfl⟩, fun ⟨⟨a, ha, h⟩, b, hb, h'⟩ ↦ ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.forall.2 ⟨congrFun h, congrFun h'⟩)⟩⟩
theorem matrix_map_direct_sum_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.degree_direct_sum_of_generated A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := ext fun w ↦ by
  simp only [mem_subspace_map, mem_subspace_sup_iff, generated_action_fromCols_apply]
  exact ⟨fun ⟨x, ⟨hl, hr⟩, h⟩ ↦ ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩⟩
theorem product_subspace_eq_inf_selector_comap {J : Type} [Fintype J] (A : J → M.Sub ι) :
    indexedSubspaceProduct A = Finset.univ.inf fun j ↦ (A j).pullbackTensorValuation (coordinateSelectorMatrix R fun i ↦ (i, j)) :=
  indexed_product_eq_inf_pullbacks A
open Finset in
/-- A matrix decomposition of the identity bounds the intersection of the coordinate preimages by any subspace containing all reconstructed pieces. -/
theorem inf_comap_le_of_sum_matrix_products [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (univ.inf fun j ↦ (A j).pullbackTensorValuation (P j)) ≤ B := by
  intro x hx
  rw [mem_subspace_finset_inf_iff] at hx
  rw [← generated_subspace_action_one_apply (R := R) (W := M.W) x, ← h]
  exact sum_induction _ (fun t ↦ generated_subspace_action M.W t x ∈ B.1) (fun a b ha hb ↦ generated_subspace_action_add_apply a b x ▸ B.1.add_mem ha hb)
    (by simp) fun j _ ↦ hA j (mem_subspace_map.2 ⟨_, hx j (mem_univ j), (generated_subspace_action_mul _ _ _).symm⟩)
theorem component_transpose_map_le_product {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (coordinateSelectorMatrix R fun i ↦ (i, j)).transpose ≤ indexedSubspaceProduct A := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  refine mem_indexed_subspace_product.2 fun j' ↦ ?_
  by_cases hj : j' = j
  · subst hj
    convert hx using 1
    classical simp [generated_subspace_action_apply, coordinateSelectorMatrix]
  · convert (A j').1.zero_mem using 1
    funext i
    simp [generated_subspace_action_apply, coordinateSelectorMatrix, hj]
end SubspaceSystem.Sub

end Shukta
namespace Shukta.RelativeRankTheory
open SubspaceSystem SubspaceSystem.Sub

variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_same_eq_zero (A : M.toSubspaceSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_sup_right_eq (A B : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem rel_eq_of_inf_eq {A B B' : M.toSubspaceSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_eq_rel_inf_right A B, h, M.rel_eq_rel_inf_right]

theorem rel_le_rel_of_left_le {A A' : M.toSubspaceSystem.Sub ι} (h : A ≤ A') (B : M.toSubspaceSystem.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_right_eq M A, ← rel_sup_right_eq M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  simp

theorem rel_le_rel_of_right_ge (A : M.toSubspaceSystem.Sub ι) {B B' : M.toSubspaceSystem.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_eq_rel_inf_right A B, ← M.rel_eq_rel_inf_right A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  simp

theorem rel_le_of_le_of_ge {A A' B B' : M.toSubspaceSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (rel_le_rel_of_left_le M hA B).trans (rel_le_rel_of_right_ge M A' hB)

theorem rel_triangle_bound (A B C : M.toSubspaceSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  (rel_le_rel_of_right_ge M A (inf_le_right : A ⊓ B ⊓ C ≤ C)).trans (by
    rw [M.rel_add inf_le_left inf_le_left, M.rel_eq_rel_inf_right, M.rel_eq_rel_inf_right]
    exact add_le_add le_rfl (rel_le_rel_of_left_le M inf_le_right C))

theorem rel_inf_inf_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [rel_eq_of_inf_eq M (by aesop : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact rel_le_rel_of_left_le M inf_le_left B

theorem rel_sup_sup_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_le_rel_of_left_le M (sup_le_sup_left le_sup_right A) _).trans ((rel_sup_right_eq M _ _).trans_le (rel_le_rel_of_right_ge M A le_sup_left))

theorem rel_sup_sup_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (rel_triangle_bound M _ (A' ⊔ B) _).trans (add_le_add (rel_sup_sup_le M A A' B) (by simpa only [sup_comm] using rel_sup_sup_le M B B' A'))

theorem rel_inf_inf_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (rel_triangle_bound M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_inf_le M A A' B) (by simpa only [inf_comm] using rel_inf_inf_le M B B' A'))

theorem rel_matrix_map_eq_comap (t : Matrix κ ι R) (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.pullbackTensorValuation t) :=
  (rel_sup_right_eq M _ _).symm.trans (M.rel_map t A B)

theorem rel_image_le_of_val_control (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [rel_matrix_map_eq_comap]
  exact rel_le_rel_of_right_ge M A (le_matrix_comap_map t B)

theorem rel_matrix_comap_le (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.pullbackTensorValuation t) (B.pullbackTensorValuation t) ≤ M.rel A B := by
  rw [← rel_matrix_map_eq_comap]
  exact rel_le_rel_of_left_le M (matrix_map_comap_le t A) B

open Sub in
theorem rel_product_eq_sum {J : Type} [Fintype J] (A B : J → M.toSubspaceSystem.Sub ι) :
    M.rel (indexedSubspaceProduct A) (indexedSubspaceProduct B) = ∑ j, M.rel (A j) (B j) := by
  classical
  set P := indexedSubspaceProduct A with hP
  suffices ∀ s : Finset J, M.rel P (P ⊓ s.inf fun j ↦ (B j).pullbackTensorValuation (reindexMatrix R fun i ↦ (i, j))) = ∑ j ∈ s, M.rel (A j) (B j) by
    rw [← this, ← indexed_product_eq_inf_pullbacks B, M.rel_eq_rel_inf_right, hP]
  intro s
  induction s using Finset.induction_on with
  | empty => simp [rel_same_eq_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.inf_insert, ← inf_assoc, inf_right_comm, M.rel_add inf_le_left inf_le_left,
      M.rel_eq_rel_inf_right (_ ⊓ _), ← rel_matrix_map_eq_comap, add_comm]
    congr 2
    ext y
    simp only [mem_map_reindex_matrix, mem_subspace_inf_iff, mem_subspace_finset_inf_iff, mem_pullback_reindex_matrix, hP,
      mem_indexed_subspace_product, Function.comp_def]
    refine ⟨fun ⟨x, ⟨hx, _⟩, e⟩ ↦ e ▸ hx a, fun hy ↦ ⟨fun p ↦ if p.2 = a then y p.1 else 0, ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩, by simp⟩⟩
    · by_cases h : j = a
      · simp_all
      · simp [h]
        exact (A j).1.zero_mem
    · simp [ne_of_mem_of_not_mem hj ha]
      exact (B j).1.zero_mem

theorem rel_pow_eq_card_mul (ι : Type) [Fintype ι] (U V : M.toSubspaceSystem.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toSubspaceSystem.Sub Unit,
      X.pow ι = (Sub.indexedSubspaceProduct fun _ : ι ↦ X).pullbackTensorValuation (reindexMatrix R (Equiv.punitProd ι)) := fun X ↦ by
    ext x
    simp [mem_indexed_subspace_product, mem_subspace_coordinate_power]
  rw [hp, hp, ← rel_matrix_map_eq_comap, SubspaceCongruenceQuotient.map_comap_selector_of_injective (Equiv.injective _), rel_product_eq_sum]
  simp

/-- For a linear map with an admissible graph, relative rank from its image equals relative rank to its preimage. -/
theorem rel_graph_image_eq_preimage {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubspaceSystem.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k ↦ x (.inr k)) = g fun i ↦ x (.inl i))
    {A B' : M.toSubspaceSystem.Sub ι} {A' B : M.toSubspaceSystem.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  set G := Γ ⊓ A.pullbackTensorValuation (reindexMatrix R Sum.inl) with hG
  have hm z : z ∈ G.1 ↔ z ∘ Sum.inr = g (z ∘ Sum.inl) ∧ z ∘ Sum.inl ∈ A.1 := by
    aesop
  have h1 : A' = G.map (reindexMatrix R Sum.inr) := Sub.ext fun y ↦ by
    rw [hA, Submodule.mem_map, mem_map_reindex_matrix]
    exact ⟨fun ⟨x, hx, e⟩ ↦ ⟨Sum.elim x (g x), (hm _).2 ⟨rfl, hx⟩, e⟩, fun ⟨z, hz, e⟩ ↦ ⟨_, ((hm z).1 hz).2, ((hm z).1 hz).1.symm.trans e⟩⟩
  have h2 : A = G.map (reindexMatrix R Sum.inl) := Sub.ext fun y => by
    rw [mem_map_reindex_matrix]
    exact ⟨fun hy => ⟨Sum.elim y (g y), (hm _).2 ⟨rfl, hy⟩, rfl⟩, fun ⟨z, hz, e⟩ => e ▸ ((hm z).1 hz).2⟩
  rw [h1, rel_matrix_map_eq_comap, rel_eq_of_inf_eq M (B' := B'.pullbackTensorValuation (reindexMatrix R Sum.inl)),
    ← rel_matrix_map_eq_comap, ← h2]
  ext z
  simp only [mem_subspace_inf_iff, mem_pullback_reindex_matrix, hB, Submodule.mem_comap]
  grind

open Filter Topology
open scoped NNReal
variable {M}

theorem valuation_distance_triangle (A B C : M.toSubspaceSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) :=
  (add_le_add (rel_triangle_bound M A B C) (rel_triangle_bound M C B A)).trans_eq (by ring)

scoped instance relativeRankPseudoEMetric : PseudoEMetricSpace (M.toSubspaceSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by
    simp [rel_same_eq_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := valuation_distance_triangle

theorem edist_eq_rel_add_rel (A B : M.toSubspaceSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem tendsto_iff_symm_rel_tendsto_zero {α : Type*} {l : Filter α} {A : α → M.toSubspaceSystem.Sub ι} {B : M.toSubspaceSystem.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x ↦ M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

theorem cauchySeq_iff_eventually_rel_le {A : ℕ → M.toSubspaceSystem.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε :=
  uniformity_basis_edist_le.cauchySeq_iff.trans ⟨fun h ε hε ↦ (h ε hε).imp fun k hk m hm n hn ↦ le_self_add.trans (hk m hm n hn), fun h ε hε ↦ (h _ (ENNReal.half_pos hε.ne')).imp fun k hk m hm n hn ↦ (add_le_add (hk m hm n hn) (hk n hn m hm)).trans (ENNReal.add_halves ε).le⟩

theorem continuous_of_relative_rank_le {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B)
    {A : ℕ → M.toSubspaceSystem.Sub ι} {S} (hA : Tendsto A atTop (𝓝 S)) :
    Tendsto (fun i ↦ f (A i)) atTop (𝓝 (f S)) :=
  ((LipschitzWith.of_edist_le fun A B ↦ add_le_add (h A B) (h B A)).continuous.tendsto S).comp hA

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubspaceSystem.Sub ι} {S S' : M.toSubspaceSystem.Sub ι}
  {B : α → M.toSubspaceSystem.Sub κ} {T : M.toSubspaceSystem.Sub κ}
theorem edist_eq_relative_rank_sum {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub ι}
    (hf : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x ↦ f (A x) (A' x)) l (𝓝 (f S S')) := by
  rw [tendsto_iff_symm_rel_tendsto_zero] at h h' ⊢
  exact tendsto_nhds_bot_mono' (by simpa using h.add h') fun x ↦ (add_le_add (hf _ _ _ _) (hf _ _ _ _)).trans_eq (by ring)

theorem tendsto_rel_to_limit_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x ↦ M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) := by
  simpa [edist_eq_rel_add_rel, M.rel_eq_rel_inf_right, M.rel_eq_zero_of_le inf_le_left] using h.edist (edist_eq_relative_rank_sum (rel_inf_inf_le_add M) h h')
end Tendsto

theorem exists_limit_of_valuation_cauchy (hM : M.IsRelRankComplete) {A : ℕ → M.toSubspaceSystem.Sub ι} (hA : CauchySeq A) :
    ∃ B, Tendsto A atTop (𝓝 B) := by
  suffices CompleteSpace (M.toSubspaceSystem.Sub ι) from cauchySeq_tendsto_of_complete hA
  refine EMetric.complete_of_convergent_controlled_sequences (2⁻¹ ^ ·) (fun n ↦ ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n) fun u hu ↦ ?_
  have h := ne_top_of_le_ne_top (by simp) (ENNReal.tsum_le_tsum fun j ↦ (hu j j _ le_rfl j.le_succ).le)
  set T := fun n ↦ ∑' k, edist (u (k + n)) (u (k + n + 1))
  have hT n := ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) fun j ↦ edist (u j) (u (j + 1)))
  let P n m := Nat.rec (motive := fun _ ↦ M.toSubspaceSystem.Sub ι) (u n) (fun k X ↦ u (n + (k + 1)) ⊔ X) m
  have hP n m : u (n + m) ≤ P n m := by cases m <;> [exact le_rfl; exact le_sup_left]
  have hb n m : M.rel (P n m) (u n) ≤ T n := by
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range m))
    induction m with
    | zero => exact (rel_same_eq_zero M _).trans_le zero_le
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (rel_triangle_bound M _ (P n m) _).trans ((add_le_add ?_ ih).trans_eq (add_comm _ _))
      rw [add_comm m n]
      exact (rel_sup_right_eq M _ _).trans_le ((rel_le_rel_of_right_ge M _ (hP n m)).trans le_add_self)
  choose D hD hD' using fun n ↦ hM.up (P n) (monotone_nat_of_le_succ fun _ ↦ le_sup_right) (ne_top_of_le_ne_top (hT n) (iSup_le (hb n)))
  have hDu n : M.rel (D n) (u n) ≤ T n := by
    simpa using ge_of_tendsto' ((hD' n).add_const (T n)) fun m ↦ (rel_triangle_bound M _ (P n m) _).trans (add_le_add le_rfl (hb n m))
  have hTail j k (h : j ≤ k) : M.rel (u k) (D j) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact le_antisymm ((rel_le_rel_of_left_le M (hP j m) _).trans_eq (hD j m)) zero_le
  let F n := (Finset.Iic n).inf D
  have hFD n : F n ≤ D n := Finset.inf_le (Finset.mem_Iic.2 le_rfl)
  have huF n : M.rel (u n) (F n) = 0 := Finset.inf_induction (p := fun X ↦ M.rel (u n) X = 0) (M.rel_eq_zero_of_le le_top)
    (fun a ha b hb ↦ by simpa [ha, hb] using rel_inf_inf_le_add M (u n) a (u n) b) fun j hj ↦ hTail j n (Finset.mem_Iic.1 hj)
  obtain ⟨E, hE, hE'⟩ := hM.down F (fun _ _ h ↦ Finset.inf_mono (Finset.Iic_subset_Iic.2 h)) (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT 0, h⟩)
    (iSup_le fun n ↦ (rel_triangle_bound M _ (u n) _).trans (by
      rw [huF, add_zero]
      exact (rel_triangle_bound M _ (u 0) _).trans (add_le_add ((rel_le_rel_of_left_le M (hFD 0) _).trans (hDu 0))
        (le_self_add.trans ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))))))
  refine ⟨E, tendsto_iff_symm_rel_tendsto_zero.2 (tendsto_nhds_bot_mono' (by simpa using hE'.add (ENNReal.tendsto_sum_nat_add _ h)) fun n ↦ add_le_add ?_ ?_)⟩
  · exact (rel_triangle_bound M _ (F n) _).trans (by simp_all)
  · exact (rel_triangle_bound M _ (F n) _).trans (by rw [hE, zero_add]
                                                     exact (rel_le_rel_of_left_le M (hFD n) _).trans (hDu n))

theorem rel_complete_of_cauchySeq_converges
    (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.IsRelRankComplete := by
  constructor <;> intro ι _ A hA hb
  all_goals
    obtain ⟨B, hB⟩ := h ι A (cauchySeq_of_edist_le_of_tsum_ne_top
      (fun n ↦ edist (A n) (A (n + 1))) (fun _ ↦ le_rfl)
      (ne_top_of_le_ne_top hb (ENNReal.tsum_le_of_sum_range_le fun N ↦ le_iSup_of_le N (by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, edist_eq_rel_add_rel, M.rel_eq_zero_of_le (hA N.le_succ)]
          first
          | rw [zero_add, M.rel_add (hA N.zero_le) (hA N.le_succ), add_comm]
            exact add_le_add le_rfl ih
          | rw [add_zero, M.rel_add (hA N.le_succ) (hA N.zero_le)]
            exact add_le_add ih le_rfl))))
    have ht := tendsto_iff_symm_rel_tendsto_zero.1 hB
    refine ⟨B, fun n ↦ ?_, tendsto_nhds_bot_mono' ht fun _ ↦ by first | exact le_add_self | exact le_self_add⟩
    apply nonpos_iff_eq_zero.mp
    first
    | exact ge_of_tendsto (tendsto_nhds_bot_mono' ht fun _ ↦ le_self_add)
        ((eventually_ge_atTop n).mono fun m hm ↦ rel_le_rel_of_left_le M (hA hm) _)
    | exact ge_of_tendsto (tendsto_nhds_bot_mono' ht fun _ ↦ le_add_self)
        ((eventually_ge_atTop n).mono fun m hm ↦ rel_le_rel_of_right_ge M _ (hA hm))

open Function in
/-- Relative rank data have a realization by a complete system whose relative rank detects order. -/
theorem exists_relative_rank_realization (M : RelativeRankSubspaceSystem.{u} R) (h : M.IsRelRankComplete) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    (∀ ι [Fintype ι], Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := exists_surjective_congruence_quotient M.toSubspaceSystem
    { le A B := M.rel A B = 0
      of_le := M.rel_eq_zero_of_le
      trans {_ _ A B C} h h' := by simpa [h, h'] using rel_triangle_bound M A B C
      inf C h := nonpos_iff_eq_zero.1 ((rel_inf_inf_le M _ _ C).trans_eq h)
      sup C h := nonpos_iff_eq_zero.1 ((rel_sup_sup_le M _ _ C).trans_eq h)
      map t _ _ h := nonpos_iff_eq_zero.1 ((rel_image_le_of_val_control M t _ _).trans_eq h)
      comap t _ _ h := nonpos_iff_eq_zero.1 ((rel_matrix_comap_le M t _ _).trans_eq h) }
  have key : ∀ {ι} [Fintype ι] {X Y : M.toSubspaceSystem.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e ↦ (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y ↦
    M.rel (surjInv (hs _) X) (surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toSubspaceSystem.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := surjInv_eq (hs ι)
    have H {A A' B B' : M.toSubspaceSystem.Sub ι} (h₁ : φ.app ι A = φ.app ι A')
        (h₂ : φ.app ι B = φ.app ι B') : M.rel A B ≤ M.rel A' B' := by
      simpa [key h₁, key h₂.symm] using (rel_triangle_bound M A A' B).trans (add_le_add le_rfl (rel_triangle_bound M A' B' B))
    exact le_antisymm (H (e _) (e _)) (H (e _).symm (e _).symm)
  let P : RelativeRankSubspaceSystem.{u} R := .ofSubspaceFamily N r (by
    constructor
    · intro ι _ X Y hXY
      exact (hφ ι _ _).1 (by simpa only [surjInv_eq])
    · intro ι _ X Y
      obtain ⟨a, rfl⟩ := hs _ X
      obtain ⟨b, rfl⟩ := hs _ Y
      rw [← InfHomClass.map_inf, hr, hr, M.rel_eq_rel_inf_right]
    · intro ι _ X Y Z hIntermediateRelation hYX
      obtain ⟨a, rfl⟩ := hs _ X
      obtain ⟨b, rfl⟩ := hs _ Y
      obtain ⟨d, rfl⟩ := hs _ Z
      rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf hIntermediateRelation (hIntermediateRelation.trans hYX)), ← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
      exact M.rel_add inf_le_right inf_le_right
    · intro ι κ _ _ t X Y
      obtain ⟨a, rfl⟩ := hs _ X
      obtain ⟨b, rfl⟩ := hs _ Y
      rw [← φ.app_map_eq, ← SupHomClass.map_sup, ← φ.app_pullback_eq, hr, hr, M.rel_map])
  refine ⟨{ toRelativeRankSubspaceSystem := P, strict := fun {ι} _ X Y hXY ↦ by simpa only [surjInv_eq] using (hφ ι _ _).2 hXY, complete := rel_complete_of_cauchySeq_converges fun ι _ X hX ↦
    let ⟨B, hB⟩ := exists_limit_of_valuation_cauchy (A := fun n ↦ surjInv (hs ι) (X n)) h (cauchySeq_iff_eventually_rel_le.2 ((cauchySeq_iff_eventually_rel_le (M := P)).1 hX))
    ⟨φ.app ι B, tendsto_iff_symm_rel_tendsto_zero.2 (by simpa only [← hr, surjInv_eq] using tendsto_iff_symm_rel_tendsto_zero.1 hB)⟩ },
    φ, hs, hr⟩

section Extend
variable {M : SubspaceSystem.{u} R} {N : RelativeRankSubspaceSystem.{u} R} {P : CompleteRelativeRankSystem.{u} R} {φ : M.Hom N.toSubspaceSystem} {ψ : M.Hom P.toSubspaceSystem}
  {c : ℝ≥0}

end Extend

open SubspaceSystem

section Closure
variable {M : SubspaceSystem.{u} R} {Q : RelativeRankSubspaceSystem.{u} R} (φ : M.Hom Q.toSubspaceSystem)

theorem is_relative_rank_pullback : IsRelativeRank M fun {ι} _ A B ↦ Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h ↦ Q.rel_eq_zero_of_le (φ.mono h), fun _ _ ↦ by simp [Q.rel_eq_rel_inf_right],
    fun h h' ↦ Q.rel_add (φ.mono h) (φ.mono h'), fun _ _ _ ↦ by simp [φ.app_map_eq, φ.app_pullback_eq, Q.rel_map]⟩

def IsFiltrationUltralimit (X : Q.toSubspaceSystem.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n ↦ φ.app ι (A n)) atTop (𝓝 X)

/-- Collects ambient admissible subspaces that are limits of sequences in a homomorphism's image. -/
def sequentialImageClosure (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], IsFiltrationUltralimit φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_sequential_image_closure_iff [i : Fintype ι] {X : Q.toSubspaceSystem.Sub ι} : X.1 ∈ sequentialImageClosure φ ι ↔ IsFiltrationUltralimit φ X :=
  ⟨fun h ↦ h.2, fun hX ↦ ⟨X.2, fun {j} ↦ Subsingleton.elim i j ▸ hX⟩⟩

/-- Sequential limits of image subspaces satisfy the closure laws for a subspace system. -/
theorem sequential_image_closure_closed : IsSubspaceSystemFamily R Q.W (sequentialImageClosure φ) :=
  ⟨fun ι _ ↦ ⟨Q.bot_mem ι, ⟨_, tendsto_const_nhds.congr fun _ ↦ φ.subspace_hom_app_bot.symm⟩⟩,
    fun ⟨hA, a⟩ ⟨hB, b⟩ ↦ ⟨Q.inf_mem hA hB, fun {j} ↦ let ⟨x, hx⟩ := @a j; let ⟨y, hy⟩ := @b j
      ⟨_, (edist_eq_relative_rank_sum (rel_inf_inf_le_add _) hx hy).congr fun _ ↦ (φ.subspace_hom_app_inf _ _).symm⟩⟩,
    fun ⟨hA, a⟩ ⟨hB, b⟩ ↦ ⟨Q.sup_mem hA hB, fun {j} ↦ let ⟨x, hx⟩ := @a j; let ⟨y, hy⟩ := @b j
      ⟨_, (edist_eq_relative_rank_sum (rel_sup_sup_le_add _) hx hy).congr fun _ ↦ (φ.subspace_hom_app_sup _ _).symm⟩⟩,
    fun t _ ⟨hA, a⟩ ↦ ⟨Q.map_mem t hA, let ⟨x, hx⟩ := a; ⟨_, (continuous_of_relative_rank_le (rel_image_le_of_val_control _ t) hx).congr fun _ ↦ (φ.app_map_eq t _).symm⟩⟩,
    fun t _ hB ↦ let ⟨x, hx⟩ := hB.2; (mem_sequential_image_closure_iff (X := Sub.pullbackTensorValuation t ⟨_, hB.1⟩)).2
      ⟨_, (continuous_of_relative_rank_le (rel_matrix_comap_le _ t) hx).congr fun _ ↦ (φ.app_pullback_eq t _).symm⟩⟩

/-- Forms the subspace system consisting of sequential limits of image subspaces. -/
def sequentialImageClosureSystem : SubspaceSystem.{u} R := .ofSubspaceFamily Q.W (sequentialImageClosure φ) (sequential_image_closure_closed φ)

/-- Includes the system of sequential limits of image subspaces into the ambient system. -/
def closureInclusionHom : (sequentialImageClosureSystem φ).Hom Q.toSubspaceSystem :=
  ⟨fun _ _ ↦ ⟨⟨⟨fun X ↦ ⟨X.1, X.2.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, rfl, rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Factors a homomorphism through the system formed from limits of sequences of its images. -/
def homToImageClosure : M.Hom (sequentialImageClosureSystem φ) where
  app ι _ :=
    { toFun A := ⟨_, mem_sequential_image_closure_iff.2 ⟨fun _ ↦ A, tendsto_const_nhds⟩⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_bot (ι := ι)) :) }
  app_map_eq t A := Subtype.ext (congrArg Subtype.val (φ.app_map_eq t A) :)
  app_pullback_eq t A := Subtype.ext (congrArg Subtype.val (φ.app_pullback_eq t A) :)

/-- Equips the sequential image closure system with the relative rank inherited from the ambient system. -/
def relativeRankImageClosure : RelativeRankSubspaceSystem.{u} R := .ofSubspaceFamily (sequentialImageClosureSystem φ) _ (is_relative_rank_pullback (closureInclusionHom φ))

theorem valuation_limit_comparison (X : (relativeRankImageClosure φ).toSubspaceSystem.Sub ι) {ε} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((closureInclusionHom φ).app ι X) < ε :=
  let ⟨A, hA⟩ := X.2.2
  let ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  ⟨A n, hn⟩

end Closure

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def realUltralimit (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_real_ultralimit_of_bounded (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (realUltralimit 𝒰 a)) :=
  Ultrafilter.le_nhds_lim _

theorem real_ultralimit_const (c : ℝ≥0∞) : realUltralimit 𝒰 (fun _ ↦ c) = c :=
  tendsto_nhds_unique (tendsto_real_ultralimit_of_bounded 𝒰 _) tendsto_const_nhds

theorem ultralimit_ennreal_add (a b : I → ℝ≥0∞) : realUltralimit 𝒰 (fun i ↦ a i + b i) = realUltralimit 𝒰 a + realUltralimit 𝒰 b :=
  tendsto_nhds_unique (tendsto_real_ultralimit_of_bounded 𝒰 _) ((tendsto_real_ultralimit_of_bounded 𝒰 _).add (tendsto_real_ultralimit_of_bounded 𝒰 _))

variable (M : I → RelativeRankSubspaceSystem.{u} R)

/-- Computes the ultralimit of the directed relative ranks between corresponding components of two product subspaces. -/
def componentwiseUltralimitRel {ι : Type} [Fintype ι] (X Y : (indexedSubspaceProduct fun i ↦ (M i).toSubspaceSystem).Sub ι) : ℝ≥0∞ :=
  realUltralimit 𝒰 fun i ↦ (M i).rel ((exists_product_system_projection i).choose.app ι X) ((exists_product_system_projection i).choose.app ι Y)

theorem ultralimit_rel_assembled_subspaces (S T : ∀ i, (M i).toSubspaceSystem.Sub ι) :
    componentwiseUltralimitRel 𝒰 M (assembleSubspaces S) (assembleSubspaces T) = realUltralimit 𝒰 fun i ↦ (M i).rel (S i) (T i) := by
  grind [componentwiseUltralimitRel]

/-- Equips the product system with the ultralimit of the componentwise relative ranks. -/
def ultraproductRelativeRankSystem : RelativeRankSubspaceSystem.{u} R := .ofSubspaceFamily _ (componentwiseUltralimitRel 𝒰 M) <|
  have H i := is_relative_rank_pullback (exists_product_system_projection (N := fun i ↦ (M i).toSubspaceSystem) i).choose
  let U := realUltralimit 𝒰
  ⟨fun h ↦ (congrArg U (funext fun i ↦ (H i).1 h)).trans (real_ultralimit_const 𝒰 0), fun _ _ ↦ congrArg U (funext fun i ↦ (H i).2 _ _),
    fun h h' ↦ (congrArg U (funext fun i ↦ (H i).3 h h')).trans (ultralimit_ennreal_add 𝒰 _ _), fun _ _ _ ↦ congrArg U (funext fun i ↦ (H i).4 _ _ _)⟩
end Ultra

end Shukta.RelativeRankTheory
open MeasureTheory
open scoped BigOperators
namespace Shukta

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle_bound (A B C : M.toSubspaceSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := RelativeRankTheory.rel_triangle_bound M A B C
theorem rel_inf_inf_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := RelativeRankTheory.rel_inf_inf_le M A B C
theorem rel_sup_sup_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := RelativeRankTheory.rel_sup_sup_le M A B C
theorem rel_image_le_of_val_control (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := RelativeRankTheory.rel_image_le_of_val_control M t A B
theorem rel_matrix_comap_le (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.pullbackTensorValuation t) (B.pullbackTensorValuation t) ≤ M.rel A B := RelativeRankTheory.rel_matrix_comap_le M t A B
end RelativeRankSubspaceSystem
namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R]
theorem exists_relative_rank_realization (M : RelativeRankSubspaceSystem.{u} R) (h : M.IsRelRankComplete) : ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  RelativeRankTheory.exists_relative_rank_realization M h
/-- States that every target subspace can be approximated arbitrarily closely by images in the symmetrized relative rank. -/
def _root_.Shukta.SubspaceSystem.Hom.HasRelativeRankDenseRange {M : SubspaceSystem.{u} R} {N : RelativeRankSubspaceSystem.{u} R} (φ : M.Hom N.toSubspaceSystem) : Prop :=
  ∀ ι [Fintype ι] (B : N.toSubspaceSystem.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem IsRelRankComplete.exists_limit_of_valuation_cauchy {M : RelativeRankSubspaceSystem.{u} R} (h : M.IsRelRankComplete) {ι : Type} [Fintype ι]
    (A : ℕ → M.toSubspaceSystem.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n ↦ M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (RelativeRankTheory.exists_limit_of_valuation_cauchy h (RelativeRankTheory.cauchySeq_iff_eventually_rel_le.2 hA)).imp
    fun _ ↦ RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.1
theorem rel_complete_of_cauchySeq_converges {M : RelativeRankSubspaceSystem.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n ↦ M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.IsRelRankComplete :=
  RelativeRankTheory.rel_complete_of_cauchySeq_converges fun ι _ A hA ↦
    (h ι A (RelativeRankTheory.cauchySeq_iff_eventually_rel_le.1 hA)).imp fun _ ↦ RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.2
/-- Extends the given data from the dense image to the ambient construction. -/
theorem _root_.Shukta.SubspaceSystem.Hom.HasRelativeRankDenseRange.extendFromDenseImage {M : SubspaceSystem.{u} R} {N P : CompleteRelativeRankSystem.{u} R} {φ : M.Hom N.toSubspaceSystem}
    (hφ : SubspaceSystem.Hom.HasRelativeRankDenseRange (N := N.toRelativeRankSubspaceSystem) φ) (ψ : M.Hom P.toSubspaceSystem) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubspaceSystem.Hom P.toSubspaceSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B :=
  open RelativeRankTheory SubspaceSystem in by
    letI := @relativeRankPseudoEMetric R _
    have H {ι} [Fintype ι] {α} {l : Filter α} {B} {A A' : α → M.Sub ι} (hA : Tendsto (fun x ↦ φ.app ι (A x)) l (𝓝 B))
        (hA' : Tendsto (fun x ↦ φ.app ι (A' x)) l (𝓝 B)) : Tendsto (fun x ↦ (ψ.app ι (A x), ψ.app ι (A' x))) l (uniformity _) :=
      uniformity_basis_edist_le.tendsto_right_iff.2 (ENNReal.tendsto_nhds_zero.1 (by simpa [edist_eq_rel_add_rel, h, ← mul_add] using ENNReal.Tendsto.const_mul (a := c) (hA.edist hA') (.inr ENNReal.coe_ne_top)))
    choose a ha using fun ι [Fintype ι] B (n : ℕ) ↦ hφ ι B _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have ha' ι [Fintype ι] B :=
      tendsto_iff_symm_rel_tendsto_zero.2 (tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ (ha ι B n).le)
    choose F hF using fun ι [Fintype ι] B ↦ exists_limit_of_valuation_cauchy P.complete
      ((cauchySeq_iff_tendsto (u := fun n => ψ.app ι (a ι B n))).2 (by rw [← prod_atTop_atTop_eq]
                                                                       exact H ((ha' ι B).comp tendsto_fst) ((ha' ι B).comp tendsto_snd)))
    have U ι [Fintype ι] B (A : ℕ → M.Sub ι) {C} (hA : Tendsto (fun n ↦ φ.app ι (A n)) atTop (𝓝 B))
        (hC : Tendsto (fun n ↦ ψ.app ι (A n)) atTop (𝓝 C)) :=
      (add_eq_zero.1 (EMetric.inseparable_iff.1 (tendsto_nhds_unique_inseparable ((hF ι B).congr_uniformity (H (ha' ι B) hA)) hC))).elim fun h h' ↦ le_antisymm (P.strict h) (P.strict h')
    have hFφ ι [Fintype ι] A := U ι _ (fun _ ↦ A) tendsto_const_nhds tendsto_const_nhds
    refine ⟨{ app := fun ι _ ↦
          { toFun := F ι
            map_sup' := fun X Y ↦ U ι _ (fun n ↦ a ι X n ⊔ a ι Y n)
              (by simpa using edist_eq_relative_rank_sum (rel_sup_sup_le_add _) (ha' ι X) (ha' ι Y))
              (by simpa using edist_eq_relative_rank_sum (rel_sup_sup_le_add _) (hF ι X) (hF ι Y))
            map_inf' := fun X Y ↦ U ι _ (fun n ↦ a ι X n ⊓ a ι Y n)
              (by simpa using edist_eq_relative_rank_sum (rel_inf_inf_le_add _) (ha' ι X) (ha' ι Y))
              (by simpa using edist_eq_relative_rank_sum (rel_inf_inf_le_add _) (hF ι X) (hF ι Y))
            map_top' := by simpa using hFφ ι ⊤
            map_bot' := by simpa using hFφ ι ⊥ },
              app_map_eq := fun t X ↦ U _ _ (fun n ↦ (a _ X n).map t)
                  (by simpa [Hom.app_map_eq] using continuous_of_relative_rank_le (rel_image_le_of_val_control _ t) (ha' _ X))
                  (by simp [Hom.app_map_eq]
                      exact continuous_of_relative_rank_le (rel_image_le_of_val_control _ t) (hF _ X)),
              app_pullback_eq := fun t Y ↦ U _ _ (fun n ↦ (a _ Y n).pullbackTensorValuation t)
                  (by simpa [Hom.app_pullback_eq] using continuous_of_relative_rank_le (rel_matrix_comap_le _ t) (ha' _ Y))
                  (by simp [Hom.app_pullback_eq]
                      exact continuous_of_relative_rank_le (rel_matrix_comap_le _ t) (hF _ Y)) },
      ⟨hFφ, fun ι _ X Y ↦ tendsto_nhds_unique (tendsto_rel_to_limit_rel (hF ι X) (hF ι Y)) ?_⟩, ?_⟩
    · simpa [h] using ENNReal.Tendsto.const_mul (a := c) (tendsto_rel_to_limit_rel (ha' ι X) (ha' ι Y)) (.inr ENNReal.coe_ne_top)
    rintro χ' ⟨hχ, hχ'⟩
    refine Hom.ext fun ι _ X ↦ (U ι X (a ι X) (ha' ι X) ?_).symm
    have hL : LipschitzWith c (χ'.app ι) := fun A B => by simp [edist_eq_rel_add_rel, hχ', mul_add]
    simpa [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha' ι X)
theorem rel_matrix_image_sup_eq_preimage (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι M.toSubspaceSystem.admissibleEndomorphismAlgebra)
    (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) : M.rel (A.endomorphismMatrixImage t ⊔ B) B = M.rel A (B.endomorphismMatrixPreimage t) := by
  obtain ⟨Γ, h, hΓ⟩ := SubspaceSystem.exists_endomorphism_matrix_graph t
  rw [RelativeRankTheory.rel_sup_right_eq]
  exact RelativeRankTheory.rel_graph_image_eq_preimage M (Γ := ⟨Γ, h⟩) hΓ rfl rfl
theorem rel_product_eq_sum (M : RelativeRankSubspaceSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toSubspaceSystem.Sub ι) :
    M.rel (SubspaceSystem.Sub.indexedSubspaceProduct A) (SubspaceSystem.Sub.indexedSubspaceProduct B) = ∑ j, M.rel (A j) (B j) := RelativeRankTheory.rel_product_eq_sum M A B
open RelativeRankTheory in
/-- Every relative-rank system has a relative-rank-preserving homomorphism with dense range into a complete system. -/
theorem exists_rel_completion_with_dense_range (M : RelativeRankSubspaceSystem.{u} R) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem), SubspaceSystem.Hom.HasRelativeRankDenseRange (N := N.toRelativeRankSubspaceSystem) φ ∧
      ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let Q := ultraproductRelativeRankSystem U fun _ ↦ M
  let φ : M.toSubspaceSystem.Hom Q.toSubspaceSystem := .productHom fun _ ↦ .identityHom _
  have hp {ι} [Fintype ι] (A B : M.toSubspaceSystem.Sub ι) : Q.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
    (ultralimit_rel_assembled_subspaces U _ (fun _ ↦ A) fun _ ↦ B).trans (RelativeRankTheory.real_ultralimit_const U _)
  have hc : (relativeRankImageClosure φ).IsRelRankComplete := by
    refine RelativeRankTheory.rel_complete_of_cauchySeq_converges fun ι _ X hX ↦ ?_
    choose A hA using fun n : ℕ ↦ valuation_limit_comparison φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have hL : Tendsto (fun n ↦ (φ.app ι (A n), (closureInclusionHom φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε ↦
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)).mono fun n hn ↦ (hA n).trans hn
    have hb : CauchySeq fun n ↦ (closureInclusionHom φ).app ι (X n) := EMetric.cauchySeq_iff.2 (EMetric.cauchySeq_iff.1 hX :)
    have ha : CauchySeq A := by
      have ha : CauchySeq fun n ↦ φ.app ι (A n) := by
        rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
        exact ((hL.comp tendsto_fst).uniformity_trans hb).uniformity_trans (hL.comp tendsto_snd).uniformity_symm
      simpa only [cauchySeq_iff_eventually_rel_le, hp] using ha
    have hY : Tendsto (fun n ↦ φ.app ι (A n)) atTop (𝓝 (SubspaceSystem.assembleSubspaces A)) := by
      obtain ⟨b, hb, hb0⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 ha
      refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' hb0 fun n ↦ (congrArg₂ (· + ·) (ultralimit_rel_assembled_subspaces U _ (fun _ ↦ A n) A)
        (ultralimit_rel_assembled_subspaces U _ A fun _ ↦ A n)).trans_le ?_)
      rw [← ultralimit_ennreal_add]
      exact le_of_tendsto (RelativeRankTheory.tendsto_real_ultralimit_of_bounded U _) (hU ((eventually_ge_atTop n).mono fun i hi ↦ hb n i n le_rfl hi))
    exact ⟨⟨(SubspaceSystem.assembleSubspaces A).1, mem_sequential_image_closure_iff.2 ⟨A, hY⟩⟩,
      tendsto_iff_edist_tendsto_0.2 (tendsto_iff_edist_tendsto_0.1 (hY.congr_uniformity hL) :)⟩
  obtain ⟨N, ψ, hs, hr⟩ := exists_relative_rank_realization _ hc
  refine ⟨N, ψ.comp (homToImageClosure _), fun ι _ B ε hε ↦ ?_, fun ι _ A B ↦ (hr ι _ _).trans (hp A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  exact (valuation_limit_comparison _ X hε).imp fun _ ↦ (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt
theorem exists_relative_rank_completion (M : RelativeRankSubspaceSystem.{u} R) : ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  (exists_rel_completion_with_dense_range M).imp fun _ ⟨φ, _, h⟩ ↦ ⟨φ, h⟩
end RelativeRankSubspaceSystem

namespace RelativeRankTheory
open SubspaceSystem SubspaceSystem.Sub

section CompleteRelativeRankSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot_eq_card_mul :
    M.rel (⊤ : M.toSubspaceSystem.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubspaceSystem.Sub Unit) ⊥ := by
  simpa using rel_pow_eq_card_mul _ ι (⊤ : M.toSubspaceSystem.Sub Unit) ⊥

theorem rel_top_bot_ne_top : M.rel (⊤ : M.toSubspaceSystem.Sub ι) ⊥ ≠ ∞ :=
  rel_top_bot_eq_card_mul (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem relative_rank_ne_top (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (rel_le_of_le_of_ge _ le_top bot_le)

theorem iSup_relative_rank_ne_top (A B : ℕ → M.toSubspaceSystem.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ ↦ rel_le_of_le_of_ge _ le_top bot_le)

/-- Computes rank from the defining relative rank or the rank difference of a matrix presentation. -/
abbrev presentationRank (A : M.toSubspaceSystem.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem rank_eq_rel_toReal_add_rank_inf (A B : M.toSubspaceSystem.Sub ι) : presentationRank A = (M.rel A B).toReal + presentationRank (A ⊓ B) := by
  unfold presentationRank
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.rel_eq_rel_inf_right,
    ENNReal.toReal_add (relative_rank_ne_top _ _) (relative_rank_ne_top _ _)]

theorem rank_eq_rel_add_rank_of_le {A B : M.toSubspaceSystem.Sub ι} (h : B ≤ A) : presentationRank A = (M.rel A B).toReal + presentationRank B := by
  rw [rank_eq_rel_toReal_add_rank_inf A B, inf_eq_right.2 h]

theorem rank_sup_add_rank_inf (A B : M.toSubspaceSystem.Sub ι) : presentationRank (A ⊔ B) + presentationRank (A ⊓ B) = presentationRank A + presentationRank B := by
  rw [rank_eq_rel_add_rank_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_right_eq _ A B, rank_eq_rel_toReal_add_rank_inf A B]
  ring

theorem strictMono_relative_rank_to_bot : StrictMono (presentationRank : M.toSubspaceSystem.Sub ι → ℝ) := fun A B hAB ↦ by
  rw [rank_eq_rel_add_rank_of_le hAB.le]
  linarith [ENNReal.toReal_pos (fun h ↦ hAB.not_ge (M.strict h)) (relative_rank_ne_top B A)]

/-- An increasing sequence of subspaces has an upper bound whose rank is the limit of their ranks. -/
theorem exists_upper_bound_with_rank_limit (A : ℕ → M.toSubspaceSystem.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n ↦ presentationRank (A n)) atTop (𝓝 (presentationRank B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (iSup_relative_rank_ne_top A fun _ ↦ A 0)
  refine ⟨B, fun n ↦ M.strict (hB n), ?_⟩
  simp_rw [fun n ↦ eq_sub_of_add_eq' (rank_eq_rel_add_rank_of_le (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

/-- A decreasing sequence of subspaces has a lower bound whose rank is the limit of their ranks. -/
theorem exists_lower_bound_with_rank_limit (A : ℕ → M.toSubspaceSystem.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n ↦ presentationRank (A n)) atTop (𝓝 (presentationRank B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (iSup_relative_rank_ne_top (fun _ ↦ A 0) A)
  refine ⟨B, fun n ↦ M.strict (hB n), ?_⟩
  simp_rw [fun n ↦ rank_eq_rel_add_rank_of_le (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def ultralimitRelativeValuation : ContinuousValuedLattice (M.toSubspaceSystem.Sub ι) where
  val := presentationRank
  val_sup_add_val_inf := rank_sup_add_rank_inf
  strict := strictMono_relative_rank_to_bot
  up A h _ := exists_upper_bound_with_rank_limit A h
  down A h _ := exists_lower_bound_with_rank_limit A h

end CompleteRelativeRankSystem

/-- The supremum of the individual column images equals the matrix image of the product of the assigned unit subspaces. -/
theorem iSup_column_images_eq_product_map {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.localFiltrationBoxDefect (fun k ↦ t k i) (U i)).1 =
      ((Sub.indexedSubspaceProduct U).map (Matrix.of fun k p ↦ t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨w, hw, rfl⟩ := mem_subspace_vector_image.1 hx
    refine mem_subspace_map.2 ⟨fun p ↦ if p.2 = i then w else 0, mem_indexed_subspace_product.2 fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [generated_subspace_action_apply, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ ↦
      Submodule.mem_iSup_of_mem i (mem_subspace_vector_image.2 ⟨x ((), i), mem_indexed_subspace_product.1 hx i, rfl⟩) using 1
    ext k
    simp [generated_subspace_action_apply, Fintype.sum_prod_type]

section CompleteLatticeMapLaws
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : BoundedLatticeHom L L')
  (statusFlagWeight : ∀ a, val (f a) = val a)
include statusFlagWeight

end CompleteLatticeMapLaws

end RelativeRankTheory

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] (M : RankedSubspaceSystem.{u} R)
abbrev Sub (ι : Type) := M.toSubspaceSystem.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- Computes the real rank of an admissible subspace from its relative rank over bottom. -/
def subspaceRank (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_isLUB_ranked_subspaces (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := @ContinuousValuedLattice.exists_isLUB_of_bounded_order _ _ RelativeRankTheory.ultralimitRelativeValuation _ s
theorem exists_isGLB_ranked_subspaces (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := @ContinuousValuedLattice.exists_isGLB_of_bounded_order _ _ RelativeRankTheory.ultralimitRelativeValuation _ s
theorem subspace_rank_modular (A B : M.Sub ι) : subspaceRank (A ⊔ B) + subspaceRank (A ⊓ B) = subspaceRank A + subspaceRank B :=
  RelativeRankTheory.rank_sup_add_rank_inf A B
theorem strictMono_subspace_rank : StrictMono (subspaceRank : M.Sub ι → ℝ) := RelativeRankTheory.strictMono_relative_rank_to_bot
/-- A bounded increasing subspace sequence has an upper bound realizing the limit of its ranks. -/
theorem rank_limit_of_monotone_subspaces (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n ↦ subspaceRank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n ↦ subspaceRank (a n)) atTop (𝓝 (subspaceRank b)) :=
  RelativeRankTheory.exists_upper_bound_with_rank_limit a h
/-- A decreasing subspace sequence has a lower bound realizing the limit of its ranks. -/
theorem rank_limit_of_antitone_subspaces (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n ↦ subspaceRank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n ↦ subspaceRank (a n)) atTop (𝓝 (subspaceRank b)) :=
  RelativeRankTheory.exists_lower_bound_with_rank_limit a h
theorem subspace_rank_bot : subspaceRank (⊥ : M.Sub ι) = 0 := by simp [subspaceRank, M.rel_eq_zero_of_le le_rfl]
instance instNormalizedCompleteValuedLatticeSub : NormalizedCompleteValuedLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toSubspaceSystem.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toSubspaceSystem.Sub ι))
  sSup s := (exists_isLUB_ranked_subspaces s).choose
  sInf s := (exists_isGLB_ranked_subspaces s).choose
  isLUB_sSup s := (exists_isLUB_ranked_subspaces s).choose_spec
  isGLB_sInf s := (exists_isGLB_ranked_subspaces s).choose_spec
  val := subspaceRank
  val_sup_add_val_inf := subspace_rank_modular
  strict := strictMono_subspace_rank
  up := rank_limit_of_monotone_subspaces
  down := rank_limit_of_antitone_subspaces
  val_bot := subspace_rank_bot
theorem lattice_val_eq_subspace_rank (A : M.Sub ι) : val A = subspaceRank A := rfl
def totalValuation (M : RankedSubspaceSystem.{u} R) : ℝ := subspaceRank (⊤ : M.Sub Unit)
theorem rank_top_eq_card_mul_system_rank : subspaceRank (⊤ : M.Sub ι) = Fintype.card ι * M.totalValuation := by
  rw [subspaceRank, RelativeRankTheory.rel_top_bot_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl
/-- Matrix rank-nullity expresses the rank of an admissible subspace as the sum of its image rank and the rank of its intersection with the kernel. -/
theorem rank_eq_matrix_image_add_kernel (t : Matrix κ ι R) (A : M.Sub ι) :
    subspaceRank A = subspaceRank (A.map t) + subspaceRank (A ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) :=
  (RelativeRankTheory.rank_eq_rel_toReal_add_rank_inf A (SubspaceSystem.Sub.pullbackTensorValuation t ⊥)).trans
    (congrArg (· + _) (congrArg ENNReal.toReal (RelativeRankTheory.rel_matrix_map_eq_comap _ t A ⊥).symm))
abbrev F (M : RankedSubspaceSystem.{u} R) := ValuedFiltration (M.Sub Unit)
theorem relative_rank_ne_top (A B : M.Sub ι) : M.rel A B ≠ ∞ := RelativeRankTheory.relative_rank_ne_top A B
theorem rel_toReal_eq_lattice_rel (A B : M.Sub ι) : (M.rel A B).toReal = ContinuousValuedLattice.rel A B :=
  eq_sub_of_add_eq (RelativeRankTheory.rank_eq_rel_toReal_add_rank_inf A B).symm
theorem rel_eq_ofReal_lattice_rel (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (ContinuousValuedLattice.rel A B) := by
  rw [← rel_toReal_eq_lattice_rel, ENNReal.ofReal_toReal (relative_rank_ne_top A B)]
theorem total_valuation_eq_total_mass : Shukta.totalValuation (M.Sub Unit) = M.totalValuation := rfl
theorem subspace_lattice_rank_eq_card_mul : Shukta.totalValuation (M.Sub ι) = Fintype.card ι * M.totalValuation := rank_top_eq_card_mul_system_rank
theorem subspace_rank_product_eq_sum {J : Type} [Fintype J] (A : J → M.Sub ι) :
    subspaceRank (SubspaceSystem.Sub.indexedSubspaceProduct A : M.Sub (ι × J)) = ∑ j, subspaceRank (A j) := by
  rw [subspaceRank, ← SubspaceSystem.Sub.indexed_subspace_product_bot, RelativeRankTheory.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ ↦ relative_rank_ne_top _ _]
  rfl
theorem subspace_rank_pow_eq_card_mul (U : M.Sub Unit) : subspaceRank (U.pow ι : M.Sub ι) = Fintype.card ι * subspaceRank U := by
  rw [subspaceRank, ← SubspaceSystem.Sub.subspace_coordinate_power_bot, RelativeRankTheory.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl
theorem subspace_rank_matrix_map_le (t : Matrix κ ι R) (A : M.Sub ι) : subspaceRank (A.map t : M.Sub κ) ≤ subspaceRank A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (rank_eq_matrix_image_add_kernel t A).symm
theorem rank_eq_endomorphism_image_add_kernel (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A : M.Sub ι) :
    subspaceRank A = subspaceRank (A.endomorphismImage f : M.Sub ι) + subspaceRank (A ⊓ SubspaceSystem.Sub.endomorphismPreimage f ⊥) :=
  open Matrix SubspaceSystem in by
    classical
    refine (RelativeRankTheory.rank_eq_rel_toReal_add_rank_inf A (Sub.endomorphismPreimage f ⊥)).trans
      (congrArg (· + _) (congrArg ENNReal.toReal ?_))
    symm
    obtain ⟨Γ, h, hΓ⟩ := exists_endomorphism_matrix_graph (diagonal fun _ : ι ↦ f)
    refine RelativeRankTheory.rel_graph_image_eq_preimage _ (Γ := ⟨Γ, h⟩) (g := LinearMap.compLeft f.1 ι) (fun x ↦ ?_) rfl rfl
    exact (hΓ x).trans (by
      rw [show endomorphismMatrixAction (diagonal fun _ : ι ↦ f) = LinearMap.compLeft f.1 ι from
        LinearMap.ext fun x ↦ funext fun k ↦ by simp [endomorphism_matrix_action_apply, diagonal_apply, apply_ite, ite_apply]])

theorem lattice_dist_matrix_map_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ContinuousValuedLattice.valuationDistance (A.map t : M.Sub κ) (B.map t) ≤ ContinuousValuedLattice.valuationDistance A B :=
  by
    simp [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, ← rel_toReal_eq_lattice_rel]
    gcongr <;> simp [relative_rank_ne_top, M.rel_image_le_of_val_control]
theorem lattice_dist_matrix_comap_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    ContinuousValuedLattice.valuationDistance (A.pullbackTensorValuation t : M.Sub ι) (B.pullbackTensorValuation t) ≤ ContinuousValuedLattice.valuationDistance A B :=
  by
    simp [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, ← rel_toReal_eq_lattice_rel]
    gcongr <;> simp [relative_rank_ne_top, M.rel_matrix_comap_le]
theorem matrix_map_iSup {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) :=
  (SubspaceSystem.Sub.galoisConnection_subspace_map_pullback t).l_iSup
theorem matrix_comap_iInf {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).pullbackTensorValuation t : M.Sub ι) = ⨅ j, ((A j).pullbackTensorValuation t : M.Sub ι) :=
  (SubspaceSystem.Sub.galoisConnection_subspace_map_pullback t).u_iInf
theorem coe_subspace_iSup_of_finite {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  cases nonempty_fintype J
  rw [← Finset.sup_univ_eq_iSup A, SubspaceSystem.Sub.coe_subspace_finset_sup, Finset.sup_univ_eq_iSup]
theorem iSup_column_images_eq_product_map (t : Matrix κ ι R) (U : ι → M.Sub Unit) :
    (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k ↦ t k i) (U i) : M.Sub κ) =
    (SubspaceSystem.Sub.indexedSubspaceProduct U).map (Matrix.of fun k p ↦ t k p.2) :=
  Subtype.ext (by rw [coe_subspace_iSup_of_finite]
                  exact RelativeRankTheory.iSup_column_images_eq_product_map t U)
theorem rank_pow_sub_le_card_mul (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp [lattice_val_eq_subspace_rank, subspace_rank_pow_eq_card_mul, mul_sub]
open SubspaceSystem in
/-- Replicates each step of a unit-coordinate filtration over the specified finite coordinate type. -/
def replicateFiltration (ι : Type) [Fintype ι] (x : M.F) : ValuedFiltration (M.Sub ι) :=
  ValuedFiltration.mapValuationControlled ⟨Sub.pow ι, fun _ _ ↦ Sub.subspace_coordinate_power_mono⟩ (Fintype.card ι) rank_pow_sub_le_card_mul Sub.subspace_coordinate_power_top
    Sub.subspace_coordinate_power_bot x
@[simp] theorem replicate_filtration_step (x : M.F) (a : ℝ) : (replicateFiltration ι x).step a = (x.step a).pow ι := rfl

/-- States that a subspace system homomorphism preserves the rank of every admissible subspace. -/
def IsRankPreservingHom {M N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), subspaceRank (M := N) (φ.app ι A) = subspaceRank A
namespace IsRankPreservingHom
variable {M N P : RankedSubspaceSystem.{u} R} {φ : M.toSubspaceSystem.Hom N.toSubspaceSystem} (h : IsRankPreservingHom φ)
theorem identityHom (M : RankedSubspaceSystem.{u} R) : IsRankPreservingHom (SubspaceSystem.Hom.identityHom M.toSubspaceSystem) := by simp [IsRankPreservingHom]
include h
theorem comp {ψ : N.toSubspaceSystem.Hom P.toSubspaceSystem} (h' : IsRankPreservingHom ψ) : IsRankPreservingHom (ψ.comp φ) :=
  by simp_all [IsRankPreservingHom]

theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  simp only [rel_eq_ofReal_lattice_rel, ContinuousValuedLattice.rel, ← SubspaceSystem.Hom.subspace_hom_app_inf, lattice_val_eq_subspace_rank, h ι]
open ContinuousValuedLattice in
theorem valuationDistance (A B : M.Sub ι) : valuationDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valuationDistance A B := by
  simp only [valuation_distance_eq_rel_add_rel, ← rel_toReal_eq_lattice_rel, h.rel]
theorem app_le_app_iff_of_order_reflecting {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e ↦ M.strict ((h.rel A B).symm.trans (N.rel_eq_zero_of_le e)), φ.mono⟩
theorem injective_app_of_rank_preserving : Function.Injective (φ.app ι) :=
  (OrderEmbedding.ofMapLEIff _ fun _ _ ↦ h.app_le_app_iff_of_order_reflecting).injective
theorem totalValuation : N.totalValuation = M.totalValuation := by simpa [RankedSubspaceSystem.totalValuation] using h Unit ⊤
theorem rank_preserving_hom_app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  by
    have statusFlagWeight : ∀ a, val (φ.app ι a : N.Sub ι) = val a := h ι
    refine (ContinuousValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono (φ.app ι)).le_map_iSup ?_).symm
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_sup_val_approx (fun i : PLift J ↦ A i.down) hε
    rw [iSup_plift_down] at hs
    have := ContinuousValuedLattice.val_le_val_of_le ((map_finset_sup (φ.app ι) s fun i : PLift J ↦ A i.down).trans_le
      (Finset.sup_le fun j _ ↦ le_iSup (fun j ↦ (φ.app ι) (A j)) j.down))
    grind
theorem rank_preserving_hom_app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  by
    have statusFlagWeight : ∀ a, val (φ.app ι a : N.Sub ι) = val a := h ι
    refine ContinuousValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono (φ.app ι)).map_iInf_le ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_inf_val_approx (fun i : PLift J ↦ A i.down) hε
    rw [iInf_plift_down] at hs
    have := ContinuousValuedLattice.val_le_val_of_le ((Finset.le_inf fun j _ ↦ iInf_le (fun j ↦ (φ.app ι) (A j)) j.down).trans_eq
      (map_finset_inf (φ.app ι) s fun i : PLift J ↦ A i.down).symm)
    grind
end IsRankPreservingHom
theorem rank_preserving_of_rel_preserving {M N : RankedSubspaceSystem.{u} R} {φ : M.toSubspaceSystem.Hom N.toSubspaceSystem}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : IsRankPreservingHom φ :=
  fun ι _ A ↦ by simpa [subspaceRank] using congrArg ENNReal.toReal (h ι A ⊥)
/-- Applies a rank-preserving homomorphism to each step of a filtration. -/
def mapFiltration {M N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (h : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) (x : M.F) : N.F :=
  ValuedFiltration.mapValuationPreserving (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h
    (φ.app Unit).map_top' x
variable {N P : RankedSubspaceSystem.{u} R}
open MetricCone
section FiltrationTransport
variable (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (h : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A)
@[simp] theorem map_filtration_step (x : M.F) (a : ℝ) : (mapFiltration φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry_map_filtration : Isometry (mapFiltration φ h) :=
  ValuedFiltration.isometry_map_of_preserves_inf _ h φ.subspace_hom_app_top φ.subspace_hom_app_inf
theorem map_filtration_convolution (x y : M.F) : mapFiltration φ h (x ⊞₂ y) = mapFiltration φ h x ⊞₂ mapFiltration φ h y :=
  ValuedFiltration.map_box_of_preserves_inf _ h _ φ.subspace_hom_app_inf x y
theorem map_filtration_smul (t : ℝ≥0) (x : M.F) : mapFiltration φ h (t • x) = t • mapFiltration φ h x :=
  ValuedFiltration.map_valuation_preserving_smul _ h _ t x
theorem map_filtration_zero : mapFiltration φ h 0 = 0 :=
  ValuedFiltration.map_valuation_preserving_zero _ h _
theorem map_filtration_pairing (x y : M.F) : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y :=
  ValuedFiltration.pairing_map_of_preserves_inf _ h _ φ.subspace_hom_app_inf x y
theorem map_filtration_slope_measure (x : M.F) : (mapFiltration φ h x).slopeMeasure = x.slopeMeasure :=
  ValuedFiltration.slope_measure_map_valuation_preserving _ h _ x
theorem map_filtration_truncate (A : ℝ≥0) (x : M.F) : mapFiltration φ h (x.truncateRange A) = (mapFiltration φ h x).truncateRange A :=
  ValuedFiltration.map_valuation_preserving_truncate _ h _ A x
theorem opposite_map_filtration {x x' : M.F} (e : ValuedFiltration.IsOppositeFiltration x x') : ValuedFiltration.IsOppositeFiltration (mapFiltration φ h x) (mapFiltration φ h x') :=
  e.mapValuationPreserving _ h _ <| (isometry_map_filtration φ h).dist_eq x x'
end FiltrationTransport

structure SubspaceSystemAction (G : Type) [Group G] (M : RankedSubspaceSystem.{u} R) extends SubspaceSystem.SubspaceSystemAction G M.toSubspaceSystem where
  subspaceRank : ∀ g ι [Fintype ι] (S : M.Sub ι), subspaceRank (M := M) ((hom g).app ι S) = subspaceRank S
namespace SubspaceSystemAction
variable {G : Type} [Group G] (a : SubspaceSystemAction G M)
theorem group_hom_is_rank_preserving (g : G) : IsRankPreservingHom (a.hom g) := a.subspaceRank g
/-- Acts on a filtration by applying the given subspace maps to its steps. -/
def actOnFiltration2 (g : G) (x : M.F) : M.F := mapFiltration (a.hom g) (a.subspaceRank g Unit) x
@[simp] theorem filtration_action_step2 (g : G) (x : M.F) (c : ℝ) :
    (a.actOnFiltration2 g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem filtration_action_one2 (x : M.F) : a.actOnFiltration2 1 x = x :=
  ValuedFiltration.ext <| funext fun _ ↦ a.one Unit _
theorem filtration_action_mul2 (g h : G) (x : M.F) : a.actOnFiltration2 (g * h) x = a.actOnFiltration2 g (a.actOnFiltration2 h x) :=
  ValuedFiltration.ext <| funext fun _ ↦ a.mul g h Unit _
@[reducible] def quotientAction : MulAction G M.F where
  smul := a.actOnFiltration2
  one_smul := a.filtration_action_one2
  mul_smul := a.filtration_action_mul2
theorem filtration_action_convolution (g : G) (x y : M.F) : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y :=
  map_filtration_convolution _ _ x y
def pullbackTensorValuation {H : Type} [Group H] (f : H →* G) : SubspaceSystemAction H M := ⟨a.toSubspaceSystemAction.pullbackTensorValuation f, fun h ↦ a.subspaceRank (f h)⟩
@[simp] theorem restrict_action_on_filtration {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.pullbackTensorValuation f).actOnFiltration2 h x = a.actOnFiltration2 (f h) x := rfl
end SubspaceSystemAction
end RankedSubspaceSystem

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem SubspaceSystem.Sub

theorem rel_same_eq_zero (A : M.toSubspaceSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_sup_right_eq (A B : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B :=
  RelativeRankTheory.rel_sup_right_eq M A B

theorem rel_sup_left_eq (A B : M.toSubspaceSystem.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, rel_sup_right_eq]

theorem rel_eq_of_inf_eq {A B B' : M.toSubspaceSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' :=
  RelativeRankTheory.rel_eq_of_inf_eq M h

theorem rel_le_rel_of_left_le {A A' : M.toSubspaceSystem.Sub ι} (h : A ≤ A') (B : M.toSubspaceSystem.Sub ι) :
    M.rel A B ≤ M.rel A' B :=
  RelativeRankTheory.rel_le_rel_of_left_le M h B

theorem rel_le_rel_of_right_ge (A : M.toSubspaceSystem.Sub ι) {B B' : M.toSubspaceSystem.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B :=
  RelativeRankTheory.rel_le_rel_of_right_ge M A h

theorem rel_matrix_map_eq_comap (t : Matrix κ ι R) (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.pullbackTensorValuation t) :=
  RelativeRankTheory.rel_matrix_map_eq_comap M t A B

theorem rel_map_map_eq_rel_sup_kernel (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ pullbackTensorValuation t ⊥) := by
  rw [rel_matrix_map_eq_comap, pullback_map_eq_sup_ker]

theorem rel_map_map_eq_rel_sup_inf_kernel (t : Matrix κ ι R) {A B : M.toSubspaceSystem.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ pullbackTensorValuation t ⊥) := by
  rw [rel_map_map_eq_rel_sup_kernel]
  apply rel_eq_of_inf_eq
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

/-- Relative rank of nested subspaces splits into their image relative rank and the contribution of the kernel intersection. -/
theorem rel_eq_rel_map_add_kernel (t : Matrix κ ι R) {A B : M.toSubspaceSystem.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ pullbackTensorValuation t ⊥) B := by
  rw [rel_map_map_eq_rel_sup_inf_kernel M t h, M.rel_add le_sup_left (sup_le h inf_le_left), rel_sup_left_eq]

theorem rel_matrix_map_of_inf_kernel_bot (t : Matrix κ ι R) {A B : M.toSubspaceSystem.Sub ι}
    (h : (A ⊔ B) ⊓ pullbackTensorValuation t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [rel_map_map_eq_rel_sup_kernel]
  apply rel_eq_of_inf_eq
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem rel_matrix_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toSubspaceSystem.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [rel_map_map_eq_rel_sup_kernel, matrix_comap_bot_of_left_inverse h, sup_bot_eq]

theorem rel_direct_sum_direct_sum (A B : M.toSubspaceSystem.Sub ι) (A' B' : M.toSubspaceSystem.Sub κ) :
    M.rel (A.degree_direct_sum_of_generated A') (B.degree_direct_sum_of_generated B') = M.rel A B + M.rel A' B' := by
  have h : A.degree_direct_sum_of_generated A' ⊓ B.pullbackTensorValuation (reindexMatrix R Sum.inl) = (A ⊓ B).degree_direct_sum_of_generated A' := by
    rw [subspace_direct_sum_eq_inf_pullbacks, subspace_direct_sum_eq_inf_pullbacks, inf_right_comm, ← subspace_pullback_inf]
  rw [subspace_direct_sum_eq_inf_pullbacks B, ← M.rel_eq_rel_inf_right (A.degree_direct_sum_of_generated A'), ← inf_assoc,
    M.rel_add inf_le_left inf_le_left, M.rel_eq_rel_inf_right, M.rel_eq_rel_inf_right, h, ← rel_matrix_map_eq_comap,
    ← rel_matrix_map_eq_comap]
  congr 2 <;> ext y <;> rw [mem_map_reindex_matrix]
  · exact ⟨fun ⟨x, hx, e⟩ ↦ e ▸ hx.1, fun hy ↦ ⟨Sum.elim y 0, ⟨hy, A'.1.zero_mem⟩, rfl⟩⟩
  · exact ⟨fun ⟨x, hx, e⟩ ↦ e ▸ hx.2, fun hy ↦ ⟨Sum.elim 0 y, ⟨(A ⊓ B).1.zero_mem, hy⟩, rfl⟩⟩
end RelativeRankSubspaceSystem

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_rank_direct_sum (A : M.Sub ι) (B : M.Sub κ) : subspaceRank (A.degree_direct_sum_of_generated B : M.Sub (ι ⊕ κ)) = subspaceRank A + subspaceRank B := by
  simp [subspaceRank, ← SubspaceSystem.Sub.generated_direct_sum_bot_bot, RelativeRankSubspaceSystem.rel_direct_sum_direct_sum, ENNReal.toReal_add, relative_rank_ne_top]

theorem subspace_rank_nonneg (A : M.Sub ι) : 0 ≤ subspaceRank A := ENNReal.toReal_nonneg

theorem subspace_rank_mono {A B : M.Sub ι} (h : A ≤ B) : subspaceRank A ≤ subspaceRank B := strictMono_subspace_rank.monotone h

theorem eq_of_le_of_rank_ge {A B : M.Sub ι} (h : A ≤ B) (h' : subspaceRank B ≤ subspaceRank A) : A = B :=
  h.eq_of_not_lt fun hl ↦ (strictMono_subspace_rank hl).not_ge h'

theorem rel_toReal_eq_rank_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = subspaceRank A - subspaceRank B :=
  eq_sub_of_add_eq (RelativeRankTheory.rank_eq_rel_add_rank_of_le h).symm

theorem valuation_distance_eq_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : ContinuousValuedLattice.valuationDistance A B = subspaceRank A - subspaceRank B := by
  simp [ContinuousValuedLattice.valuationDistance, h, lattice_val_eq_subspace_rank]

open SubspaceSystem in
/-- The sum of lattice distances between matrix images and between kernel intersections is bounded by the original distance. -/
theorem lattice_dist_map_add_kernel_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ContinuousValuedLattice.valuationDistance (A.map t : M.Sub κ) (B.map t) +
      ContinuousValuedLattice.valuationDistance (A ⊓ Sub.pullbackTensorValuation t ⊥) (B ⊓ Sub.pullbackTensorValuation t ⊥) ≤ ContinuousValuedLattice.valuationDistance A B := by
  simp [ContinuousValuedLattice.valuationDistance, lattice_val_eq_subspace_rank, ← Sub.subspace_map_sup, inf_inf_inf_comm]
  linarith [rank_eq_matrix_image_add_kernel t (A ⊔ B), rank_eq_matrix_image_add_kernel t (A ⊓ B), subspace_rank_mono (Sub.matrix_map_inf_le t A B),
    subspace_rank_mono (M := M) (sup_le (inf_le_inf_right (Sub.pullbackTensorValuation t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end RankedSubspaceSystem

end Shukta
end
open Filter Topology
noncomputable section
namespace Shukta.EndomorphismRankCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem

section Elements
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι : Type} [Fintype ι]

theorem endomorphism_image_top_eq_pow f :
    (⊤ : M.Sub ι).endomorphismImage f = ((⊤ : M.Sub Unit).endomorphismImage f).pow ι := by
  simpa using endomorphism_image_pow (ι := ι) f ⊤

theorem endomorphism_graph_map_inl_top f : (chosenEndomorphismGraph f).map (reindexMatrix R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (subspace_le_iff_mem_imp.2 fun y _ ↦
    mem_map_reindex_matrix.2 ⟨Sum.elim y fun _ ↦ f.1 (y ()), mem_linear_graph_iff.2 rfl, rfl⟩)

end Elements

section RankEstimates
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι : Type} [Fintype ι]

open Sum in
theorem rank_graph_subspace_map_inl {f} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ chosenEndomorphismGraph f) :
    subspaceRank (G.map (reindexMatrix R inl) : M.Sub Unit) = subspaceRank G := by
  have hk : G ⊓ pullbackTensorValuation (reindexMatrix R inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (subspace_le_iff_mem_imp.2 fun x hx ↦ mem_subspace_bot_iff.2 ?_)
    rw [mem_subspace_inf_iff, mem_pullback_reindex_matrix, mem_subspace_bot_iff] at hx
    have h0 := congrFun hx.2 ()
    have h1 := mem_linear_graph_iff.1 (subspace_le_iff_mem_imp.1 h _ hx.1)
    aesop
  rw [rank_eq_matrix_image_add_kernel (reindexMatrix R inl) G, hk, subspace_rank_bot, add_zero]

theorem endomorphism_graph_rank_eq_unit_rank (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : subspaceRank (M := M) (chosenEndomorphismGraph f) = M.totalValuation := by
  rw [← rank_graph_subspace_map_inl (le_refl (chosenEndomorphismGraph f)), endomorphism_graph_map_inl_top]
  rfl

theorem graph_dist_eq_rank_image_sub (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : ContinuousValuedLattice.valuationDistance (L := M.Sub (Unit ⊕ Unit)) (chosenEndomorphismGraph f) (chosenEndomorphismGraph g) =
    2 * subspaceRank ((⊤ : M.Sub Unit).endomorphismImage (f - g) : M.Sub Unit) := by
  have e : (chosenEndomorphismGraph f ⊓ chosenEndomorphismGraph g).map (reindexMatrix R Sum.inl) =
      (⊥ : M.Sub Unit).endomorphismPreimage (f - g) := by
    refine ext fun y ↦ ?_
    rw [mem_map_reindex_matrix, mem_endomorphism_preimage_iff, mem_subspace_bot_iff]
    simp [mem_linear_graph_iff]
    constructor
    · aesop
    · exact fun hy ↦ ⟨Sum.elim y fun _ ↦ f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
  have hA := e ▸ rank_graph_subspace_map_inl (G := chosenEndomorphismGraph f ⊓ chosenEndomorphismGraph g) inf_le_left
  have hk := rank_eq_endomorphism_image_add_kernel (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : subspaceRank (⊤ : M.Sub Unit) = M.totalValuation := rfl
  rw [ContinuousValuedLattice.valuationDistance, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]
  linarith [subspace_rank_modular (chosenEndomorphismGraph f) (chosenEndomorphismGraph g), endomorphism_graph_rank_eq_unit_rank f, endomorphism_graph_rank_eq_unit_rank g]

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

theorem replicate_filtration_slope_measure (x : M.F) : (replicateFiltration ι x).slopeMeasure = (Fintype.card ι : ℝ≥0) • x.slopeMeasure := by
  refine ValuedFiltration.slope_measure_eq_of_real_Ici _ fun a ↦ ?_
  rw [replicate_filtration_step, lattice_val_eq_subspace_rank, subspace_rank_pow_eq_card_mul,
    ← lattice_val_eq_subspace_rank, ← ValuedFiltration.slope_measure_real_Ici]
  simp

open ValuedFiltration in
theorem opposite_replicate_filtration {x x' : M.F} (h : IsOppositeFiltration x x') : IsOppositeFiltration (replicateFiltration ι x) (replicateFiltration ι x') := by
  unfold IsOppositeFiltration at *
  have e : replicateFiltration ι (0 : M.F) = 0 := by
    refine eq_of_step_eq_on_dense dense_univ fun a _ ↦ ?_
    rw [replicate_filtration_step, zero_filtration_step, zero_filtration_step]
    aesop
  rw [← h] at e
  rw [← e]
  refine box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) ?_
  · simp only [replicate_filtration_step, ← subspace_coordinate_power_inf]
    exact subspace_coordinate_power_mono (step_inf_le_box_step_add x x' a b)
  · have H (y : M.F) : (replicateFiltration ι y).slopeMoment = Fintype.card ι * y.slopeMoment := by
      simp [slopeMoment, replicate_filtration_slope_measure, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    simp only [H, slope_moment_box_add, mul_add, le_refl]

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
open SubspaceSystem Sub in
/-- At an atom-free cutoff of opposite filtrations, an admissible idempotent and its complement have images equal to the two cutoff subspaces. -/
theorem exists_idempotent_of_opposite_steps {x x' : M.F} (h : ValuedFiltration.IsOppositeFiltration x x') a (ha : x.slopeMeasure {a} = 0) :
    ∃ e : M.toSubspaceSystem.admissibleEndomorphismAlgebra, e * e = e ∧ endomorphismImage e ⊤ = x.step a ∧
      endomorphismImage (1 - e) ⊤ = x'.step (-a) :=
  exists_idempotent_of_isCompl (h.isCompl_steps_of_atomless_level ha)
theorem is_split_along_iff_pairing_sum_zero {x x' : M.F} (h : ValuedFiltration.IsOppositeFiltration x x') (_hm : x.slopeMoment = 0) S :
    ValuedFiltration.IsSplitElement x x' S ↔
    ∀ a, x.slopeMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.is_split_element_iff_step_decomposition S
/-- Measures an endomorphism by the rank of its image on the full unit-coordinate space. -/
def endomorphismRank f := subspaceRank (SubspaceSystem.Sub.endomorphismImage f (⊤ : M.Sub Unit))
theorem endomorphism_rank_nonneg (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : 0 ≤ endomorphismRank f := ENNReal.toReal_nonneg
theorem endomorphism_rank_eq_zero_iff {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} : endomorphismRank f = 0 ↔ f = 0 := by
  open SubspaceSystem Sub in
    rw [endomorphismRank, ← subspace_rank_bot (M := M) (ι := Unit)]
    refine ⟨fun h ↦ Subtype.ext (LinearMap.ext fun w ↦ ?_), fun h ↦ by rw [h, endomorphism_image_zero]⟩
    have e := eq_of_le_of_rank_ge bot_le h.le
    exact congrFun (mem_subspace_bot_iff.1 (subspace_le_iff_mem_imp.1 e.ge _
      (mem_endomorphism_image_iff.2 ⟨fun _ : Unit ↦ w, mem_subspace_top _, rfl⟩))) ()
theorem endomorphism_rank_add_le (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismRank (f + g) ≤ endomorphismRank f + endomorphismRank g :=
  (strictMono_subspace_rank.monotone (SubspaceSystem.Sub.endomorphism_image_add_le_sup f g ⊤)).trans
    ((le_add_of_nonneg_right (subspace_rank_nonneg _)).trans_eq (subspace_rank_modular _ _))
theorem endomorphism_rank_neg (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismRank (-f) = endomorphismRank f :=
  open SubspaceSystem Sub in by
    unfold endomorphismRank
    congr 1
    ext y
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, mem_subspace_top _, by ext; simp⟩
theorem endomorphism_rank_mul_le_factors (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismRank (f * g) ≤ endomorphismRank f ∧ endomorphismRank (f * g) ≤ endomorphismRank g := by
  rw [endomorphismRank, endomorphismRank, endomorphismRank, SubspaceSystem.Sub.endomorphism_image_mul]
  exact ⟨strictMono_subspace_rank.monotone ((SubspaceSystem.Sub.endomorphism_image_preimage_gc f).monotone_l le_top),
    (le_add_of_nonneg_right (subspace_rank_nonneg _)).trans_eq (rank_eq_endomorphism_image_add_kernel f _).symm⟩
theorem endomorphism_rank_add_of_orthogonal {e e' : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (he : e * e = e) (hBasisEmbeddingOrPos : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : endomorphismRank (e + e') = endomorphismRank e + endomorphismRank e' :=
  open SubspaceSystem Sub in
    let I := fun f ↦ endomorphismImage f (⊤ : M.Sub Unit)
    have mono {f g} (l : f * g = g) : I g ≤ I f := by
      simpa only [I, ← endomorphism_image_mul, l] using
        (endomorphism_image_preimage_gc f).monotone_l (le_top : I g ≤ ⊤)
    have hs : I (e + e') = I e ⊔ I e' :=
      le_antisymm (endomorphism_image_add_le_sup _ _ _)
        (sup_le (mono (by rw [add_mul, he, h', add_zero])) (mono (by rw [add_mul, h, hBasisEmbeddingOrPos, zero_add])))
    have hi : I e ⊓ I e' = ⊥ := by
      refine eq_bot_iff.2 fun x hx ↦ mem_subspace_bot_iff.2 (funext fun i ↦ ?_)
      obtain ⟨y, -, hy⟩ := mem_endomorphism_image_iff.1 hx.1
      obtain ⟨z, -, hz⟩ := mem_endomorphism_image_iff.1 hx.2
      calc
        x i = e.1 (x i) := by rw [← hy]; exact (LinearMap.congr_fun (congrArg Subtype.val he) (y i)).symm
        _ = 0 := by rw [← hz]; exact LinearMap.congr_fun (congrArg Subtype.val h) (z i)
    show subspaceRank (I (e + e')) = subspaceRank (I e) + subspaceRank (I e') by
      rw [hs, ← subspace_rank_modular, hi, subspace_rank_bot, add_zero]
/-- Every sequence of admissible endomorphisms that is Cauchy in the image-rank metric converges to an admissible endomorphism. -/
theorem exists_endomorphism_rank_limit (f : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, subspaceRank (SubspaceSystem.Sub.endomorphismImage (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubspaceSystem.admissibleEndomorphismAlgebra,
      Tendsto (fun n ↦ subspaceRank (SubspaceSystem.Sub.endomorphismImage (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  open EndomorphismRankCalculus SubspaceSystem Sub Sum in by
    obtain ⟨Γ, hΓ⟩ := ContinuousValuedLattice.exists_limit_of_valuation_cauchy (fun n ↦ (chosenEndomorphismGraph (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm n hn ↦ by simp [graph_dist_eq_rank_image_sub]
                                   linarith [hN m hm n hn]⟩
    have hm : subspaceRank (⊤ : M.Sub Unit) = M.totalValuation := rfl
    have hd' : ∀ n, M.totalValuation - subspaceRank (Γ.map (reindexMatrix R Sum.inl) : M.Sub Unit) ≤
        ContinuousValuedLattice.valuationDistance (L := M.Sub (Unit ⊕ Unit)) (chosenEndomorphismGraph (f n)) Γ := fun n ↦ by
      have h1 := lattice_dist_matrix_map_le (reindexMatrix R Sum.inl) (chosenEndomorphismGraph (f n)) Γ
      rw [endomorphism_graph_map_inl_top, valuation_distance_eq_sub_of_le le_top] at h1
      linarith
    have h₁ : subspaceRank (Γ.map (reindexMatrix R inl) : M.Sub Unit) = M.totalValuation :=
      (le_antisymm (subspace_rank_mono le_top) (by linarith [ge_of_tendsto' hΓ hd']))
    have h₂ : subspaceRank Γ = M.totalValuation := by
      linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ (fun n ↦ by simpa [lattice_val_eq_subspace_rank, endomorphism_graph_rank_eq_unit_rank] using ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance (chosenEndomorphismGraph (f n)) Γ))]
    have hKernelCondition : Γ ⊓ pullbackTensorValuation (reindexMatrix R inl) (⊥ : M.Sub Unit) = ⊥ :=
      (eq_of_le_of_rank_ge bot_le (by rw [subspace_rank_bot]
                                      linarith [rank_eq_matrix_image_add_kernel (reindexMatrix R inl) Γ])).symm
    have total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w := by
      intro w
      obtain ⟨x, hx, hxw⟩ := mem_map_reindex_matrix.1 (subspace_le_iff_mem_imp.1
          (eq_of_le_of_rank_ge le_top h₁.ge).ge _ (mem_subspace_top fun _ : Unit ↦ w))
      exact ⟨x, hx, congrFun hxw ()⟩
    have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) := by
      intro x hx y hy e
      have hz := subspace_le_iff_mem_imp.1 hKernelCondition.le (x - y)
        ⟨Γ.1.sub_mem hx hy, mem_pullback_reindex_matrix.2 (mem_subspace_bot_iff.2 (funext fun _ ↦ sub_eq_zero.2 e))⟩
      exact sub_eq_zero.1 (congrFun (mem_subspace_bot_iff.1 hz) (.inr ()))
    choose c hc hSelectedWitnessEq using total
    let g : M.W →ₗ[R] M.W :=
      { toFun := fun w ↦ c w (.inr ())
        map_add' := fun a b ↦ by
          simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp_all)
        map_smul' := fun r a ↦ by
          simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp_all) }
    have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x ↦
      ⟨fun hx ↦ uniq x hx _ (hc _) (hSelectedWitnessEq _).symm, fun hx ↦ by
        convert hc (x (.inl ()))
        aesop⟩
    let f' : M.toSubspaceSystem.admissibleEndomorphismAlgebra := ⟨g, Γ.1, Γ.2, key⟩
    have hChosenGraphEq : chosenEndomorphismGraph f' = Γ := ext fun x ↦ by rw [mem_linear_graph_iff, key]
    exact ⟨f', by simpa [← hChosenGraphEq, graph_dist_eq_rank_image_sub] using hΓ.div_const 2⟩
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
  refine ⟨φ, fun ι _ A ↦ ?_, hφ⟩
  have hk : A ⊓ SubspaceSystem.Sub.endomorphismPreimage f.1 ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ SubspaceSystem.Sub.mem_subspace_bot_iff.2 (funext fun i ↦ hl.injective ?_)
    simpa using congrFun hx.2 i
  rw [hφ, rank_eq_endomorphism_image_add_kernel f.1 A, hk, subspace_rank_bot, add_zero]
open ValuedFiltration in
theorem replicated_compatibility_of_generated {x x' : M.F} (h : IsOppositeFiltration x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, IsSplitElement x x' U)
    {S : M.Sub ι} (hS : SubspaceSystem.IsGeneratedSubspace 𝒰 ι S) : IsSplitElement (replicateFiltration ι x) (replicateFiltration ι x') S :=
  open EndomorphismRankCalculus SubspaceSystem Sub in by
    rw [(opposite_replicate_filtration h).is_split_element_iff_step_decomposition]
    intro a ha
    by_cases h0 : x.slopeMeasure {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := exists_idempotent_of_isCompl (h.isCompl_steps_of_atomless_level h0)
      rw [replicate_filtration_step, replicate_filtration_step, ← h1, ← h2,
        ← endomorphism_image_top_eq_pow, ← endomorphism_image_top_eq_pow, ← endomorphism_stable_iff_idempotent_split he]
      clear ha
      induction hS with
      | @gen U hU =>
        rw [endomorphism_stable_iff_idempotent_split he, h1, h2]
        exact (h.is_split_element_iff_step_decomposition U).1 (h𝒰 U hU) a h0
      | bot => exact (endomorphism_image_preimage_gc e _ _).2 bot_le
      | inf _ _ ha hb =>
        exact le_inf (((endomorphism_image_preimage_gc e).monotone_l inf_le_left).trans ha)
          (((endomorphism_image_preimage_gc e).monotone_l inf_le_right).trans hb)
      | sup _ _ ha hb => rw [(endomorphism_image_preimage_gc e).l_sup]; exact sup_le_sup ha hb
      | map t _ ha => rw [endomorphism_image_matrix_map_comm]; exact subspace_map_mono t ha
      | comap t _ hb =>
        apply subspace_map_le_iff_le_pullback.1
        rw [← endomorphism_image_matrix_map_comm]
        exact ((endomorphism_image_preimage_gc e).monotone_l (matrix_map_comap_le t _)).trans hb
    · have : IsEmpty ι := by simpa [replicate_filtration_slope_measure, h0, Fintype.card_eq_zero_iff] using ha
      exact Sub.ext fun y ↦ by simp
theorem replicate_filtration_unit (x : M.F) : replicateFiltration Unit x = x := ValuedFiltration.eq_of_step_eq_on_dense dense_univ fun a _ ↦ by rw [replicate_filtration_step, SubspaceSystem.Sub.subspace_pow_unit_eq]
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
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem product_subspace_map_kronecker (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.indexedSubspaceProduct Y).map (matrixWithIdentityFactor J t) = Sub.indexedSubspaceProduct fun j ↦ (Y j).map t := by
  ext x
  simp [mem_indexed_subspace_product, matrix_identity_factor_action]
  refine ⟨fun ⟨y, hy, e⟩ j ↦ ⟨_, hy j, e ▸ rfl⟩, fun h ↦ ?_⟩
  choose y hy hyx using h
  exact ⟨fun p ↦ y p.2 p.1, hy, funext fun p ↦ congrFun (hyx p.2) p.1⟩

theorem subspace_pow_sum (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).degree_direct_sum_of_generated (U.pow κ) := by
  ext x
  simp [mem_subspace_coordinate_power, mem_subspace_direct_sum]

theorem subspace_comap_equiv_eq_map_symm (e : ι ≃ κ) (A : M.Sub ι) : A.pullbackTensorValuation (reindexMatrix R e) = A.map (reindexMatrix R e.symm) := by
  classical
  exact (Sub.subspace_map_eq_pullback_inverse (by rw [reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id]) (by rw [reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id]) A).symm

theorem subspace_comap_equiv_symm (e : ι ≃ κ) (A : M.Sub ι) :
    (A.pullbackTensorValuation (reindexMatrix R e)).pullbackTensorValuation (reindexMatrix R e.symm) = A := by
  classical
  rw [Sub.subspace_pullback_pullback_eq_mul, reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id]
  simp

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
  simpa [reindexSubspace, subspace_comap_equiv_eq_map_symm] using N.rel_matrix_map_of_left_inverse (by rw [reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id]) A B

def up ι [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := reindexSubspace (Equiv.prodPUnit ι).symm
theorem mem_insert_unit_coordinate_iff {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i ↦ x (i, ())) ∈ A.1 := mem_reindexed_subspace_iff
theorem insert_unit_coordinate_eq_product (A : M.Sub ι) : up ι A = Sub.indexedSubspaceProduct fun _ : Unit ↦ A := by
  ext x
  rw [mem_insert_unit_coordinate_iff, mem_indexed_subspace_product]
  aesop
theorem insert_unit_coordinate_pow (U : M.Sub Unit) : up ι (U.pow ι) = U.replicateSubspace ι := by
  ext x
  rw [mem_insert_unit_coordinate_iff, mem_subspace_coordinate_power, Sub.mem_replicate_subspace_iff]
theorem insert_unit_coordinate_matrix_map (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (matrixWithIdentityFactor Unit t) := by
  rw [insert_unit_coordinate_eq_product, insert_unit_coordinate_eq_product, product_subspace_map_kronecker]
theorem insert_unit_coordinate_matrix_comap (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.pullbackTensorValuation t) = (up ι' A).pullbackTensorValuation (matrixWithIdentityFactor Unit t) := by
  ext x
  simp [mem_insert_unit_coordinate_iff, matrix_identity_factor_action]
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
  simp [mem_unit_padded_product_iff, Sub.mem_replicate_subspace_iff, mem_subspace_coordinate_power, mem_indexed_subspace_product]
  aesop

open RankedSubspaceSystem RelativeRankSubspaceSystem in
theorem rel_clamp_toReal_eq_rank_sub {N : RankedSubspaceSystem.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = subspaceRank (S ⊓ a) - subspaceRank (S ⊓ b) := by
  rw [rel_sup_right_eq, rel_eq_of_inf_eq _ (by rw [inf_inf_inf_comm, inf_idem, inf_assoc]), rel_toReal_eq_rank_sub_of_le (inf_le_inf_left _ h)]

section FourCycleFactorData
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem subquotient_lift_le_replicated_upper (S : (subquotientSystem A B hBA).Sub ι) : subquotientLift S ≤ A.replicateSubspace ι :=
  (subquotient_lift_le_iff.2 le_top).trans_eq subquotient_lift_top
theorem replicated_lower_le_subquotient_lift (S : (subquotientSystem A B hBA).Sub ι) : B.replicateSubspace ι ≤ subquotientLift S :=
  subquotient_lift_bot.symm.trans_le (subquotient_lift_le_iff.2 bot_le)

theorem mem_lift_direct_sum_iff {S : (subquotientSystem A B hBA).Sub ι} {T : (subquotientSystem A B hBA).Sub ι'} {x} :
    x ∈ (subquotientLift (S.degree_direct_sum_of_generated T)).1 ↔
      (fun p ↦ x (.inl p.1, p.2)) ∈ (subquotientLift S).1 ∧
        (fun p ↦ x (.inr p.1, p.2)) ∈ (subquotientLift T).1 := by
  refine ⟨fun ⟨h, hS⟩ ↦ ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ ↦
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.mem_subspace_direct_sum.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := by simpa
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

private theorem iSup_ne_top_of_smul_iSup_ne_top {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' ↦ h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

section FourCycleFactorData
variable {κ : Type} [Fintype κ]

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
theorem is_relative_rank_smul (M : RankedSubspaceSystem.{u} R) (c : ℝ≥0) : IsRelativeRank M.toSubspaceSystem fun A B ↦ c * M.rel A B where
  rel_eq_zero_of_le h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  rel_eq_rel_inf_right A B := by rw [M.rel_eq_rel_inf_right]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]
theorem is_finite_complete_rel_rank_smul (M : RankedSubspaceSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily M.toSubspaceSystem (fun A B ↦ c * M.rel A B) (is_relative_rank_smul M c)) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs ↦ ?_, fun A hA hs ↦ ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (RankedSubquotientCalculus.iSup_ne_top_of_smul_iSup_ne_top hc hs)
      exact ⟨B, fun n ↦ by simp_all, by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (RankedSubquotientCalculus.iSup_ne_top_of_smul_iSup_ne_top hc hs)
      exact ⟨B, fun n ↦ by simp_all, by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin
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
    M.rel (subquotientLift S) (subquotientLift T) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le (subquotient_lift_le_iff.mpr h)
  rel_eq_rel_inf_right S T := by rw [subquotient_lift_inf, M.rel_eq_rel_inf_right]
  rel_add h₁ h₂ := M.rel_add (subquotient_lift_le_iff.mpr h₁) (subquotient_lift_le_iff.mpr h₂)
  rel_map t S T := by
    rw [subquotient_lift_sup, subquotient_lift_map, sup_assoc, sup_eq_right.mpr (RankedSubquotientCalculus.replicated_lower_le_subquotient_lift T), M.rel_map,
      subquotient_lift_comap, ← M.rel_eq_rel_inf_right _ (_ ⊓ A.replicateSubspace _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (RankedSubquotientCalculus.subquotient_lift_le_replicated_upper S), M.rel_eq_rel_inf_right]
open SubspaceSystem in
theorem is_finite_complete_rel_rank_subquotient (h : M.rel A B ≠ ∞) : IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily (subquotientSystem A B hBA) (fun S T ↦
    M.rel (subquotientLift S) (subquotientLift T))
    (is_relative_rank_subquotient M A B hBA)) where
  strict hST := subquotient_lift_le_iff.mp (M.strict hST)
  complete := by
    constructor <;> intro ι _ S hS hs
    all_goals
      have hc (X Y : M.toSubspaceSystem.Sub (ι × κ)) :
          M.rel (subquotientLift (subquotientProject hBA X)) (subquotientLift (subquotientProject hBA Y)) ≤ M.rel X Y := by
        rw [subquotient_lift_project_eq_clamp, subquotient_lift_project_eq_clamp]
        exact (M.rel_sup_sup_le _ _ _).trans (M.rel_inf_inf_le _ _ _)
      let L n := subquotientLift (hBA := hBA) (S n)
      have he n : subquotientLift (subquotientProject hBA (L n)) = L n := by
        rw [subquotient_lift_project_eq_clamp,
          inf_eq_left.2 (RankedSubquotientCalculus.subquotient_lift_le_replicated_upper _),
          sup_eq_left.2 (RankedSubquotientCalculus.replicated_lower_le_subquotient_lift _)]
    case' up => obtain ⟨X, h₁, h₂⟩ := M.complete.up L (fun _ _ e ↦ subquotient_lift_le_iff.2 (hS e)) hs
    case' down => obtain ⟨X, h₁, h₂⟩ := M.complete.down L (fun _ _ e ↦ subquotient_lift_le_iff.2 (hS e)) hs
    all_goals
      refine ⟨subquotientProject hBA X, fun n ↦ nonpos_iff_eq_zero.mp (le_trans ?_ (h₁ n).le),
        tendsto_nhds_bot_mono' h₂ fun n ↦ ?_⟩ <;>
        first | simpa only [he] using hc X (L n)
              | simpa only [he] using hc (L n) X
  fin := by
    have e (C : M.toSubspaceSystem.Sub κ) : RankedSubquotientCalculus.reindexSubspace (Equiv.punitProd κ).symm C = C.replicateSubspace Unit := by
      ext x
      rw [RankedSubquotientCalculus.mem_reindexed_subspace_iff, Sub.mem_replicate_subspace_iff]
      aesop
    simpa only [subquotient_lift_top, subquotient_lift_bot, ← e, RankedSubquotientCalculus.rel_reindex_subspace]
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
  (OrderEmbedding.ofMapLEIff _ fun _ _ ↦ ranked_lift_le_iff).injective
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
open SubspaceSystem Sub in
theorem FiniteSubspaceChain.chain_lower_product_le_upper (C : M.FiniteSubspaceChain) : (indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.succ) ≤
    indexedSubspaceProduct fun j ↦ C.c j.castSucc := indexed_subspace_product_mono C.chain_succ_le_castSucc
/-- Specifies the target graded system or the component map into the target of the construction. -/
def FiniteSubspaceChain.gradedTarget (C : M.FiniteSubspaceChain) :=
  M.toCompleteRelativeRankSystem.subquotientSystem (SubspaceSystem.Sub.indexedSubspaceProduct fun j : Fin C.n ↦ C.c j.castSucc) (SubspaceSystem.Sub.indexedSubspaceProduct fun j ↦ C.c j.succ)
    C.chain_lower_product_le_upper (relative_rank_ne_top _ _)
/-- Builds the ambient product representative for a subspace by clamping its replicated slices to consecutive chain intervals. -/
private def FiniteSubspaceChain.gradedAmbientRepresentative (C : M.FiniteSubspaceChain) {ι} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  RankedSubquotientCalculus.unitPaddedProduct fun j ↦ S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem FiniteSubspaceChain.lower_product_le_graded_lift (C : M.FiniteSubspaceChain) {ι} [Fintype ι] S :
    (SubspaceSystem.Sub.indexedSubspaceProduct fun j ↦ C.c j.succ).replicateSubspace ι ≤ C.gradedAmbientRepresentative S := by
  rw [← RankedSubquotientCalculus.unit_product_pow_eq_replicate]
  exact RankedSubquotientCalculus.unit_padded_product_mono fun j ↦ le_sup_right

open SubspaceSystem RankedSubquotientCalculus in
/-- A finite chain yields a top-preserving order map to its associated graded system with preserved ranks and explicit slice membership. -/
theorem FiniteSubspaceChain.exists_rank_preserving_graded_map (C : M.FiniteSubspaceChain) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.gradedTarget.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ quotientLiftSubmodule _ _ (f S).1 ↔ ∀ j, (fun i ↦ x (i, (), j)) ∈
        (S ⊓ Sub.pow ι (C.c j.castSucc) ⊔ Sub.pow ι (C.c j.succ)).1 := by
  let f : M.Sub ι →o C.gradedTarget.Sub ι :=
    ⟨fun S ↦ CompleteRelativeRankSystem.transportData C.chain_lower_product_le_upper (relative_rank_ne_top _ _) (C.gradedAmbientRepresentative S),
      fun _ _ l ↦ CompleteRelativeRankSystem.ranked_subquotient_projection_mono
        (unit_padded_product_mono fun j ↦ sup_le_sup_right (inf_le_inf_right _ l) _)⟩
  have e S : CompleteRelativeRankSystem.lift (f S) = C.gradedAmbientRepresentative S := by
    unfold f
    erw [CompleteRelativeRankSystem.ranked_lift_project_eq_clamp, inf_eq_left.2 _, sup_eq_left.2 (C.lower_product_le_graded_lift S)]
    rw [← unit_product_pow_eq_replicate]
    exact unit_padded_product_mono fun j ↦ sup_le inf_le_right (Sub.subspace_coordinate_power_mono (C.chain_succ_le_castSucc j))
  refine ⟨f, fun S ↦ ?_, ?_, fun S x ↦ (Iff.of_eq (congrArg (x ∈ ·.1) (e S))).trans mem_unit_padded_product_iff⟩
  · erw [lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank, CompleteRelativeRankSystem.rank_subquotient_eq_lift_rel, e]
    rw [FiniteSubspaceChain.gradedAmbientRepresentative, ← unit_product_pow_eq_replicate, unitPaddedProduct, unitPaddedProduct, rel_reindex_subspace, RelativeRankSubspaceSystem.rel_product_eq_sum,
      ENNReal.toReal_sum fun j _ ↦ relative_rank_ne_top _ _]
    rw [Finset.sum_congr rfl fun j _ ↦
      rel_clamp_toReal_eq_rank_sub S (Sub.subspace_coordinate_power_mono (C.chain_succ_le_castSucc j)), Finset.sum_sub_distrib]
    have := Fin.sum_univ_succ fun k ↦ subspaceRank (S ⊓ (C.c k).pow ι)
    have := Fin.sum_univ_castSucc fun k ↦ subspaceRank (S ⊓ (C.c k).pow ι)
    simp [C.first, C.last, subspace_rank_bot] at *
    linarith
  · apply CompleteRelativeRankSystem.injective_ranked_lift
    erw [e, CompleteRelativeRankSystem.ranked_lift_top, FiniteSubspaceChain.gradedAmbientRepresentative, ← unit_product_pow_eq_replicate]
    simp [Sub.subspace_coordinate_power_mono, C.chain_succ_le_castSucc]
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
private theorem FiniteSubspaceChain.lift_graded_subspace_eq_product (C : M.FiniteSubspaceChain) {ι} [Fintype ι] S :
    CompleteRelativeRankSystem.lift (C.associatedGradedSubspace ι S) = C.gradedAmbientRepresentative S :=
  SubspaceSystem.Sub.ext fun x ↦ (C.mem_lift_graded_subspace_iff S x).trans RankedSubquotientCalculus.mem_unit_padded_product_iff.symm
theorem FiniteSubspaceChain.graded_subspace_map_le (C : M.FiniteSubspaceChain) {ι κ : Type} [Fintype ι] [Fintype κ] t
    (A : M.Sub ι) :
    (C.associatedGradedSubspace ι A).map t ≤ C.associatedGradedSubspace κ (A.map t) := by
  refine CompleteRelativeRankSystem.ranked_lift_le_iff.1 ?_
  erw [CompleteRelativeRankSystem.ranked_lift_matrix_map, C.lift_graded_subspace_eq_product, C.lift_graded_subspace_eq_product]
  open SubspaceSystem Sub RankedSubquotientCalculus in
    refine sup_le ?_ (C.lower_product_le_graded_lift _)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
    refine mem_unit_padded_product_iff.2 fun j ↦ ?_
    have h : (A ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι).map t ≤
        (A.map t ⊓ (C.c j.castSucc).pow κ ⊔ (C.c j.succ).pow κ) := by
      rw [subspace_map_sup]
      exact sup_le_sup (le_inf (subspace_map_mono _ inf_le_left)
        ((subspace_map_mono _ inf_le_right).trans (matrix_map_pow_le t _))) (matrix_map_pow_le t _)
    exact subspace_le_iff_mem_imp.1 h _ (mem_subspace_map.2 ⟨_, mem_unit_padded_product_iff.1 hx j, by rw [matrix_identity_factor_action]⟩)
theorem FiniteSubspaceChain.graded_subspace_comap_le (C : M.FiniteSubspaceChain) {ι κ : Type} [Fintype ι] [Fintype κ]
    t (B : M.Sub κ) :
    C.associatedGradedSubspace ι (B.pullbackTensorValuation t) ≤ (C.associatedGradedSubspace κ B).pullbackTensorValuation t := by
  exact SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1
    ((C.graded_subspace_map_le t _).trans ((C.associatedGradedSubspace κ).monotone
      (SubspaceSystem.Sub.matrix_map_comap_le t B)))
theorem FiniteSubspaceChain.graded_subspace_direct_sum (C : M.FiniteSubspaceChain) {ι κ} [Fintype ι] [Fintype κ] A
    (B : M.Sub κ) :
    C.associatedGradedSubspace (ι ⊕ κ) (A.degree_direct_sum_of_generated B) = (C.associatedGradedSubspace ι A).degree_direct_sum_of_generated (C.associatedGradedSubspace κ B) := by
  refine CompleteRelativeRankSystem.injective_ranked_lift (SubspaceSystem.Sub.ext fun x ↦ (C.mem_lift_graded_subspace_iff _ x).trans ?_)
  erw [RankedSubquotientCalculus.mem_lift_direct_sum_iff, C.mem_lift_graded_subspace_iff, C.mem_lift_graded_subspace_iff]
  simp [RankedSubquotientCalculus.subspace_pow_sum, SubspaceSystem.Sub.generated_direct_sum_inf, ← SubspaceSystem.Sub.generated_direct_sum_sup, SubspaceSystem.Sub.mem_subspace_direct_sum, forall_and]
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
    S : CompleteRelativeRankSystem.lift (unitSubquotientProjection h ι S) = RankedSubquotientCalculus.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  RankedSubquotientCalculus.lift_unit_subquotient_eq_clamp h S
theorem rank_unit_subquotient_projection {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι} [Fintype ι]
    S :
    subspaceRank (unitSubquotientProjection h ι S) = subspaceRank (S ⊓ a.pow ι) - subspaceRank (S ⊓ b.pow ι) := by
  erw [CompleteRelativeRankSystem.rank_subquotient_eq_lift_rel, lift_unit_subquotient_projection, ← RankedSubquotientCalculus.insert_unit_coordinate_pow, RankedSubquotientCalculus.rel_insert_unit_coordinate,
    RankedSubquotientCalculus.rel_clamp_toReal_eq_rank_sub S (SubspaceSystem.Sub.subspace_coordinate_power_mono h)]
theorem val_subquotient_projection_sub_le {M : RankedSubspaceSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) S T (l : T ≤ S) :
    val (unitSubquotientProjection h Unit S) - val (unitSubquotientProjection h Unit T) ≤ 1 * (val S - val T) := by
  simp [lattice_val_eq_subspace_rank, rank_unit_subquotient_projection]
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
open scoped NNReal ENNReal BigOperators
namespace Shukta.RankedSubquotientCalculus
universe u
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section UnitSubquotient
variable {b a : M.Sub Unit} {h : b ≤ a}

def strictThresholdStep (T : (M.unitSubquotientSystem b a h).Sub ι) : M.Sub ι := (up ι).symm (CompleteRelativeRankSystem.lift T)

theorem lifted_subspace_le_iff {S T : (M.unitSubquotientSystem b a h).Sub ι} : strictThresholdStep S ≤ strictThresholdStep T ↔ S ≤ T :=
  (up ι).symm.le_iff_le.trans CompleteRelativeRankSystem.ranked_lift_le_iff

theorem injective_lifted_subspace : Function.Injective (strictThresholdStep : (M.unitSubquotientSystem b a h).Sub ι → M.Sub ι) :=
  (up ι).symm.injective.comp CompleteRelativeRankSystem.injective_ranked_lift

theorem lift_unit_projection_eq_clamp (S : M.Sub ι) : strictThresholdStep (unitSubquotientProjection h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show (up ι).symm (subquotientLift (subquotientProject h (up ι S))) = _
  rw [lift_unit_subquotient_eq_clamp, OrderIso.symm_apply_apply]

theorem lifted_subspace_inf (S T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep (S ⊓ T) = strictThresholdStep S ⊓ strictThresholdStep T := (congrArg _ (CompleteRelativeRankSystem.ranked_lift_inf S T)).trans (OrderIso.map_inf _ _ _)

theorem lifted_subspace_sup (S T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep (S ⊔ T) = strictThresholdStep S ⊔ strictThresholdStep T := (congrArg _ (CompleteRelativeRankSystem.ranked_lift_sup S T)).trans (OrderIso.map_sup _ _ _)

theorem lift_map_eq_map_sup_bot (t : Matrix κ ι R) (S : (M.unitSubquotientSystem b a h).Sub ι) :
    strictThresholdStep (S.map t : (M.unitSubquotientSystem b a h).Sub κ) = (strictThresholdStep S).map t ⊔ b.pow κ := by
  rw [strictThresholdStep, OrderIso.symm_apply_eq, OrderIso.map_sup, insert_unit_coordinate_matrix_map, strictThresholdStep, OrderIso.apply_symm_apply, insert_unit_coordinate_pow]
  exact CompleteRelativeRankSystem.ranked_lift_matrix_map t S

theorem lower_le_lifted_subspace (T : (M.unitSubquotientSystem b a h).Sub ι) : b.pow ι ≤ strictThresholdStep T := by
  rw [strictThresholdStep, OrderIso.le_symm_apply, insert_unit_coordinate_pow]
  exact replicated_lower_le_subquotient_lift T

theorem lifted_subspace_le_upper (T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep T ≤ a.pow ι := by
  rw [strictThresholdStep, OrderIso.symm_apply_le, insert_unit_coordinate_pow]
  exact subquotient_lift_le_replicated_upper T

theorem lift_unit_projection_of_mem_Icc {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    strictThresholdStep (unitSubquotientProjection h ι S) = S := by
  rw [lift_unit_projection_eq_clamp, inf_eq_left.2 h₂, sup_eq_left.2 h₁]

theorem unit_projection_lift_eq (T : (M.unitSubquotientSystem b a h).Sub ι) : unitSubquotientProjection h ι (strictThresholdStep T) = T :=
  injective_lifted_subspace (lift_unit_projection_of_mem_Icc (lower_le_lifted_subspace T) (lifted_subspace_le_upper T))

theorem lift_unit_interval_projection (c : Set.Icc b a) : strictThresholdStep (unitSubquotientProjection h Unit c.1) = c.1 :=
  lift_unit_projection_of_mem_Icc ((subspace_pow_unit_eq b).le.trans c.2.1) (c.2.2.trans (subspace_pow_unit_eq a).ge)

theorem unit_projection_le_iff_of_mem_Icc {c d : Set.Icc b a} : unitSubquotientProjection h Unit c.1 ≤ unitSubquotientProjection h Unit d.1 ↔ c ≤ d := by
  rw [← lifted_subspace_le_iff, lift_unit_interval_projection, lift_unit_interval_projection]
  rfl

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

/-- Projecting a filtration to the subquotient is equivalent to clamping it to the interval and transporting it through the order isomorphism. -/
theorem project_filtration_eq_interval_transport [Fact (b ≤ a)] (x : M.F) : projectFiltrationToSubquotient h x =
    ValuedFiltration.mapValuationPreserving ⟨unitSubquotientOrderIso h, (unitSubquotientOrderIso h).monotone⟩ unit_interval_order_iso_preserves_val (unitSubquotientOrderIso h).map_top (ValuedFiltration.transportData b a x) :=
  ValuedFiltration.eq_of_step_eq_on_dense dense_univ fun c _ ↦ by
    apply injective_lifted_subspace
    show strictThresholdStep (unitSubquotientProjection h Unit _) =
      strictThresholdStep (unitSubquotientProjection h Unit (ValuedFiltration.intervalProjection b a _).1)
    rw [lift_unit_interval_projection, lift_unit_projection_eq_clamp, subspace_pow_unit_eq, subspace_pow_unit_eq]
    rfl
end UnitSubquotient

end Shukta.RankedSubquotientCalculus
namespace Shukta
universe u
open SubspaceSystem SubspaceSystem.Sub

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_reindex_subspace (e : κ ≃ ι) X : subspaceRank (M := M) (X.pullbackTensorValuation (reindexMatrix R e)) = subspaceRank X := by
  change (M.rel (RankedSubquotientCalculus.reindexSubspace e X) ⊥).toReal = _
  rw [← (RankedSubquotientCalculus.reindexSubspace (M := M.toSubspaceSystem) e).map_bot,
    RankedSubquotientCalculus.rel_reindex_subspace]
  rfl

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
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace Shukta
universe u

namespace AssociatedGradedCalculus
open SubspaceSystem SubspaceSystem.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section DigitBlock
variable {M N : SubspaceSystem.{u} R}
def unitPaddedProduct (Y : J → M.Sub ι) :=
  (Sub.indexedSubspaceProduct Y).pullbackTensorValuation (reindexMatrix R fun p ↦ (p.1, (), p.2))

theorem mem_unit_padded_product_iff {Y : J → M.Sub ι} {x} :
    x ∈ (unitPaddedProduct Y).1 ↔ ∀ j, (fun i ↦ x (i, (), j)) ∈ (Y j).1 :=
  Sub.mem_pullback_reindex_matrix.trans Sub.mem_indexed_subspace_product

theorem unit_padded_product_inf (Y Z : J → M.Sub ι) : unitPaddedProduct (fun j ↦ Y j ⊓ Z j) = unitPaddedProduct Y ⊓ unitPaddedProduct Z := by
  simp [unitPaddedProduct, Sub.indexed_subspace_product_inf, Sub.subspace_pullback_inf]

theorem unit_padded_product_sup (Y Z : J → M.Sub ι) : unitPaddedProduct (fun j ↦ Y j ⊔ Z j) = unitPaddedProduct Y ⊔ unitPaddedProduct Z := by
  exact (congrArg (RankedSubquotientCalculus.reindexSubspace ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm))
    (Sub.indexed_subspace_product_sup Y Z)).trans (OrderIso.map_sup _ _ _)

open Sub in
theorem replicate_product_eq_unit_padded_pow (U : J → M.Sub Unit) : (indexedSubspaceProduct U).replicateSubspace ι = unitPaddedProduct fun j ↦ (U j).pow ι := by
  exact (RankedSubquotientCalculus.unit_product_pow_eq_replicate U).symm

theorem hom_app_unit_padded_product (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (unitPaddedProduct Y) = unitPaddedProduct fun j ↦ φ.app ι (Y j) := by
  simp [unitPaddedProduct, φ.app_pullback_eq, Hom.subspace_hom_app_indexed_product]

def limitComparison (X : M.Sub (ι × Unit)) := X.pullbackTensorValuation (reindexMatrix R Prod.fst)

theorem mem_drop_unit_coordinate_iff {X : M.Sub (ι × Unit)} {x} :
    x ∈ (limitComparison X).1 ↔ (fun p ↦ x p.1) ∈ X.1 := Sub.mem_pullback_reindex_matrix

theorem drop_unit_coordinate_replicate (U : M.Sub Unit) : limitComparison (U.replicateSubspace ι) = U.pow ι := by
  exact (congrArg (RankedSubquotientCalculus.up ι).symm
    (RankedSubquotientCalculus.insert_unit_coordinate_pow U).symm).trans (OrderIso.symm_apply_apply _ _)

end DigitBlock

section RankEstimates
open RankedSubspaceSystem
variable {M : RankedSubspaceSystem.{u} R}

theorem rank_unit_padded_product (Y : J → M.Sub ι) : subspaceRank (M := M) (unitPaddedProduct Y) = ∑ j, subspaceRank (Y j) :=
  (rank_reindex_subspace (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (subspace_rank_product_eq_sum Y)

theorem rank_limit_of_antitone_subspaces (X : M.Sub (ι × Unit)) : subspaceRank (M := M) (limitComparison X) = subspaceRank X :=
  rank_reindex_subspace (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}

theorem rank_lift_sub_rank_lower (S : (M.toCompleteRelativeRankSystem.subquotientSystem A B hBA h).Sub ι) :
    subspaceRank S = subspaceRank (M := M) (CompleteRelativeRankSystem.lift S) - subspaceRank (M := M) (B.replicateSubspace ι) := by
  rw [CompleteRelativeRankSystem.rank_subquotient_eq_lift_rel]
  exact rel_toReal_eq_rank_sub_of_le (RankedSubquotientCalculus.replicated_lower_le_subquotient_lift S)
end RankEstimates
end AssociatedGradedCalculus

end Shukta
end
end
end
end
