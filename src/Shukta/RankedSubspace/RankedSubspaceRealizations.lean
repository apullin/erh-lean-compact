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
  | .formalOutput _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

/-- Recovers a formal term's generating constraint node by forgetting the selected output index. -/
def ConstraintTerm.constraintNode : ConstraintTerm M → ConstraintNode M
  | .formalOutput n m T x _ => ⟨n, m, T, x⟩

namespace ConstraintNode
variable (g : ConstraintNode M)

/-- Constructs a formal term by selecting an output coordinate of a constraint node. -/
def formalOutput (j : Fin g.m) := ConstraintTerm.formalOutput _ _ g.T g.x j

def depth := Finset.univ.sup fun i => (g.x i).depth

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
  exact (hd.trans_lt (e ▸ this.trans_le (Finset.le_sup (f := fun i => (h.x i).depth) (Finset.mem_univ i)))).false

end ConstraintNode

variable (c : M.SubspacePreorder)

def conj (G : Finset (ConstraintNode M)) := G.inf ConstraintNode.constraintProjection

def IsDiscriminantCoprimePrime (G : Finset (ConstraintNode M)) :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (ConstraintNode M)} {A B : Submodule R (ConstraintTerm M → M.W)}

theorem IsDiscriminantCoprimePrime.insert_min_preserves_threshold_weights [DecidableEq (ConstraintNode M)] (hG : IsDiscriminantCoprimePrime c G) {g : ConstraintNode M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : IsDiscriminantCoprimePrime c (insert g G) := fun k hk => by
  have hs := Finset.inf_mono (f := ConstraintNode.constraintProjection) (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.congr_le_of_left_le hs, (hG k hk).congr_le_of_left_le hs]

/-- A subfamily remains valid when every retained constraint has depth at most every discarded constraint. -/
theorem IsDiscriminantCoprimePrime.valid_constraints_of_depth_closed_subset (hG : IsDiscriminantCoprimePrime c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : IsDiscriminantCoprimePrime c H := fun g hg =>
  (hG g (hHG hg)).congr_le_of_left_le (Finset.inf_mono fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_filter.2 ⟨by_contra fun h => not_le.2 hlt (hd k hk h g hg), hlt⟩)

/-- A conclusion supported away from discarded nodes survives restriction to a valid initial family in depth. -/
theorem IsDiscriminantCoprimePrime.congr_le_of_discarding_deep_constraints (hG : IsDiscriminantCoprimePrime c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → IsFinitelySupportedSubspace M g.externalCoordinates A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    grind
  | succ n ih =>
    obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (G \ H) ConstraintNode.depth (Finset.card_pos.1 (by omega))
    obtain ⟨hgG, hgH⟩ := Finset.mem_sdiff.1 hg
    have hD : ∀ k ∈ G, k.depth ≤ g.depth := by grind
    have hC : IsFinitelySupportedSubspace M g.externalCoordinates (conj (G.erase g)) :=
      finitely_supported_finset_inf _ fun k hk => finitely_supported_pullback_of_range (by
        rintro _ ⟨i | j, rfl⟩
        exacts [ConstraintNode.input_range_subset_external_coordinates (hD k (Finset.mem_of_mem_erase hk)) ⟨i, rfl⟩, Finset.ne_of_mem_erase hk]) _
    refine ih (hG.valid_constraints_of_depth_closed_subset (Finset.erase_subset _ _) fun k hk hk' l hl => ?_)
      (Finset.subset_erase.2 ⟨hHG, hgH⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk)) (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      ((hC.le_self_of_finitely_supported.meet_closed ((hG g hgG).congr_le_of_left_le (Finset.inf_mono fun k hk =>
        let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩))).trans
        (Le.elim hC (hA g hgG hgH) (ConstraintNode.input_range_subset_external_coordinates le_rfl) g.injective_formal_output
          (fun _ h => h rfl) (h.congr_le_of_left_le (by rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hgG]) :
            Le c (conj (G.erase g) ⊓ g.constraintProjection) A))) ?_
    · simp_all
    grind

/-- States that a subspace follows from a finite valid family of constraints under the system congruence. -/
def IsDerivableSubspace (c : M.SubspacePreorder) (A : Submodule R (ConstraintTerm M → M.W)) :=
  ∃ G, IsDiscriminantCoprimePrime c G ∧ Le c (conj G) A

theorem derivable_subspace_top : IsDerivableSubspace c ⊤ :=
  ⟨∅, by simp [IsDiscriminantCoprimePrime], congr_le_top⟩

theorem IsDerivableSubspace.mono (h : IsDerivableSubspace c A) (hAB : A ≤ B) : IsDerivableSubspace c B :=
  h.imp fun _ => And.imp_right (·.congr_le_of_right_le hAB)

theorem IsDerivableSubspace.meet_closed : IsDerivableSubspace c A → IsDerivableSubspace c B → IsDerivableSubspace c (A ⊓ B) := by
  classical
  rintro ⟨G, hG, h⟩ ⟨H, hH, h'⟩
  refine ⟨G ∪ H, fun g hg => ?_, (h.congr_le_of_left_le (Finset.inf_mono Finset.subset_union_left)).meet_closed
    (h'.congr_le_of_left_le (Finset.inf_mono Finset.subset_union_right))⟩
  rcases Finset.mem_union.1 hg with hg | hg
  exacts [(hG g hg).congr_le_of_left_le (Finset.inf_mono (Finset.filter_subset_filter _ Finset.subset_union_left)),
    (hH g hg).congr_le_of_left_le (Finset.inf_mono (Finset.filter_subset_filter _ Finset.subset_union_right))]

theorem IsDerivableSubspace.constraintProjection {g : ConstraintNode M} : IsDerivableSubspace c g.pre → IsDerivableSubspace c g.constraintProjection := by
  classical
  rintro ⟨G, hG, hle⟩
  set F := G.filter fun k => k.depth < g.depth
  have hD : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := by aesop
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := by grind
  refine ⟨insert g F, (hG.valid_constraints_of_depth_closed_subset (Finset.filter_subset _ _) hd).insert_min_preserves_threshold_weights ?_,
    (finitely_supported_pullback_of_range subset_rfl _).le_self_of_finitely_supported.congr_le_of_left_le (Finset.inf_le (Finset.mem_insert_self _ _))⟩
  simpa only [Finset.filter_filter, and_self, ConstraintNode.pre] using hG.congr_le_of_discarding_deep_constraints (Finset.filter_subset _ _) hd
    (fun k hk h => finitely_supported_pullback_of_range (ConstraintNode.input_range_subset_external_coordinates (hD k hk h)) _) hle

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
  zero_mem' := derivable_subspace_top.mono fun ω _ => by simp [mem_eval_pullback_iff, eval_zero_coeff]
  add_mem' h h' := (h.meet_closed h').mono fun ω ⟨h1, h2⟩ => by
    rw [mem_eval_pullback_iff, eval_coeff_add]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [mem_eval_pullback_iff, eval_coeff_smul]
    exact S.1.smul_mem r h1

theorem mem_derivable_coefficients_iff {α} {S : M.Sub α} {v} :
    v ∈ derivableCoefficientSubmodule c S ↔ IsDerivableSubspace c (subtractProfiles v S) := Iff.rfl

theorem derivable_coeff_inf (A B : M.Sub ι) : derivableCoefficientSubmodule c (A ⊓ B) = derivableCoefficientSubmodule c A ⊓ derivableCoefficientSubmodule c B := by
  ext v
  simp [mem_derivable_coefficients_iff, subtractProfiles, Sub.coe_subspace_inf, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.meet_closed h.2⟩

theorem derivable_coeff_matrix_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    derivableCoefficientSubmodule c (B.pullbackTensorValuation t) = (derivableCoefficientSubmodule c B).comap (generated_subspace_action _ t) := by
  ext
  simp [mem_derivable_coefficients_iff, eval_pullback_matrix_action]

/-- Derivable coefficients for a matrix image are bounded by the image of the original coefficient submodule joined with the coefficients for bottom. -/
theorem derivable_coeff_map_le (t : Matrix κ ι R) (A : M.Sub ι) :
    derivableCoefficientSubmodule c (A.map t) ≤ (derivableCoefficientSubmodule c A).map (generated_subspace_action _ t) ⊔ derivableCoefficientSubmodule c (⊥ : M.Sub κ) := by
  intro v hv
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_of_finitely_supported_rows v
  let T := A.pullbackTensorValuation (reindexMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).pullbackTensorValuation (t * reindexMatrix R Sum.inr - V * reindexMatrix R Sum.inl)
  have key : ∀ z, z ∈ T.1 ↔ z ∘ Sum.inr ∈ A.1 ∧ generated_subspace_action M.W t (z ∘ Sum.inr) = generated_subspace_action M.W V (z ∘ Sum.inl) := fun z => by
    simp only [T, Sub.coe_subspace_inf, Submodule.mem_inf, Sub.mem_subspace_pullback, Sub.coe_subspace_bot, Submodule.mem_bot, generated_subspace_action_sub_apply, sub_eq_zero]
    rw [← reindex_matrix_action_apply (R := R) Sum.inr z, ← reindex_matrix_action_apply (R := R) Sum.inl z, generated_action_apply_apply_eq_mul,
      generated_action_apply_apply_eq_mul]
    rfl
  obtain ⟨g, y, -, -, -, hg', hpre⟩ := exists_node_realizing_relation x T
  have hg : IsDerivableSubspace c g.constraintProjection := IsDerivableSubspace.constraintProjection <| hpre ▸ IsDerivableSubspace.mono hv fun ω hω => by
    rw [mem_eval_pullback_iff, eval_matrix_action_comm, eval_coordinate_basis_vectors, Sub.mem_subspace_map] at hω
    obtain ⟨a, ha, h⟩ := hω
    exact Sub.mem_map_reindex_matrix.2 ⟨Sum.elim (ω ∘ x) a, (key _).2 ⟨ha, h⟩, rfl⟩
  rw [hg'] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨coordinateBasisVectors R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, mem_derivable_coefficients_iff, eval_pullback_basis_eq_pull]
    exact hg.mono fun ω hω => ((key _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [mem_eval_pullback_iff, eval_coeff_sub, eval_matrix_action_comm, eval_coordinate_basis_vectors, sub_eq_zero, comp_assoc] using
      ((key _).1 (mem_coordinate_pullback_iff.1 hω)).2.symm

theorem submodule_sup_eq_sum_matrix_image {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (degree_direct_sum_of_generated A B).map (generated_subspace_action W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp [Submodule.mem_map, Submodule.mem_sup, generated_action_fromCols_apply, generated_subspace_action_one_apply]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩, fun ⟨_, ⟨ha, hb⟩, h⟩ => ⟨_, ha, _, hb, h⟩⟩

namespace SubspacePrerealization
variable (c)

theorem monotone_prerealization {A B : M.Sub ι} (h : A ≤ B) : derivableCoefficientSubmodule c A ≤ derivableCoefficientSubmodule c B :=
  inf_eq_left.mp (by rw [← derivable_coeff_inf, inf_eq_left.mpr h])

theorem prerealization_top : derivableCoefficientSubmodule c (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.subspace_pullback_zero (⊥ : M.Sub Unit), derivable_coeff_matrix_comap, generated_subspace_action_zero, Submodule.comap_zero]

def integerMatrixKernelPart := (derivableCoefficientSubmodule c (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

private theorem prerealization_finset_inf {J : Type} (s : Finset J) (A : J → M.Sub ι) :
    derivableCoefficientSubmodule c (s.inf A) = s.inf fun j => derivableCoefficientSubmodule c (A j) :=
  map_finset_inf (⟨⟨_, derivable_coeff_inf⟩, prerealization_top c⟩ : InfTopHom (M.Sub ι) _) s A

theorem mem_prerealization_bot_iff {v : ι → _} : v ∈ derivableCoefficientSubmodule c (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ integerMatrixKernelPart c := by
  rw [← Sub.subspace_coordinate_power_bot (ι := ι), Sub.subspace_pow_eq_inf_pullbacks, prerealization_finset_inf]
  simp [Finset.inf_eq_iInf, Finset.mem_univ, forall_const, derivable_coeff_matrix_comap, Submodule.mem_comap, reindex_matrix_action_apply]
  rfl

def q (α : Type) := (integerMatrixKernelPart c).mkQ.compLeft α

theorem surjective_coordinate_quotient (α : Type) : Surjective (q c α) :=
  (Submodule.mkQ_surjective _).comp_left

theorem ker_coordinate_quotient_eq_psi_bot : LinearMap.ker (q c ι) = derivableCoefficientSubmodule c (⊥ : M.Sub ι) := by
  ext v
  simp [q, mem_prerealization_bot_iff, funext_iff]

theorem coordinate_quotient_matrix_action (t : Matrix κ ι R) : q c κ ∘ₗ generated_subspace_action _ t = generated_subspace_action _ t ∘ₗ q c ι :=
  LinearMap.ext fun v => funext fun k => by simp [q, generated_subspace_action_apply]

def φ {α : Type} (A : M.Sub α) := (derivableCoefficientSubmodule c A).map (q c α)

theorem realization_comap_coordinate_quotient (A : M.Sub ι) : (φ c A).comap (q c ι) = derivableCoefficientSubmodule c A := by
  rw [φ, Submodule.comap_map_eq, ker_coordinate_quotient_eq_psi_bot, sup_eq_left.mpr (monotone_prerealization c bot_le)]

theorem realization_bot : φ c (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr (ker_coordinate_quotient_eq_psi_bot c).ge)

theorem realization_top : φ c (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, prerealization_top, Submodule.map_top, LinearMap.range_eq_top.mpr (surjective_coordinate_quotient c ι)]

theorem realization_inf (A B : M.Sub ι) : φ c (A ⊓ B) = φ c A ⊓ φ c B :=
  Submodule.comap_injective_of_surjective (surjective_coordinate_quotient c ι) (by simp [realization_comap_coordinate_quotient, derivable_coeff_inf])

theorem realization_matrix_comap (t : Matrix κ ι R) (B : M.Sub κ) : φ c (B.pullbackTensorValuation t) = (φ c B).comap (generated_subspace_action _ t) :=
  Submodule.comap_injective_of_surjective (surjective_coordinate_quotient c ι) (by
    rw [realization_comap_coordinate_quotient, ← Submodule.comap_comp, ← coordinate_quotient_matrix_action, Submodule.comap_comp,
      realization_comap_coordinate_quotient, derivable_coeff_matrix_comap])

theorem realization_matrix_map (t : Matrix κ ι R) (A : M.Sub ι) : φ c (A.map t) = (φ c A).map (generated_subspace_action _ t) := by
  refine le_antisymm ((Submodule.map_mono (derivable_coeff_map_le t A)).trans ?_) ?_
  · rw [Submodule.map_sup, ← Submodule.map_comp, coordinate_quotient_matrix_action, Submodule.map_comp]
    exact sup_le le_rfl ((realization_bot c).trans_le bot_le)
  · rw [Submodule.map_le_iff_le_comap, ← realization_matrix_comap]
    exact Submodule.map_mono (monotone_prerealization c (Sub.subspace_map_le_iff_le_pullback.mp le_rfl))

theorem realization_sup (A B : M.Sub ι) : φ c (A ⊔ B) = φ c A ⊔ φ c B := by
  classical
  rw [show A ⊔ B = (A.degree_direct_sum_of_generated B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) from Subtype.ext (submodule_sup_eq_sum_matrix_image A.1 B.1),
    realization_matrix_map, Sub.subspace_direct_sum_eq_inf_pullbacks, realization_inf, realization_matrix_comap, realization_matrix_comap,
    reindex_matrix_action_eq_funLeft, reindex_matrix_action_eq_funLeft, submodule_sup_eq_sum_matrix_image]
  rfl

/-- The specified submodules are closed under the operations of a subspace system. -/
theorem realized_subspaces_closed : IsSubspaceSystemFamily R _ fun α => Set.range fun A => φ c A := {
  bot_mem := fun _ _ => ⟨⊥, realization_bot c⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊓ B, hA ▸ hB ▸ realization_inf c A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊔ B, hA ▸ hB ▸ realization_sup c A B⟩
  map_mem := fun t _ ⟨A, hA⟩ => ⟨A.map t, hA ▸ realization_matrix_map c t A⟩
  matrix_preimage_mem := fun t _ ⟨B, hB⟩ => ⟨B.pullbackTensorValuation t, hB ▸ realization_matrix_comap c t B⟩ }

def hom : M.Hom (SubspaceSystem.ofSubspaceFamily _ _ (realized_subspaces_closed c)) where
  app _ _ :=
    { toFun A := ⟨φ c A, A, rfl⟩
      map_sup' A B := Subtype.ext (realization_sup c A B)
      map_inf' A B := Subtype.ext (realization_inf c A B)
      map_top' := Subtype.ext (realization_top c)
      map_bot' := Subtype.ext (realization_bot c) }
  app_map_eq t A := Subtype.ext (realization_matrix_map c t A)
  app_pullback_eq t B := Subtype.ext (realization_matrix_comap c t B)

end SubspacePrerealization

/-- Inclusion between the derivable coefficient submodules is equivalent to the original congruence inequality. -/
theorem derivable_coeff_le_iff_congr_le {A B : M.Sub ι} : derivableCoefficientSubmodule c A ≤ derivableCoefficientSubmodule c B ↔ c.le A B := by
  classical
  obtain ⟨g, y, hn, hy, hyg, hg', -⟩ := exists_node_realizing_relation Fin.elim0 (A.pullbackTensorValuation (reindexMatrix R Sum.inr))
  have hA : pull y A = g.constraintProjection := by rw [hg', ← pullback_comp_index_map, Sum.elim_comp_inr]
  have h0 : ⊤ ≤ g.pre := fun ω _ => mem_coordinate_pullback_iff.2 ((funext fun i => (Fin.cast hn i).elim0 : 0 = ω ∘ g.x) ▸ zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v hv => Exists.imp (fun _ => And.imp_right (·.trans (congr_le_eval_pullback v h))) hv⟩
  obtain ⟨G, hG, hle⟩ : IsDerivableSubspace c (pull y B) :=
    eval_pullback_basis_eq_pull y B ▸ h (mem_derivable_coefficients_iff.2 (by rw [eval_pullback_basis_eq_pull, hA]
                                                                              exact (derivable_subspace_top.mono h0).constraintProjection))
  have := (hG.insert_min_preserves_threshold_weights (congr_le_top.congr_le_of_right_le h0)).congr_le_of_discarding_deep_constraints
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ Finset.sup_le fun i _ => (Fin.cast hn i).elim0)
    (fun k _ hk => (finitely_supported_pullback_of_range hyg B).mono (by rintro _ ⟨j, rfl⟩ e
                                                                         simp_all))
    (hle.congr_le_of_left_le (Finset.inf_mono (Finset.subset_insert _ _)))
  rw [hA]
  rwa [conj, Finset.inf_singleton] at this

end Shukta.SubspaceCongruenceQuotient

namespace Shukta.SubspaceSystem
open SubspaceCongruenceQuotient SubspacePrerealization
variable {R : Type} [CommRing R]
theorem exists_surjective_congruence_quotient (M : SubspaceSystem.{u} R) (c : M.SubspacePreorder) : ∃ (N : SubspaceSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨_, hom c, fun _ _ ⟨_, A, h⟩ => ⟨A, Subtype.ext h⟩, fun _ _ _ _ =>
    (⟨fun h => by simpa only [realization_comap_coordinate_quotient] using Submodule.comap_mono (f := q c _) h, Submodule.map_mono⟩ :
      φ c _ ≤ φ c _ ↔ _).trans derivable_coeff_le_iff_congr_le⟩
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
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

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
    (x : ι → W) : generated_subspace_action W t x = fun k => x (f k) := by
  funext k
  rw [generated_subspace_action_apply, Fintype.sum_eq_single (f k) fun i hi => by simp_all, h₁, one_smul]

end act

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem subspace_eq_of_mem_iff {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := by aesop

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
  Sub.ext fun x => by rw [mem_subspace_pullback, mem_subspace_pullback, generated_subspace_action_smul_apply, Submodule.smul_mem_iff_of_isUnit _ hc]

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
  fun k i => if i = f k then 1 else 0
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
    ∑ j : J, (coordinateSelectorMatrix R fun i : ι => (i, j)).transpose * coordinateSelectorMatrix R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateSelectorMatrix, Matrix.one_apply, ite_and]
theorem sum_singleton_selector_gram (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (coordinateSelectorMatrix R fun _ : Unit => j).transpose * coordinateSelectorMatrix R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateSelectorMatrix, Matrix.one_apply]

section SubspaceSystemAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem selector_matrix_action_apply (f : κ → ι) (x : ι → W) : generated_subspace_action W (coordinateSelectorMatrix R f) x = fun k => x (f k) :=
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
  eq_bot_iff.2 fun x hx => show x = 0 by rw [← generated_subspace_action_one_apply (R := R) (W := M.W) x, ← h, generated_subspace_action_mul, hx, map_zero]
/-- A matrix with a left inverse sends a subspace to the intersection of its inverse preimage and the projection kernel defining the matrix range. -/
theorem matrix_map_eq_two_comaps [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = pullbackTensorValuation (1 - t * s) ⊥ ⊓ A.pullbackTensorValuation s := by
  refine Sub.ext fun y => ?_
  rw [mem_subspace_inf_iff, mem_subspace_pullback, mem_subspace_pullback, mem_subspace_bot_iff, mem_subspace_map, generated_subspace_action_sub_apply, generated_subspace_action_one_apply, generated_subspace_action_mul, sub_eq_zero]
  refine ⟨?_, fun ⟨e, hs⟩ => ⟨_, hs, e.symm⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [generated_action_apply_apply_eq_mul s, h, generated_subspace_action_one_apply]
  simp_all

theorem mem_selector_comap_iff {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.pullbackTensorValuation (coordinateSelectorMatrix R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  mem_pullback_reindex_matrix

theorem matrix_map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  rw [mem_subspace_coordinate_power] at hx ⊢
  intro k
  convert U.1.sum_mem (t := .univ) fun i _ => U.1.smul_mem (t k i) (hx i) using 1
  aesop
theorem matrix_map_pow_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  (matrix_map_pow_le t U).antisymm (by simpa only [subspace_map_map_eq_mul, h, subspace_map_one] using subspace_map_mono t (matrix_map_pow_le s U))
theorem subspace_pow_unit_eq (U : M.Sub Unit) : pow Unit U = U :=
  Sub.ext fun _ => mem_subspace_coordinate_power.trans ⟨fun h => h (), fun h _ => h⟩
theorem matrix_map_direct_sum_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.degree_direct_sum_of_generated A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).degree_direct_sum_of_generated (A'.map t') := Sub.ext fun y => by
  simp [mem_subspace_map, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply, add_zero, zero_add]
  exact ⟨fun ⟨x, ⟨hl, hr⟩, h⟩ => h ▸ ⟨⟨_, hl, rfl⟩, _, hr, rfl⟩, fun ⟨⟨a, ha, h⟩, b, hb, h'⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.forall.2 ⟨congrFun h, congrFun h'⟩)⟩⟩
theorem matrix_map_direct_sum_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.degree_direct_sum_of_generated A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := Sub.ext fun w => by
  simp only [mem_subspace_map, mem_subspace_sup_iff, generated_action_fromCols_apply]
  exact ⟨fun ⟨x, ⟨hl, hr⟩, h⟩ => ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩⟩
theorem product_subspace_eq_inf_selector_comap {J : Type} [Fintype J] (A : J → M.Sub ι) :
    indexedSubspaceProduct A = Finset.univ.inf fun j => (A j).pullbackTensorValuation (coordinateSelectorMatrix R fun i => (i, j)) :=
  indexed_product_eq_inf_pullbacks A
/-- A matrix decomposition of the identity bounds the intersection of the coordinate preimages by any subspace containing all reconstructed pieces. -/
theorem inf_comap_le_of_sum_matrix_products [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).pullbackTensorValuation (P j)) ≤ B := by
  intro x hx
  rw [mem_subspace_finset_inf_iff] at hx
  rw [← generated_subspace_action_one_apply (R := R) (W := M.W) x, ← h]
  exact Finset.sum_induction _ (fun t => generated_subspace_action M.W t x ∈ B.1) (fun a b ha hb => generated_subspace_action_add_apply a b x ▸ B.1.add_mem ha hb)
    (by simp) fun j _ => hA j (mem_subspace_map.2 ⟨_, hx j (Finset.mem_univ j), (generated_subspace_action_mul _ _ _).symm⟩)
theorem component_transpose_map_le_product {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (coordinateSelectorMatrix R fun i => (i, j)).transpose ≤ indexedSubspaceProduct A := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  refine mem_indexed_subspace_product.2 fun j' => ?_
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

theorem rel_product_eq_sum {J : Type} [Fintype J] (A B : J → M.toSubspaceSystem.Sub ι) :
    M.rel (Sub.indexedSubspaceProduct A) (Sub.indexedSubspaceProduct B) = ∑ j, M.rel (A j) (B j) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = Sub.indexedSubspaceProduct A := by simp
  suffices ∀ s : Finset J, M.rel P (P ⊓ s.inf fun j => (B j).pullbackTensorValuation (reindexMatrix R fun i => (i, j))) = ∑ j ∈ s, M.rel (A j) (B j) by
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
    refine ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx a, fun hy => ⟨fun p => if p.2 = a then y p.1 else 0, ⟨fun j => ?_, fun j hj => ?_⟩, by simp⟩⟩
    · by_cases h : j = a
      · simp_all
      · simp [h]
        exact (A j).1.zero_mem
    · simp [ne_of_mem_of_not_mem hj ha]
      exact (B j).1.zero_mem

theorem rel_pow_eq_card_mul (ι : Type) [Fintype ι] (U V : M.toSubspaceSystem.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toSubspaceSystem.Sub Unit,
      X.pow ι = (Sub.indexedSubspaceProduct fun _ : ι => X).pullbackTensorValuation (reindexMatrix R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [mem_indexed_subspace_product, mem_subspace_coordinate_power]
  rw [hp, hp, ← rel_matrix_map_eq_comap, SubspaceCongruenceQuotient.map_comap_selector_of_injective (Equiv.injective _), rel_product_eq_sum]
  simp

private theorem direct_sum_map_inl {N : SubspaceSystem.{u} R} (A : N.Sub ι) B :
    (A.degree_direct_sum_of_generated B).map (reindexMatrix R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [mem_map_reindex_matrix]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem direct_sum_map_inr {N : SubspaceSystem.{u} R} (A : N.Sub ι) B :
    (A.degree_direct_sum_of_generated B).map (reindexMatrix R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [mem_map_reindex_matrix]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

/-- For a linear map with an admissible graph, relative rank from its image equals relative rank to its preimage. -/
theorem rel_graph_image_eq_preimage {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubspaceSystem.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.toSubspaceSystem.Sub ι} {A' B : M.toSubspaceSystem.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G, G = Γ ⊓ A.pullbackTensorValuation (reindexMatrix R Sum.inl) := by simp
  have hm z : z ∈ G.1 ↔ z ∘ Sum.inr = g (z ∘ Sum.inl) ∧ z ∘ Sum.inl ∈ A.1 := by
    aesop
  have h1 : A' = G.map (reindexMatrix R Sum.inr) := Sub.ext fun y => by
    rw [hA, Submodule.mem_map, mem_map_reindex_matrix]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨Sum.elim x (g x), (hm _).2 ⟨rfl, hx⟩, e⟩, fun ⟨z, hz, e⟩ => ⟨_, ((hm z).1 hz).2, ((hm z).1 hz).1.symm.trans e⟩⟩
  have h2 : A = G.map (reindexMatrix R Sum.inl) := Sub.ext fun y => by
    rw [mem_map_reindex_matrix]
    exact ⟨fun hy => ⟨Sum.elim y (g y), (hm _).2 ⟨rfl, hy⟩, rfl⟩, fun ⟨z, hz, e⟩ => e ▸ ((hm z).1 hz).2⟩
  rw [h1, rel_matrix_map_eq_comap, rel_eq_of_inf_eq M (B' := B'.pullbackTensorValuation (reindexMatrix R Sum.inl)),
    ← rel_matrix_map_eq_comap, ← h2]
  ext z
  simp only [mem_subspace_inf_iff, mem_pullback_reindex_matrix, hB, Submodule.mem_comap]
  grind

theorem rel_matrix_image_eq_matrix_preimage (t : Matrix κ ι M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.endomorphismMatrixImage t) B = M.rel A (B.endomorphismMatrixPreimage t) :=
  let ⟨Γ, h, hΓ⟩ := exists_endomorphism_matrix_graph t
  rel_graph_image_eq_preimage M (Γ := ⟨Γ, h⟩) hΓ rfl rfl

theorem rel_endomorphism_image_eq_preimage (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.endomorphismImage f) B = M.rel A (B.endomorphismPreimage f) := by
  classical
  obtain ⟨Γ, h, hΓ⟩ := exists_endomorphism_matrix_graph (Matrix.diagonal fun _ : ι => f)
  refine rel_graph_image_eq_preimage M (Γ := ⟨Γ, h⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  exact (hΓ x).trans (by
    rw [show endomorphismMatrixAction (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι from
      LinearMap.ext fun x => funext fun k => by simp [endomorphism_matrix_action_apply, Matrix.diagonal_apply, apply_ite, ite_apply]])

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
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

theorem cauchySeq_iff_eventually_rel_le {A : ℕ → M.toSubspaceSystem.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε :=
  uniformity_basis_edist_le.cauchySeq_iff.trans ⟨fun h ε hε => (h ε hε).imp fun k hk m hm n hn => le_self_add.trans (hk m hm n hn), fun h ε hε => (h _ (ENNReal.half_pos hε.ne')).imp fun k hk m hm n hn => (add_le_add (hk m hm n hn) (hk n hn m hm)).trans (ENNReal.add_halves ε).le⟩

theorem continuous_of_relative_rank_le {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubspaceSystem.Sub ι} {S S' : M.toSubspaceSystem.Sub ι}
  {B : α → M.toSubspaceSystem.Sub κ} {T : M.toSubspaceSystem.Sub κ}
theorem edist_eq_relative_rank_sum {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub ι}
    (hf : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => f (A x) (A' x)) l (𝓝 (f S S')) := by
  rw [tendsto_iff_symm_rel_tendsto_zero] at h h' ⊢
  exact tendsto_nhds_bot_mono' (by simpa using h.add h') fun x => (add_le_add (hf _ _ _ _) (hf _ _ _ _)).trans_eq (by ring)
theorem tendsto_subspace_matrix_map (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_of_relative_rank_le (rel_image_le_of_val_control M t)).tendsto S).comp h
theorem tendsto_subspace_matrix_comap (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).pullbackTensorValuation t) l (𝓝 (T.pullbackTensorValuation t)) :=
  ((continuous_of_relative_rank_le (rel_matrix_comap_le M t)).tendsto T).comp h
theorem tendsto_subspace_inf (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  edist_eq_relative_rank_sum (rel_inf_inf_le_add M) h h'
theorem tendsto_subspace_sup (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) :=
  edist_eq_relative_rank_sum (rel_sup_sup_le_add M) h h'
theorem tendsto_rel_to_limit_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) := by
  simpa [edist_eq_rel_add_rel, M.rel_eq_rel_inf_right, M.rel_eq_zero_of_le inf_le_left] using h.edist (tendsto_subspace_inf h h')
end Tendsto

theorem exists_limit_of_valuation_cauchy (hM : M.IsRelRankComplete) {A : ℕ → M.toSubspaceSystem.Sub ι} (hA : CauchySeq A) :
    ∃ B, Tendsto A atTop (𝓝 B) := by
  suffices CompleteSpace (M.toSubspaceSystem.Sub ι) from cauchySeq_tendsto_of_complete hA
  refine EMetric.complete_of_convergent_controlled_sequences (2⁻¹ ^ ·) (fun n => ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n) fun u hu => ?_
  have h := ne_top_of_le_ne_top (by simp) (ENNReal.tsum_le_tsum fun j => (hu j j _ le_rfl j.le_succ).le)
  set T := fun n => ∑' k, edist (u (k + n)) (u (k + n + 1))
  have hT n := ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) fun j => edist (u j) (u (j + 1)))
  let P n m := Nat.rec (motive := fun _ => M.toSubspaceSystem.Sub ι) (u n) (fun k X => u (n + (k + 1)) ⊔ X) m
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
  choose D hD hD' using fun n => hM.up (P n) (monotone_nat_of_le_succ fun _ => le_sup_right) (ne_top_of_le_ne_top (hT n) (iSup_le (hb n)))
  have hDu n : M.rel (D n) (u n) ≤ T n := by
    simpa using ge_of_tendsto' ((hD' n).add_const (T n)) fun m => (rel_triangle_bound M _ (P n m) _).trans (add_le_add le_rfl (hb n m))
  have hTail j k (h : j ≤ k) : M.rel (u k) (D j) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact le_antisymm ((rel_le_rel_of_left_le M (hP j m) _).trans_eq (hD j m)) zero_le
  let F n := (Finset.Iic n).inf D
  have hFD n : F n ≤ D n := Finset.inf_le (Finset.mem_Iic.2 le_rfl)
  have huF n : M.rel (u n) (F n) = 0 := Finset.inf_induction (p := fun X => M.rel (u n) X = 0) (M.rel_eq_zero_of_le le_top)
    (fun a ha b hb => by simpa [ha, hb] using rel_inf_inf_le_add M (u n) a (u n) b) fun j hj => hTail j n (Finset.mem_Iic.1 hj)
  obtain ⟨E, hE, hE'⟩ := hM.down F (fun _ _ h => Finset.inf_mono (Finset.Iic_subset_Iic.2 h)) (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT 0, h⟩)
    (iSup_le fun n => (rel_triangle_bound M _ (u n) _).trans (by
      rw [huF, add_zero]
      exact (rel_triangle_bound M _ (u 0) _).trans (add_le_add ((rel_le_rel_of_left_le M (hFD 0) _).trans (hDu 0))
        (le_self_add.trans ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))))))
  refine ⟨E, tendsto_iff_symm_rel_tendsto_zero.2 (tendsto_nhds_bot_mono' (by simpa using hE'.add (ENNReal.tendsto_sum_nat_add _ h)) fun n => add_le_add ?_ ?_)⟩
  · exact (rel_triangle_bound M _ (F n) _).trans (by simp_all)
  · exact (rel_triangle_bound M _ (F n) _).trans (by rw [hE, zero_add]
                                                     exact (rel_le_rel_of_left_le M (hFD n) _).trans (hDu n))

theorem rel_complete_of_cauchySeq_converges
    (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.IsRelRankComplete := by
  constructor <;> intro ι _ A hA hb
  · obtain ⟨B, hB⟩ := h ι A (cauchySeq_of_edist_le_of_tsum_ne_top (fun n => M.rel (A (n + 1)) (A n)) (fun n => by rw [edist_eq_rel_add_rel, M.rel_eq_zero_of_le (hA n.le_succ), zero_add])
      (ne_top_of_le_ne_top hb (ENNReal.tsum_le_of_sum_range_le fun N => le_iSup_of_le N (by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, M.rel_add (hA N.zero_le) (hA N.le_succ)]
                       exact (add_le_add ih le_rfl).trans_eq (add_comm _ _)))))
    have := tendsto_iff_symm_rel_tendsto_zero.1 hB
    exact ⟨B, fun n => le_antisymm (ge_of_tendsto (tendsto_nhds_bot_mono' this fun _ => le_self_add) ((eventually_ge_atTop n).mono fun m hm => rel_le_rel_of_left_le M (hA hm) _)) zero_le,
      tendsto_nhds_bot_mono' this fun _ => le_add_self⟩
  · obtain ⟨B, hB⟩ := h ι A (cauchySeq_of_edist_le_of_tsum_ne_top (fun n => M.rel (A n) (A (n + 1))) (fun n => by rw [edist_eq_rel_add_rel, M.rel_eq_zero_of_le (hA n.le_succ), add_zero])
      (ne_top_of_le_ne_top hb (ENNReal.tsum_le_of_sum_range_le fun N => le_iSup_of_le N (by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, M.rel_add (hA N.le_succ) (hA N.zero_le)]
                       bound))))
    have := tendsto_iff_symm_rel_tendsto_zero.1 hB
    exact ⟨B, fun n => le_antisymm (ge_of_tendsto (tendsto_nhds_bot_mono' this fun _ => le_add_self) ((eventually_ge_atTop n).mono fun m hm => rel_le_rel_of_right_ge M _ (hA hm))) zero_le,
      tendsto_nhds_bot_mono' this fun _ => le_self_add⟩

theorem rel_le_of_zero_rel_at_endpoints {A A' B B' : M.toSubspaceSystem.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle_bound M A A' B).trans (add_le_add le_rfl (rel_triangle_bound M A' B' B))

/-- Relative rank data have a realization by a complete system whose relative rank detects order. -/
theorem exists_relative_rank_realization (M : RelativeRankSubspaceSystem.{u} R) (h : M.IsRelRankComplete) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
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
    by grind
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toSubspaceSystem.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (rel_le_of_zero_rel_at_endpoints (key (e _)) (key (e _).symm))
      (rel_le_of_zero_rel_at_endpoints (key (e _).symm) (key (e _)))
  let P : RelativeRankSubspaceSystem.{u} R := .ofSubspaceFamily N r (by
    constructor
    · intro ι _ X Y hXY
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
      rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
      exact M.rel_eq_zero_of_le inf_le_right
    · intro ι _ X Y
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
      rw [← InfHomClass.map_inf, hr, hr, M.rel_eq_rel_inf_right]
    · intro ι _ X Y Z hIntermediateRelation hYX
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
      rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf hIntermediateRelation (hIntermediateRelation.trans hYX)), ← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
      exact M.rel_add inf_le_right inf_le_right
    · intro ι κ _ _ t X Y
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
      rw [← φ.app_map_eq, ← SupHomClass.map_sup, ← φ.app_pullback_eq, hr, hr, M.rel_map])
  refine ⟨{ toRelativeRankSubspaceSystem := P, strict := fun {ι} _ X Y hXY => by simpa only [Function.surjInv_eq] using (hφ ι _ _).2 hXY, complete := rel_complete_of_cauchySeq_converges fun ι _ X hX =>
    let ⟨B, hB⟩ := exists_limit_of_valuation_cauchy (A := fun n => Function.surjInv (hs ι) (X n)) h (cauchySeq_iff_eventually_rel_le.2 ((cauchySeq_iff_eventually_rel_le (M := P)).1 hX))
    ⟨φ.app ι B, tendsto_iff_symm_rel_tendsto_zero.2 (by simpa only [← hr, Function.surjInv_eq] using tendsto_iff_symm_rel_tendsto_zero.1 hB)⟩ },
    φ, hs, hr⟩

section Extend
variable {M : SubspaceSystem.{u} R} {N : RelativeRankSubspaceSystem.{u} R} {P : CompleteRelativeRankSystem.{u} R} {φ : M.Hom N.toSubspaceSystem} {ψ : M.Hom P.toSubspaceSystem}
  {c : ℝ≥0}

theorem exists_unique_extension_of_dense
    (hφ : ∀ ι [Fintype ι] (B : N.toSubspaceSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubspaceSystem.Hom P.toSubspaceSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have H {ι} [Fintype ι] {α} {l : Filter α} {B} {A A' : α → M.Sub ι} (hA : Tendsto (fun x => φ.app ι (A x)) l (𝓝 B))
      (hA' : Tendsto (fun x => φ.app ι (A' x)) l (𝓝 B)) : Tendsto (fun x => (ψ.app ι (A x), ψ.app ι (A' x))) l (uniformity _) :=
    uniformity_basis_edist_le.tendsto_right_iff.2 (ENNReal.tendsto_nhds_zero.1 (by simpa [edist_eq_rel_add_rel, h, ← mul_add] using ENNReal.Tendsto.const_mul (a := c) (hA.edist hA') (.inr ENNReal.coe_ne_top)))
  choose a ha using fun ι [Fintype ι] B (n : ℕ) => hφ ι B _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have ha' ι [Fintype ι] B :=
    tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (ha ι B n).le)
  choose F hF using fun ι [Fintype ι] B => exists_limit_of_valuation_cauchy P.complete
    ((cauchySeq_iff_tendsto (u := fun n => ψ.app ι (a ι B n))).2 (by rw [← prod_atTop_atTop_eq]
                                                                     exact H ((ha' ι B).comp tendsto_fst) ((ha' ι B).comp tendsto_snd)))
  have U ι [Fintype ι] B (A : ℕ → M.Sub ι) {C} (hA : Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B))
      (hC : Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C)) :=
    (add_eq_zero.1 (EMetric.inseparable_iff.1 (tendsto_nhds_unique_inseparable ((hF ι B).congr_uniformity (H (ha' ι B) hA)) hC))).elim fun h h' => le_antisymm (P.strict h) (P.strict h')
  have hFφ ι [Fintype ι] A := U ι _ (fun _ => A) tendsto_const_nhds tendsto_const_nhds
  refine ⟨{ app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => U ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using tendsto_subspace_sup (ha' ι X) (ha' ι Y))
            (by simpa only [SupHomClass.map_sup] using tendsto_subspace_sup (hF ι X) (hF ι Y))
          map_inf' := fun X Y => U ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using tendsto_subspace_inf (ha' ι X) (ha' ι Y))
            (by simpa only [InfHomClass.map_inf] using tendsto_subspace_inf (hF ι X) (hF ι Y))
          map_top' := by simpa using hFφ ι ⊤
          map_bot' := by simpa using hFφ ι ⊥ },
            app_map_eq := fun t X => U _ _ (fun n => (a _ X n).map t)
                (by simpa only [Hom.app_map_eq] using tendsto_subspace_matrix_map t (ha' _ X))
                (by simp [Hom.app_map_eq]
                    exact tendsto_subspace_matrix_map t (hF _ X)),
            app_pullback_eq := fun t Y => U _ _ (fun n => (a _ Y n).pullbackTensorValuation t)
                (by simpa only [Hom.app_pullback_eq] using tendsto_subspace_matrix_comap t (ha' _ Y))
                (by simp [Hom.app_pullback_eq]
                    exact tendsto_subspace_matrix_comap t (hF _ Y)) },
    ⟨hFφ, fun ι _ X Y => tendsto_nhds_unique (tendsto_rel_to_limit_rel (hF ι X) (hF ι Y)) ?_⟩, ?_⟩
  · simpa only [h] using ENNReal.Tendsto.const_mul (a := c) (tendsto_rel_to_limit_rel (ha' ι X) (ha' ι Y)) (.inr ENNReal.coe_ne_top)
  rintro χ' ⟨hχ, hχ'⟩
  refine Hom.ext fun ι _ X => (U ι X (a ι X) (ha' ι X) ?_).symm
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, hχ', hχ', mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha' ι X)
end Extend

open SubspaceSystem

section Closure
variable {M : SubspaceSystem.{u} R} {Q : RelativeRankSubspaceSystem.{u} R} (φ : M.Hom Q.toSubspaceSystem)

theorem is_relative_rank_pullback : IsRelativeRank M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.rel_eq_zero_of_le (φ.mono h), fun _ _ => by simp [Q.rel_eq_rel_inf_right],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'), fun _ _ _ => by simp [φ.app_map_eq, φ.app_pullback_eq, Q.rel_map]⟩

def IsFiltrationUltralimit (X : Q.toSubspaceSystem.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

/-- Collects ambient admissible subspaces that are limits of sequences in a homomorphism's image. -/
def sequentialImageClosure (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], IsFiltrationUltralimit φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_sequential_image_closure_iff [i : Fintype ι] {X : Q.toSubspaceSystem.Sub ι} : X.1 ∈ sequentialImageClosure φ ι ↔ IsFiltrationUltralimit φ X :=
  ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

/-- Sequential limits of image subspaces satisfy the closure laws for a subspace system. -/
theorem sequential_image_closure_closed : IsSubspaceSystemFamily R Q.W (sequentialImageClosure φ) :=
  ⟨fun ι _ => ⟨Q.bot_mem ι, ⟨_, tendsto_const_nhds.congr fun _ => φ.subspace_hom_app_bot.symm⟩⟩,
    fun ⟨hA, a⟩ ⟨hB, b⟩ => ⟨Q.inf_mem hA hB, fun {j} => let ⟨x, hx⟩ := @a j; let ⟨y, hy⟩ := @b j
      ⟨_, (tendsto_subspace_inf hx hy).congr fun _ => (φ.subspace_hom_app_inf _ _).symm⟩⟩,
    fun ⟨hA, a⟩ ⟨hB, b⟩ => ⟨Q.sup_mem hA hB, fun {j} => let ⟨x, hx⟩ := @a j; let ⟨y, hy⟩ := @b j
      ⟨_, (tendsto_subspace_sup hx hy).congr fun _ => (φ.subspace_hom_app_sup _ _).symm⟩⟩,
    fun t _ ⟨hA, a⟩ => ⟨Q.map_mem t hA, let ⟨x, hx⟩ := a; ⟨_, (tendsto_subspace_matrix_map t hx).congr fun _ => (φ.app_map_eq t _).symm⟩⟩,
    fun t _ hB => let ⟨x, hx⟩ := hB.2; (mem_sequential_image_closure_iff (X := Sub.pullbackTensorValuation t ⟨_, hB.1⟩)).2
      ⟨_, (tendsto_subspace_matrix_comap t hx).congr fun _ => (φ.app_pullback_eq t _).symm⟩⟩

/-- Forms the subspace system consisting of sequential limits of image subspaces. -/
def sequentialImageClosureSystem : SubspaceSystem.{u} R := .ofSubspaceFamily Q.W (sequentialImageClosure φ) (sequential_image_closure_closed φ)

/-- Includes the system of sequential limits of image subspaces into the ambient system. -/
def closureInclusionHom : (sequentialImageClosureSystem φ).Hom Q.toSubspaceSystem :=
  ⟨fun _ _ => ⟨⟨⟨fun X => ⟨X.1, X.2.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Factors a homomorphism through the system formed from limits of sequences of its images. -/
def homToImageClosure : M.Hom (sequentialImageClosureSystem φ) where
  app ι _ :=
    { toFun A := ⟨_, mem_sequential_image_closure_iff.2 ⟨fun _ => A, tendsto_const_nhds⟩⟩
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

/-- Completeness of the sequential image closure follows when every Cauchy sequence of image subspaces converges in the ambient system. -/
theorem rel_complete_image_closure (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (relativeRankImageClosure φ).IsRelRankComplete := by
  refine rel_complete_of_cauchySeq_converges fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => valuation_limit_comparison φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have hL : Tendsto (fun n => (φ.app ι (A n), (closureInclusionHom φ).app ι (X n))) atTop (uniformity _) :=
    uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
      (ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)).mono fun n hn => (hA n).trans hn
  have hb : CauchySeq fun n => (closureInclusionHom φ).app ι (X n) := EMetric.cauchySeq_iff.2 (EMetric.cauchySeq_iff.1 hX :)
  obtain ⟨Y, hY⟩ := h ι A (by
    rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
    exact ((hL.comp tendsto_fst).uniformity_trans hb).uniformity_trans (hL.comp tendsto_snd).uniformity_symm)
  exact ⟨⟨Y.1, mem_sequential_image_closure_iff.2 ⟨A, hY⟩⟩,
    tendsto_iff_edist_tendsto_0.2 (tendsto_iff_edist_tendsto_0.1 (hY.congr_uniformity hL) :)⟩
end Closure

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def realUltralimit (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_real_ultralimit_of_bounded (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (realUltralimit 𝒰 a)) :=
  Ultrafilter.le_nhds_lim _

theorem real_ultralimit_const (c : ℝ≥0∞) : realUltralimit 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_real_ultralimit_of_bounded 𝒰 _) tendsto_const_nhds

theorem ultralimit_ennreal_add (a b : I → ℝ≥0∞) : realUltralimit 𝒰 (fun i => a i + b i) = realUltralimit 𝒰 a + realUltralimit 𝒰 b :=
  tendsto_nhds_unique (tendsto_real_ultralimit_of_bounded 𝒰 _) ((tendsto_real_ultralimit_of_bounded 𝒰 _).add (tendsto_real_ultralimit_of_bounded 𝒰 _))

variable (M : I → RelativeRankSubspaceSystem.{u} R)

/-- Computes the ultralimit of the directed relative ranks between corresponding components of two product subspaces. -/
def componentwiseUltralimitRel {ι : Type} [Fintype ι] (X Y : (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Sub ι) : ℝ≥0∞ :=
  realUltralimit 𝒰 fun i => (M i).rel ((exists_product_system_projection i).choose.app ι X) ((exists_product_system_projection i).choose.app ι Y)

theorem ultralimit_rel_assembled_subspaces (S T : ∀ i, (M i).toSubspaceSystem.Sub ι) :
    componentwiseUltralimitRel 𝒰 M (assembleSubspaces S) (assembleSubspaces T) = realUltralimit 𝒰 fun i => (M i).rel (S i) (T i) := by
  grind [componentwiseUltralimitRel]

/-- Equips the product system with the ultralimit of the componentwise relative ranks. -/
def ultraproductRelativeRankSystem : RelativeRankSubspaceSystem.{u} R := .ofSubspaceFamily _ (componentwiseUltralimitRel 𝒰 M) <|
  have H i := is_relative_rank_pullback (exists_product_system_projection (N := fun i => (M i).toSubspaceSystem) i).choose
  let U := realUltralimit 𝒰
  ⟨fun h => (congrArg U (funext fun i => (H i).1 h)).trans (real_ultralimit_const 𝒰 0), fun _ _ => congrArg U (funext fun i => (H i).2 _ _),
    fun h h' => (congrArg U (funext fun i => (H i).3 h h')).trans (ultralimit_ennreal_add 𝒰 _ _), fun _ _ _ => congrArg U (funext fun i => (H i).4 _ _ _)⟩
end Ultra

/-- Maps an object to its constant family in the corresponding product construction. -/
def diagonalEmbedding (𝒰 : Ultrafilter ℕ) (M : RelativeRankSubspaceSystem.{u} R) : M.toSubspaceSystem.Hom (ultraproductRelativeRankSystem 𝒰 fun _ => M).toSubspaceSystem :=
  Hom.productHom fun _ => Hom.identityHom M.toSubspaceSystem

theorem diagonal_embedding_preserves_rel (𝒰 : Ultrafilter ℕ) (M : RelativeRankSubspaceSystem.{u} R) (A B : M.toSubspaceSystem.Sub ι) :
    (ultraproductRelativeRankSystem 𝒰 fun _ => M).rel ((diagonalEmbedding 𝒰 M).app ι A) ((diagonalEmbedding 𝒰 M).app ι B) = M.rel A B :=
  (ultralimit_rel_assembled_subspaces 𝒰 _ (fun _ => A) fun _ => B).trans (real_ultralimit_const 𝒰 _)

/-- A Cauchy sequence in the diagonal copy converges to the ultraproduct subspace represented by that sequence. -/
theorem tendsto_diagonal_of_cauchySeq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : RelativeRankSubspaceSystem.{u} R}
    {A : ℕ → M.toSubspaceSystem.Sub ι} (hA : CauchySeq A) :
    Tendsto (fun n => (diagonalEmbedding 𝒰 M).app ι (A n)) atTop
      (𝓝 (assembleSubspaces A)) := by
  obtain ⟨b, hb, hb0⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' hb0 fun n => (congrArg₂ (· + ·) (ultralimit_rel_assembled_subspaces 𝒰 _ (fun _ => A n) A)
    (ultralimit_rel_assembled_subspaces 𝒰 _ A fun _ => A n)).trans_le ?_)
  rw [← ultralimit_ennreal_add]
  exact le_of_tendsto (tendsto_real_ultralimit_of_bounded 𝒰 _) (h𝒰 ((eventually_ge_atTop n).mono fun i hi => hb n i n le_rfl hi))

end Shukta.RelativeRankTheory
open MeasureTheory
open scoped BigOperators
namespace Shukta

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle_bound (A B C : M.toSubspaceSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  apply RelativeRankTheory.rel_triangle_bound
theorem rel_inf_inf_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  apply RelativeRankTheory.rel_inf_inf_le
theorem rel_sup_sup_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  apply RelativeRankTheory.rel_sup_sup_le
theorem rel_image_le_of_val_control (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  apply RelativeRankTheory.rel_image_le_of_val_control
theorem rel_matrix_comap_le (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.pullbackTensorValuation t) (B.pullbackTensorValuation t) ≤ M.rel A B := by
  apply RelativeRankTheory.rel_matrix_comap_le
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
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (RelativeRankTheory.exists_limit_of_valuation_cauchy h (RelativeRankTheory.cauchySeq_iff_eventually_rel_le.2 hA)).imp
    fun _ => RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.1
theorem rel_complete_of_cauchySeq_converges {M : RelativeRankSubspaceSystem.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.IsRelRankComplete :=
  RelativeRankTheory.rel_complete_of_cauchySeq_converges fun ι _ A hA =>
    (h ι A (RelativeRankTheory.cauchySeq_iff_eventually_rel_le.1 hA)).imp fun _ => RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.2
/-- Extends the given data from the dense image to the ambient construction. -/
theorem _root_.Shukta.SubspaceSystem.Hom.HasRelativeRankDenseRange.extendFromDenseImage {M : SubspaceSystem.{u} R} {N P : CompleteRelativeRankSystem.{u} R} {φ : M.Hom N.toSubspaceSystem}
    (hφ : SubspaceSystem.Hom.HasRelativeRankDenseRange (N := N.toRelativeRankSubspaceSystem) φ) (ψ : M.Hom P.toSubspaceSystem) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubspaceSystem.Hom P.toSubspaceSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B :=
  RelativeRankTheory.exists_unique_extension_of_dense hφ h
theorem rel_matrix_image_sup_eq_preimage (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι M.toSubspaceSystem.admissibleEndomorphismAlgebra)
    (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) : M.rel (A.endomorphismMatrixImage t ⊔ B) B = M.rel A (B.endomorphismMatrixPreimage t) := by
  rw [RelativeRankTheory.rel_sup_right_eq, RelativeRankTheory.rel_matrix_image_eq_matrix_preimage]
theorem rel_product_eq_sum (M : RelativeRankSubspaceSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toSubspaceSystem.Sub ι) :
    M.rel (SubspaceSystem.Sub.indexedSubspaceProduct A) (SubspaceSystem.Sub.indexedSubspaceProduct B) = ∑ j, M.rel (A j) (B j) := by
  apply RelativeRankTheory.rel_product_eq_sum
/-- Every relative-rank system has a relative-rank-preserving homomorphism with dense range into a complete system. -/
theorem exists_rel_completion_with_dense_range (M : RelativeRankSubspaceSystem.{u} R) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem), SubspaceSystem.Hom.HasRelativeRankDenseRange (N := N.toRelativeRankSubspaceSystem) φ ∧
      ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, ψ, hs, hr⟩ := exists_relative_rank_realization _ (RelativeRankTheory.rel_complete_image_closure (RelativeRankTheory.diagonalEmbedding (.of atTop) M)
    fun ι _ A hA => ⟨_, RelativeRankTheory.tendsto_diagonal_of_cauchySeq (Ultrafilter.of_le _) (by
      simpa only [RelativeRankTheory.cauchySeq_iff_eventually_rel_le, RelativeRankTheory.diagonal_embedding_preserves_rel] using hA)⟩)
  refine ⟨N, ψ.comp (RelativeRankTheory.homToImageClosure _), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (RelativeRankTheory.diagonal_embedding_preserves_rel _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  exact (RelativeRankTheory.valuation_limit_comparison _ X hε).imp fun _ => (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt
theorem exists_relative_rank_completion (M : RelativeRankSubspaceSystem.{u} R) : ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  (exists_rel_completion_with_dense_range M).imp fun _ ⟨φ, _, h⟩ => ⟨φ, h⟩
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
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ => rel_le_of_le_of_ge _ le_top bot_le)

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

theorem strictMono_relative_rank_to_bot : StrictMono (presentationRank : M.toSubspaceSystem.Sub ι → ℝ) := fun A B hAB => by
  rw [rank_eq_rel_add_rank_of_le hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (relative_rank_ne_top B A)]

/-- An increasing sequence of subspaces has an upper bound whose rank is the limit of their ranks. -/
theorem exists_upper_bound_with_rank_limit (A : ℕ → M.toSubspaceSystem.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => presentationRank (A n)) atTop (𝓝 (presentationRank B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (iSup_relative_rank_ne_top A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (rank_eq_rel_add_rank_of_le (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

/-- A decreasing sequence of subspaces has a lower bound whose rank is the limit of their ranks. -/
theorem exists_lower_bound_with_rank_limit (A : ℕ → M.toSubspaceSystem.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => presentationRank (A n)) atTop (𝓝 (presentationRank B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (iSup_relative_rank_ne_top (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => rank_eq_rel_add_rank_of_le (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def ultralimitRelativeValuation : ContinuousValuedLattice (M.toSubspaceSystem.Sub ι) where
  val := presentationRank
  val_sup_add_val_inf := rank_sup_add_rank_inf
  strict := strictMono_relative_rank_to_bot
  up A h _ := exists_upper_bound_with_rank_limit A h
  down A h _ := exists_lower_bound_with_rank_limit A h

theorem rank_eq_rank_add_inf_of_rel_eq {A K : M.toSubspaceSystem.Sub ι} {A' : M.toSubspaceSystem.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    presentationRank A = presentationRank A' + presentationRank (A ⊓ K) := by
  simpa only [presentationRank, h] using rank_eq_rel_toReal_add_rank_inf A K
end CompleteRelativeRankSystem

/-- The supremum of the individual column images equals the matrix image of the product of the assigned unit subspaces. -/
theorem iSup_column_images_eq_product_map {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.localFiltrationBoxDefect (fun k => t k i) (U i)).1 =
      ((Sub.indexedSubspaceProduct U).map (Matrix.of fun k p => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_subspace_vector_image.1 hx
    refine mem_subspace_map.2 ⟨fun p => if p.2 = i then w else 0, mem_indexed_subspace_product.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [generated_subspace_action_apply, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (mem_subspace_vector_image.2 ⟨x ((), i), mem_indexed_subspace_product.1 hx i, rfl⟩) using 1
    ext k
    simp [generated_subspace_action_apply, Fintype.sum_prod_type]

section CompleteLatticeMapLaws
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : BoundedLatticeHom L L')
  (statusFlagWeight : ∀ a, val (f a) = val a)
include statusFlagWeight

theorem rank_preserving_map_iSup {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (ContinuousValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono f).le_map_iSup ?_).symm
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_sup_val_approx (fun i : PLift J => a i.down) hε
  rw [iSup_plift_down] at hs
  have := ContinuousValuedLattice.val_le_val_of_le ((map_finset_sup f s fun i : PLift J => a i.down).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down))
  grind

theorem rank_preserving_map_iInf {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine ContinuousValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono f).map_iInf_le ?_
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_inf_val_approx (fun i : PLift J => a i.down) hε
  rw [iInf_plift_down] at hs
  have := ContinuousValuedLattice.val_le_val_of_le ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down).trans_eq
    (map_finset_inf f s fun i : PLift J => a i.down).symm)
  grind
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
theorem rank_limit_of_monotone_subspaces (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => subspaceRank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => subspaceRank (a n)) atTop (𝓝 (subspaceRank b)) :=
  RelativeRankTheory.exists_upper_bound_with_rank_limit a h
/-- A decreasing subspace sequence has a lower bound realizing the limit of its ranks. -/
theorem rank_limit_of_antitone_subspaces (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => subspaceRank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => subspaceRank (a n)) atTop (𝓝 (subspaceRank b)) :=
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
  RelativeRankTheory.rank_eq_rank_add_inf_of_rel_eq (RelativeRankTheory.rel_matrix_map_eq_comap _ t A ⊥)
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
  rw [subspaceRank, ← SubspaceSystem.Sub.indexed_subspace_product_bot, RelativeRankTheory.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ => relative_rank_ne_top _ _]
  rfl
theorem subspace_rank_pow_eq_card_mul (U : M.Sub Unit) : subspaceRank (U.pow ι : M.Sub ι) = Fintype.card ι * subspaceRank U := by
  rw [subspaceRank, ← SubspaceSystem.Sub.subspace_coordinate_power_bot, RelativeRankTheory.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl
theorem subspace_rank_matrix_map_le (t : Matrix κ ι R) (A : M.Sub ι) : subspaceRank (A.map t : M.Sub κ) ≤ subspaceRank A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (rank_eq_matrix_image_add_kernel t A).symm
theorem rank_eq_endomorphism_image_add_kernel (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A : M.Sub ι) :
    subspaceRank A = subspaceRank (A.endomorphismImage f : M.Sub ι) + subspaceRank (A ⊓ SubspaceSystem.Sub.endomorphismPreimage f ⊥) :=
  RelativeRankTheory.rank_eq_rank_add_inf_of_rel_eq (RelativeRankTheory.rel_endomorphism_image_eq_preimage _ f A ⊥)
private theorem point_valuation_dist_le_sqrt_rank_dist {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : ContinuousValuedLattice.valuationDistance C D ≤ ContinuousValuedLattice.valuationDistance A B := by
  simp [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, ← rel_toReal_eq_lattice_rel]
  gcongr <;> simp [relative_rank_ne_top, *]
theorem lattice_dist_matrix_map_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ContinuousValuedLattice.valuationDistance (A.map t : M.Sub κ) (B.map t) ≤ ContinuousValuedLattice.valuationDistance A B :=
  point_valuation_dist_le_sqrt_rank_dist (M.rel_image_le_of_val_control t A B) (M.rel_image_le_of_val_control t B A)
theorem lattice_dist_matrix_comap_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    ContinuousValuedLattice.valuationDistance (A.pullbackTensorValuation t : M.Sub ι) (B.pullbackTensorValuation t) ≤ ContinuousValuedLattice.valuationDistance A B :=
  point_valuation_dist_le_sqrt_rank_dist (M.rel_matrix_comap_le t A B) (M.rel_matrix_comap_le t B A)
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
    (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => t k i) (U i) : M.Sub κ) =
    (SubspaceSystem.Sub.indexedSubspaceProduct U).map (Matrix.of fun k p => t k p.2) :=
  Subtype.ext (by rw [coe_subspace_iSup_of_finite]
                  exact RelativeRankTheory.iSup_column_images_eq_product_map t U)
theorem rank_pow_sub_le_card_mul (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp [lattice_val_eq_subspace_rank, subspace_rank_pow_eq_card_mul, mul_sub]
/-- Replicates each step of a unit-coordinate filtration over the specified finite coordinate type. -/
def replicateFiltration (ι : Type) [Fintype ι] (x : M.F) : ValuedFiltration (M.Sub ι) :=
  ValuedFiltration.mapValuationControlled ⟨SubspaceSystem.Sub.pow ι, fun _ _ => SubspaceSystem.Sub.subspace_coordinate_power_mono⟩ (Fintype.card ι) rank_pow_sub_le_card_mul SubspaceSystem.Sub.subspace_coordinate_power_top
    SubspaceSystem.Sub.subspace_coordinate_power_bot x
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
theorem rank_preserving_hom_lattice_rel (A B : M.Sub ι) :
    ContinuousValuedLattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ContinuousValuedLattice.rel A B := by
  simp only [ContinuousValuedLattice.rel, ← SubspaceSystem.Hom.subspace_hom_app_inf, lattice_val_eq_subspace_rank, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal_lattice_rel, rel_eq_ofReal_lattice_rel, h.rank_preserving_hom_lattice_rel]
theorem valuationDistance (A B : M.Sub ι) : ContinuousValuedLattice.valuationDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ContinuousValuedLattice.valuationDistance A B := by
  simp [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, h.rank_preserving_hom_lattice_rel]
theorem app_le_app_iff_of_order_reflecting {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e => ContinuousValuedLattice.le_of_rel_nonpos ((h.rank_preserving_hom_lattice_rel A B).symm.trans (ContinuousValuedLattice.rel_eq_zero_of_le e)).le, (φ.mono ·)⟩
theorem injective_app_of_rank_preserving : Function.Injective (φ.app ι) :=
  fun _ _ e => le_antisymm (h.app_le_app_iff_of_order_reflecting.1 e.le) (h.app_le_app_iff_of_order_reflecting.1 e.ge)
theorem totalValuation : N.totalValuation = M.totalValuation := by simpa [RankedSubspaceSystem.totalValuation] using h Unit ⊤
theorem rank_preserving_hom_app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  RelativeRankTheory.rank_preserving_map_iSup (φ.app ι) (fun A => h ι A) A
theorem rank_preserving_hom_app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  RelativeRankTheory.rank_preserving_map_iInf (φ.app ι) (fun A => h ι A) A
end IsRankPreservingHom
theorem rank_preserving_of_rel_preserving {M N : RankedSubspaceSystem.{u} R} {φ : M.toSubspaceSystem.Hom N.toSubspaceSystem}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : IsRankPreservingHom φ :=
  fun ι _ A => by simpa [subspaceRank] using congrArg ENNReal.toReal (h ι A ⊥)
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
  subspaceRank : ∀ g ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) ((hom g).app ι S) = RankedSubspaceSystem.subspaceRank S
namespace SubspaceSystemAction
variable {G : Type} [Group G] (a : SubspaceSystemAction G M)
theorem group_hom_is_rank_preserving (g : G) : IsRankPreservingHom (a.hom g) := a.subspaceRank g
/-- Acts on a filtration by applying the given subspace maps to its steps. -/
def actOnFiltration2 (g : G) (x : M.F) : M.F := mapFiltration (a.hom g) (a.subspaceRank g Unit) x
@[simp] theorem filtration_action_step2 (g : G) (x : M.F) (c : ℝ) :
    (a.actOnFiltration2 g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem filtration_action_one2 (x : M.F) : a.actOnFiltration2 1 x = x :=
  ValuedFiltration.ext <| funext fun _ => a.one Unit _
theorem filtration_action_mul2 (g h : G) (x : M.F) : a.actOnFiltration2 (g * h) x = a.actOnFiltration2 g (a.actOnFiltration2 h x) :=
  ValuedFiltration.ext <| funext fun _ => a.mul g h Unit _
@[reducible] def quotientAction : MulAction G M.F where
  smul := a.actOnFiltration2
  one_smul := a.filtration_action_one2
  mul_smul := a.filtration_action_mul2
theorem filtration_action_convolution (g : G) (x y : M.F) : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y :=
  map_filtration_convolution _ _ x y
def pullbackTensorValuation {H : Type} [Group H] (f : H →* G) : SubspaceSystemAction H M := ⟨a.toSubspaceSystemAction.pullbackTensorValuation f, fun h => a.subspaceRank (f h)⟩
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
    ← rel_matrix_map_eq_comap, RelativeRankTheory.direct_sum_map_inl, RelativeRankTheory.direct_sum_map_inr]
end RelativeRankSubspaceSystem

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_rank_direct_sum (A : M.Sub ι) (B : M.Sub κ) : subspaceRank (A.degree_direct_sum_of_generated B : M.Sub (ι ⊕ κ)) = subspaceRank A + subspaceRank B := by
  simp [subspaceRank, ← SubspaceSystem.Sub.generated_direct_sum_bot_bot, RelativeRankSubspaceSystem.rel_direct_sum_direct_sum, ENNReal.toReal_add, relative_rank_ne_top]

theorem subspace_rank_nonneg (A : M.Sub ι) : 0 ≤ subspaceRank A := ENNReal.toReal_nonneg

theorem subspace_rank_mono {A B : M.Sub ι} (h : A ≤ B) : subspaceRank A ≤ subspaceRank B := strictMono_subspace_rank.monotone h

theorem eq_of_le_of_rank_ge {A B : M.Sub ι} (h : A ≤ B) (h' : subspaceRank B ≤ subspaceRank A) : A = B :=
  h.eq_of_not_lt fun hl => (strictMono_subspace_rank hl).not_ge h'

theorem rel_toReal_eq_rank_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = subspaceRank A - subspaceRank B :=
  eq_sub_of_add_eq (RelativeRankTheory.rank_eq_rel_add_rank_of_le h).symm

theorem valuation_distance_eq_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : ContinuousValuedLattice.valuationDistance A B = subspaceRank A - subspaceRank B := by
  simp [ContinuousValuedLattice.valuationDistance, h, lattice_val_eq_subspace_rank]

/-- The sum of lattice distances between matrix images and between kernel intersections is bounded by the original distance. -/
theorem lattice_dist_map_add_kernel_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ContinuousValuedLattice.valuationDistance (A.map t : M.Sub κ) (B.map t) +
      ContinuousValuedLattice.valuationDistance (A ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) (B ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) ≤ ContinuousValuedLattice.valuationDistance A B := by
  simp [ContinuousValuedLattice.valuationDistance, lattice_val_eq_subspace_rank, ← SubspaceSystem.Sub.subspace_map_sup, inf_inf_inf_comm]
  linarith [rank_eq_matrix_image_add_kernel t (A ⊔ B), rank_eq_matrix_image_add_kernel t (A ⊓ B), subspace_rank_mono (SubspaceSystem.Sub.matrix_map_inf_le t A B),
    subspace_rank_mono (M := M) (sup_le (inf_le_inf_right (SubspaceSystem.Sub.pullbackTensorValuation t ⊥) (le_sup_left (b := B)))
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

theorem endomorphism_image_mono f {A B : M.Sub ι} (h : A ≤ B) : A.endomorphismImage f ≤ B.endomorphismImage f :=
  (endomorphism_image_preimage_gc f).monotone_l h

theorem endomorphism_image_neg f (A : M.Sub ι) : A.endomorphismImage (-f) = A.endomorphismImage f := by
  refine ext fun y ↦ ?_
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i
                                                                        simp⟩

theorem endomorphism_image_top_mul_le (f g : M.admissibleEndomorphismAlgebra) :
    (⊤ : M.Sub ι).endomorphismImage (f * g) ≤ (⊤ : M.Sub ι).endomorphismImage f :=
  (endomorphism_image_mul f g ⊤).trans_le (endomorphism_image_mono f le_top)

theorem endomorphism_image_top_eq_bot_iff {f} : (⊤ : M.Sub Unit).endomorphismImage f = ⊥ ↔ f = 0 := by
  refine ⟨fun h ↦ Subtype.ext (LinearMap.ext fun w ↦ ?_), fun h ↦ h ▸ endomorphism_image_zero _⟩
  exact congrFun (mem_subspace_bot_iff.1 (subspace_le_iff_mem_imp.1 h.le _ (mem_endomorphism_image_iff.2 ⟨fun _ : Unit ↦ w, mem_subspace_top _, rfl⟩))) ()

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
  · exact mem_subspace_bot_iff.2 (funext fun i ↦
      (idempotent_fixes_image_coordinate he hx.1 i).symm.trans (orthogonal_endomorphism_kills_image h hx.2 i))

theorem inf_endomorphism_kernel_eq_bot {f} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ endomorphismPreimage f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (subspace_le_iff_mem_imp.2 fun x hx ↦ mem_subspace_bot_iff.2 (funext fun i ↦ hf ?_))
  simpa using congrFun hx.2 i

/-- A total relation with zero output over zero input is the graph of an admissible endomorphism. -/
theorem exists_admissible_endomorphism_of_graph (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.admissibleEndomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy ↦ by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp_all)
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
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem endomorphism_graph_map_inl_top f : (chosenEndomorphismGraph f).map (reindexMatrix R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (subspace_le_iff_mem_imp.2 fun y _ ↦
    mem_map_reindex_matrix.2 ⟨Sum.elim y fun _ ↦ f.1 (y ()), mem_linear_graph_iff.2 rfl, rfl⟩)

theorem graph_inf_map_inl_eq_sub_kernel f g :
    (chosenEndomorphismGraph f ⊓ chosenEndomorphismGraph g).map (reindexMatrix R Sum.inl) = (⊥ : M.Sub Unit).endomorphismPreimage (f - g) := by
  refine ext fun y ↦ ?_
  rw [mem_map_reindex_matrix, mem_endomorphism_preimage_iff, mem_subspace_bot_iff]
  simp [mem_linear_graph_iff]
  constructor
  · aesop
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
    have h0 := congrFun hx.2 ()
    have h1 := mem_linear_graph_iff.1 (subspace_le_iff_mem_imp.1 h _ hx.1)
    aesop
  rw [rank_eq_matrix_image_add_kernel (reindexMatrix R inl) G, hk, subspace_rank_bot, add_zero]

theorem endomorphism_graph_rank_eq_unit_rank (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : subspaceRank (M := M) (chosenEndomorphismGraph f) = M.totalValuation := by
  rw [← rank_graph_subspace_map_inl (le_refl (chosenEndomorphismGraph f)), endomorphism_graph_map_inl_top]
  rfl

open Sum in
/-- A relation and its input projection of full unit rank determine an admissible endomorphism. -/
theorem exists_endomorphism_of_full_rank_graph (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : subspaceRank (Γ.map (reindexMatrix R inl) : M.Sub Unit) = M.totalValuation)
    (h₂ : subspaceRank Γ = M.totalValuation) : ∃ f : M.toSubspaceSystem.admissibleEndomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have hKernelCondition : Γ ⊓ pullbackTensorValuation (reindexMatrix R inl) (⊥ : M.Sub Unit) = ⊥ :=
    (eq_of_le_of_rank_ge bot_le (by rw [subspace_rank_bot]
                                    linarith [rank_eq_matrix_image_add_kernel (reindexMatrix R inl) Γ])).symm
  refine exists_admissible_endomorphism_of_graph (M := M.toSubspaceSystem) Γ (fun w ↦ ?_) (fun x hx h0 ↦ ?_)
  · obtain ⟨x, hx, hxw⟩ := mem_map_reindex_matrix.1 (subspace_le_iff_mem_imp.1
      (eq_of_le_of_rank_ge le_top h₁.ge).ge _ (mem_subspace_top fun _ : Unit ↦ w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := subspace_le_iff_mem_imp.1 hKernelCondition.le x
      (mem_subspace_inf_iff.2 ⟨hx, mem_pullback_reindex_matrix.2 (mem_subspace_bot_iff.2 (funext fun _ ↦ h0))⟩)
    simp_all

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
    exact ⟨N, fun m hm n hn ↦ by simp [graph_dist_eq_rank_image_sub]
                                 linarith [hN m hm n hn]⟩
  have hm : subspaceRank (⊤ : M.Sub Unit) = M.totalValuation := rfl
  have hd' : ∀ n, M.totalValuation - subspaceRank (Γ.map (reindexMatrix R Sum.inl) : M.Sub Unit) ≤
      ContinuousValuedLattice.valuationDistance (L := M.Sub (Unit ⊕ Unit)) (chosenEndomorphismGraph (f n)) Γ := fun n ↦ by
    have h1 := lattice_dist_matrix_map_le (reindexMatrix R Sum.inl) (chosenEndomorphismGraph (f n)) Γ
    rw [endomorphism_graph_map_inl_top, valuation_distance_eq_sub_of_le le_top] at h1
    linarith
  obtain ⟨g, hg⟩ := exists_endomorphism_of_full_rank_graph Γ (le_antisymm (subspace_rank_mono le_top) (by linarith [ge_of_tendsto' hΓ hd'])) (by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ (fun n ↦ by simpa [lattice_val_eq_subspace_rank, endomorphism_graph_rank_eq_unit_rank] using ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance (chosenEndomorphismGraph (f n)) Γ))])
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
  simp [ValuedFiltration.slopeMeasure, replicate_filtration_joint_measure]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem replicate_filtration_first_moment (x : M.F) : (replicateFiltration ι x).slopeMoment = Fintype.card ι * x.slopeMoment := by
  simp [ValuedFiltration.slopeMoment, replicate_filtration_slope_measure, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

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
  aesop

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
  simp only [replicate_filtration_slope_measure]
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
      simp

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
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_endomorphism_image_iff.1 hy
  rw [mem_subspace_pullback] at hz ⊢
  have hc : generated_subspace_action _ t (fun i ↦ e.1 (z i)) = fun k ↦ e.1 (generated_subspace_action _ t z k) := by
    funext k
    simp [generated_subspace_action_apply]
  rw [hc]
  exact subspace_le_iff_coe_le.1 hS' (mem_endomorphism_image_iff.2 ⟨_, hz, rfl⟩)

open ValuedFiltration in
/-- Compatibility of the generators with opposite filtrations extends to every generated subspace after replication. -/
theorem replicated_compatibility_of_generated {x x' : M.F} (h : IsOppositeFiltration x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, IsSplitElement x x' U)
    {S : M.Sub ι} (hS : IsGeneratedSubspace 𝒰 ι S) : IsSplitElement (replicateFiltration ι x) (replicateFiltration ι x') S := by
  induction hS with
  | @gen U hU => rw [replicate_filtration_unit, replicate_filtration_unit]
                 simp_all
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
  exact ⟨φ, fun ι _ A ↦ by rw [hφ]
                           exact EndomorphismRankCalculus.rank_endomorphism_image_of_injective hl.injective A, hφ⟩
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
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem product_subspace_map_kronecker (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.indexedSubspaceProduct Y).map (matrixWithIdentityFactor J t) = Sub.indexedSubspaceProduct fun j ↦ (Y j).map t := by
  ext x
  simp [mem_indexed_subspace_product, matrix_identity_factor_action]
  refine ⟨fun ⟨y, hy, e⟩ j ↦ ⟨_, hy j, e ▸ rfl⟩, fun h ↦ ?_⟩
  choose y hy hyx using h
  exact ⟨fun p ↦ y p.2 p.1, hy, funext fun p ↦ congrFun (hyx p.2) p.1⟩

theorem product_subspace_comap_kronecker (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.indexedSubspaceProduct Y).pullbackTensorValuation (matrixWithIdentityFactor J t) = Sub.indexedSubspaceProduct fun j ↦ (Y j).pullbackTensorValuation t := by
  ext x
  simp [mem_indexed_subspace_product, matrix_identity_factor_action]


theorem subspace_pow_sum (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).degree_direct_sum_of_generated (U.pow κ) := by
  ext x
  simp [mem_subspace_coordinate_power, mem_subspace_direct_sum]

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
  aesop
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
  simp [mem_unit_padded_product_iff, Sub.mem_replicate_subspace_iff, mem_subspace_coordinate_power, mem_indexed_subspace_product]
  aesop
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
    aesop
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
  rw [RelativeRankSubspaceSystem.rel_sup_right_eq, RelativeRankSubspaceSystem.rel_eq_of_inf_eq _ (by rw [inf_inf_inf_comm, inf_idem, inf_assoc]), rel_toReal_eq_rank_sub_of_le (inf_le_inf_left _ h)]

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
      exact ⟨B, fun n ↦ by simp_all, by simpa using Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (iSup_ne_top_of_smul_iSup_ne_top hc hs)
      exact ⟨B, fun n ↦ by simp_all, by simpa using Tendsto.const_mul h₂ (by simp)⟩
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
      refine ⟨subquotientProject hBA X, fun n ↦ ?_, ?_⟩ <;> simp only [subquotient_lift_project_eq_clamp]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ ↦ zero_le)
          fun n ↦ le_add_self.trans_eq (M.rel_add (hle n) (sup_le inf_le_left ((replicated_lower_le_subquotient_lift (S 0)).trans (M.strict (h₁ 0))))).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n ↦ subquotientLift (S n)) (fun m n hmn ↦ subquotient_lift_le_iff.mpr (hS hmn)) hs
      have hle n : X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι ≤ subquotientLift (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (replicated_lower_le_subquotient_lift _)
      refine ⟨subquotientProject hBA X, fun n ↦ ?_, ?_⟩ <;> simp only [subquotient_lift_project_eq_clamp]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ ↦ zero_le)
          fun n ↦ le_self_add.trans_eq (M.rel_add (le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (subquotient_lift_le_replicated_upper _)))) (hle n)).symm
  fin := by
    have e (C : M.toSubspaceSystem.Sub κ) : reindexSubspace (Equiv.punitProd κ).symm C = C.replicateSubspace Unit := by
      ext x
      rw [mem_reindexed_subspace_iff, Sub.mem_replicate_subspace_iff]
      aesop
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
    Sub.indexedSubspaceProduct fun j ↦ C.c j.castSucc := Sub.indexed_subspace_product_mono C.chain_succ_le_castSucc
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
private theorem FiniteSubspaceChain.graded_lift_le_upper_product (C : M.FiniteSubspaceChain) {ι} [Fintype ι] S :
    C.gradedAmbientRepresentative S ≤ (SubspaceSystem.Sub.indexedSubspaceProduct fun j ↦ C.c j.castSucc).replicateSubspace ι := by
  rw [← RankedSubquotientCalculus.unit_product_pow_eq_replicate]
  exact RankedSubquotientCalculus.unit_padded_product_mono fun j ↦ sup_le inf_le_right (SubspaceSystem.Sub.subspace_coordinate_power_mono (C.chain_succ_le_castSucc j))
private theorem FiniteSubspaceChain.lift_project_graded_carrier (C : M.FiniteSubspaceChain) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteRelativeRankSystem.lift (CompleteRelativeRankSystem.transportData C.chain_lower_product_le_upper (relative_rank_ne_top _ _) (C.gradedAmbientRepresentative S)) = C.gradedAmbientRepresentative S :=
  RankedSubquotientCalculus.subquotient_lift_project_of_mem_Icc (C.lower_product_le_graded_lift S) (C.graded_lift_le_upper_product S)
open RankedSubquotientCalculus in
private theorem FiniteSubspaceChain.graded_carrier_rel_eq_rank (C : M.FiniteSubspaceChain) {ι} [Fintype ι] S :
    (M.rel (C.gradedAmbientRepresentative S) ((SubspaceSystem.Sub.indexedSubspaceProduct fun j ↦ C.c j.succ).replicateSubspace ι)).toReal = subspaceRank S := by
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
private theorem FiniteSubspaceChain.lift_graded_subspace_eq_product (C : M.FiniteSubspaceChain) {ι} [Fintype ι] S :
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
  simp [RankedSubquotientCalculus.direct_sum_clamp_eq_clamp_direct_sum, SubspaceSystem.Sub.mem_subspace_direct_sum, forall_and]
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

theorem lifted_subspace_inf (S T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep (S ⊓ T) = strictThresholdStep S ⊓ strictThresholdStep T := (congrArg _ (CompleteRelativeRankSystem.ranked_lift_inf S T)).trans (OrderIso.map_inf _ _ _)

theorem lifted_subspace_sup (S T : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep (S ⊔ T) = strictThresholdStep S ⊔ strictThresholdStep T := (congrArg _ (CompleteRelativeRankSystem.ranked_lift_sup S T)).trans (OrderIso.map_sup _ _ _)

theorem lift_map_eq_map_sup_bot (t : Matrix κ ι R) (S : (M.unitSubquotientSystem b a h).Sub ι) :
    strictThresholdStep (S.map t : (M.unitSubquotientSystem b a h).Sub κ) = (strictThresholdStep S).map t ⊔ b.pow κ := by
  rw [strictThresholdStep, OrderIso.symm_apply_eq, OrderIso.map_sup, insert_unit_coordinate_matrix_map, insert_unit_coordinate_eq_ranked_lift, insert_unit_coordinate_pow]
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

theorem unit_order_iso_clamp_eq_projection [Fact (b ≤ a)] (S : M.Sub Unit) :
    unitSubquotientOrderIso h (ValuedFiltration.intervalProjection b a S) = unitSubquotientProjection h Unit S := by
  apply injective_lifted_subspace
  show strictThresholdStep (unitSubquotientProjection h Unit (S ⊓ a ⊔ b)) = _
  rw [lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, subspace_pow_unit_eq, subspace_pow_unit_eq, 
    inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

/-- Projecting a filtration to the subquotient is equivalent to clamping it to the interval and transporting it through the order isomorphism. -/
theorem project_filtration_eq_interval_transport [Fact (b ≤ a)] (x : M.F) : projectFiltrationToSubquotient h x =
    ValuedFiltration.mapValuationPreserving ⟨unitSubquotientOrderIso h, (unitSubquotientOrderIso h).monotone⟩ unit_interval_order_iso_preserves_val (unitSubquotientOrderIso h).map_top (ValuedFiltration.transportData b a x) :=
  ValuedFiltration.eq_of_step_eq_on_dense dense_univ fun c _ ↦ (unit_order_iso_clamp_eq_projection _).symm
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
    refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ by simp_all⟩
    simpa using congrFun hx (e.symm i)
  have htop : map (M := M.toSubspaceSystem) (reindexMatrix R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp 
    exact ⟨y ∘ e.symm, by aesop⟩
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
  (Sub.indexedSubspaceProduct Y).pullbackTensorValuation (reindexMatrix R fun p ↦ (p.1, (), p.2))

theorem mem_unit_padded_product_iff {Y : J → M.Sub ι} {x} :
    x ∈ (unitPaddedProduct Y).1 ↔ ∀ j, (fun i ↦ x (i, (), j)) ∈ (Y j).1 :=
  Sub.mem_pullback_reindex_matrix.trans Sub.mem_indexed_subspace_product

private theorem unit_padded_product_eq_reindex_map (Y : J → M.Sub ι) :
    unitPaddedProduct Y = (Sub.indexedSubspaceProduct Y).map (reindexMatrix R fun q ↦ (q.1, q.2.2)) := by
  classical
  exact (Sub.subspace_map_eq_pullback_inverse ((reindex_matrix_mul _ _).trans reindex_matrix_id) ((reindex_matrix_mul _ _).trans reindex_matrix_id) _).symm


theorem unit_padded_product_inf (Y Z : J → M.Sub ι) : unitPaddedProduct (fun j ↦ Y j ⊓ Z j) = unitPaddedProduct Y ⊓ unitPaddedProduct Z := by
  simp [unitPaddedProduct, Sub.indexed_subspace_product_inf, Sub.subspace_pullback_inf]

theorem unit_padded_product_sup (Y Z : J → M.Sub ι) : unitPaddedProduct (fun j ↦ Y j ⊔ Z j) = unitPaddedProduct Y ⊔ unitPaddedProduct Z := by
  simp [unit_padded_product_eq_reindex_map, Sub.indexed_subspace_product_sup, Sub.subspace_map_sup]

open Sub in
theorem replicate_product_eq_unit_padded_pow (U : J → M.Sub Unit) : (indexedSubspaceProduct U).replicateSubspace ι = unitPaddedProduct fun j ↦ (U j).pow ι := by
  ext x
  simp [mem_replicate_subspace_iff, mem_indexed_subspace_product, mem_unit_padded_product_iff, mem_subspace_coordinate_power]
  aesop



theorem hom_app_unit_padded_product (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (unitPaddedProduct Y) = unitPaddedProduct fun j ↦ φ.app ι (Y j) := by
  simp [unitPaddedProduct, φ.app_pullback_eq, Hom.subspace_hom_app_indexed_product]

def limitComparison (X : M.Sub (ι × Unit)) := X.pullbackTensorValuation (reindexMatrix R Prod.fst)

theorem mem_drop_unit_coordinate_iff {X : M.Sub (ι × Unit)} {x} :
    x ∈ (limitComparison X).1 ↔ (fun p ↦ x p.1) ∈ X.1 := Sub.mem_pullback_reindex_matrix





theorem drop_unit_coordinate_replicate (U : M.Sub Unit) : limitComparison (U.replicateSubspace ι) = U.pow ι := by
  ext x
  simp [mem_drop_unit_coordinate_iff, Sub.mem_replicate_subspace_iff, Sub.mem_subspace_coordinate_power]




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
end
