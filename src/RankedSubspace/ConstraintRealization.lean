module

public import Filtration.Valued.MeasuredCells
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings

/-! Builds ranked subspace prerealizations from finite derivations involving formal constraint nodes and matrix operations. -/

section
@[expose] public section

noncomputable section
namespace Shukta.SubspaceCongruenceQuotient
open SubspaceSystem Function Set
universe u

variable {R : Type} [CommRing R]

/-- Represents a formal output coordinate obtained by applying a subspace relation to a finite family of previously constructed terms. -/
inductive ConstraintTerm (M : SubspaceSystem.{u} R) : Type u
  | formalOutput (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → ConstraintTerm M) (j : Fin m) : ConstraintTerm M

/-- Records a subspace relation, the input terms it constrains and the number of output coordinates. -/
structure ConstraintNode (M : SubspaceSystem.{u} R) : Type u where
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
def formalOutput (j : Fin g.m) : ConstraintTerm M := .formalOutput g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

private theorem node_depth_add_one (v : ConstraintTerm M) : v.constraintNode.depth + 1 = v.depth := by
  cases v; rfl

/-- Constructs a coordinate projection or pulls back the defining relation along the selected coordinates. -/
def constraintProjection : Submodule R (ConstraintTerm M → M.W) := pull (Sum.elim g.x g.formalOutput) g.T

def pre : Submodule R (ConstraintTerm M → M.W) := pull g.x (g.T.map (reindexMatrix R Sum.inl))

@[simp] theorem constraint_node_of_output (j : Fin g.m) : (g.formalOutput j).constraintNode = g := rfl

theorem injective_formal_output : Injective g.formalOutput := by
  intro a b hab
  simpa [formalOutput] using hab

theorem input_node_depth_lt (i : Fin g.n) : (g.x i).constraintNode.depth < g.depth :=
  (node_depth_add_one (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

/-- Selects the coordinates outside the distinguished part of the construction. -/
def externalCoordinates : Set (ConstraintTerm M) := {a | a.constraintNode ≠ g}

variable {g} {h : ConstraintNode M}

theorem input_range_subset_external_coordinates (hd : h.depth ≤ g.depth) : range h.x ⊆ g.externalCoordinates := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ input_node_depth_lt h i)).false

theorem node_constraint_supported_off_node (hd : h.depth ≤ g.depth) (hSideCondition : h ≠ g) : IsFinitelySupportedSubspace M g.externalCoordinates h.constraintProjection :=
  finitely_supported_pullback_of_range (by rintro _ ⟨i | j, rfl⟩; exacts [input_range_subset_external_coordinates hd ⟨i, rfl⟩, hSideCondition]) _

end ConstraintNode

variable (c : M.SubspacePreorder)

def conj (G : Finset (ConstraintNode M)) : Submodule R (ConstraintTerm M → M.W) := G.inf ConstraintNode.constraintProjection

theorem constraint_conjunction_antitone {G H : Finset (ConstraintNode M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def IsDiscriminantCoprimePrime (G : Finset (ConstraintNode M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (ConstraintNode M)} {A B : Submodule R (ConstraintTerm M → M.W)}

theorem IsDiscriminantCoprimePrime.valid_constraint_family_union [DecidableEq (ConstraintNode M)] (hG : IsDiscriminantCoprimePrime c G) (hH : IsDiscriminantCoprimePrime c H) :
    IsDiscriminantCoprimePrime c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).congr_le_of_left_le
    (constraint_conjunction_antitone (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).congr_le_of_left_le
    (constraint_conjunction_antitone (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem IsDiscriminantCoprimePrime.insert_min_preserves_threshold_weights [DecidableEq (ConstraintNode M)] (hG : IsDiscriminantCoprimePrime c G) {g : ConstraintNode M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : IsDiscriminantCoprimePrime c (insert g G) := by
  intro k hk
  have hs := constraint_conjunction_antitone (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.congr_le_of_left_le hs, (hG k hk).congr_le_of_left_le hs]

/-- A subfamily remains valid when every retained constraint has depth at most every discarded constraint. -/
theorem IsDiscriminantCoprimePrime.valid_constraints_of_depth_closed_subset (hG : IsDiscriminantCoprimePrime c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : IsDiscriminantCoprimePrime c H := by
  intro g hg
  refine (hG g (hHG hg)).congr_le_of_left_le (constraint_conjunction_antitone fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun hSubsetMembershipCase => not_le.2 hlt (hd k hk hSubsetMembershipCase g hg), hlt⟩

/-- A deepest valid constraint can be erased when the conclusion depends only on coordinates outside its outputs. -/
theorem IsDiscriminantCoprimePrime.congr_le_erase_deepest_constraint [DecidableEq (ConstraintNode M)] (hG : IsDiscriminantCoprimePrime c G) {g : ConstraintNode M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : IsFinitelySupportedSubspace M g.externalCoordinates A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : IsFinitelySupportedSubspace M g.externalCoordinates (conj (G.erase g)) :=
    finitely_supported_finset_inf _ fun k hk => ConstraintNode.node_constraint_supported_off_node (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (ConstraintNode.input_range_subset_external_coordinates le_rfl) g.injective_formal_output
    (fun j (hj : (g.formalOutput j).constraintNode ≠ g) => hj rfl) (h.congr_le_of_left_le (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.constraintProjection) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).congr_le_of_left_le (constraint_conjunction_antitone fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.le_self_of_finitely_supported.meet_closed hpre).trans he

/-- A conclusion supported away from discarded nodes survives restriction to a valid initial family in depth. -/
theorem IsDiscriminantCoprimePrime.congr_le_of_discarding_deep_constraints (hG : IsDiscriminantCoprimePrime c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → IsFinitelySupportedSubspace M g.externalCoordinates A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.congr_le_of_left_le (constraint_conjunction_antitone hn)
  | succ n ih =>
    obtain ⟨g, hMemDepthDifference, hmax⟩ :=
      Finset.exists_max_image (G \ H) ConstraintNode.depth (Finset.card_pos.1 (by omega))
    obtain ⟨hPointwiseMajorant, hDiscardedNode⟩ := Finset.mem_sdiff.1 hMemDepthDifference
    have hDiagonalOrDecayFormula : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if hSubsetMembershipCase : k ∈ H then hd g hPointwiseMajorant hDiscardedNode k hSubsetMembershipCase else hmax k (Finset.mem_sdiff.2 ⟨hk, hSubsetMembershipCase⟩)
    have hE : IsDiscriminantCoprimePrime c (G.erase g) := hG.valid_constraints_of_depth_closed_subset (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact hDiagonalOrDecayFormula l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, hDiscardedNode⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.congr_le_erase_deepest_constraint hPointwiseMajorant hDiagonalOrDecayFormula (hA g hPointwiseMajorant hDiscardedNode) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hMemDepthDifference, hn]

/-- States that a subspace follows from a finite valid family of constraints under the system congruence. -/
def IsDerivableSubspace (c : M.SubspacePreorder) (A : Submodule R (ConstraintTerm M → M.W)) : Prop :=
  ∃ G, IsDiscriminantCoprimePrime c G ∧ Le c (conj G) A

theorem derivable_subspace_top : IsDerivableSubspace c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, congr_le_top⟩

theorem IsDerivableSubspace.derivable_subspace_of_congr_le (h : IsDerivableSubspace c A) (hAB : Le c A B) : IsDerivableSubspace c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem IsDerivableSubspace.mono (h : IsDerivableSubspace c A) (hAB : A ≤ B) : IsDerivableSubspace c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.congr_le_of_right_le hAB⟩

theorem IsDerivableSubspace.meet_closed (hA : IsDerivableSubspace c A) (hB : IsDerivableSubspace c B) : IsDerivableSubspace c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hFirstConstraintConsequence⟩ := hA
  obtain ⟨H, hH, hSecondConstraintConsequence⟩ := hB
  exact ⟨G ∪ H, hG.valid_constraint_family_union hH, (hFirstConstraintConsequence.congr_le_of_left_le (constraint_conjunction_antitone Finset.subset_union_left)).meet_closed
    (hSecondConstraintConsequence.congr_le_of_left_le (constraint_conjunction_antitone Finset.subset_union_right))⟩

theorem congr_le_node_constraint_of_mem {g : ConstraintNode M} (hg : g ∈ G) : Le c (conj G) g.constraintProjection :=
  (IsFinitelySupportedSubspace.le_self_of_finitely_supported (finitely_supported_pullback_of_range (s := range (Sum.elim g.x g.formalOutput)) subset_rfl g.T)).congr_le_of_left_le
    (Finset.inf_le hg)

theorem IsDerivableSubspace.constraintProjection {g : ConstraintNode M} (h : IsDerivableSubspace c g.pre) : IsDerivableSubspace c g.constraintProjection := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have hDepthLeOutside : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk hSubsetMembershipCase =>
    not_lt.1 fun e => hSubsetMembershipCase (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk hSubsetMembershipCase l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (hDepthLeOutside k hk hSubsetMembershipCase)
  refine ⟨insert g F, (hG.valid_constraints_of_depth_closed_subset (Finset.filter_subset _ _) hd).insert_min_preserves_threshold_weights ?_,
    congr_le_node_constraint_of_mem (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, ConstraintNode.pre] using
    hG.congr_le_of_discarding_deep_constraints (Finset.filter_subset _ _) hd
      (fun k hk hSubsetMembershipCase => finitely_supported_pullback_of_range (ConstraintNode.input_range_subset_external_coordinates (hDepthLeOutside k hk hSubsetMembershipCase)) _) hle

/-- An input-free node implies any valid consequence supported on its output coordinates. -/
theorem IsDerivableSubspace.congr_le_of_input_free_node {g : ConstraintNode M} (hg : g.n = 0) (hA : IsFinitelySupportedSubspace M (range g.formalOutput) A) (h : IsDerivableSubspace c A) :
    Le c g.constraintProjection A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [ConstraintNode.pre, mem_coordinate_pullback_iff, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.insert_min_preserves_threshold_weights (hpre ▸ congr_le_top)).congr_le_of_discarding_deep_constraints
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.congr_le_of_left_le (constraint_conjunction_antitone (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end Shukta.SubspaceCongruenceQuotient
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.SubspaceCongruenceQuotient
open SubspaceSystem Function
universe u

variable {R : Type} [CommRing R]

/-- Assigns submodules to admissible subspaces with meet and preimage laws and a matrix image bound modulo bottom. -/
structure SubspacePrerealization (M : SubspaceSystem.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  prerealization_inf : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  prerealization_matrix_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    ψ (B.pullbackTensorValuation t) = (ψ B).comap (generated_subspace_action F t)
  image_le_map_sup_bottom : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (generated_subspace_action F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubspacePrerealization
variable {M : SubspaceSystem.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubspacePrerealization M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem monotone_prerealization {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B :=
  inf_eq_left.mp (by rw [← prerealization_inf, inf_eq_left.mpr h])

theorem prerealization_top : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.subspace_pullback_zero (⊥ : M.Sub Unit), prerealization_matrix_comap, generated_subspace_action_zero, Submodule.comap_zero]

private theorem prerealization_finset_inf {J : Type} (s : Finset J) (A : J → M.Sub ι) :
    P.ψ (s.inf A) = s.inf fun j => P.ψ (A j) :=
  map_finset_inf (⟨⟨P.ψ, P.prerealization_inf⟩, P.prerealization_top⟩ : InfTopHom (M.Sub ι) _) s A

def integerMatrixKernelPart : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_prerealization_bot_iff {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.integerMatrixKernelPart := by
  rw [← Sub.subspace_coordinate_power_bot (ι := ι), Sub.subspace_pow_eq_inf_pullbacks, prerealization_finset_inf]
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_const, prerealization_matrix_comap,
    Submodule.mem_comap, reindex_matrix_action_apply]
  rfl

abbrev W : Type u := F ⧸ P.integerMatrixKernelPart

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.integerMatrixKernelPart.mkQ.compLeft α

theorem surjective_coordinate_quotient (α : Type) : Surjective (P.q α) :=
  (Submodule.mkQ_surjective P.integerMatrixKernelPart).comp_left

theorem ker_coordinate_quotient_eq_psi_bot : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  simp [q, Submodule.Quotient.mk_eq_zero, mem_prerealization_bot_iff, funext_iff]

theorem coordinate_quotient_matrix_action (t : Matrix κ ι R) (v : ι → F) : P.q κ (generated_subspace_action F t v) = generated_subspace_action P.W t (P.q ι v) := by
  funext k
  simp [q, generated_subspace_action_apply, map_sum, map_smul]

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem realization_comap_coordinate_quotient (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_coordinate_quotient_eq_psi_bot, sup_eq_left.mpr (P.monotone_prerealization bot_le)]

theorem quotient_mem_realization_iff {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← Submodule.mem_comap, realization_comap_coordinate_quotient]

theorem realization_le_iff {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B :=
  ⟨fun h => by simpa only [realization_comap_coordinate_quotient] using Submodule.comap_mono (f := P.q ι) h, Submodule.map_mono⟩

theorem realization_bot : P.φ (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr P.ker_coordinate_quotient_eq_psi_bot.ge)

theorem realization_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, prerealization_top, Submodule.map_top, LinearMap.range_eq_top.mpr (P.surjective_coordinate_quotient ι)]

theorem realization_inf (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B :=
  Submodule.comap_injective_of_surjective (P.surjective_coordinate_quotient ι) (by simp [realization_comap_coordinate_quotient, prerealization_inf])

theorem realization_matrix_comap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.pullbackTensorValuation t) = (P.φ B).comap (generated_subspace_action P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjective_coordinate_quotient ι w
  simp only [Submodule.mem_comap, ← coordinate_quotient_matrix_action, quotient_mem_realization_iff, prerealization_matrix_comap]

theorem realization_matrix_map (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (generated_subspace_action P.W t) := by
  refine le_antisymm ((Submodule.map_mono (P.image_le_map_sup_bottom t A)).trans ?_) ?_
  · have h : P.q κ ∘ₗ generated_subspace_action F t = generated_subspace_action P.W t ∘ₗ P.q ι := LinearMap.ext (P.coordinate_quotient_matrix_action t)
    rw [Submodule.map_sup, ← Submodule.map_comp, h, Submodule.map_comp]
    exact sup_le le_rfl (P.realization_bot.trans_le bot_le)
  · rw [Submodule.map_le_iff_le_comap, ← realization_matrix_comap]
    exact Submodule.map_mono (P.monotone_prerealization (Sub.subspace_map_le_iff_le_pullback.mp le_rfl))

theorem _root_.Shukta.SubspaceCongruenceQuotient.submodule_sup_eq_sum_matrix_image {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (degree_direct_sum_of_generated A B).map (generated_subspace_action W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_sup, mem_generated_subspace_direct_sum, generated_action_fromCols_apply, generated_subspace_action_one_apply]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩,
    fun ⟨_, ⟨ha, hb⟩, h⟩ => ⟨_, ha, _, hb, h⟩⟩

theorem realization_sup (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have h : A ⊔ B = (A.degree_direct_sum_of_generated B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) :=
    Subtype.ext (by rw [Sub.coe_subspace_sup, Sub.coe_subspace_map]; exact submodule_sup_eq_sum_matrix_image A.1 B.1)
  rw [h, realization_matrix_map, Sub.subspace_direct_sum_eq_inf_pullbacks, realization_inf, realization_matrix_comap, realization_matrix_comap, reindex_matrix_action_eq_funLeft, reindex_matrix_action_eq_funLeft, submodule_sup_eq_sum_matrix_image]
  rfl

/-- The specified submodules are closed under the operations of a subspace system. -/
theorem realized_subspaces_closed : IsSubspaceSystemFamily R P.W fun α => Set.range fun A : M.Sub α => P.φ A := {
  bot_mem := fun _ _ => ⟨⊥, P.realization_bot⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊓ B, hA ▸ hB ▸ P.realization_inf A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊔ B, hA ▸ hB ▸ P.realization_sup A B⟩
  map_mem := fun t _ ⟨A, hA⟩ => ⟨A.map t, hA ▸ P.realization_matrix_map t A⟩
  matrix_preimage_mem := fun t _ ⟨B, hB⟩ => ⟨B.pullbackTensorValuation t, hB ▸ P.realization_matrix_comap t B⟩ }

def shukta_witness_of_extremal_flat : SubspaceSystem.{u} R := SubspaceSystem.ofSubspaceFamily P.W _ P.realized_subspaces_closed

def hom : M.Hom P.shukta_witness_of_extremal_flat where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.realization_sup A B)
      map_inf' A B := Subtype.ext (P.realization_inf A B)
      map_top' := Subtype.ext P.realization_top
      map_bot' := Subtype.ext P.realization_bot }
  app_map_eq t A := Subtype.ext (P.realization_matrix_map t A)
  app_pullback_eq t B := Subtype.ext (P.realization_matrix_comap t B)

theorem surjective_realization_hom_app : Surjective (P.hom.app ι) :=
  fun ⟨_, A, h⟩ => ⟨A, Subtype.ext h⟩

theorem realization_hom_app_le_iff {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B :=
  P.realization_le_iff

end SubspacePrerealization
end Shukta.SubspaceCongruenceQuotient
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.SubspaceCongruenceQuotient
open SubspaceSystem Function Set
universe u

variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {c : M.SubspacePreorder} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Every finite relation on specified input terms can be represented by a node with distinct formal outputs and the prescribed input projection. -/
theorem exists_node_realizing_relation {n : ℕ} (x : Fin n → ConstraintTerm M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : ConstraintNode M) (y : ι → ConstraintTerm M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.formalOutput ∧ g.constraintProjection = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (reindexMatrix R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : ConstraintNode M := ⟨n, _, T.pullbackTensorValuation (reindexMatrix R (Sum.map id e)), x⟩
  refine ⟨g, g.formalOutput ∘ e, rfl, g.injective_formal_output.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← pullback_comp_index_map, Sum.elim_comp_map]
    rfl
  · show pull x ((T.pullbackTensorValuation (reindexMatrix R (Sum.map id e))).map (reindexMatrix R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.mem_map_reindex_matrix, Sub.mem_pullback_reindex_matrix]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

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

theorem mem_derivable_coefficients_iff {α : Type} {S : M.Sub α} {v : α → ConstraintTerm M →₀ R} :
    v ∈ derivableCoefficientSubmodule c S ↔ IsDerivableSubspace c (subtractProfiles v S) := Iff.rfl

theorem derivable_coeff_inf (A B : M.Sub ι) : derivableCoefficientSubmodule c (A ⊓ B) = derivableCoefficientSubmodule c A ⊓ derivableCoefficientSubmodule c B := by
  ext v
  simp only [Submodule.mem_inf, mem_derivable_coefficients_iff, subtractProfiles, Sub.coe_subspace_inf, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.meet_closed h.2⟩

theorem derivable_coeff_matrix_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    derivableCoefficientSubmodule c (B.pullbackTensorValuation t) = (derivableCoefficientSubmodule c B).comap (generated_subspace_action (ConstraintTerm M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, mem_derivable_coefficients_iff, eval_pullback_matrix_action]

private theorem mem_linear_graph_iff {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.pullbackTensorValuation (reindexMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).pullbackTensorValuation (t * reindexMatrix R Sum.inr - V * reindexMatrix R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ generated_subspace_action M.W t (z ∘ Sum.inr) = generated_subspace_action M.W V (z ∘ Sum.inl) := by
  simp only [Sub.coe_subspace_inf, Submodule.mem_inf, Sub.mem_subspace_pullback, Sub.coe_subspace_bot, Submodule.mem_bot, generated_subspace_action_sub_apply,
    reindex_matrix_action_apply, sub_eq_zero]
  rw [← reindex_matrix_action_apply (R := R) Sum.inr z, ← reindex_matrix_action_apply (R := R) Sum.inl z, generated_action_apply_apply_eq_mul, generated_action_apply_apply_eq_mul]
  rfl

/-- Derivable coefficients for a matrix image are bounded by the image of the original coefficient submodule joined with the coefficients for bottom. -/
theorem derivable_coeff_map_le (t : Matrix κ ι R) (A : M.Sub ι) :
    derivableCoefficientSubmodule c (A.map t) ≤ (derivableCoefficientSubmodule c A).map (generated_subspace_action (ConstraintTerm M →₀ R) t) ⊔ derivableCoefficientSubmodule c (⊥ : M.Sub κ) := by
  intro v statusFlagWeight
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_of_finitely_supported_rows v
  obtain ⟨g, y, -, -, -, hNodeConstraintPullback, hpre⟩ := exists_node_realizing_relation x
    (A.pullbackTensorValuation (reindexMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).pullbackTensorValuation (t * reindexMatrix R Sum.inr - V * reindexMatrix R Sum.inl))
  have hg : IsDerivableSubspace c g.constraintProjection := IsDerivableSubspace.constraintProjection <| hpre ▸ statusFlagWeight.mono fun ω hω => by
    rw [mem_eval_pullback_iff, eval_matrix_action_comm, eval_coordinate_basis_vectors, Sub.mem_subspace_map] at hω
    obtain ⟨a, ha, hThresholdCase⟩ := hω
    exact Sub.mem_map_reindex_matrix.2 ⟨Sum.elim (ω ∘ x) a, (mem_linear_graph_iff t V A _).2 ⟨ha, hThresholdCase⟩, rfl⟩
  rw [hNodeConstraintPullback] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨coordinateBasisVectors R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, mem_derivable_coefficients_iff, eval_pullback_basis_eq_pull]
    exact hg.mono fun ω hω => ((mem_linear_graph_iff t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [mem_eval_pullback_iff, eval_coeff_sub, eval_matrix_action_comm, eval_coordinate_basis_vectors, sub_eq_zero, comp_assoc] using
      ((mem_linear_graph_iff t V A _).1 (mem_coordinate_pullback_iff.1 hω)).2.symm

/-- Bundles derivable coefficient submodules as a prerealization on the free module of formal terms. -/
def congruencePrerealization (c : M.SubspacePreorder) : SubspacePrerealization M (ConstraintTerm M →₀ R) where
  ψ := derivableCoefficientSubmodule c
  prerealization_inf := derivable_coeff_inf
  prerealization_matrix_comap := derivable_coeff_matrix_comap
  image_le_map_sup_bottom := derivable_coeff_map_le

/-- Inclusion between the derivable coefficient submodules is equivalent to the original congruence inequality. -/
theorem derivable_coeff_le_iff_congr_le {A B : M.Sub ι} : derivableCoefficientSubmodule c A ≤ derivableCoefficientSubmodule c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, hNodeConstraintPullback, hpre⟩ := exists_node_realizing_relation Fin.elim0 (A.pullbackTensorValuation (reindexMatrix R Sum.inr))
  have hA : pull y A = g.constraintProjection := by rw [hNodeConstraintPullback, ← pullback_comp_index_map, Sum.elim_comp_inr]
  have hg : IsDerivableSubspace c g.constraintProjection := IsDerivableSubspace.constraintProjection <| hpre ▸ derivable_subspace_top.mono fun ω _ =>
    mem_coordinate_pullback_iff.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v statusFlagWeight => IsDerivableSubspace.derivable_subspace_of_congr_le statusFlagWeight (congr_le_eval_pullback v h)⟩
  rw [hA]
  exact IsDerivableSubspace.congr_le_of_input_free_node hn (finitely_supported_pullback_of_range hyg B) (eval_pullback_basis_eq_pull y B ▸ h (mem_derivable_coefficients_iff.2 (by rwa [eval_pullback_basis_eq_pull, hA])))

/-- Every system congruence is realized by a surjective homomorphism whose target order pulls back to the congruence relation. -/
theorem exists_surjective_congruence_quotient (M : SubspaceSystem.{u} R) (c : M.SubspacePreorder) : ∃ (N : SubspaceSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(congruencePrerealization c).shukta_witness_of_extremal_flat, (congruencePrerealization c).hom, fun _ _ => (congruencePrerealization c).surjective_realization_hom_app,
    fun _ _ _ _ => (congruencePrerealization c).realization_hom_app_le_iff.trans derivable_coeff_le_iff_congr_le⟩

end Shukta.SubspaceCongruenceQuotient
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R]
theorem exists_surjective_congruence_quotient (M : SubspaceSystem.{u} R) (c : M.SubspacePreorder) : ∃ (N : SubspaceSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  SubspaceCongruenceQuotient.exists_surjective_congruence_quotient M c
end SubspaceSystem

end Shukta
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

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

end Shukta
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

/-- A matrix with a single unit entry in each row acts by the associated coordinate selection. -/
theorem matrix_action_eq_coordinate_select (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : generated_subspace_action W t x = fun k => x (f k) := by
  funext k
  rw [generated_subspace_action_apply, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), h₁, one_smul]

end act

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem subspace_eq_of_mem_iff {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Sub.ext h

theorem subspace_le_iff_mem_imp {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem mem_subspace_top (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := by
  rw [Sub.coe_subspace_top]; exact Submodule.mem_top

theorem mem_subspace_bot_iff {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := by
  rw [Sub.coe_subspace_bot, Submodule.mem_bot]

theorem mem_subspace_inf_iff {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem mem_subspace_sup_iff {A B : M.Sub ι} {x : ι → M.W} :
    x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := by
  rw [Sub.coe_subspace_sup, Submodule.mem_sup]

theorem matrix_map_le_iff_le_comap {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.pullbackTensorValuation t :=
  Sub.subspace_map_le_iff_le_pullback

theorem matrix_map_unit_smul {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := by
  obtain ⟨u, rfl⟩ := hc
  ext y
  rw [Sub.mem_subspace_map, Sub.mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(u : R) • x, A.1.smul_mem _ hx, by rw [generated_subspace_action_smul_apply, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩
    rw [generated_subspace_action_smul_apply, map_smul, smul_smul, Units.mul_inv, one_smul]

theorem matrix_comap_unit_smul {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.pullbackTensorValuation (c • t) = B.pullbackTensorValuation t := by
  obtain ⟨u, rfl⟩ := hc
  ext x
  rw [Sub.mem_subspace_pullback, Sub.mem_subspace_pullback, generated_subspace_action_smul_apply]
  refine ⟨fun h => ?_, fun h => B.1.smul_mem _ h⟩
  have := B.1.smul_mem ((u⁻¹ : Rˣ) : R) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

omit [Fintype ι] in
theorem subspace_eq_of_isEmpty_index [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end SubspaceSystem.Sub

end Shukta
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta
universe u

open Classical in
/-- Builds a matrix with a single unit entry in each row at the selected input coordinate. -/
def coordinateSelectorMatrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem selector_matrix_map_ringHom {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (coordinateSelectorMatrix R f).map φ = coordinateSelectorMatrix S f := reindex_matrix_map φ f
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
  | empty => rw [Finset.inf_empty]; exact iff_of_true (mem_subspace_top _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, mem_subspace_inf_iff, ih]; simp

theorem matrix_map_comap_le (t : Matrix κ ι R) (B : M.Sub κ) : (B.pullbackTensorValuation t).map t ≤ B :=
  (galoisConnection_subspace_map_pullback t).l_u_le B
theorem le_matrix_comap_map (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).pullbackTensorValuation t :=
  (galoisConnection_subspace_map_pullback t).le_u_l A
theorem matrix_map_inf_le (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (subspace_map_mono t inf_le_left) (subspace_map_mono t inf_le_right)
theorem matrix_map_smul_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [subspace_le_iff_mem_imp]; rintro _ ⟨x, hx, rfl⟩
  exact mem_subspace_map.2 ⟨c • x, A.1.smul_mem c hx, by rw [generated_subspace_action_smul_apply, map_smul]⟩
theorem matrix_comap_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    pullbackTensorValuation t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (subspace_le_iff_mem_imp.2 fun x hx => ?_) bot_le
  rw [mem_subspace_pullback, mem_subspace_bot_iff] at hx
  rw [mem_subspace_bot_iff, ← generated_subspace_action_one_apply (R := R) (W := M.W) x, ← h, generated_subspace_action_mul, hx, map_zero]
/-- A matrix with a left inverse sends a subspace to the intersection of its inverse preimage and the projection kernel defining the matrix range. -/
theorem matrix_map_eq_two_comaps [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = pullbackTensorValuation (1 - t * s) ⊥ ⊓ A.pullbackTensorValuation s := by
  apply subspace_eq_of_mem_iff; intro y
  rw [mem_subspace_inf_iff, mem_subspace_pullback, mem_subspace_pullback, mem_subspace_bot_iff, mem_subspace_map, generated_subspace_action_sub_apply, generated_subspace_action_one_apply, generated_subspace_action_mul, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : generated_subspace_action M.W s (generated_subspace_action M.W t x) = x := by rw [generated_action_apply_apply_eq_mul, h, generated_subspace_action_one_apply]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem mem_selector_comap_iff {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.pullbackTensorValuation (coordinateSelectorMatrix R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  mem_pullback_reindex_matrix

theorem matrix_map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [subspace_le_iff_mem_imp]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  rw [mem_subspace_coordinate_power] at hx ⊢; intro k
  have e : (fun _ : Unit => generated_subspace_action M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [generated_subspace_action_apply, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem matrix_map_pow_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (matrix_map_pow_le t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [subspace_map_map_eq_mul, h, subspace_map_one]
    _ ≤ (pow ι U).map t := subspace_map_mono t (matrix_map_pow_le   s U)
theorem subspace_pow_unit_eq (U : M.Sub Unit) : pow Unit U = U :=
  subspace_eq_of_mem_iff fun x => by rw [mem_subspace_coordinate_power]; exact ⟨fun h => h (), fun h _ => h⟩
theorem matrix_map_direct_sum_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.degree_direct_sum_of_generated A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).degree_direct_sum_of_generated (A'.map t') := by
  apply subspace_eq_of_mem_iff; intro y
  simp only [mem_subspace_map, mem_subspace_direct_sum, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, hExpLogEquality⟩, ⟨b, hb, hSecondWitness⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun hExpLogEquality i, congrFun hSecondWitness i]⟩
theorem matrix_map_direct_sum_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.degree_direct_sum_of_generated A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply subspace_eq_of_mem_iff; intro w
  simp only [mem_subspace_map, mem_subspace_direct_sum, mem_subspace_sup_iff, generated_action_fromCols_apply]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem product_subspace_eq_inf_selector_comap {J : Type} [Fintype J] (A : J → M.Sub ι) :
    indexedSubspaceProduct A = Finset.univ.inf fun j => (A j).pullbackTensorValuation (coordinateSelectorMatrix R fun i => (i, j)) :=
  indexed_product_eq_inf_pullbacks A
/-- A matrix decomposition of the identity bounds the intersection of the coordinate preimages by any subspace containing all reconstructed pieces. -/
theorem inf_comap_le_of_sum_matrix_products [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).pullbackTensorValuation (P j)) ≤ B := by
  rw [subspace_le_iff_mem_imp]; intro x hx
  rw [mem_subspace_finset_inf_iff] at hx
  have key : generated_subspace_action M.W (∑ j, I j * P j) x = ∑ j, generated_subspace_action M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => generated_subspace_action M.W t x) (generated_subspace_action_add_apply · · x)) _ _
  rw [← generated_subspace_action_one_apply (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => subspace_le_iff_mem_imp.1 (hA j) _
    (mem_subspace_map.2 ⟨_, mem_subspace_pullback.1 (hx j (Finset.mem_univ j)), (generated_subspace_action_mul _ _ _).symm⟩)
theorem component_transpose_map_le_product {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (coordinateSelectorMatrix R fun i => (i, j)).transpose ≤ indexedSubspaceProduct A := by
  rw [subspace_le_iff_mem_imp]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  rw [mem_indexed_subspace_product]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [generated_subspace_action_apply, coordinateSelectorMatrix]
  · convert (A j').1.zero_mem using 1; funext i; simp [generated_subspace_action_apply, coordinateSelectorMatrix, hj]
end SubspaceSystem.Sub

end Shukta
end
end
end

section
@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace Shukta.RelativeRankTheory
universe u
open SubspaceSystem SubspaceSystem.Sub

variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_same_eq_zero (A : M.toSubspaceSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_sup_right_eq (A B : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.subspace_map_one, Sub.subspace_pullback_one] at h

theorem rel_eq_of_inf_eq {A B B' : M.toSubspaceSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_eq_rel_inf_right A B, h, M.rel_eq_rel_inf_right]

theorem rel_le_rel_of_left_le {A A' : M.toSubspaceSystem.Sub ι} (h : A ≤ A') (B : M.toSubspaceSystem.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_right_eq M A B, ← rel_sup_right_eq M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_le_rel_of_right_ge (A : M.toSubspaceSystem.Sub ι) {B B' : M.toSubspaceSystem.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_eq_rel_inf_right A B, ← M.rel_eq_rel_inf_right A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_le_of_le_of_ge {A A' B B' : M.toSubspaceSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (rel_le_rel_of_left_le M hA B).trans (rel_le_rel_of_right_ge M A' hB)

theorem rel_triangle_bound (A B C : M.toSubspaceSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_le_rel_of_right_ge M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_eq_rel_inf_right, M.rel_eq_rel_inf_right]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_le_rel_of_left_le M inf_le_right C)

theorem rel_inf_inf_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [rel_eq_of_inf_eq M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact rel_le_rel_of_left_le M inf_le_left B

theorem rel_sup_sup_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := rel_le_rel_of_left_le M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := rel_sup_right_eq M _ _
    _ ≤ M.rel A B := rel_le_rel_of_right_ge M A le_sup_left

theorem rel_sup_sup_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_bound M _ (A' ⊔ B) _).trans (add_le_add (rel_sup_sup_le M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_sup_sup_le M B B' A'

theorem rel_inf_inf_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_bound M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_inf_le M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_inf_inf_le M B B' A'

theorem rel_matrix_map_eq_comap (t : Matrix κ ι R) (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.pullbackTensorValuation t) :=
  (rel_sup_right_eq M _ _).symm.trans (M.rel_map t A B)

theorem rel_image_le_of_val_control (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [rel_matrix_map_eq_comap]
  exact rel_le_rel_of_right_ge M A (Sub.le_matrix_comap_map t B)

theorem rel_matrix_comap_le (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.pullbackTensorValuation t) (B.pullbackTensorValuation t) ≤ M.rel A B := by
  rw [← rel_matrix_map_eq_comap]
  exact rel_le_rel_of_left_le M (Sub.matrix_map_comap_le t A) B

theorem rel_comap_equiv (e : κ ≃ ι) (A B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.pullbackTensorValuation (reindexMatrix R e)) (B.pullbackTensorValuation (reindexMatrix R e)) = M.rel A B := by
  have key : ∀ C : M.toSubspaceSystem.Sub κ, (C.pullbackTensorValuation (reindexMatrix R e)).pullbackTensorValuation (reindexMatrix R e.symm) = C := fun C => by
    ext x
    rw [Sub.mem_pullback_reindex_matrix, Sub.mem_pullback_reindex_matrix, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (rel_matrix_comap_le M _ A B) ?_
  have h := rel_matrix_comap_le M (reindexMatrix R e.symm) (A.pullbackTensorValuation (reindexMatrix R e)) (B.pullbackTensorValuation (reindexMatrix R e))
  rwa [key, key] at h

theorem product_subspace_map_slice {J : Type} [Fintype J] {N : SubspaceSystem.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.indexedSubspaceProduct C).map (reindexMatrix R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.mem_map_reindex_matrix]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.mem_indexed_subspace_product.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.mem_indexed_subspace_product.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem mem_product_partial_inf_iff {J : Type} [Fintype J] [DecidableEq J] {N : SubspaceSystem.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.indexedSubspaceProduct fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.indexedSubspaceProduct A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.mem_indexed_subspace_product, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

/-- The relative rank to a product partially intersected with another family is the sum of the relative ranks on the selected indices. -/
theorem rel_product_partial_inf_eq_sum {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toSubspaceSystem.Sub ι)
    (s : Finset J) :
    M.rel (Sub.indexedSubspaceProduct A) (Sub.indexedSubspaceProduct fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [rel_same_eq_zero]
  | @insert a s ha ih =>
    set P : M.toSubspaceSystem.Sub (ι × J) := Sub.indexedSubspaceProduct fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have hDecompositionEq : (Sub.indexedSubspaceProduct fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).pullbackTensorValuation (reindexMatrix R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.mem_subspace_inf_iff, mem_product_partial_inf_iff, Sub.mem_pullback_reindex_matrix, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have hIntermediateSubspaceLe : P ≤ Sub.indexedSubspaceProduct A := Sub.indexed_subspace_product_mono fun j => by split_ifs <;> simp
    have hActionCompatibility : P.map (reindexMatrix R fun i => (i, a)) = A a := by
      rw [hP, product_subspace_map_slice]
      simp [ha]
    rw [Finset.sum_insert ha, hDecompositionEq, M.rel_add inf_le_left hIntermediateSubspaceLe, ih, M.rel_eq_rel_inf_right, ← rel_matrix_map_eq_comap, hActionCompatibility,
      add_comm]

theorem rel_product_eq_sum {J : Type} [Fintype J] (A B : J → M.toSubspaceSystem.Sub ι) :
    M.rel (Sub.indexedSubspaceProduct A) (Sub.indexedSubspaceProduct B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.indexed_subspace_product_inf, M.rel_eq_rel_inf_right] using rel_product_partial_inf_eq_sum M A B Finset.univ


theorem rel_pow_eq_card_mul (ι : Type) [Fintype ι] (U V : M.toSubspaceSystem.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toSubspaceSystem.Sub Unit,
      X.pow ι = (Sub.indexedSubspaceProduct fun _ : ι => X).pullbackTensorValuation (reindexMatrix R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.mem_indexed_subspace_product, Sub.mem_subspace_coordinate_power]
  rw [hp, hp, rel_comap_equiv, rel_product_eq_sum]
  simp

private theorem direct_sum_map_inl {N : SubspaceSystem.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.degree_direct_sum_of_generated B).map (reindexMatrix R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.mem_map_reindex_matrix]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_subspace_direct_sum.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.mem_subspace_direct_sum.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem direct_sum_map_inr {N : SubspaceSystem.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.degree_direct_sum_of_generated B).map (reindexMatrix R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.mem_map_reindex_matrix]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_subspace_direct_sum.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.mem_subspace_direct_sum.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem matrix_comap_inl_bot {N : SubspaceSystem.{u} R} :
    (⊥ : N.Sub ι).pullbackTensorValuation (reindexMatrix R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).degree_direct_sum_of_generated (⊤ : N.Sub κ) := by
  rw [Sub.subspace_direct_sum_eq_inf_pullbacks, Sub.subspace_pullback_top, inf_top_eq]

private theorem matrix_comap_inr_bot {N : SubspaceSystem.{u} R} :
    (⊥ : N.Sub κ).pullbackTensorValuation (reindexMatrix R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).degree_direct_sum_of_generated (⊥ : N.Sub κ) := by
  rw [Sub.subspace_direct_sum_eq_inf_pullbacks, Sub.subspace_pullback_top, top_inf_eq]

theorem rel_direct_sum_bot (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.degree_direct_sum_of_generated B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.degree_direct_sum_of_generated B) ((⊥ : M.toSubspaceSystem.Sub ι).degree_direct_sum_of_generated B) = M.rel A ⊥ := by
    rw [rel_eq_of_inf_eq M (B' := (⊥ : M.toSubspaceSystem.Sub ι).pullbackTensorValuation (reindexMatrix R Sum.inl))
      (by rw [matrix_comap_inl_bot, Sub.generated_direct_sum_inf, Sub.generated_direct_sum_inf]; simp), ← rel_matrix_map_eq_comap, direct_sum_map_inl]
  have h2 : M.rel ((⊥ : M.toSubspaceSystem.Sub ι).degree_direct_sum_of_generated B) ⊥ = M.rel B ⊥ := by
    rw [rel_eq_of_inf_eq M (B' := (⊥ : M.toSubspaceSystem.Sub κ).pullbackTensorValuation (reindexMatrix R Sum.inr))
      (by rw [matrix_comap_inr_bot, Sub.generated_direct_sum_inf]; simp), ← rel_matrix_map_eq_comap, direct_sum_map_inr]
  rw [M.rel_add bot_le (Sub.generated_direct_sum_mono bot_le le_rfl), h1, h2]

/-- For a linear map with an admissible graph, relative rank from its image equals relative rank to its preimage. -/
theorem rel_graph_image_eq_preimage {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubspaceSystem.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.toSubspaceSystem.Sub ι} {A' B : M.toSubspaceSystem.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.toSubspaceSystem.Sub (ι ⊕ κ),
      G = Γ ⊓ A.pullbackTensorValuation (reindexMatrix R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (reindexMatrix R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.mem_map_reindex_matrix, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.mem_subspace_inf_iff.2 ⟨(hΓ _).2 rfl, Sub.mem_pullback_reindex_matrix.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.mem_pullback_reindex_matrix.1 (Sub.mem_subspace_inf_iff.1 hz).2,
        ((hΓ z).1 (Sub.mem_subspace_inf_iff.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (reindexMatrix R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.mem_map_reindex_matrix, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.mem_subspace_inf_iff.2 ⟨(hΓ _).2 rfl, Sub.mem_pullback_reindex_matrix.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.mem_pullback_reindex_matrix.1 (Sub.mem_subspace_inf_iff.1 hz).2⟩
  have h3 : G ⊓ B'.pullbackTensorValuation (reindexMatrix R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.pullbackTensorValuation (reindexMatrix R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.mem_subspace_inf_iff, Sub.mem_pullback_reindex_matrix, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (reindexMatrix R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.pullbackTensorValuation (reindexMatrix R (Sum.inr : κ → ι ⊕ κ))) := rel_matrix_map_eq_comap M   _ _ _
    _ = M.rel G (B'.pullbackTensorValuation (reindexMatrix R (Sum.inl : ι → ι ⊕ κ))) := rel_eq_of_inf_eq M h3.symm
    _ = M.rel (G.map (reindexMatrix R (Sum.inl : ι → ι ⊕ κ))) B' := (rel_matrix_map_eq_comap M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem rel_matrix_image_eq_matrix_preimage (t : Matrix κ ι M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.endomorphismMatrixImage t) B = M.rel A (B.endomorphismMatrixPreimage t) := by
  obtain ⟨Γ, hGraphAdmissible, hΓ⟩ := exists_endomorphism_matrix_graph (M := M.toSubspaceSystem) t
  exact rel_graph_image_eq_preimage M (Γ := ⟨Γ, hGraphAdmissible⟩) hΓ rfl rfl

private theorem endomorphism_matrix_diagonal_action [DecidableEq ι] (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) :
    endomorphismMatrixAction (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [endomorphism_matrix_action_apply, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem rel_endomorphism_image_eq_preimage (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.endomorphismImage f) B = M.rel A (B.endomorphismPreimage f) := by
  classical
  obtain ⟨Γ, hGraphAdmissible, hΓ⟩ := exists_endomorphism_matrix_graph (M := M.toSubspaceSystem) (Matrix.diagonal fun _ : ι => f)
  refine rel_graph_image_eq_preimage M (Γ := ⟨Γ, hGraphAdmissible⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← endomorphism_matrix_diagonal_action M f]
  exact hΓ x

end Shukta.RelativeRankTheory
end
end
end

section
@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta.RelativeRankTheory
universe u

variable {R : Type} [CommRing R] {M : RelativeRankSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem valuation_distance_triangle (A B C : M.toSubspaceSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) :=
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (rel_triangle_bound M A B C) (rel_triangle_bound M C B A)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

scoped instance relativeRankPseudoEMetric : PseudoEMetricSpace (M.toSubspaceSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by
    show M.rel A A + M.rel A A = 0
    simp [rel_same_eq_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := valuation_distance_triangle

theorem edist_eq_rel_add_rel (A B : M.toSubspaceSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_subspace_edist (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_subspace_edist_swap (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_symm_rel_tendsto_zero {α : Type*} {l : Filter α} {A : α → M.toSubspaceSystem.Sub ι} {B : M.toSubspaceSystem.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

/-- A sequence is Cauchy exactly when its ordered pairs of sufficiently late terms have uniformly small directed relative rank. -/
theorem cauchySeq_iff_eventually_rel_le {A : ℕ → M.toSubspaceSystem.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, fun m hm n hn => (rel_le_subspace_edist _ _).trans (hk m hm n hn).le⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hMeshUpper⟩ := exists_between hε
    obtain ⟨k, hk⟩ := h _ (ENNReal.half_pos hδ.ne')
    exact ⟨k, fun m hm n hn => ((add_le_add (hk m hm n hn) (hk n hn m hm)).trans
      (ENNReal.add_halves δ).le).trans_lt hMeshUpper⟩

theorem subspace_limit_unique_of_strict_rel {N : CompleteRelativeRankSystem.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.toSubspaceSystem.Sub ι}
    {B C : N.toSubspaceSystem.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h := add_eq_zero.1 (EMetric.inseparable_iff.1 (tendsto_nhds_unique_inseparable hB hC))
  exact le_antisymm (N.strict h.1) (N.strict h.2)

theorem continuous_relative_rank : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 ENNReal.ofNat_ne_top fun p q => ?_
  show M.rel p.1 p.2 ≤ M.rel q.1 q.2 + 2 * edist p q
  rw [Prod.edist_eq, two_mul]
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + M.rel q.1 q.2 + M.rel q.2 p.2 :=
        (rel_triangle_bound M _ q.2 _).trans (add_le_add (rel_triangle_bound M _ _ _) le_rfl)
    _ = M.rel q.1 q.2 + (M.rel p.1 q.1 + M.rel q.2 p.2) := by ring
    _ ≤ _ := add_le_add le_rfl (add_le_add ((rel_le_subspace_edist _ _).trans (le_max_left _ _))
        ((rel_le_subspace_edist_swap _ _).trans (le_max_right _ _)))

theorem continuous_of_relative_rank_le {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B =>
    show M.rel (f A) (f B) + M.rel (f B) (f A) ≤ M.rel A B + M.rel B A
    from add_le_add (h A B) (h B A)).continuous

theorem edist_eq_relative_rank_sum {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι => f p.1 p.2 := by
  have hL : LipschitzWith 2 fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι => f p.1 p.2 := fun p q => by
    rw [Prod.edist_eq, ENNReal.coe_ofNat, two_mul]
    calc edist (f p.1 p.2) (f q.1 q.2)
          = M.rel (f p.1 p.2) (f q.1 q.2) + M.rel (f q.1 q.2) (f p.1 p.2) := rfl
      _ ≤ (M.rel p.1 q.1 + M.rel p.2 q.2) + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
          add_le_add (h _ _ _ _) (h _ _ _ _)
      _ = edist p.1 q.1 + edist p.2 q.2 := by simp only [edist_eq_rel_add_rel]; ring
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_right _ _)
  exact hL.continuous

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubspaceSystem.Sub ι} {S S' : M.toSubspaceSystem.Sub ι}
  {B : α → M.toSubspaceSystem.Sub κ} {T : M.toSubspaceSystem.Sub κ}
theorem tendsto_rel_to_limit_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_relative_rank.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_subspace_matrix_map (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_of_relative_rank_le (rel_image_le_of_val_control M t)).tendsto S).comp h
theorem tendsto_subspace_matrix_comap (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).pullbackTensorValuation t) l (𝓝 (T.pullbackTensorValuation t)) :=
  ((continuous_of_relative_rank_le (rel_matrix_comap_le M t)).tendsto T).comp h
theorem tendsto_subspace_inf (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  ((edist_eq_relative_rank_sum (f := fun X Y : M.toSubspaceSystem.Sub ι => X ⊓ Y)
    fun X X' Y Y' => rel_inf_inf_le_add M X X' Y Y').tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_subspace_sup (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  rw [Shukta.RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero] at h h' ⊢
  refine tendsto_nhds_bot_mono' (by simpa using h.add h') fun x => ?_
  calc _ ≤ (M.rel (A x) S + M.rel (A' x) S') + (M.rel S (A x) + M.rel S' (A' x)) :=
        add_le_add (rel_sup_sup_le_add M _ _ _ _) (rel_sup_sup_le_add M _ _ _ _)
    _ = _ := by ring
end Tendsto

/-- A sequence with finite sum of consecutive extended distances converges in a relative-rank complete system. -/
private theorem exists_limit_of_summable_edist (hM : M.IsRelRankComplete) (u : ℕ → M.toSubspaceSystem.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  set s : ℕ → ℝ≥0∞ := fun j => edist (u j) (u (j + 1))
  set T : ℕ → ℝ≥0∞ := fun n => ∑' k, s (k + n)
  have hTailSumConverges : Tendsto T atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add s h
  have hTfin (n : ℕ) : T n ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) s)
  have hUniformUpperOrConvexity (j : ℕ) : M.rel (u (j + 1)) (u j) ≤ s j := rel_le_subspace_edist_swap _ _
  have hStepRelBound (j : ℕ) : M.rel (u j) (u (j + 1)) ≤ s j := rel_le_subspace_edist _ _
  obtain ⟨P, hP0, hPs⟩ : ∃ P : ℕ → ℕ → M.toSubspaceSystem.Sub ι, (∀ n, P n 0 = u n) ∧
      ∀ n m, P n (m + 1) = P n m ⊔ u (n + (m + 1)) :=
    ⟨fun n m => Nat.rec (motive := fun _ => M.toSubspaceSystem.Sub ι) (u n) (fun k X => X ⊔ u (n + (k + 1))) m,
      fun _ => rfl, fun _ _ => rfl⟩
  have hEnvelopeMonotone : ∀ n, Monotone (P n) := fun n =>
    monotone_nat_of_le_succ fun m => by rw [hPs]; exact le_sup_left
  have hTailTermLeEnvelope : ∀ n m, u (n + m) ≤ P n m := by
    rintro n (_ | m)
    · exact (hP0 n).ge
    · rw [hPs]; exact le_sup_right
  have hApproximationBound : ∀ n m, M.rel (P n m) (u n) ≤ T n := by
    intro n m
    have key : M.rel (P n m) (u n) ≤ ∑ i ∈ Finset.range m, s (i + n) := by
      induction m with
      | zero => simp [hP0, rel_same_eq_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range m, s (i + n))]
        refine (rel_triangle_bound M _ (P n m) _).trans (add_le_add ?_ ih)
        rw [hPs, sup_comm, rel_sup_right_eq]
        calc M.rel (u (n + (m + 1))) (P n m) ≤ M.rel (u (n + (m + 1))) (u (n + m)) :=
              rel_le_rel_of_right_ge M _ (hTailTermLeEnvelope n m)
          _ ≤ s (m + n) := by rw [add_comm m n]; exact hUniformUpperOrConvexity (n + m)
    exact key.trans (ENNReal.sum_le_tsum _)
  choose D hRadiusOrCoeffUpper hEnvelopeConvergence using fun n => hM.up (P n) (hEnvelopeMonotone n)
    (ne_top_of_le_ne_top (hTfin n) (iSup_le fun m => by rw [hP0]; exact hApproximationBound n m))
  have hTailConstraint : ∀ n k, M.rel (u (n + k)) (D n) = 0 := fun n k =>
    nonpos_iff_eq_zero.1 ((rel_triangle_bound M _ (P n k) _).trans
      (by rw [M.rel_eq_zero_of_le (hTailTermLeEnvelope n k), hRadiusOrCoeffUpper n k, add_zero]))
  have hEnvelopeRelBound (n : ℕ) : M.rel (D n) (u n) ≤ T n := by
    simpa using ge_of_tendsto' ((hEnvelopeConvergence n).add_const (T n)) fun m =>
      (rel_triangle_bound M (D n) (P n m) (u n)).trans (add_le_add le_rfl (hApproximationBound n m))
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → M.toSubspaceSystem.Sub ι, F 0 = D 0 ∧ ∀ n, F (n + 1) = F n ⊓ D (n + 1) :=
    ⟨fun n => Nat.rec (motive := fun _ => M.toSubspaceSystem.Sub ι) (D 0) (fun k X => X ⊓ D (k + 1)) n,
      rfl, fun _ => rfl⟩
  have hLowerChainAntitone : Antitone F := antitone_nat_of_succ_le fun n => by rw [hFs]; exact inf_le_left
  have hPointwiseDomination : ∀ n, F n ≤ D n := by
    rintro (_ | n)
    · exact hF0.le
    · rw [hFs]; exact inf_le_right
  have huF (m n : ℕ) (hn : m ≤ n) : M.rel (u n) (F m) = 0 := by
    induction m generalizing n with
    | zero => simpa [hF0] using hTailConstraint 0 n
    | succ m ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have key := rel_inf_inf_le_add M (u (m + 1 + k)) (F m) (u (m + 1 + k)) (D (m + 1))
      rwa [inf_idem, ih _ (by omega), hTailConstraint, add_zero, ← hFs, nonpos_iff_eq_zero] at key
  have hu0 : ∀ n, M.rel (u 0) (u n) ≤ ∑' j, s j := by
    intro n
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
    induction n with
    | zero => simp [rel_same_eq_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (rel_triangle_bound M _ (u n) _).trans (add_le_add ih (hStepRelBound n))
  have hbound (n : ℕ) : M.rel (F 0) (F n) ≤ T 0 + ∑' j, s j := by
    refine (rel_triangle_bound M _ (u n) _).trans ?_
    rw [hF0, huF n n le_rfl, add_zero]
    exact (rel_triangle_bound M _ (u 0) _).trans (add_le_add (hEnvelopeRelBound 0) (hu0 n))
  obtain ⟨E, hLowerComparison, hLowerLimitRelZero⟩ := hM.down F hLowerChainAntitone
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hTfin 0, h⟩) (iSup_le hbound))
  refine ⟨E, Shukta.RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.2 ?_⟩
  refine tendsto_nhds_bot_mono' (by simpa using hLowerLimitRelZero.add hTailSumConverges) fun n => add_le_add ?_ ?_
  · exact (rel_triangle_bound M _ (F n) _).trans (by rw [huF n n le_rfl, zero_add])
  · refine (rel_triangle_bound M _ (F n) _).trans ?_
    rw [hLowerComparison n, zero_add]
    exact (rel_le_rel_of_left_le M (hPointwiseDomination n) _).trans (hEnvelopeRelBound n)

theorem completeSpace_of_lattice_limits (hM : M.IsRelRankComplete) : CompleteSpace (M.toSubspaceSystem.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n) fun u hu => ?_
  refine exists_limit_of_summable_edist hM u (ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le))
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_ne_top

theorem exists_limit_of_valuation_cauchy (hM : M.IsRelRankComplete) {A : ℕ → M.toSubspaceSystem.Sub ι} (hA : CauchySeq A) :
    ∃ B, Tendsto A atTop (𝓝 B) :=
  haveI := Shukta.RelativeRankTheory.completeSpace_of_lattice_limits (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem exists_approx_sup_of_iSup_ne_top {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  rcases eq_or_ne (⨆ n, a n) 0 with h0 | h0
  · exact ⟨0, fun m => (le_iSup a m).trans (h0.le.trans (zero_le))⟩
  · obtain ⟨k, hk⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self h h0 hε.ne')
    refine ⟨k, fun m => (le_iSup a m).trans ?_⟩
    rw [add_comm]
    exact tsub_le_iff_right.1 hk.le

theorem cauchySeq_of_monotone_rel_bounded {A : ℕ → M.toSubspaceSystem.Sub ι} (hA : Monotone A)
    (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) : CauchySeq A := by
  refine Shukta.RelativeRankTheory.cauchySeq_iff_eventually_rel_le.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_approx_sup_of_iSup_ne_top h hε
  have hfin : M.rel (A k) (A 0) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  refine ⟨k, fun m hm n hn => (rel_le_rel_of_right_ge M _ (hA hn)).trans ?_⟩
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [← M.rel_add (hA (Nat.zero_le k)) (hA hm)]
  exact hk m

theorem cauchySeq_of_antitone_rel_bounded {A : ℕ → M.toSubspaceSystem.Sub ι} (hA : Antitone A)
    (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) : CauchySeq A := by
  refine Shukta.RelativeRankTheory.cauchySeq_iff_eventually_rel_le.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_approx_sup_of_iSup_ne_top h hε
  have hfin : M.rel (A 0) (A k) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  refine ⟨k, fun m hm n hn => (rel_le_rel_of_left_le M (hA hm) _).trans ?_⟩
  refine ENNReal.le_of_add_le_add_left hfin ?_
  rw [← M.rel_add (hA hn) (hA (Nat.zero_le k)), add_comm]
  exact hk n

private theorem tendsto_zero_each_of_add_tendsto_zero {α : Type*} {l : Filter α} {a b : α → ℝ≥0∞}
    (h : Tendsto (fun x => a x + b x) l (𝓝 0)) : Tendsto a l (𝓝 0) ∧ Tendsto b l (𝓝 0) :=
  ⟨tendsto_nhds_bot_mono' h fun _ => le_self_add, tendsto_nhds_bot_mono' h fun _ => le_add_self⟩

/-- Convergence of every Cauchy sequence gives the monotone and antitone completeness laws for relative rank. -/
theorem rel_complete_of_cauchySeq_converges
    (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.IsRelRankComplete := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (cauchySeq_of_monotone_rel_bounded hA hb)
    obtain ⟨h1, h2⟩ := tendsto_zero_each_of_add_tendsto_zero (Shukta.RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h1 ?_), h2⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.rel_eq_zero_of_le (hA hm)] using rel_triangle_bound M (A n) (A m) B
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (cauchySeq_of_antitone_rel_bounded hA hb)
    obtain ⟨h1, h2⟩ := tendsto_zero_each_of_add_tendsto_zero (Shukta.RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h2 ?_), h1⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.rel_eq_zero_of_le (hA hm)] using rel_triangle_bound M B (A m) (A n)

end Shukta.RelativeRankTheory
end
end
end

section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.RelativeRankTheory
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_le_of_zero_rel_at_endpoints {M : RelativeRankSubspaceSystem.{u} R} {A A' B B' : M.toSubspaceSystem.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle_bound M A A' B).trans (add_le_add le_rfl (rel_triangle_bound M A' B' B))

def congr (M : RelativeRankSubspaceSystem.{u} R) : M.toSubspaceSystem.SubspacePreorder where
  le A B := M.rel A B = 0
  of_le := fun h => M.rel_eq_zero_of_le h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((rel_le_of_zero_rel_at_endpoints (A := A) (A' := B) (B := C) h (M.rel_eq_zero_of_le le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((rel_inf_inf_le M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((rel_sup_sup_le M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((rel_image_le_of_val_control M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((rel_matrix_comap_le M t _ _).trans_eq h)

/-- A candidate relative rank satisfies the laws when its pullback along a surjective homomorphism is a relative rank. -/
theorem is_relative_rank_of_surjective_pullback {M : RelativeRankSubspaceSystem.{u} R} {N : SubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : IsRelativeRank N r := by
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
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf hIntermediateRelation (hIntermediateRelation.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← SubspaceSystem.Hom.app_map_eq, ← SupHomClass.map_sup, ← SubspaceSystem.Hom.app_pullback_eq, hr, hr, M.rel_map]

/-- Any monotone sequence lifts through a surjective join homomorphism to a monotone sequence. -/
private theorem exists_monotone_lift_of_surjective {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

/-- Completeness descends along homomorphisms that are surjective on subspaces and preserve relative rank. -/
theorem rel_complete_of_surjective_hom {M N : RelativeRankSubspaceSystem.{u} R} (hM : M.IsRelRankComplete) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.IsRelRankComplete := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, hLiftedSequenceImage⟩ := exists_monotone_lift_of_surjective (hs ι) hA
    obtain rfl := funext hLiftedSequenceImage
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, hLiftedSequenceImage⟩ := exists_monotone_lift_of_surjective (α := (M.toSubspaceSystem.Sub ι)ᵒᵈ)
      (β := (N.toSubspaceSystem.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (hLiftedSequenceImage n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

/-- Relative rank data have a realization by a complete system whose relative rank detects order. -/
theorem exists_relative_rank_realization (M : RelativeRankSubspaceSystem.{u} R) (h : M.IsRelRankComplete) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := SubspaceSystem.exists_surjective_congruence_quotient M.toSubspaceSystem (RelativeRankTheory.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.toSubspaceSystem.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toSubspaceSystem.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (rel_le_of_zero_rel_at_endpoints (key (e _)) (key (e _).symm))
      (rel_le_of_zero_rel_at_endpoints (key (e _).symm) (key (e _)))
  let P : RelativeRankSubspaceSystem.{u} R := RelativeRankSubspaceSystem.ofSubspaceFamily N r (is_relative_rank_of_surjective_pullback φ hs hr)
  refine ⟨{ toRelativeRankSubspaceSystem := P, strict := ?_, complete := rel_complete_of_surjective_hom (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : SubspaceSystem.{u} R} {N : RelativeRankSubspaceSystem.{u} R} {P : CompleteRelativeRankSystem.{u} R} {φ : M.Hom N.toSubspaceSystem} {ψ : M.Hom P.toSubspaceSystem}
  {c : ℝ≥0}

theorem exists_seq_of_edist_dense (hφ : ∀ B : N.toSubspaceSystem.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.toSubspaceSystem.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem tendsto_nnreal_mul_ennreal {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem edist_eq_scaled_of_rel_eq_scaled
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, h, h, mul_add]

/-- Any sequence of source subspaces approaching a fixed point under the first map approaches a common limit under the second map. -/
theorem exists_common_limit_of_scaled_rel
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toSubspaceSystem.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toSubspaceSystem.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (edist_eq_scaled_of_rel_eq_scaled h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using RelativeRankTheory.tendsto_nnreal_mul_ennreal c hb₀⟩
  obtain ⟨C, hC⟩ := exists_limit_of_valuation_cauchy P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (RelativeRankTheory.tendsto_nnreal_mul_ennreal c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← edist_eq_scaled_of_rel_eq_scaled h]
  exact edist_triangle _ _ _

/-- A map whose relative rank scales by a fixed factor extends uniquely from a dense image to a complete target with the same scaling. -/
theorem exists_unique_extension_of_dense
    (hφ : ∀ ι [Fintype ι] (B : N.toSubspaceSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubspaceSystem.Hom P.toSubspaceSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.toSubspaceSystem.Sub ι) => exists_seq_of_edist_dense (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.toSubspaceSystem.Sub ι) => exists_common_limit_of_scaled_rel (h ι) ⟨_, ha ι B⟩
  have F_eq_weighted_image (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    subspace_limit_unique_of_strict_rel (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toSubspaceSystem.Hom P.toSubspaceSystem :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => subspace_limit_unique_of_strict_rel (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using tendsto_subspace_sup (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              tendsto_subspace_sup (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => subspace_limit_unique_of_strict_rel (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using tendsto_subspace_inf (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              tendsto_subspace_inf (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using F_eq_weighted_image ι ⊤
          map_bot' := by simpa using F_eq_weighted_image ι ⊥ }
      app_map_eq := fun t X => subspace_limit_unique_of_strict_rel (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [SubspaceSystem.Hom.app_map_eq] using tendsto_subspace_matrix_map t (ha _ X)))
        (by simp only [SubspaceSystem.Hom.app_map_eq]; exact tendsto_subspace_matrix_map t (hF _ _ _ (ha _ X)))
      app_pullback_eq := fun t Y => subspace_limit_unique_of_strict_rel (hF _ _ (fun n => (a _ Y n).pullbackTensorValuation t)
        (by simpa only [SubspaceSystem.Hom.app_pullback_eq] using tendsto_subspace_matrix_comap t (ha _ Y)))
        (by simp only [SubspaceSystem.Hom.app_pullback_eq]; exact tendsto_subspace_matrix_comap t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨F_eq_weighted_image, fun ι _ X Y => tendsto_nhds_unique
    (tendsto_rel_to_limit_rel (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using RelativeRankTheory.tendsto_nnreal_mul_ennreal c (tendsto_rel_to_limit_rel (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, hExtensionRelScaling⟩
  refine SubspaceSystem.Hom.ext fun ι _ X => subspace_limit_unique_of_strict_rel ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, hExtensionRelScaling, hExtensionRelScaling, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end Shukta.RelativeRankTheory
end
end
end

section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.RelativeRankTheory
universe u
open SubspaceSystem

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def realUltralimit (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_real_ultralimit_of_bounded (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (realUltralimit 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem real_ultralimit_const (c : ℝ≥0∞) : realUltralimit 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_real_ultralimit_of_bounded 𝒰 _) tendsto_const_nhds

theorem ultralimit_ennreal_add (a b : I → ℝ≥0∞) : realUltralimit 𝒰 (fun i => a i + b i) = realUltralimit 𝒰 a + realUltralimit 𝒰 b :=
  tendsto_nhds_unique (tendsto_real_ultralimit_of_bounded 𝒰 _) ((tendsto_real_ultralimit_of_bounded 𝒰 a).add (tendsto_real_ultralimit_of_bounded 𝒰 b))

variable (M : I → RelativeRankSubspaceSystem.{u} R)

/-- Computes the ultralimit of the directed relative ranks between corresponding components of two product subspaces. -/
def componentwiseUltralimitRel {ι : Type} [Fintype ι] (X Y : (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Sub ι) : ℝ≥0∞ :=
  realUltralimit 𝒰 fun i => (M i).rel (productSubspaceComponent X i) (productSubspaceComponent Y i)

section Comp
variable {N : I → SubspaceSystem.{u} R}

private theorem coordinate_change_eq_comp {A : (SubspaceSystem.indexedSubspaceProduct N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : assembleSubspaces S = A) :
    productSubspaceComponent A = S := by
  subst h; exact product_components_assemble S

private theorem product_components_mono {A B : (SubspaceSystem.indexedSubspaceProduct N).Sub ι} (h : A ≤ B) : productSubspaceComponent A ≤ productSubspaceComponent B :=
  assembled_subspaces_le_iff.1 (by rwa [assemble_product_components, assemble_product_components])

private theorem product_component_inf (A B : (SubspaceSystem.indexedSubspaceProduct N).Sub ι) : productSubspaceComponent (A ⊓ B) = productSubspaceComponent A ⊓ productSubspaceComponent B :=
  coordinate_change_eq_comp (by rw [assemble_subspaces_inf, assemble_product_components, assemble_product_components])

private theorem product_component_map_sup (t : Matrix κ ι R) (A : (SubspaceSystem.indexedSubspaceProduct N).Sub ι) (B : (SubspaceSystem.indexedSubspaceProduct N).Sub κ) :
    productSubspaceComponent (A.map t ⊔ B) = fun i => (productSubspaceComponent A i).map t ⊔ productSubspaceComponent B i := by
  refine coordinate_change_eq_comp ?_
  change assembleSubspaces ((fun i => (productSubspaceComponent A i).map t) ⊔ productSubspaceComponent B) = _
  rw [assemble_subspaces_sup, assemble_subspaces_matrix_map, assemble_product_components, assemble_product_components]

private theorem product_component_matrix_comap (t : Matrix κ ι R) (B : (SubspaceSystem.indexedSubspaceProduct N).Sub κ) :
    productSubspaceComponent (B.pullbackTensorValuation t) = fun i => (productSubspaceComponent B i).pullbackTensorValuation t :=
  coordinate_change_eq_comp (by rw [assemble_subspaces_matrix_comap, assemble_product_components])
end Comp

theorem ultralimit_rel_assembled_subspaces (S T : ∀ i, (M i).toSubspaceSystem.Sub ι) :
    componentwiseUltralimitRel 𝒰 M (assembleSubspaces S) (assembleSubspaces T) = realUltralimit 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [componentwiseUltralimitRel, product_components_assemble]

/-- The relative rank obtained by the construction satisfies the defining relative-rank laws. -/
theorem is_relative_rank_of_construction : IsRelativeRank (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem) (componentwiseUltralimitRel 𝒰 M) :=
  ⟨fun h => by simp only [componentwiseUltralimitRel, fun i => (M i).rel_eq_zero_of_le (product_components_mono h i), real_ultralimit_const],
    fun _ _ => by simp only [componentwiseUltralimitRel, product_component_inf, Pi.inf_apply, RelativeRankSubspaceSystem.rel_eq_rel_inf_right],
    fun h h' => by
      simp only [componentwiseUltralimitRel, ← ultralimit_ennreal_add, fun i => (M i).rel_add (product_components_mono h i) (product_components_mono h' i)],
    fun _ _ _ => by simp only [componentwiseUltralimitRel, product_component_map_sup, product_component_matrix_comap, RelativeRankSubspaceSystem.rel_map]⟩

/-- Equips the product system with the ultralimit of the componentwise relative ranks. -/
def ultraproductRelativeRankSystem : RelativeRankSubspaceSystem.{u} R := .ofSubspaceFamily _ (componentwiseUltralimitRel 𝒰 M) (is_relative_rank_of_construction 𝒰 M)
end Ultra

section Closure
variable {M : SubspaceSystem.{u} R} {Q : RelativeRankSubspaceSystem.{u} R} (φ : M.Hom Q.toSubspaceSystem)

theorem is_relative_rank_pullback : IsRelativeRank M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.rel_eq_zero_of_le (φ.mono h), fun _ _ => by simp only [Hom.subspace_hom_app_inf, RelativeRankSubspaceSystem.rel_eq_rel_inf_right],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.subspace_hom_app_sup, Hom.app_map_eq, Hom.app_pullback_eq, RelativeRankSubspaceSystem.rel_map]⟩

def IsFiltrationUltralimit (X : Q.toSubspaceSystem.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

/-- Collects ambient admissible subspaces that are limits of sequences in a homomorphism's image. -/
def sequentialImageClosure (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], IsFiltrationUltralimit φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_sequential_image_closure_iff [i : Fintype ι] {X : Q.toSubspaceSystem.Sub ι} : X.1 ∈ sequentialImageClosure φ ι ↔ IsFiltrationUltralimit φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem image_mem_sequential_closure (A : M.Sub ι) : IsFiltrationUltralimit φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

/-- Sequential limits of image subspaces satisfy the closure laws for a subspace system. -/
theorem sequential_image_closure_closed : IsSubspaceSystemFamily R Q.W (sequentialImageClosure φ) := by
  constructor
  · intro ι _
    exact (mem_sequential_image_closure_iff (X := ⊥)).2 (φ.subspace_hom_app_bot (ι := ι) ▸ image_mem_sequential_closure φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_sequential_image_closure_iff (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (tendsto_subspace_inf ha hb).congr fun n => (φ.subspace_hom_app_inf _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_sequential_image_closure_iff (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (tendsto_subspace_sup ha hb).congr fun n => (φ.subspace_hom_app_sup _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (mem_sequential_image_closure_iff (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (tendsto_subspace_matrix_map t ha).congr fun n => (φ.app_map_eq t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_sequential_image_closure_iff (X := Sub.pullbackTensorValuation t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).pullbackTensorValuation t, (tendsto_subspace_matrix_comap t hb).congr fun n => (φ.app_pullback_eq t _).symm⟩

/-- Forms the subspace system consisting of sequential limits of image subspaces. -/
def sequentialImageClosureSystem : SubspaceSystem.{u} R := .ofSubspaceFamily Q.W (sequentialImageClosure φ) (sequential_image_closure_closed φ)

/-- Includes the system of sequential limits of image subspaces into the ambient system. -/
def closureInclusionHom : (sequentialImageClosureSystem φ).Hom Q.toSubspaceSystem where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map_eq _ _ := rfl
  app_pullback_eq _ _ := rfl

/-- Factors a homomorphism through the system formed from limits of sequences of its images. -/
def homToImageClosure : M.Hom (sequentialImageClosureSystem φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, mem_sequential_image_closure_iff.2 (image_mem_sequential_closure φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_bot (ι := ι)) :) }
  app_map_eq t A := Subtype.ext (congrArg Subtype.val (φ.app_map_eq t A) :)
  app_pullback_eq t A := Subtype.ext (congrArg Subtype.val (φ.app_pullback_eq t A) :)

/-- Equips the sequential image closure system with the relative rank inherited from the ambient system. -/
def relativeRankImageClosure : RelativeRankSubspaceSystem.{u} R := .ofSubspaceFamily (sequentialImageClosureSystem φ) _ (is_relative_rank_pullback (closureInclusionHom φ))

theorem valuation_limit_comparison (X : (relativeRankImageClosure φ).toSubspaceSystem.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((closureInclusionHom φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (mem_sequential_image_closure_iff (φ := φ) (X := (closureInclusionHom φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

/-- A sequence asymptotic to a Cauchy sequence in a uniform space is Cauchy. -/
theorem cauchySeq_of_asymptotic_cauchy {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

/-- Completeness of the sequential image closure follows when every Cauchy sequence of image subspaces converges in the ambient system. -/
theorem rel_complete_image_closure (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (relativeRankImageClosure φ).IsRelRankComplete := by
  refine rel_complete_of_cauchySeq_converges fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => valuation_limit_comparison φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have hLocalPairingEstimate : Tendsto (fun n => (φ.app ι (A n), (closureInclusionHom φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have hImageCauchy : CauchySeq fun n => (closureInclusionHom φ).app ι (X n) :=
    (cauchySeq_iff_eventually_rel_le (M := Q)).2 ((cauchySeq_iff_eventually_rel_le (M := relativeRankImageClosure φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (cauchySeq_of_asymptotic_cauchy hImageCauchy hLocalPairingEstimate)
  exact ⟨⟨Y.1, (mem_sequential_image_closure_iff (X := Y)).2 ⟨A, hY⟩⟩,
    (tendsto_iff_symm_rel_tendsto_zero (M := relativeRankImageClosure φ)).2 ((tendsto_iff_symm_rel_tendsto_zero (M := Q)).1 (hY.congr_uniformity hLocalPairingEstimate))⟩
end Closure

/-- Maps an object to its constant family in the corresponding product construction. -/
def diagonalEmbedding (𝒰 : Ultrafilter ℕ) (M : RelativeRankSubspaceSystem.{u} R) : M.toSubspaceSystem.Hom (ultraproductRelativeRankSystem 𝒰 fun _ => M).toSubspaceSystem :=
  Hom.productHom fun _ => Hom.identityHom M.toSubspaceSystem

private theorem diagonal_embedding_app (𝒰 : Ultrafilter ℕ) (M : RelativeRankSubspaceSystem.{u} R) (A : M.toSubspaceSystem.Sub ι) :
    (diagonalEmbedding 𝒰 M).app ι A = assembleSubspaces fun _ => A :=
  Hom.product_hom_app _ A

theorem diagonal_embedding_preserves_rel (𝒰 : Ultrafilter ℕ) (M : RelativeRankSubspaceSystem.{u} R) (A B : M.toSubspaceSystem.Sub ι) :
    (ultraproductRelativeRankSystem 𝒰 fun _ => M).rel ((diagonalEmbedding 𝒰 M).app ι A) ((diagonalEmbedding 𝒰 M).app ι B) = M.rel A B := by
  change componentwiseUltralimitRel 𝒰 (fun _ => M) _ _ = _
  rw [diagonal_embedding_app, diagonal_embedding_app, ultralimit_rel_assembled_subspaces, real_ultralimit_const]

/-- A Cauchy sequence in the diagonal copy converges to the ultraproduct subspace represented by that sequence. -/
theorem tendsto_diagonal_of_cauchySeq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : RelativeRankSubspaceSystem.{u} R}
    {A : ℕ → M.toSubspaceSystem.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ultraproductRelativeRankSystem 𝒰 fun _ => M).toSubspaceSystem.Sub ι) (fun n => (diagonalEmbedding 𝒰 M).app ι (A n)) atTop
      (𝓝 (assembleSubspaces A)) := by
  refine (tendsto_iff_symm_rel_tendsto_zero (M := ultraproductRelativeRankSystem 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := cauchySeq_iff_eventually_rel_le.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have hEventuallyLocal : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change componentwiseUltralimitRel 𝒰 (fun _ => M) _ _ + componentwiseUltralimitRel 𝒰 (fun _ => M) _ _ ≤ ε
  rw [diagonal_embedding_app, ultralimit_rel_assembled_subspaces, ultralimit_rel_assembled_subspaces, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (tendsto_real_ultralimit_of_bounded 𝒰 _) (hEventuallyLocal.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (tendsto_real_ultralimit_of_bounded 𝒰 _) (hEventuallyLocal.mono fun i hi => hk i hi n hn))

/-- Every relative-rank system maps densely into a complete system by a homomorphism preserving relative rank. -/
theorem exists_relative_rank_completion (M : RelativeRankSubspaceSystem.{u} R) : ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    (∀ ι [Fintype ι] (B : N.toSubspaceSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (relativeRankImageClosure (diagonalEmbedding 𝒰 M)).IsRelRankComplete := by
    refine rel_complete_image_closure _ fun ι _ A hA => ⟨_, tendsto_diagonal_of_cauchySeq h𝒰 ?_⟩
    rw [cauchySeq_iff_eventually_rel_le] at hA ⊢
    simpa only [diagonal_embedding_preserves_rel] using hA
  obtain ⟨N, ψ, hs, hr⟩ := exists_relative_rank_realization _ hc
  refine ⟨N, ψ.comp (homToImageClosure (diagonalEmbedding 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := valuation_limit_comparison (diagonalEmbedding 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [edist_eq_rel_add_rel] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (diagonal_embedding_preserves_rel 𝒰 M A B)

end Shukta.RelativeRankTheory
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle_bound (A B C : M.toSubspaceSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  exact RelativeRankTheory.rel_triangle_bound M A B C
theorem rel_inf_inf_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  exact RelativeRankTheory.rel_inf_inf_le M A B C
theorem rel_sup_sup_le (A B C : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  exact RelativeRankTheory.rel_sup_sup_le M A B C
theorem rel_image_le_of_val_control (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  exact RelativeRankTheory.rel_image_le_of_val_control M t A B
theorem rel_matrix_comap_le (t : Matrix κ ι R) (A B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.pullbackTensorValuation t) (B.pullbackTensorValuation t) ≤ M.rel A B := by
  exact RelativeRankTheory.rel_matrix_comap_le M t A B
end RelativeRankSubspaceSystem
namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R]
theorem exists_relative_rank_realization (M : RelativeRankSubspaceSystem.{u} R) (h : M.IsRelRankComplete) : ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  exact RelativeRankTheory.exists_relative_rank_realization M h
/-- States that every target subspace can be approximated arbitrarily closely by images in the symmetrized relative rank. -/
def _root_.Shukta.SubspaceSystem.Hom.HasRelativeRankDenseRange {M : SubspaceSystem.{u} R} {N : RelativeRankSubspaceSystem.{u} R} (φ : M.Hom N.toSubspaceSystem) : Prop :=
  ∀ ι [Fintype ι] (B : N.toSubspaceSystem.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem IsRelRankComplete.exists_limit_of_valuation_cauchy {M : RelativeRankSubspaceSystem.{u} R} (h : M.IsRelRankComplete) {ι : Type} [Fintype ι]
    (A : ℕ → M.toSubspaceSystem.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := RelativeRankTheory.exists_limit_of_valuation_cauchy h (RelativeRankTheory.cauchySeq_iff_eventually_rel_le.2 hA)
  exact ⟨B, RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.1 hB⟩
theorem rel_complete_of_cauchySeq_converges {M : RelativeRankSubspaceSystem.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubspaceSystem.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.IsRelRankComplete := by
  refine RelativeRankTheory.rel_complete_of_cauchySeq_converges fun ι _ A hA => ?_
  obtain ⟨B, hB⟩ := h ι A (RelativeRankTheory.cauchySeq_iff_eventually_rel_le.1 hA)
  exact ⟨B, RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.2 hB⟩
/-- Extends the given data from the dense image to the ambient construction. -/
theorem _root_.Shukta.SubspaceSystem.Hom.HasRelativeRankDenseRange.extendFromDenseImage {M : SubspaceSystem.{u} R} {N P : CompleteRelativeRankSystem.{u} R} {φ : M.Hom N.toSubspaceSystem}
    (hφ : SubspaceSystem.Hom.HasRelativeRankDenseRange (N := N.toRelativeRankSubspaceSystem) φ) (ψ : M.Hom P.toSubspaceSystem) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubspaceSystem.Hom P.toSubspaceSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  refine RelativeRankTheory.exists_unique_extension_of_dense (fun ι _ B ε hε => ?_) h
  obtain ⟨A, hA⟩ := hφ ι B ε hε
  exact ⟨A, by rwa [RelativeRankTheory.edist_eq_rel_add_rel]⟩
theorem rel_matrix_image_sup_eq_preimage (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι M.toSubspaceSystem.admissibleEndomorphismAlgebra)
    (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) : M.rel (A.endomorphismMatrixImage t ⊔ B) B = M.rel A (B.endomorphismMatrixPreimage t) := by
  rw [RelativeRankTheory.rel_sup_right_eq, RelativeRankTheory.rel_matrix_image_eq_matrix_preimage]
theorem rel_endomorphism_sup_eq_preimage (M : RelativeRankSubspaceSystem.{u} R) {ι : Type} [Fintype ι] (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra)
    (A B : M.toSubspaceSystem.Sub ι) :
    M.rel (A.endomorphismImage f ⊔ B) B = M.rel A (B.endomorphismPreimage f) := by
  rw [RelativeRankTheory.rel_sup_right_eq, RelativeRankTheory.rel_endomorphism_image_eq_preimage]
theorem rel_product_eq_sum (M : RelativeRankSubspaceSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toSubspaceSystem.Sub ι) :
    M.rel (SubspaceSystem.Sub.indexedSubspaceProduct A) (SubspaceSystem.Sub.indexedSubspaceProduct B) = ∑ j, M.rel (A j) (B j) := by
  exact RelativeRankTheory.rel_product_eq_sum M A B
/-- Every relative-rank system has a relative-rank-preserving homomorphism with dense range into a complete system. -/
theorem exists_rel_completion_with_dense_range (M : RelativeRankSubspaceSystem.{u} R) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem), SubspaceSystem.Hom.HasRelativeRankDenseRange (N := N.toRelativeRankSubspaceSystem) φ ∧
      ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hd, hr⟩ := RelativeRankTheory.exists_relative_rank_completion M
  refine ⟨N, φ, fun ι _ B ε hε => ?_, hr⟩
  obtain ⟨A, hA⟩ := hd ι B ε hε
  exact ⟨A, by rwa [RelativeRankTheory.edist_eq_rel_add_rel] at hA⟩
theorem exists_relative_rank_completion (M : RelativeRankSubspaceSystem.{u} R) : ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem),
    ∀ ι [Fintype ι] (A B : M.toSubspaceSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, -, hr⟩ := exists_rel_completion_with_dense_range M
  exact ⟨N, φ, hr⟩
end RelativeRankSubspaceSystem

end Shukta
end
end
end

section
@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta.RelativeRankTheory
universe u
open SubspaceSystem SubspaceSystem.Sub

section CompleteRelativeRankSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot_eq_card_mul :
    M.rel (⊤ : M.toSubspaceSystem.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubspaceSystem.Sub Unit) ⊥ := by
  simpa using rel_pow_eq_card_mul M.toRelativeRankSubspaceSystem ι (⊤ : M.toSubspaceSystem.Sub Unit) ⊥

theorem rel_top_bot_ne_top : M.rel (⊤ : M.toSubspaceSystem.Sub ι) ⊥ ≠ ∞ :=
  rel_top_bot_eq_card_mul (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem relative_rank_ne_top (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (rel_le_of_le_of_ge M.toRelativeRankSubspaceSystem le_top bot_le)

theorem iSup_relative_rank_ne_top (A B : ℕ → M.toSubspaceSystem.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ => rel_le_of_le_of_ge M.toRelativeRankSubspaceSystem le_top bot_le)

/-- Computes rank from the defining relative rank or the rank difference of a matrix presentation. -/
abbrev presentationRank (A : M.toSubspaceSystem.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem rank_eq_rel_toReal_add_rank_inf (A B : M.toSubspaceSystem.Sub ι) : presentationRank A = (M.rel A B).toReal + presentationRank (A ⊓ B) := by
  unfold presentationRank
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.rel_eq_rel_inf_right,
    ENNReal.toReal_add (relative_rank_ne_top _ _) (relative_rank_ne_top _ _)]

theorem rank_eq_rel_add_rank_of_le {A B : M.toSubspaceSystem.Sub ι} (h : B ≤ A) : presentationRank A = (M.rel A B).toReal + presentationRank B := by
  rw [rank_eq_rel_toReal_add_rank_inf A B, inf_eq_right.2 h]

theorem rank_sup_add_rank_inf (A B : M.toSubspaceSystem.Sub ι) : presentationRank (A ⊔ B) + presentationRank (A ⊓ B) = presentationRank A + presentationRank B := by
  rw [rank_eq_rel_add_rank_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_right_eq M.toRelativeRankSubspaceSystem A B, rank_eq_rel_toReal_add_rank_inf A B]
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

theorem exists_isLUB_with_valuation (s : Set (M.toSubspaceSystem.Sub ι)) : ∃ B, IsLUB s B :=
  @ContinuousValuedLattice.exists_isLUB_of_bounded_order _ _ (ultralimitRelativeValuation (M := M) (ι := ι)) _ s

theorem exists_isGLB_with_valuation (s : Set (M.toSubspaceSystem.Sub ι)) : ∃ B, IsGLB s B :=
  @ContinuousValuedLattice.exists_isGLB_of_bounded_order _ _ (ultralimitRelativeValuation (M := M) (ι := ι)) _ s

theorem rank_eq_rank_add_inf_of_rel_eq {A K : M.toSubspaceSystem.Sub ι} {A' : M.toSubspaceSystem.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    presentationRank A = presentationRank A' + presentationRank (A ⊓ K) := by
  simpa only [presentationRank, h] using rank_eq_rel_toReal_add_rank_inf A K
end CompleteRelativeRankSystem

/-- The supremum of the individual column images equals the matrix image of the product of the assigned unit subspaces. -/
theorem iSup_column_images_eq_product_map {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.localFiltrationBoxDefect (fun k => t k i) (U i)).1 =
      ((Sub.indexedSubspaceProduct U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.mem_subspace_vector_image.1 hx
    refine Sub.mem_subspace_map.2 ⟨fun p => if p.2 = i then w else 0, Sub.mem_indexed_subspace_product.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [generated_subspace_action_apply, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_subspace_map.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.mem_subspace_vector_image.2 ⟨x ((), i), Sub.mem_indexed_subspace_product.1 hx i, rfl⟩) using 1
    ext k
    simp [generated_subspace_action_apply, Fintype.sum_prod_type]

section CompleteLatticeMapLaws
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : BoundedLatticeHom L L')
  (statusFlagWeight : ∀ a, val (f a) = val a)
include statusFlagWeight

theorem rank_preserving_map_iSup {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)]; 
    
    exact this _
  intro J a
  refine (ContinuousValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [statusFlagWeight]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_sup_val_approx a hε
  have := ContinuousValuedLattice.val_le_val_of_le ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [statusFlagWeight (s.sup a)]

theorem rank_preserving_map_iInf {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine ContinuousValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono f).map_iInf_le ?_
  rw [statusFlagWeight]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_inf_val_approx a hε
  have := ContinuousValuedLattice.val_le_val_of_le ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [statusFlagWeight (s.inf a)]
end CompleteLatticeMapLaws

end Shukta.RelativeRankTheory
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] (M : RankedSubspaceSystem.{u} R)
abbrev Sub (ι : Type) := M.toSubspaceSystem.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- Computes the real rank of an admissible subspace from its relative rank over bottom. -/
def subspaceRank (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_isLUB_ranked_subspaces (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := RelativeRankTheory.exists_isLUB_with_valuation s
theorem exists_isGLB_ranked_subspaces (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := RelativeRankTheory.exists_isGLB_with_valuation s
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
instance : NormalizedCompleteValuedLattice (M.Sub ι) where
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
  rw [subspaceRank, RelativeRankTheory.rel_top_bot_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
/-- Matrix rank-nullity expresses the rank of an admissible subspace as the sum of its image rank and the rank of its intersection with the kernel. -/
theorem rank_eq_matrix_image_add_kernel (t : Matrix κ ι R) (A : M.Sub ι) :
    subspaceRank A = subspaceRank (A.map t) + subspaceRank (A ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) :=
  RelativeRankTheory.rank_eq_rank_add_inf_of_rel_eq (RelativeRankTheory.rel_matrix_map_eq_comap M.toRelativeRankSubspaceSystem t A ⊥)
theorem subspace_rank_direct_sum (A : M.Sub ι) (B : M.Sub κ) : subspaceRank (A.degree_direct_sum_of_generated B : M.Sub (ι ⊕ κ)) = subspaceRank A + subspaceRank B := by
  simp [subspaceRank, RelativeRankTheory.rel_direct_sum_bot, ENNReal.toReal_add, RelativeRankTheory.relative_rank_ne_top]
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
  rw [subspaceRank, ← SubspaceSystem.Sub.indexed_subspace_product_bot, RelativeRankTheory.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ => relative_rank_ne_top _ _]; rfl
theorem subspace_rank_pow_eq_card_mul (U : M.Sub Unit) : subspaceRank (U.pow ι : M.Sub ι) = Fintype.card ι * subspaceRank U := by
  rw [subspaceRank, ← SubspaceSystem.Sub.subspace_coordinate_power_bot, RelativeRankTheory.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem subspace_rank_matrix_map_le (t : Matrix κ ι R) (A : M.Sub ι) : subspaceRank (A.map t : M.Sub κ) ≤ subspaceRank A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (rank_eq_matrix_image_add_kernel t A).symm
theorem rank_eq_endomorphism_image_add_kernel (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A : M.Sub ι) :
    subspaceRank A = subspaceRank (A.endomorphismImage f : M.Sub ι) + subspaceRank (A ⊓ SubspaceSystem.Sub.endomorphismPreimage f ⊥) :=
  RelativeRankTheory.rank_eq_rank_add_inf_of_rel_eq (RelativeRankTheory.rel_endomorphism_image_eq_preimage M.toRelativeRankSubspaceSystem f A ⊥)
private theorem point_valuation_dist_le_sqrt_rank_dist {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : ContinuousValuedLattice.valuationDistance C D ≤ ContinuousValuedLattice.valuationDistance A B := by
  simp only [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, ← rel_toReal_eq_lattice_rel]
  gcongr <;> simp [relative_rank_ne_top, *]
theorem lattice_dist_matrix_map_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ContinuousValuedLattice.valuationDistance (A.map t : M.Sub κ) (B.map t) ≤ ContinuousValuedLattice.valuationDistance A B :=
  point_valuation_dist_le_sqrt_rank_dist (RelativeRankTheory.rel_image_le_of_val_control M.toRelativeRankSubspaceSystem t A B) (RelativeRankTheory.rel_image_le_of_val_control M.toRelativeRankSubspaceSystem t B A)
theorem lattice_dist_matrix_comap_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    ContinuousValuedLattice.valuationDistance (A.pullbackTensorValuation t : M.Sub ι) (B.pullbackTensorValuation t) ≤ ContinuousValuedLattice.valuationDistance A B :=
  point_valuation_dist_le_sqrt_rank_dist (RelativeRankTheory.rel_matrix_comap_le M.toRelativeRankSubspaceSystem t A B) (RelativeRankTheory.rel_matrix_comap_le M.toRelativeRankSubspaceSystem t B A)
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
    (SubspaceSystem.Sub.indexedSubspaceProduct U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext (by rw [coe_subspace_iSup_of_finite]; exact RelativeRankTheory.iSup_column_images_eq_product_map t U)
theorem rank_pow_sub_le_card_mul (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp only [lattice_val_eq_subspace_rank, subspace_rank_pow_eq_card_mul, mul_sub, le_refl]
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
theorem identityHom (M : RankedSubspaceSystem.{u} R) : IsRankPreservingHom (SubspaceSystem.Hom.identityHom M.toSubspaceSystem) := fun _ _ _ => by simp
include h
theorem comp {ψ : N.toSubspaceSystem.Hom P.toSubspaceSystem} (h' : IsRankPreservingHom ψ) : IsRankPreservingHom (ψ.comp φ) :=
  fun ι _ A => by simp [h ι A, h' ι]
theorem rank_preserving_hom_lattice_rel (A B : M.Sub ι) :
    ContinuousValuedLattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ContinuousValuedLattice.rel A B := by
  simp only [ContinuousValuedLattice.rel, ← SubspaceSystem.Hom.subspace_hom_app_inf, lattice_val_eq_subspace_rank, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal_lattice_rel, rel_eq_ofReal_lattice_rel, h.rank_preserving_hom_lattice_rel]
theorem valuationDistance (A B : M.Sub ι) : ContinuousValuedLattice.valuationDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ContinuousValuedLattice.valuationDistance A B := by
  rw [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, h.rank_preserving_hom_lattice_rel, h.rank_preserving_hom_lattice_rel]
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
end RankedSubspaceSystem

end Shukta
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M N P : RankedSubspaceSystem.{u} R}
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

end Shukta
end
end
end

section
@[expose] public section

open scoped ENNReal
noncomputable section
namespace Shukta
universe u

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem SubspaceSystem.Sub

theorem rel_same_eq_zero (A : M.toSubspaceSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_sup_right_eq (A B : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem rel_sup_left_eq (A B : M.toSubspaceSystem.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, rel_sup_right_eq]

theorem rel_eq_of_inf_eq {A B B' : M.toSubspaceSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_eq_rel_inf_right A B, h, M.rel_eq_rel_inf_right]

theorem rel_le_rel_of_left_le {A A' : M.toSubspaceSystem.Sub ι} (h : A ≤ A') (B : M.toSubspaceSystem.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_right_eq M A, ← rel_sup_right_eq M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_le_rel_of_right_ge (A : M.toSubspaceSystem.Sub ι) {B B' : M.toSubspaceSystem.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_eq_rel_inf_right A B, ← M.rel_eq_rel_inf_right A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_matrix_map_eq_comap (t : Matrix κ ι R) (A : M.toSubspaceSystem.Sub ι) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.pullbackTensorValuation t) := by
  rw [← M.rel_map, rel_sup_right_eq]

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

private theorem rel_direct_sum_left_top (X : M.toSubspaceSystem.Sub ι) (Y Z : M.toSubspaceSystem.Sub κ) :
    M.rel (X.degree_direct_sum_of_generated Y) ((⊤ : M.toSubspaceSystem.Sub ι).degree_direct_sum_of_generated Z) = M.rel Y Z := by
  rw [subspace_direct_sum_eq_inf_pullbacks ⊤ Z, subspace_pullback_top, top_inf_eq, ← rel_matrix_map_eq_comap]
  congr
  ext y
  simp only [mem_map_reindex_matrix, mem_subspace_direct_sum]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem rel_direct_sum_right_top (X W : M.toSubspaceSystem.Sub ι) (Y : M.toSubspaceSystem.Sub κ) :
    M.rel (X.degree_direct_sum_of_generated Y) (W.degree_direct_sum_of_generated (⊤ : M.toSubspaceSystem.Sub κ)) = M.rel X W := by
  rw [subspace_direct_sum_eq_inf_pullbacks W ⊤, subspace_pullback_top, inf_top_eq, ← rel_matrix_map_eq_comap]
  congr
  ext y
  simp only [mem_map_reindex_matrix, mem_subspace_direct_sum]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem rel_direct_sum_direct_sum (A B : M.toSubspaceSystem.Sub ι) (A' B' : M.toSubspaceSystem.Sub κ) :
    M.rel (A.degree_direct_sum_of_generated A') (B.degree_direct_sum_of_generated B') = M.rel A B + M.rel A' B' := by
  rw [← M.rel_eq_rel_inf_right (A.degree_direct_sum_of_generated A'), generated_direct_sum_inf,
    M.rel_add (generated_direct_sum_mono le_rfl inf_le_left) (generated_direct_sum_mono inf_le_left le_rfl),
    ← rel_direct_sum_right_top M A B A', ← rel_direct_sum_left_top M (A ⊓ B) A' B',
    ← M.rel_eq_rel_inf_right _ (B.degree_direct_sum_of_generated ⊤), ← M.rel_eq_rel_inf_right _ ((⊤ : M.toSubspaceSystem.Sub ι).degree_direct_sum_of_generated B')]
  simp only [generated_direct_sum_inf, inf_top_eq]
end RelativeRankSubspaceSystem

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_rank_nonneg (A : M.Sub ι) : 0 ≤ subspaceRank A := ENNReal.toReal_nonneg

theorem subspace_rank_mono {A B : M.Sub ι} (h : A ≤ B) : subspaceRank A ≤ subspaceRank B := strictMono_subspace_rank.monotone h

theorem eq_of_le_of_rank_ge {A B : M.Sub ι} (h : A ≤ B) (h' : subspaceRank B ≤ subspaceRank A) : A = B :=
  h.eq_of_not_lt fun hl => (strictMono_subspace_rank hl).not_ge h'

theorem rel_toReal_eq_rank_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = subspaceRank A - subspaceRank B := by
  unfold subspaceRank
  rw [M.rel_add bot_le h, ENNReal.toReal_add (relative_rank_ne_top A B) (relative_rank_ne_top B ⊥),
    add_sub_cancel_right]

theorem valuation_distance_eq_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : ContinuousValuedLattice.valuationDistance A B = subspaceRank A - subspaceRank B := by
  simp [ContinuousValuedLattice.valuationDistance, h, lattice_val_eq_subspace_rank]

/-- The sum of lattice distances between matrix images and between kernel intersections is bounded by the original distance. -/
theorem lattice_dist_map_add_kernel_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ContinuousValuedLattice.valuationDistance (A.map t : M.Sub κ) (B.map t) +
      ContinuousValuedLattice.valuationDistance (A ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) (B ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) ≤ ContinuousValuedLattice.valuationDistance A B := by
  simp only [ContinuousValuedLattice.valuationDistance, lattice_val_eq_subspace_rank, ← SubspaceSystem.Sub.subspace_map_sup, inf_inf_inf_comm, inf_idem]
  linarith [rank_eq_matrix_image_add_kernel t (A ⊔ B), rank_eq_matrix_image_add_kernel t (A ⊓ B), subspace_rank_mono (SubspaceSystem.Sub.matrix_map_inf_le t A B),
    subspace_rank_mono (M := M) (sup_le (inf_le_inf_right (SubspaceSystem.Sub.pullbackTensorValuation t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end RankedSubspaceSystem

end Shukta
end
end
end
