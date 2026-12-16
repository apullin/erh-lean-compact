module

public import Valuation.Local.PrimePlaceData
import Valuation.Local.PrimeFieldReduction
public import Ultraproduct.BinaryPartitionLifts
public import Ultraproduct.FolnerReplication
public import RankedSubspace.ConstraintRealization
public import PolynomialFiltration.GeneratedPairings
public import Filtration.Valued.OppositePairings
public import Valuation.Local.Saturation
public import RankedSubspace.GradedSubquotients
public import Mathlib
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import Ultraproduct.RankedSystems
public import Filtration.Partition.EntropyInputs

/-! Computes prime-local determinant indices, controls reduction errors by matrix defects, and bounds adelic elimination chains by weighted rank entropy. -/

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
universe u

theorem ShuktaReductionData.exists_unique_extension_of_dense {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K'] {A : FilteredSubspaceSystem ℚ} {T : ClosedSubspaceSystem} {b : SaturatedSubspaceEmbedding A.M T} (r : ShuktaReductionData A b K) :
    Nonempty (ShuktaReductionData A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := RankedSubspaceSystem.exists_algebraic_baseChange (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.exists_equivariant_group_action ⟨r.res.act, r.res.subspace_action_preserves_rank⟩
  have h : r.res.FilteredReductionHom N ⟨B.app Unit, OrderHomClass.mono _⟩ b' :=
    { subspaceRank := B.rank_app_eq Unit
      top := TopHomClass.map_top (B.app Unit)
      act := fun g S => hb' g Unit S
      pair := fun _ _ _ _ _ _ => (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.rank_app_eq Unit _)
      power := by
        intro m c ρ κ _ _ v x a hx
        exact B.congr (fun i => (r.res.F (c.pow (x i))).step (a i))
          (fun i => (r.res.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))
          (fun t a' => r.res.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id }
  have hr : ∀ {ι} [Fintype ι] (S S' : r.res.M.Sub ι), N.rel (B.app ι S) (B.app ι S') = r.res.M.rel S S' := fun S S' => by
    refine (ENNReal.toReal_eq_toReal_iff' (RankedSubspaceSystem.relative_rank_ne_top _ _) (RankedSubspaceSystem.relative_rank_ne_top _ _)).1 ?_
    rw [RankedSubspaceSystem.rel_toReal_eq_lattice_rel, RankedSubspaceSystem.rel_toReal_eq_lattice_rel]
    show val (B.app _ S) - val (B.app _ S ⊓ B.app _ S') = val S - val (S ⊓ S')
    rw [← InfHomClass.map_inf]
    exact congrArg₂ (· - ·) (B.rank_app_eq _ S) (B.rank_app_eq _ _)
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (castIntMatrix K' t) = B.app κ (X.map (castIntMatrix K t)) := fun t X => by
    rw [B.app_map_eq]; congr 1; ext; simp
  exact ⟨{ res := h.shukta_witness_of_extremal_flat
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           reduction_preserves_rank := fun S => (B.rank_app_eq _ _).trans (r.reduction_preserves_rank S)
           reduction_realization_step := fun x a hx => (congrArg (B.app Unit) (r.reduction_realization_step x a hx)).trans (ValuedFiltration.step_map_valuation_preserving
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.subspaceRank h.top (r.res.F x) a).symm
           reduction_equivariant := fun g ι _ S => (congrArg (B.app ι) (r.reduction_equivariant g ι S)).trans (hb' g ι _).symm
           reduction_preserves_direct_sum := fun S S' => (congrArg (B.app _) (r.reduction_preserves_direct_sum S S')).trans (B.subspace_hom_app_direct_sum _ _)
           reduction_map_le_and_defect_le := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.reduction_map_le_and_defect_le t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (castIntMatrix ℚ t))))) (e t (r.red S))).trans
                (hr _ _)).trans_le (r.reduction_map_le_and_defect_le t S).2⟩ }⟩



/-- Produces ShuktaReductionData over the algebraic closure of F_P for every prime P. -/
theorem ShuktaConstructionData.PrimeLocalData.nonempty_algClosure_reduction_data {Z : ShuktaConstructionData} (P : Nat.Primes) (D : Z.PrimeLocalData P) :
    Nonempty (ShuktaReductionData Z.toFilteredSubspaceSystem2 D.localizationMorphism (primeFieldAlgClosure P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact D.nonempty_zmod_reduction_data.elim (·.exists_unique_extension_of_dense)


theorem SaturatedSubspaceEmbedding.exists_continuous_filtration_lift {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T) (hm : M.totalValuation = 1) :
    ∃ filtrationLift : M.F → T.X, Continuous filtrationLift ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β))) (filtrationLift y).pt.1 :=
  T.exists_continuous_filtration_lift (𝔏 := M.Sub Unit) hm b.localSubspaceOrderHom (fun S => (b.pure S).1) fun S => (b.pure S).2

/-- Packages a prime localization morphism into the continuous filtration-to-place embedding structure. -/
def SaturatedSubspaceEmbedding.toPlaceEmbedding {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T) (hm : M.totalValuation = 1) : FiltrationLift (M.Sub Unit) where
  T := T
  total_valuation_eq_one := hm
  localSubspaceOrderHom := b.localSubspaceOrderHom
  pure S := (b.pure S).1
  local_subspace_rank_eq_val S := (b.pure S).2
  B := Set.univ
  is_nonempty_closed_geodesic_convex := haveI : Nonempty T.X := ⟨(b.exists_continuous_filtration_lift hm).choose 0⟩; IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ
  filtrationLift := (b.exists_continuous_filtration_lift hm).choose
  filtration_lift_mem_target _ := trivial
  continuous_filtration_lift := (b.exists_continuous_filtration_lift hm).choose_spec.1
  finite_range_lift_spec := (b.exists_continuous_filtration_lift hm).choose_spec.2




namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem isGeneratedSubspace_sSup_finite {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) :
    SubspaceSystem.IsGeneratedSubspace 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem isGeneratedSubspace_sInf_finite {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) :
    SubspaceSystem.IsGeneratedSubspace 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
end RankedSubspaceSystem

namespace ArithmeticShukta
open SubspaceSystem.Sub
variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem action_rightBlockInclusionMatrix (x : κ → A.M.W) :
    generated_subspace_action A.M.W (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [generated_subspace_action_apply, rightBlockInclusionMatrix]
private theorem action_leftBlockProjectionMatrix (z : ι ⊕ κ → A.M.W) :
    generated_subspace_action A.M.W (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [generated_subspace_action_apply, leftBlockProjectionMatrix]

private theorem action_kernelGraphMatrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    generated_subspace_action A.M.W (castIntMatrix ℚ (Matrix.fromBlocks t (-1) 1 0)) x =
      Sum.elim (generated_subspace_action A.M.W (castIntMatrix ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [generated_subspace_action_apply, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]

/-- Closure axioms for a subspace predicate under top, direct sum, reindexing, injective images, flat, and projection. -/
structure IsSubspaceInductionClosed (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' → Q (ι ⊕ κ) (shuktaSubspaceDirectSum S S')
  perm : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (reindexShuktaSubspace e S)
  img : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι}, Function.Injective g.mulVec → Q ι S → Q κ (integerMatrixSubspaceImage g S)
  flat : ∀ {ι κ} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S) ∧ Q ι (leftProjectionSubspace S)

namespace IsSubspaceInductionClosed
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : IsSubspaceInductionClosed Q)
include hQ

theorem subspace_ind_int_image (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (integerMatrixSubspaceImage t S) := by
  classical
  convert (hQ.flat (hQ.img (Matrix.fromRows t 1) (fun v w e => funext fun i => by simpa [Matrix.fromRows_mulVec] using congrFun e (.inr i)) h)).2
  exact subspace_eq_of_mem_iff fun x => by simp [Matrix.fromRows_map, generated_action_fromRows_apply, action_leftBlockProjectionMatrix]
theorem subspace_ind_bot (ι : Type) [Fintype ι] : Q ι ⊥ := by
  simpa [integerMatrixSubspaceImage] using hQ.subspace_ind_int_image (0 : Matrix ι Unit ℤ) hQ.top
theorem subspace_ind_top_of_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact (top_unique fun x _ => ⟨x ∘ e, mem_subspace_top _, by ext k; simp [generated_subspace_action_apply, reindexingPermutationMatrix]; exact (Fintype.sum_eq_single (e.symm k) fun i hi => if_neg fun h => hi (h ▸ e.symm_apply_apply i).symm).trans (by simp)⟩).symm
theorem top_mem_subspace_system (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.subspace_ind_top_of_equiv (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact (subspace_eq_of_isEmpty_index (⊥ : A.M.Sub (Fin 0)) ⊤) ▸ hQ.subspace_ind_bot _
  | succ n ih => exact hQ.subspace_ind_top_of_equiv finSumFinEquiv (by simpa [shuktaSubspaceDirectSum] using hQ.sum ih (hQ.subspace_ind_top_of_equiv (Equiv.ofUnique Unit (Fin 1)) hQ.top))
theorem inf_comap_mem_lattice (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ pullbackTensorValuation (castIntMatrix ℚ t) S') := by
  classical
  have := (hQ.flat (hQ.subspace_ind_int_image (Matrix.fromBlocks t (-1) (1 : Matrix ι ι ℤ) 0) (hQ.sum h h'))).1
  convert this
  refine subspace_eq_of_mem_iff fun x => ?_
  simp only [action_rightBlockInclusionMatrix, mem_subspace_map, action_kernelGraphMatrix, mem_subspace_inf_iff, mem_subspace_pullback, mem_subspace_direct_sum]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (generated_subspace_action A.M.W (castIntMatrix ℚ t) x), ⟨h1, h2⟩, by simp⟩
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
/-- Induction principle showing any closed predicate holding on generators holds on all generated subspaces. -/
theorem subspace_ind_of_generated {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : SubspaceSystem.IsGeneratedSubspace 𝒰 ι S) : Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.subspace_ind_bot ι
  | inf _ _ a b => simpa using hQ.inf_comap_mem_lattice 1 a b
  | sup _ _ a b =>
    convert hQ.subspace_ind_int_image (Matrix.fromCols 1 1) (hQ.sum a b)
    rw [integerMatrixSubspaceImage, castIntMatrix, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one, matrix_map_direct_sum_fromCols, subspace_map_one, subspace_map_one]
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := SaturatedSubspaceRealization.exists_unit_smul_int_matrix t
    rw [matrix_map_unit_smul hc]; exact hQ.subspace_ind_int_image t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := SaturatedSubspaceRealization.exists_unit_smul_int_matrix t
    simpa [matrix_comap_unit_smul hc] using hQ.inf_comap_mem_lattice t' (hQ.top_mem_subspace_system _) b
end IsSubspaceInductionClosed

theorem top_mem_generating_filtration_steps (A : ArithmeticShukta) : (⊤ : A.M.Sub Unit) ∈ A.generatingFiltrationSteps := A.toFilteredSubspaceSystem.top_mem_generating_filtration_steps
theorem bot_mem_generating_filtration_steps (A : ArithmeticShukta) : (⊥ : A.M.Sub Unit) ∈ A.generatingFiltrationSteps := A.toFilteredSubspaceSystem.bot_mem_generating_filtration_steps
theorem isGeneratedSubspace_of_mem_gen {U : A.M.Sub Unit} (h : U ∈ A.generatingFiltrationSteps) : A.IsGeneratedSubspace U := .gen h
theorem isGeneratedSubspace_bot : A.IsGeneratedSubspace (⊥ : A.M.Sub ι) := .bot ι
theorem isGeneratedSubspace_top : A.IsGeneratedSubspace (⊤ : A.M.Sub ι) := .top ι
theorem isGeneratedSubspace_inf {S S' : A.M.Sub ι} (h : A.IsGeneratedSubspace S) (h' : A.IsGeneratedSubspace S') : A.IsGeneratedSubspace (S ⊓ S') := h.inf h'
theorem isGeneratedSubspace_sup {S S' : A.M.Sub ι} (h : A.IsGeneratedSubspace S) (h' : A.IsGeneratedSubspace S') : A.IsGeneratedSubspace (S ⊔ S') := h.sup h'
theorem isGeneratedSubspace_map (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace (S.map t : A.M.Sub κ) :=
  h.map t
theorem isGeneratedSubspace_comap (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.IsGeneratedSubspace S) :
    A.IsGeneratedSubspace (S.pullbackTensorValuation t : A.M.Sub ι) :=
  h.comap t
theorem isGeneratedSubspace_int_kernel_part (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace (integerMatrixKernelPart t S) :=
  h.inf (.comap _ (.bot _))
theorem isGeneratedSubspace_direct_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.IsGeneratedSubspace S) (h' : A.IsGeneratedSubspace S') :
    A.IsGeneratedSubspace (shuktaSubspaceDirectSum S S') :=
  h.degree_direct_sum_of_generated h'
theorem isGeneratedSubspace_pi_subspace {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsGeneratedSubspace (S j)) :
    A.IsGeneratedSubspace (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) := .indexedSubspaceProduct h
theorem is_generated_coordinate_product {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsGeneratedSubspace (U j)) : A.IsGeneratedSubspace (PolynomialFiltrations.coordinateProduct U) :=
  by rw [PolynomialFiltrations.coordinateProduct, ← Finset.inf_univ_eq_iInf]; exact .generated_finset_inf _ fun j _ => (h j).comap _
theorem isGeneratedSubspace_act (g : finiteRenamingGroup RichIndex) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace ((A.act.hom g).app ι S) :=
  h.generated_subspace_action g
/-- Structural induction principle for generated subspaces of an ArithmeticShukta. -/
theorem isGeneratedSubspace_induction {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.generatingFiltrationSteps, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
      A.IsGeneratedSubspace S → A.IsGeneratedSubspace S' →
      P ι S → P κ S' → P (ι ⊕ κ) (shuktaSubspaceDirectSum S S'))
    (hStepPerm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      A.IsGeneratedSubspace S → P ι S → P κ (reindexShuktaSubspace e S))
    (hImageSetIdentity : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGeneratedSubspace S →
      Function.Injective g.mulVec → P ι S → P κ (integerMatrixSubspaceImage g S))
    (hDecompositionEq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsGeneratedSubspace S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (leftProjectionSubspace S))
    {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : P ι S := by
  have hQ : IsSubspaceInductionClosed fun ι [Fintype ι] S => A.IsGeneratedSubspace S ∧ P ι S :=
    ⟨⟨isGeneratedSubspace_top, step _ A.top_mem_generating_filtration_steps⟩,
      fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a.degree_direct_sum_of_generated b, hsum _ _ a b p q⟩,
      fun e _ ⟨a, p⟩ => ⟨a.map _, hStepPerm e _ a p⟩, fun g _ hg ⟨a, p⟩ => ⟨a.map _, hImageSetIdentity g _ a hg p⟩,
      fun ⟨a, p⟩ => ⟨⟨a.comap _, (hDecompositionEq _ a p).1⟩, a.map _, (hDecompositionEq _ a p).2⟩⟩
  exact (hQ.subspace_ind_of_generated (fun U hU => ⟨.gen hU, step U hU⟩) h).2
variable {y z : A.M.F}
theorem IsFinitelyGeneratedFiltration.isFinitelyGeneratedFiltration_of_finset {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.IsGeneratedSubspace S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFinitelyGeneratedFiltration y :=
      ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 fun a => by
  rcases h a with e | e | e <;> simp [e]),
  fun a => by rcases h a with e | e | e <;> simp_all [isGeneratedSubspace_top, isGeneratedSubspace_bot]⟩
theorem IsFinitelyGeneratedFiltration.isFinitelyGeneratedFiltration_of_subset (hz : A.IsFinitelyGeneratedFiltration z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFinitelyGeneratedFiltration y := isFinitelyGeneratedFiltration_of_finset hz.1 (Set.forall_mem_range.2 hz.2) h
theorem IsFinitelyGeneratedFiltration.inducedConstruction : A.IsFinitelyGeneratedFiltration 0 := isFinitelyGeneratedFiltration_of_finset Set.finite_empty (by simp) fun a => by
  rw [ValuedFiltration.zero_filtration_step]; split_ifs <;> simp
theorem IsFinitelyGeneratedFiltration.smul (h : A.IsFinitelyGeneratedFiltration y) (ξ : ℝ≥0) : A.IsFinitelyGeneratedFiltration (ξ • y) := h.isFinitelyGeneratedFiltration_of_subset fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [zero_smul_cone_point, ValuedFiltration.zero_filtration_step]; split_ifs <;> simp
  · exact .inr (.inr ⟨_, (ValuedFiltration.smul_filtration_step hξ y a).symm⟩)
theorem IsFinitelyGeneratedFiltration.translateLevels (h : A.IsFinitelyGeneratedFiltration y) (c : ℝ) : A.IsFinitelyGeneratedFiltration (y.translateLevels c) :=
  h.isFinitelyGeneratedFiltration_of_subset fun a => .inr (.inr ⟨_, rfl⟩)
theorem IsFinitelyGeneratedFiltration.discretizeLevels (h : A.IsFinitelyGeneratedFiltration y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFinitelyGeneratedFiltration (y.discretizeLevels δ θ hδ) :=
  h.isFinitelyGeneratedFiltration_of_subset fun a => .inr (.inr ⟨_, rfl⟩)
theorem IsFinitelyGeneratedFiltration.actOnFiltration (h : A.IsFinitelyGeneratedFiltration y) (g : finiteRenamingGroup RichIndex) : A.IsFinitelyGeneratedFiltration (A.toFilteredSubspaceSystem.actOnFiltration g y) :=
  ⟨(h.1.image _).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => (h.2 a).generated_subspace_action g⟩
theorem IsFinitelyGeneratedFiltration.box (h : A.IsFinitelyGeneratedFiltration y) (h' : A.IsFinitelyGeneratedFiltration z) : A.IsFinitelyGeneratedFiltration (y ⊞₂ z) := ⟨ValuedFiltration.finite_range_box h.1 h'.1,
  ValuedFiltration.box_step_mem_of_finite_sup_inf_closed (fun _ => RankedSubspaceSystem.isGeneratedSubspace_sSup_finite) (fun _ => RankedSubspaceSystem.isGeneratedSubspace_sInf_finite) h.1 h'.1 h.2 h'.2⟩
variable (P : Nat.Primes)
theorem reduceFiltration_step_eq (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.red P (y.step a) := rfl
theorem reduceFiltration_mean_eq (y : A.M.F) : (A.reduceFiltration P y).slopeMoment = y.slopeMoment := ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ y
theorem reduceFiltration_preserves_step_bound {y : A.M.F} {R : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration y R) : PolynomialFiltrations.IsBoundedIntegralFiltration (A.reduceFiltration P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.reduction_top_eq_top P),
  (congrArg (A.red P) h.2.2).trans (ValuedFiltration.map_bot_of_val_preserving _ (A.reduction_preserves_rank P))⟩
end ArithmeticShukta
namespace LocalMatrixDefect
open SubspaceSystem SubspaceSystem.Sub
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_saturated_shift_self_eq {X : T.toSubspaceSystem.Sub ι} (hX : T.IsSaturatedSubspace X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.approx_tensor_pow φ X) = ENNReal.ofReal (φ * T.endomorphismRank X) := hX.rel_shift_closed_eq h
/-- Relates the shift defect of a matrix image to the ranks of the source and kernel. -/
theorem rel_map_shift_add_ker_eq (t : Matrix κ ι ℤ) {X : T.toSubspaceSystem.Sub ι} (hX : T.IsSaturatedSubspace X) (hK : T.IsSaturatedSubspace (X ⊓ pullbackTensorValuation t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.approx_tensor_pow ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.endomorphismRank (X ⊓ pullbackTensorValuation t ⊥)) =
      ENNReal.ofReal (ϑ * T.endomorphismRank X) := by
  rw [ClosedSubspaceSystem.shift_map_closed ϑ t hX.1, ← hX.rel_shift_closed_eq h, ← hK.rel_shift_closed_eq h, T.rel_eq_rel_map_add_kernel t (T.shift_le_self_of_nonneg ϑ h X hX.1)]
  refine congrArg _ (T.rel_eq_of_inf_eq ?_).symm
  rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]

end LocalMatrixDefect

/-- The log-weighted sum of p-adic valuations of a nonzero integer equals the log of its absolute value. -/
theorem hasSum_log_mul_padicValInt (q : ℤ) :
    HasSum (fun ℓ : Nat.Primes => Real.log ℓ * padicValInt ℓ q) (Real.log |(q : ℝ)|) := by
  set n := q.natAbs
  have hPointwiseTermControl : ∀ ℓ : Nat.Primes,
      Real.log ℓ * padicValInt ℓ q = (fun p : ℕ => (n.factorization p : ℝ) * Real.log p) ℓ := fun ℓ => by
    have := Fact.mk ℓ.2
    simp [padicValInt, n, Nat.factorization_def _ ℓ.2, mul_comm]
  rw [show |(q : ℝ)| = n by simp [n, Nat.cast_natAbs, Int.cast_abs], funext hPointwiseTermControl]
  change HasSum ((fun p : ℕ => (n.factorization p : ℝ) * Real.log p) ∘ Subtype.val) _
  refine (Function.Injective.hasSum_iff Subtype.val_injective fun p hp => ?_).2 ?_
  · have : ¬ p.Prime := fun h => hp ⟨⟨p, h⟩, rfl⟩
    simp [Nat.factorization_eq_zero_of_not_prime _ this]
  · rw [Real.log_nat_eq_sum_factorization]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [Finsupp.notMem_support_iff.1 hp]

namespace ArithmeticShukta
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubspaceSystem SubspaceSystem.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem int_matrix_cast_one [DecidableEq ι] : castIntMatrix R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem int_matrix_cast_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    castIntMatrix R (s * t) = castIntMatrix R s * castIntMatrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem int_matrix_cast_fromCols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    castIntMatrix R (Matrix.fromCols s t) = Matrix.fromCols (castIntMatrix R s) (castIntMatrix R t) := by
  ext i (j | j) <;> rfl
end Cast

private theorem int_image_mul_eq_comp (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    integerMatrixSubspaceImage (s * t) S = integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) := by
  simp only [integerMatrixSubspaceImage, int_matrix_cast_mul, subspace_map_map_eq_mul]
private theorem step_power_eq_projector_image {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (U : ι → M.Sub Unit) :
    PolynomialFiltrations.coordinateProduct U = Finset.univ.inf fun j => (U j).pullbackTensorValuation (castIntMatrix K (coordinateSelectorMatrix ℤ fun _ : Unit => j)) := by
  simp only [castIntMatrix, ← Int.coe_castRingHom, selector_matrix_map_ringHom, Finset.inf_univ_eq_iInf]
  rfl
private theorem indexed_product_eq_inf_pullbacks {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    SubspaceSystem.Sub.indexedSubspaceProduct X = Finset.univ.inf fun j => (X j).pullbackTensorValuation (castIntMatrix K (coordinateSelectorMatrix ℤ fun i : ι => (i, j))) := by
  rw [product_subspace_eq_inf_selector_comap X]
  simp only [castIntMatrix, ← Int.coe_castRingHom, selector_matrix_map_ringHom]
private theorem unit_coord_map_le_inf_comap {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (coordinateSelectorMatrix K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).pullbackTensorValuation (coordinateSelectorMatrix K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_subspace_finset_inf_iff.2 fun k _ => mem_selector_comap_iff.2 ?_
  rcases eq_or_ne k j with rfl | h
  · simpa [generated_subspace_action_apply, coordinateSelectorMatrix] using hx
  · simp only [generated_subspace_action_apply, coordinateSelectorMatrix, Matrix.transpose_apply, h, ite_false, _root_.zero_smul, Finset.sum_const_zero]
    exact (U k).1.zero_mem
theorem local_subspace_map_top : A.localSubspaceOrderHom ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.localizationMorphism ℓ).local_subspace_map_top A.mass
theorem local_subspace_map_bot : A.localSubspaceOrderHom ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.localizationMorphism ℓ).local_subspace_map_bot
theorem local_subspace_map_inf (S S' : A.M.Sub ι) : A.localSubspaceOrderHom ℓ (S ⊓ S') = A.localSubspaceOrderHom ℓ S ⊓ A.localSubspaceOrderHom ℓ S' :=
  (A.localizationMorphism ℓ).local_subspace_map_inf S S'
private theorem loc_finset_inf_comap_eq {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.localSubspaceOrderHom ℓ (s.inf fun j => (S j).pullbackTensorValuation (castIntMatrix ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.localSubspaceOrderHom ℓ (S j)).pullbackTensorValuation (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using local_subspace_map_top ℓ
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.localization_inf_comap, ih]
    ac_rfl
theorem loc_int_kernel_part_eq (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localSubspaceOrderHom ℓ (integerMatrixKernelPart t S) = A.localSubspaceOrderHom ℓ S ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥ := by
  rw [← local_subspace_map_bot]
  exact A.localization_inf_comap ℓ t S ⊥
theorem loc_pi_subspace_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.localSubspaceOrderHom ℓ (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) = SubspaceSystem.Sub.indexedSubspaceProduct fun j => A.localSubspaceOrderHom ℓ (S j) := by
  classical
  rw [indexed_product_eq_inf_pullbacks, loc_finset_inf_comap_eq, product_subspace_eq_inf_selector_comap]
  exact inf_eq_right.2 fun x hx => mem_subspace_coordinate_power.2 fun p => mem_subspace_coordinate_power.1 ((A.local_image_pure_and_rank_eq ℓ (S p.2)).1.2.1 (mem_selector_comap_iff.1 (mem_subspace_finset_inf_iff.1 hx p.2 (Finset.mem_univ _)))) p.1
open Classical in
theorem loc_box_subspace_eq_inf_comap (U : ι → A.M.Sub Unit) : A.localSubspaceOrderHom ℓ (PolynomialFiltrations.coordinateProduct U) =
    Finset.univ.inf fun j => (A.localSubspaceOrderHom ℓ (U j)).pullbackTensorValuation fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [step_power_eq_projector_image, loc_finset_inf_comap_eq]
  exact inf_eq_right.2 fun x hx => mem_subspace_coordinate_power.2 fun j => mem_subspace_coordinate_power.1 ((A.local_image_pure_and_rank_eq ℓ (U j)).1.2.1 (mem_selector_comap_iff.1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ j)))) ()
theorem loc_int_image_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage t S) = (A.localSubspaceOrderHom ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.local_matrix_image_le ℓ t S)
  have hq : castIntMatrix ℚ s * castIntMatrix ℚ t = 1 := by
    rw [← int_matrix_cast_mul, h, int_matrix_cast_one]
  have hsub : (1 : Matrix κ κ ℚ) - castIntMatrix ℚ t * castIntMatrix ℚ s = castIntMatrix ℚ (1 - t * s) := by
    rw [← int_matrix_cast_mul, ← int_matrix_cast_one]; exact (Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _).symm
  have e : integerMatrixSubspaceImage t S = ((⊤ : A.M.Sub κ) ⊓ pullbackTensorValuation (castIntMatrix ℚ s) S) ⊓ pullbackTensorValuation (castIntMatrix ℚ (1 - t * s)) ⊥ := by
    unfold integerMatrixSubspaceImage
    rw [matrix_map_eq_two_comaps hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.localization_inf_comap, A.localization_inf_comap, local_subspace_map_bot, matrix_map_eq_two_comaps h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)

theorem localMatrixDefect_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ t S = 0 := by
  exact (congrArg ((A.pl ℓ).T.rel · _) (loc_int_image_of_left_inv ℓ h S)).trans (RelativeRankSubspaceSystem.rel_same_eq_zero _ _)
/-- Exact composition identity for prime-local matrix defects including the kernel defect term. -/
theorem localMatrixDefect_mul_add_ker_eq (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (s * t) S + (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (integerMatrixKernelPart s (integerMatrixSubspaceImage t S))) ((A.localSubspaceOrderHom ℓ (integerMatrixKernelPart (s * t) S)).map t) =
      A.localMatrixDefectENNReal ℓ s (integerMatrixSubspaceImage t S) + A.localMatrixDefectENNReal ℓ t S := by
  have hK : (A.localSubspaceOrderHom ℓ (integerMatrixKernelPart (s * t) S)).map t = (A.localSubspaceOrderHom ℓ S).map t ⊓ pullbackTensorValuation s ⊥ := by
    rw [loc_int_kernel_part_eq, ← subspace_pullback_pullback_eq_mul, subspace_inf_pullback_map]
  have htX := A.local_matrix_image_le ℓ t S
  unfold localMatrixDefectENNReal
  rw [show map (castIntMatrix ℚ (s * t)) S = integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) from int_image_mul_eq_comp s t S, hK, ← subspace_map_map_eq_mul, loc_int_kernel_part_eq,
    (A.pl ℓ).T.rel_add (subspace_map_mono s htX) (A.local_matrix_image_le ℓ s _), RelativeRankSubspaceSystem.rel_eq_rel_map_add_kernel _ s htX, add_assoc]
  congr 2
  exact RelativeRankSubspaceSystem.rel_eq_of_inf_eq _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem localMatrixDefect_mul_le_add (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (s * t) S ≤ A.localMatrixDefectENNReal ℓ s (integerMatrixSubspaceImage t S) + A.localMatrixDefectENNReal ℓ t S :=
  le_self_add.trans_eq (localMatrixDefect_mul_add_ker_eq ℓ s t S)
theorem localMatrixDefect_smul_eq_add {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (q • t) S = A.localMatrixDefectENNReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S)) := by
  classical
  have hX := A.local_image_pure_and_rank_eq ℓ S
  have hK := A.local_image_pure_and_rank_eq ℓ (integerMatrixKernelPart t S)
  rw [loc_int_kernel_part_eq] at hK
  have hC := (A.pl ℓ).T.map_mem_closed t _ hX.1.1
  have e := LocalMatrixDefect.rel_map_shift_add_ker_eq t hX.1 hK.1 (Nat.cast_nonneg (padicValInt ℓ q))
  rw [hK.2, hX.2, RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (RankedSubspaceSystem.subspace_rank_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (RankedSubspaceSystem.subspace_rank_nonneg _))] at e
  unfold localMatrixDefectENNReal
  rw [show castIntMatrix ℚ (q • t) = (q : ℚ) • castIntMatrix ℚ t by ext; simp [castIntMatrix], matrix_map_unit_smul (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0).isUnit,
    show (A.localSubspaceOrderHom ℓ S).map (q • t) = (A.pl ℓ).T.approx_tensor_pow (padicValInt ℓ q) ((A.localSubspaceOrderHom ℓ S).map t) by
      rw [← A.local_scalar_map_eq_valuation_shift ℓ _ hC q hq, subspace_map_map_eq_mul, Matrix.smul_mul, Matrix.one_mul],
    (A.pl ℓ).T.rel_add ((A.pl ℓ).T.shift_le_self_of_nonneg _ (Nat.cast_nonneg _) _ hC) (A.local_matrix_image_le ℓ t S), (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e]
theorem localMatrixDefect_fromBlocks_diag {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localMatrixDefectENNReal ℓ (Matrix.fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = A.localMatrixDefectENNReal ℓ t S + A.localMatrixDefectENNReal ℓ t' S' := by
  unfold localMatrixDefectENNReal
  rw [show castIntMatrix ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (castIntMatrix ℚ t) 0 0 (castIntMatrix ℚ t') by ext (i | i) (j | j) <;> simp [castIntMatrix],
    matrix_map_direct_sum_fromBlocks, A.localization_preserves_direct_sum, A.localization_preserves_direct_sum, matrix_map_direct_sum_fromBlocks, RelativeRankSubspaceSystem.rel_direct_sum_direct_sum]
theorem localMatrixDefect_submatrix_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.localMatrixDefectENNReal ℓ (t.submatrix f.symm e.symm) (reindexShuktaSubspace e S) = A.localMatrixDefectENNReal ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), reindexingPermutationMatrix ℤ g.symm * reindexingPermutationMatrix ℤ g = 1 := fun g => by
    ext a b
    simp [reindexingPermutationMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have key : t.submatrix f.symm e.symm * reindexingPermutationMatrix ℤ e = reindexingPermutationMatrix ℤ f * t := by
    ext k i
    simp [reindexingPermutationMatrix, Matrix.mul_apply]
    simp [← Equiv.eq_symm_apply]
  have hS : reindexShuktaSubspace e S = integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ e) S := by
    change map _ S = map _ S
    congr 1
    ext a b
    simp [castIntMatrix, reindexingPermutationMatrix, apply_ite]
  unfold localMatrixDefectENNReal
  rw [show map (castIntMatrix ℚ (t.submatrix f.symm e.symm)) (reindexShuktaSubspace e S) = integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ f) (integerMatrixSubspaceImage t S) by
      rw [hS]
      change integerMatrixSubspaceImage _ (integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ e) S) = _
      rw [← int_image_mul_eq_comp, ← int_image_mul_eq_comp, key],
    hS, loc_int_image_of_left_inv ℓ (hP e), loc_int_image_of_left_inv ℓ (hP f), subspace_map_map_eq_mul, key, ← subspace_map_map_eq_mul,
    RelativeRankSubspaceSystem.rel_matrix_map_of_left_inverse _ (hP f)]
theorem localMatrixDefect_act_invariant (g : finiteRenamingGroup RichIndex) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ t ((A.act.hom g).app ι S) = A.localMatrixDefectENNReal ℓ t S := by
  unfold localMatrixDefectENNReal
  have hC := (A.local_image_pure_and_rank_eq ℓ S).1.1
  rw [← (A.act.hom g).app_map_eq, ← A.localization_equivariant, ← A.localization_equivariant, ← (A.localSubspaceAction ℓ).map g t _ hC,
    (A.localSubspaceAction ℓ).rel g _ (A.local_image_pure_and_rank_eq ℓ _).1.1 _ ((A.pl ℓ).T.map_mem_closed t _ hC)]
theorem localJoinDefect_eq_fromCols_defect [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localJoinDefect ℓ S S' = A.localMatrixDefectReal ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (shuktaSubspaceDirectSum S S') := by
  simp only [localJoinDefect, localMatrixDefectReal, shuktaSubspaceDirectSum, int_matrix_cast_fromCols, int_matrix_cast_one, matrix_map_direct_sum_fromCols,
    subspace_map_one, A.localization_preserves_direct_sum]
theorem localMatrixDefectReal_eq_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localMatrixDefectReal ℓ t S = (A.localMatrixDefectENNReal ℓ t S).toReal :=
  rfl
theorem localMatrixDefect_ne_top_of_logSum {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) : A.localMatrixDefectENNReal ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem eq_of_dual_action_on_basis {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) : A.matrixDefectLogSum t S = (A.matrixDefectLogSumENNReal t S).toReal := by
  unfold matrixDefectLogSum matrixDefectLogSumENNReal
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (localMatrixDefect_ne_top_of_logSum ℓ h)]
  exact tsum_congr fun ℓ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localMatrixDefectReal_eq_toReal]
theorem summable_log_mul_localMatrixDefect {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localMatrixDefectReal ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localMatrixDefectReal_eq_toReal]
/-- Scaling an integer matrix by a nonzero integer adds rank times log |q| to the adelic defect sum. -/
theorem matrixDefectLogSum_smul_eq_add {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixDefectLogSumENNReal (q • t) S = A.matrixDefectLogSumENNReal t S + ENNReal.ofReal (RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |(q : ℝ)|) := by
  have hs := (hasSum_log_mul_padicValInt q).mul_left (RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S))
  unfold matrixDefectLogSumENNReal
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (RankedSubspaceSystem.subspace_rank_nonneg _) (by positivity)) hs.summable, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [localMatrixDefect_smul_eq_add ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
open RankedSubspaceSystem ContinuousValuedLattice
private theorem red_map_le_of_map_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (castIntMatrix ℚ t) ≤ S') : (A.red P S).map (castIntMatrix _ t) ≤ A.red P S' :=
  (A.reduction_map_le_and_defect_le P t S).1.trans ((A.red P).monotone h)
private theorem red_inf_comap_eq_of_partition_unity {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (castIntMatrix ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).pullbackTensorValuation (castIntMatrix ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).pullbackTensorValuation (castIntMatrix ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).pullbackTensorValuation (castIntMatrix _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => matrix_map_le_iff_le_comap.1 (red_map_le_of_map_le P (matrix_map_le_iff_le_comap.2 (Finset.inf_le (Finset.mem_univ j)))))
    (inf_comap_le_of_sum_matrix_products _ _ ?_ fun j => red_map_le_of_map_le P (hU j))
  rw [← map_one (Int.castRingHom _).mapMatrix, ← hs, map_sum]
  exact Finset.sum_congr rfl fun j _ => (int_matrix_cast_mul _ _ _).symm
theorem red_top_eq_top : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  eq_of_le_of_rank_ge le_top (by simp [A.reduction_preserves_rank, rank_top_eq_card_mul_system_rank, A.mass, (A.res P).mass])
theorem red_bot_eq_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (eq_of_le_of_rank_ge bot_le (by simp [A.reduction_preserves_rank, subspace_rank_bot])).symm
theorem red_box_subspace_eq (U : ι → A.M.Sub Unit) : A.red P (PolynomialFiltrations.coordinateProduct U) = PolynomialFiltrations.coordinateProduct fun j => A.red P (U j) := by
  classical
  rw [step_power_eq_projector_image, step_power_eq_projector_image,
    red_inf_comap_eq_of_partition_unity P _ _ (sum_singleton_selector_gram _ ι)]
  simp only [castIntMatrix, ← Int.coe_castRingHom, Matrix.transpose_map, selector_matrix_map_ringHom]
  exact unit_coord_map_le_inf_comap U
theorem red_pi_subspace_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) = SubspaceSystem.Sub.indexedSubspaceProduct fun j => A.red P (S j) := by
  classical
  rw [indexed_product_eq_inf_pullbacks, indexed_product_eq_inf_pullbacks,
    red_inf_comap_eq_of_partition_unity P _ _ (sum_slice_selector_gram _ ι J)]
  rw [← indexed_product_eq_inf_pullbacks]
  simp only [castIntMatrix, ← Int.coe_castRingHom, Matrix.transpose_map, selector_matrix_map_ringHom]
  exact component_transpose_map_le_product S
theorem red_inf_comap_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.pullbackTensorValuation (castIntMatrix ℚ t)) ≤ A.red P S ⊓ (A.red P S').pullbackTensorValuation (castIntMatrix _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (matrix_map_le_iff_le_comap.1 (red_map_le_of_map_le P (matrix_map_le_iff_le_comap.2 inf_le_right)))
/-- Bounds the metric error of reducing a matrix image and kernel mod P by twice the local defect. -/
theorem red_image_ker_metric_le_defect (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.localMatrixDefectENNReal P t S ≠ ∞) :
    ContinuousValuedLattice.valuationDistance (A.red P (integerMatrixSubspaceImage t S)) (X.map (castIntMatrix _ t) : (A.res P).M.Sub κ) +
      ContinuousValuedLattice.valuationDistance (A.red P (integerMatrixKernelPart t S)) (X ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix _ t) ⊥) ≤
    ContinuousValuedLattice.valuationDistance (A.red P S) X + 2 * A.localMatrixDefectReal P t S := by
  set c := castIntMatrix (primeFieldAlgClosure P) t
  set T := A.red P S
  set K := A.red P (integerMatrixKernelPart t S)
  obtain ⟨hI, hrel⟩ := A.reduction_map_le_and_defect_le P t S
  have hK : K ≤ T ⊓ pullbackTensorValuation c ⊥ := red_bot_eq_bot (A := A) (ι := κ) P ▸ red_inf_comap_le P t S ⊥
  have := A.reduction_preserves_rank P (integerMatrixSubspaceImage t S)
  have := A.reduction_preserves_rank P (integerMatrixKernelPart t S)
  have := valuation_distance_triangle (A.red P (integerMatrixSubspaceImage t S)) (T.map c) (X.map c)
  simp only [integerMatrixSubspaceImage, integerMatrixKernelPart, localMatrixDefectReal_eq_toReal] at *
  linarith [ENNReal.toReal_mono h hrel, rel_toReal_eq_rank_sub_of_le hI, rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S, rank_eq_matrix_image_add_kernel c T, A.reduction_preserves_rank P S,
    RankedSubspaceSystem.valuation_distance_eq_sub_of_le hI, RankedSubspaceSystem.valuation_distance_eq_sub_of_le hK, valuation_distance_comm K (T ⊓ pullbackTensorValuation c ⊥),
    lattice_dist_map_add_kernel_le c T X, valuation_distance_triangle K (T ⊓ pullbackTensorValuation c ⊥) (X ⊓ pullbackTensorValuation c ⊥)]

end ArithmeticShukta
namespace EliminationEntropyBound
open SubspaceSystem.Sub
/-- Converts a column vector ι → R into an ι × Unit matrix. -/
def colVecMatrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

section Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem action_mem_pow_of_mem_pow {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    generated_subspace_action M.W t x ∈ (U.pow κ).1 := by
  rw [mem_subspace_coordinate_power] at hx ⊢
  intro k
  have e : (fun _ : Unit => generated_subspace_action M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [generated_subspace_action_apply, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem mem_pow_unit_iff {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [mem_subspace_coordinate_power]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem vector_image_le_pow {U : M.Sub Unit} (v : ι → R) : U.localFiltrationBoxDefect v ≤ U.pow ι := fun _ ⟨_, hw, e⟩ =>
  e ▸ action_mem_pow_of_mem_pow _ (mem_pow_unit_iff.2 hw)

end Sub

/-- Split codimension-one exact sequence data (s, r, c, d) with s*r = 1, s*c = 0, and r*s + c*d = 1. -/
structure IsSplitCodimOne {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  proj_mul_section : s * r = 1
  proj_mul_kernel_col : s * colVecMatrix c = 0
  explicit_digit_interval_criteria : r * s + colVecMatrix c * d = 1

namespace IsSplitCodimOne
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem isSplitCodimOne_map_ringHom {R' : Type} [CommRing R'] (f : R →+* R') (h : IsSplitCodimOne s r c d) :
    IsSplitCodimOne (s.map f) (r.map f) (fun i => f (c i)) (d.map f) :=
  ⟨by simpa using congrArg (Matrix.map · f) h.1, (by simpa using congrArg (Matrix.map · f) h.2 : s.map f * (colVecMatrix c).map f = 0),
    (by simpa [Matrix.map_add] using congrArg (Matrix.map · f) h.3 : r.map f * s.map f + (colVecMatrix c).map f * d.map f = 1)⟩

theorem action_proj_colVec_eq_zero (h : IsSplitCodimOne s r c d) (z : Unit → M.W) : generated_subspace_action M.W s (generated_subspace_action M.W (colVecMatrix c) z) = 0 := by rw [← generated_subspace_action_mul, h.proj_mul_kernel_col, generated_subspace_action_zero_apply]

theorem action_colVec_retract_of_ker (h : IsSplitCodimOne s r c d) {x : ι → M.W} (hx : generated_subspace_action M.W s x = 0) :
    generated_subspace_action M.W (colVecMatrix c) (generated_subspace_action M.W d x) = x := by
  simpa only [generated_subspace_action_add_apply, generated_subspace_action_mul, generated_subspace_action_one_apply, hx, map_zero, zero_add] using congrArg (fun t : Matrix ι ι R => generated_subspace_action M.W t x) h.3

variable (U : M.Sub Unit)

theorem map_pullback_eq_range_inf (h : IsSplitCodimOne s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.pullbackTensorValuation s).map s = Y := by
  rw [subspace_inf_pullback_map]
  exact inf_eq_right.2 fun y hy => ⟨generated_subspace_action M.W r y, action_mem_pow_of_mem_pow r (hY hy), by rw [← generated_subspace_action_mul, h.1, generated_subspace_action_one_apply]⟩

theorem pow_inf_comap_sup_col_defect (h : IsSplitCodimOne s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.localFiltrationBoxDefect u).pullbackTensorValuation s = (U.pow ι ⊓ B.pullbackTensorValuation s) ⊔ U.localFiltrationBoxDefect (r.mulVec u) := by
  rw [inf_sup_assoc_of_le _ (vector_image_le_pow _)]
  conv_lhs => rw [← Matrix.one_mulVec u, ← h.proj_mul_section, ← Matrix.mulVec_mulVec, ← subspace_vector_image_map]
  congr 1
  refine le_antisymm (fun x hx => ?_) (sup_le (subspace_pullback_mono s le_sup_left) (subspace_map_le_iff_le_pullback.1 le_sup_right))
  obtain ⟨b, hb, _, ⟨e, he, rfl⟩, hbz⟩ := Submodule.mem_sup.1 (mem_subspace_pullback.1 hx)
  refine Submodule.mem_sup.2 ⟨x - e, ?_, e, he, sub_add_cancel _ _⟩
  rwa [mem_subspace_pullback, map_sub, ← hbz, add_sub_cancel_right]

theorem pullback_map_eq_sup_ker (h : IsSplitCodimOne s r c d) {Z : M.Sub ι} (integerNodeProjectiveConv : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).pullbackTensorValuation s = Z ⊔ U.localFiltrationBoxDefect c := by
  rw [SubspaceSystem.Sub.pullback_map_eq_sup_ker, inf_comm, sup_inf_assoc_of_le _ integerNodeProjectiveConv]
  congr 1
  exact le_antisymm (fun x ⟨hx, hU⟩ => ⟨_, mem_pow_unit_iff.1 (action_mem_pow_of_mem_pow d hU), h.action_colVec_retract_of_ker (mem_subspace_bot_iff.1 hx)⟩) (le_inf (fun _ ⟨w, _, e⟩ => e ▸ mem_subspace_bot_iff.2 (h.action_proj_colVec_eq_zero w)) (vector_image_le_pow c))

end IsSplitCodimOne

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem IsSplitCodimOne.rel_pow_inf_comap_eq (h : IsSplitCodimOne s r c d) (M : RelativeRankSubspaceSystem.{u} R) (U : M.toSubspaceSystem.Sub Unit) {Y : M.toSubspaceSystem.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (U.pow ι ⊓ Y.pullbackTensorValuation s) (U.pow ι ⊓ B.pullbackTensorValuation s) = M.rel Y B := by
  rw [← M.rel_eq_rel_inf_right, ← inf_assoc, inf_eq_left.2 inf_le_left, M.rel_eq_rel_inf_right, ← M.rel_map, h.map_pullback_eq_range_inf U hY, RelativeRankTheory.rel_sup_right_eq]

theorem IsSplitCodimOne.rank_comap_eq_top_add_sub_sup (h : IsSplitCodimOne s r c d) (M : RankedSubspaceSystem.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : RankedSubspaceSystem.subspaceRank (M := M) (T.pullbackTensorValuation s) = RankedSubspaceSystem.subspaceRank T + M.totalValuation := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by simpa using h.map_pullback_eq_range_inf (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
  have e' := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) s (⊤ : M.Sub ι)
  rw [hsurj, top_inf_eq, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hc] at e'
  have e := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) s (T.pullbackTensorValuation s)
  rw [SubspaceSystem.Sub.map_pullback_eq_range_inf, hsurj, top_inf_eq, inf_eq_right.2 (subspace_pullback_mono s bot_le)] at e
  push_cast at e'
  linarith

end Rel


section

theorem sum_negMulLog_le_add_mul_log_card {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) {N : ℕ} (hsN : s.card ≤ N) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤ Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log N := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [hN.ne']) fun i _ => hw i
  simp only [smul_eq_mul, ← Finset.mul_sum, Real.negMulLog_mul] at this
  refine (le_of_mul_le_mul_left (this.trans_eq ?_) (inv_pos.2 hN)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log hN (Nat.cast_le.2 hsN)) (Finset.sum_nonneg fun i _ => hw i)))
  simp [Real.negMulLog, Real.log_inv] <;> ring

/-- Number of nonzero entries in row j of an integer matrix. -/
def rowSupportCard {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ := ∑ i, if v j i = 0 then 0 else 1

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ}
  {w : Matrix ρ (ρ ⊕ κ) ℝ}

theorem matrix_entropy_bound_nonneg {w : Matrix ρ κ ℝ} (h : IsTransportWeight v sh w) : 0 ≤ weightedLogEntropy v w :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (h.nonneg j i) (by simpa using Real.log_natCast_nonneg (v j i).natAbs))
    (Real.negMulLog_nonneg (h.nonneg j i) ((Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)))

variable (h : IsTransportWeight (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h

theorem weight_left_diag_eq (j : ρ) : w j (.inl j) = u j := by
  simpa [Finset.sum_eq_single j fun j' _ hj' => h.supp j' (.inl j) (by simp [Matrix.one_apply_ne hj'])] using h.col (.inl j)

theorem sum_weight_right_eq_one_sub (j : ρ) : ∑ i, w j (.inr i) = 1 - u j := by
  simpa [Fintype.sum_sum_type, Finset.sum_eq_single j fun j' _ hj' => h.supp j (.inl j') (by simp [Matrix.one_apply_ne' hj']), weight_left_diag_eq h, eq_sub_iff_add_eq'] using h.row j

theorem fromCols_one_entropy_decomp : weightedLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| +
      ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_single j]
  · simp [weight_left_diag_eq h, Finset.sum_add_distrib]
    ring
  · intro j' _ hj'; simp [h.supp j (.inl j') (by simp [Matrix.one_apply_ne' hj'])]
  · simp

theorem row_entropy_le_binEntropy_add_log (c : ℕ) (j : ρ) : Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j) + Real.log (c + rowSupportCard v j : ℕ) := by
  set s := Finset.univ.filter fun i => v j i ≠ 0
  have hoff : ∀ i ∉ s, w j (.inr i) = 0 := fun i hi => h.supp j (.inr i) (by simpa [s] using hi)
  have e1 : ∑ i ∈ s, Real.negMulLog (w j (.inr i)) = ∑ i, Real.negMulLog (w j (.inr i)) :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hoff i hi]
  have hb := sum_negMulLog_le_add_mul_log_card s (fun i => w j (.inr i)) (fun i => h.nonneg j _) (N := c + rowSupportCard v j) (by simp [s, rowSupportCard, Finset.card_filter])
  rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi, sum_weight_right_eq_one_sub h, e1] at hb
  have := weight_left_diag_eq h j ▸ h.nonneg j (.inl j)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  nlinarith [Real.log_natCast_nonneg (c + rowSupportCard v j)]

theorem sum_weight_log_abs_le_duals {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) :
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
  have hcol : ∀ i, ∑ j, w j (.inr i) = sh i := fun i => by simpa using h.col (.inr i)
  calc _ ≤ ∑ j, ∑ i, w j (.inr i) * (lam i - a j) := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        by_cases e : v j i = 0
        · simp [h.supp j (.inr i) (by simpa using e)]
        · exact mul_le_mul_of_nonneg_left (hl j i e) (h.nonneg j _)
    _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← hcol, ← sum_weight_right_eq_one_sub h, Finset.mul_sum, Finset.sum_mul, mul_comm (lam _), mul_comm (a _)]
        rw [Finset.sum_comm]


end

open ArithmeticShukta

section OptionPivotMatrices
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
/-- Matrix embedding the non-pivot coordinates ι' into ι via Option ι' ≃ ι. -/
def optionSomeInclusionMatrix : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
/-- Vector placing 1 at the pivot coordinate e none and v j at e (some j). -/
def optionPivotVec (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
/-- Row matrix extracting the pivot coordinate e none. -/
def optionNoneProjMatrix : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0


variable [Fintype ι']
theorem optionSomeInc_mulVec_none (u : ι' → ℤ) : (optionSomeInclusionMatrix e).mulVec u (e none) = 0 := by simp [optionSomeInclusionMatrix, Matrix.mulVec, dotProduct]
theorem optionSomeInc_mulVec_some (u : ι' → ℤ) (j : ι') : (optionSomeInclusionMatrix e).mulVec u (e (some j)) = u j := by
  simp only [optionSomeInclusionMatrix, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [e.injective.eq_iff, Ne.symm hi]) (by simp)]
  simp

/-- Prepends the pivot vector as column 0 in front of the lifted matrix columns. -/
def prependPivotCol {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (optionPivotVec e v k) fun i => (optionSomeInclusionMatrix e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem prependPivotCol_zero (k : ι) : prependPivotCol e v w k 0 = optionPivotVec e v k := rfl
theorem prependPivotCol_succ (k : ι) (i : Fin n) :
    prependPivotCol e v w k i.succ = (optionSomeInclusionMatrix e).mulVec (fun j => w j i) k := by simp [prependPivotCol]

theorem rowSupportCard_prependPivotCol_none : rowSupportCard (prependPivotCol e v w) (e none) = 1 := by
  simp [rowSupportCard, Fin.sum_univ_succ, prependPivotCol_zero, prependPivotCol_succ, optionPivotVec, optionSomeInc_mulVec_none]
theorem rowSupportCard_prependPivotCol_some (j : ι') :
    rowSupportCard (prependPivotCol e v w) (e (some j)) = (if v j = 0 then 0 else 1) + rowSupportCard w j := by
  simp only [rowSupportCard, Fin.sum_univ_succ, prependPivotCol_zero, prependPivotCol_succ, optionPivotVec, Equiv.symm_apply_apply, Option.elim_some, optionSomeInc_mulVec_some]

theorem sum_option_equiv_split [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end OptionPivotMatrices

variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ S') (A.localSubspaceOrderHom ℓ S ⊔ localFiltrationBoxDefect v (A.pl ℓ).T.o)

theorem loc_step_zero_le_local_lub (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.localSubspaceOrderHom ℓ S ≤ (A.pl ℓ).T.o.pow ι :=
  local_subspace_map_top (A := A) (ι := ι) ℓ ▸ (A.localSubspaceOrderHom ℓ).monotone le_top

theorem localization_inf_comap (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.localSubspaceOrderHom ℓ (T.pullbackTensorValuation (castIntMatrix ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.localSubspaceOrderHom ℓ T).pullbackTensorValuation s := by
  simpa [local_subspace_map_top] using A.localization_inf_comap ℓ s ⊤ T

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : IsSplitCodimOne s r c d)
include h

theorem IsSplitCodimOne.index_comap_image_eq_localDefect (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((integerMatrixSubspaceImage s S).pullbackTensorValuation (castIntMatrix ℚ s)) S c = A.localMatrixDefectENNReal ℓ s S := by
  rw [index, localization_inf_comap, ← h.pullback_map_eq_sup_ker _ (loc_step_zero_le_local_lub ℓ S)]
  exact h.rel_pow_inf_comap_eq _ _ (loc_step_zero_le_local_lub ℓ _) _

theorem IsSplitCodimOne.index_comap_mulVec_eq (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.pullbackTensorValuation (castIntMatrix ℚ s)) (T.pullbackTensorValuation (castIntMatrix ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, index, localization_inf_comap, localization_inf_comap, ← h.pow_inf_comap_sup_col_defect]
  exact h.rel_pow_inf_comap_eq _ _ (loc_step_zero_le_local_lub ℓ _) _

theorem IsSplitCodimOne.comap_int_image_eq_sup_col_defect (S : A.M.Sub ι) :
    (integerMatrixSubspaceImage s S).pullbackTensorValuation (castIntMatrix ℚ s) = S ⊔ localFiltrationBoxDefect (fun k => (c k : ℚ)) ⊤ := by
  have := (h.isSplitCodimOne_map_ringHom (Int.castRingHom ℚ)).pullback_map_eq_sup_ker (M := A.M.toSubspaceSystem) ⊤ (Z := S) (by simp)
  rwa [subspace_coordinate_power_top, top_inf_eq] at this

theorem IsSplitCodimOne.comap_sup_col_defect_top (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ localFiltrationBoxDefect (fun j => (u j : ℚ)) ⊤).pullbackTensorValuation (castIntMatrix ℚ s) =
      T.pullbackTensorValuation (castIntMatrix ℚ s) ⊔ localFiltrationBoxDefect (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.isSplitCodimOne_map_ringHom (Int.castRingHom ℚ)).pow_inf_comap_sup_col_defect (M := A.M.toSubspaceSystem) ⊤ T fun j => (u j : ℚ)
  convert this using 3 <;> simp [funext_iff, Matrix.mulVec, dotProduct]

theorem IsSplitCodimOne.rank_comap_split_codim_one (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    RankedSubspaceSystem.subspaceRank (M := A.M) (T.pullbackTensorValuation (castIntMatrix ℚ s)) = RankedSubspaceSystem.subspaceRank T + 1 :=
  A.mass ▸ (h.isSplitCodimOne_map_ringHom (Int.castRingHom ℚ)).rank_comap_eq_top_add_sub_sup A.M hc T

end Step

/-- Witness pairing a subspace span chain with its adelic index defect X and dual score y. -/
structure EliminationChainWitness (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  correctedDistSq : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (RankedSubspaceSystem.subspaceRank (T (i + 1)) - RankedSubspaceSystem.subspaceRank (T i)) -
    ∑ j, Real.log (c j + rowSupportCard v j : ℕ)

theorem EliminationChainWitness.elimChainWitness_empty [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    EliminationChainWitness S a c 0 0 (n := 0) 0 (fun _ => S) 0 :=
  ⟨rfl, fun i => i.elim0, subspace_eq_of_isEmpty_index _ _, fun _ i => i.elim0, by simp, by simp⟩

/-- Inductive step lifting an elimination chain witness across a split codimension-one projection. -/
theorem EliminationChainWitness.elimChainWitness_step [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : IsSplitCodimOne s (optionSomeInclusionMatrix e) (optionPivotVec e u) (optionNoneProjMatrix e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : EliminationChainWitness (integerMatrixSubspaceImage s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    EliminationChainWitness S a c (A.matrixDefectLogSumENNReal s S + X) (y + a (e none) * (RankedSubspaceSystem.subspaceRank S - RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage s S)) - Real.log (1 + c (e none)))
      (prependPivotCol e u v) (fun i => i.rec S fun i _ => (T i).pullbackTensorValuation (castIntMatrix ℚ s)) (Fin.cons (a (e none)) lam) := by
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.val_zero, prependPivotCol_zero, Fin.val_succ, prependPivotCol_succ]
    · exact h.first ▸ hs.comap_int_image_eq_sup_col_defect S
    · exact (congrArg _ (h.next i)).trans (hs.comap_sup_col_defect_top _ _)
  · simp [h.last]
  · obtain ⟨o, rfl⟩ := e.surjective j
    have := h.correctedDistSq
    cases o <;> refine Fin.cases (fun hji => ?_) (fun i hji => ?_) i hji <;> simp_all [prependPivotCol_zero, prependPivotCol_succ, optionPivotVec, optionSomeInc_mulVec_none, optionSomeInc_mulVec_some]
  · rw [h.ind, matrixDefectLogSumENNReal, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · exact (h.first ▸ hs.index_comap_image_eq_localDefect ℓ S).symm
    · exact Finset.sum_congr rfl fun i _ => (hs.index_comap_mulVec_eq ℓ _ _ _).symm
  · rw [sum_option_equiv_split e a, sum_option_equiv_split e, Fin.sum_univ_succ, rowSupportCard_prependPivotCol_none]
    simp only [rowSupportCard_prependPivotCol_some, ← add_assoc, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.rank_comap_split_codim_one (by rw [← Fintype.card_option, Fintype.card_congr e]), Nat.rec_zero]
    rw [h.first, h.score, add_comm (c (e none))]
    push_cast; simp only [add_sub_add_right_eq_sub]; ring

/-- The adelic elimination defect plus score is finite and bounded by the weighted rank-entropy sum. -/
theorem EliminationChainWitness.elim_defect_add_score_le_entropy {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.generatingFiltrationSteps) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : EliminationChainWitness (PolynomialFiltrations.coordinateProduct U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * RankedSubspaceSystem.subspaceRank (U j) + Real.binEntropy (RankedSubspaceSystem.subspaceRank (U j))) := by
  classical
  obtain ⟨w, hw, hX⟩ := A.exists_weighted_local_defect_bound n U v T hU h.first h.next h.last
  have hX := h.ind.trans_le hX
  have h1 := sum_weight_log_abs_le_duals hw h.correctedDistSq
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => row_entropy_le_binEntropy_add_log hw (c j) j
  have h3 := ENNReal.toReal_le_of_le_ofReal (matrix_entropy_bound_nonneg hw) hX
  rw [fromCols_one_entropy_decomp hw] at h3
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  rw [h.score]
  simp only [Finset.sum_add_distrib, mul_sub, mul_one, Finset.sum_sub_distrib] at *
  linarith

end EliminationEntropyBound
end Shukta
end
end
