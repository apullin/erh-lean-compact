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

/-- Produces ShuktaReductionData over the algebraic closure of F_P for every prime P. -/
theorem ShuktaConstructionData.PrimeLocalData.nonempty_algClosure_reduction_data {Z : ShuktaConstructionData} (P : Nat.Primes) (D : Z.PrimeLocalData P) :
    Nonempty (ShuktaReductionData Z.toFilteredSubspaceSystem2 D.localizationMorphism (primeFieldAlgClosure P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r⟩ := D.nonempty_zmod_reduction_data
  obtain ⟨N, ⟨B⟩⟩ := RankedSubspaceSystem.exists_algebraic_baseChange (K' := primeFieldAlgClosure P) r.res.M
  obtain ⟨b', hb'⟩ := B.exists_equivariant_group_action ⟨r.res.act, r.res.subspace_action_preserves_rank⟩
  have h : r.res.FilteredReductionHom N (OrderHom.ofClass (B.app Unit)) b' :=
    { subspaceRank := B.rank_app_eq Unit
      top := TopHomClass.map_top (B.app Unit)
      act := fun g S => hb' g Unit S
      pair := fun _ _ _ _ _ _ => (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.rank_app_eq Unit _)
      power := by
        intro m c ρ κ _ _ v x a hx
        exact B.congr (fun i => (r.res.F (c.pow (x i))).step (a i))
          (fun i => (r.res.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))
          (fun t a' => r.res.power c t (x ∘ a') (a ∘ a') fun j => hx (a' j)) v id }
  have hr {ι} [Fintype ι] (S S' : r.res.M.Sub ι) :
      N.rel (B.app ι S) (B.app ι S') = r.res.M.rel S S' := by
    simp only [RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ContinuousValuedLattice.rel, ← InfHomClass.map_inf]
    exact congrArg ENNReal.ofReal (congrArg₂ (· - ·) (B.rank_app_eq _ S) (B.rank_app_eq _ _))
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (castIntMatrix _ t) = B.app κ (X.map (castIntMatrix _ t)) := fun t X => by
    rw [B.app_map_eq]
    simp
  exact ⟨{ res := h.shukta_witness_of_extremal_flat
           red := fun {ι} _ => (OrderHom.ofClass (B.app ι)).comp r.red
           reduction_preserves_rank := fun S => (B.rank_app_eq _ _).trans (r.reduction_preserves_rank S)
           reduction_realization_step x a hx :=
             (congrArg (B.app Unit) (r.reduction_realization_step x a hx)).trans
               (ValuedFiltration.step_map_valuation_preserving _ h.subspaceRank h.top _ a).symm
           reduction_equivariant := fun g ι _ S => (congrArg (B.app ι) (r.reduction_equivariant g ι S)).trans (hb' g ι _).symm
           reduction_preserves_direct_sum := fun S S' => (congrArg (B.app _) (r.reduction_preserves_direct_sum S S')).trans (B.subspace_hom_app_direct_sum _ _)
           reduction_map_le_and_defect_le t S := by
             obtain ⟨hle, hdef⟩ := r.reduction_map_le_and_defect_le t S
             exact ⟨(e t _).trans_le (OrderHomClass.mono _ hle),
               ((congrArg (N.rel _) (e t _)).trans (hr _ _)).trans_le hdef⟩ }⟩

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
private theorem reindexingPermutationMatrix_eq_reindexMatrix {R ι κ : Type} [CommRing R] (e : ι ≃ κ) :
    reindexingPermutationMatrix R e = reindexMatrix R e.symm :=
  Matrix.ext fun i j => by
    classical
    change (if e j = i then (1 : R) else 0) = if j = e.symm i then 1 else 0
    exact if_congr e.eq_symm_apply.symm rfl rfl

open SubspaceSystem.Sub
variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ]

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
  have e : castIntMatrix ℚ (leftBlockProjectionMatrix κ ι) = reindexMatrix ℚ Sum.inl :=
    Matrix.ext fun _ _ => by simp [leftBlockProjectionMatrix, reindexMatrix]
  convert (hQ.flat (hQ.img (Matrix.fromRows t 1) (fun v w e => funext fun i => by simpa using congrFun e (.inr i)) h)).2
  exact subspace_eq_of_mem_iff fun x => by
    simp [-reindex_matrix_action_eq_funLeft, e, Matrix.fromRows_map, generated_action_fromRows_apply,
      reindex_matrix_action_apply, Function.comp_def]
theorem subspace_ind_bot (ι : Type) [Fintype ι] : Q ι ⊥ := by
  simpa [integerMatrixSubspaceImage] using hQ.subspace_ind_int_image (0 : Matrix ι Unit ℤ) hQ.top
theorem subspace_ind_top_of_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  rw [reindexShuktaSubspace, reindexingPermutationMatrix_eq_reindexMatrix]
  exact (top_unique fun x _ => mem_map_reindex_matrix.2 ⟨x ∘ e, mem_subspace_top _, by simp [Function.comp_def]⟩).symm

theorem top_mem_subspace_system (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.subspace_ind_top_of_equiv (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact (subspace_eq_of_isEmpty_index (⊥ : A.M.Sub (Fin 0)) ⊤) ▸ hQ.subspace_ind_bot _
  | succ n ih => exact hQ.subspace_ind_top_of_equiv finSumFinEquiv (by simpa using hQ.sum ih (hQ.subspace_ind_top_of_equiv (Equiv.ofUnique Unit (Fin 1)) hQ.top))
theorem inf_comap_mem_lattice (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ pullbackTensorValuation (castIntMatrix ℚ t) S') := by
  classical
  convert ((hQ.flat (hQ.subspace_ind_int_image (Matrix.fromBlocks t (-1) (1 : Matrix ι ι ℤ) 0) (hQ.sum h h'))).1)
  refine subspace_eq_of_mem_iff fun x => ?_
  have hr : castIntMatrix ℚ (rightBlockInclusionMatrix κ ι) = Matrix.fromRows 0 (1 : Matrix ι ι ℚ) := by
    ext j k
    cases j <;> simp [rightBlockInclusionMatrix, Matrix.one_apply]
  have hg : castIntMatrix ℚ (Matrix.fromBlocks t (-1 : Matrix κ κ ℤ) (1 : Matrix ι ι ℤ) 0) =
      Matrix.fromBlocks (castIntMatrix ℚ t) (-1) (1 : Matrix ι ι ℚ) 0 := by
    ext j k
    cases j <;> cases k <;> simp [Matrix.one_apply]
  simp [hr, hg, generated_action_fromRows_apply, generated_action_fromBlocks_apply,
    generated_subspace_action_neg_apply, mem_subspace_direct_sum]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (generated_subspace_action A.M.W (castIntMatrix ℚ t) x), ⟨h1, h2⟩, by simp⟩
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    grind
/-- Induction principle showing any closed predicate holding on generators holds on all generated subspaces. -/
theorem subspace_ind_of_generated {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : SubspaceSystem.IsGeneratedSubspace 𝒰 ι S) : Q ι S := by
  classical
  induction h with
  | gen hU => simp_all
  | bot ι => exact hQ.subspace_ind_bot ι
  | inf _ _ a b => simpa using hQ.inf_comap_mem_lattice 1 a b
  | sup _ _ a b =>
    convert hQ.subspace_ind_int_image (Matrix.fromCols 1 1) (hQ.sum a b)
    rw [integerMatrixSubspaceImage, castIntMatrix, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one,
      matrix_map_direct_sum_fromCols, subspace_map_one, subspace_map_one]
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := SaturatedSubspaceRealization.exists_unit_smul_int_matrix t
    rw [matrix_map_unit_smul hc]
    exact hQ.subspace_ind_int_image t' a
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
theorem is_generated_coordinate_product {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsGeneratedSubspace (U j)) : A.IsGeneratedSubspace (PolynomialFiltrations.coordinateProduct U) := by
  rw [PolynomialFiltrations.coordinateProduct, ← Finset.inf_univ_eq_iInf]
  exact .generated_finset_inf _ fun j _ => (h j).comap _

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
  simp_all),
  fun a => by rcases h a with e | e | e <;> simp_all [isGeneratedSubspace_top, isGeneratedSubspace_bot]⟩
theorem IsFinitelyGeneratedFiltration.isFinitelyGeneratedFiltration_of_subset (hz : A.IsFinitelyGeneratedFiltration z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFinitelyGeneratedFiltration y := isFinitelyGeneratedFiltration_of_finset hz.1 (Set.forall_mem_range.2 hz.2) h
theorem IsFinitelyGeneratedFiltration.inducedConstruction : A.IsFinitelyGeneratedFiltration 0 := isFinitelyGeneratedFiltration_of_finset Set.finite_empty (by simp) fun a => by
  rw [ValuedFiltration.zero_filtration_step]
  grind
theorem IsFinitelyGeneratedFiltration.smul (h : A.IsFinitelyGeneratedFiltration y) (ξ : ℝ≥0) : A.IsFinitelyGeneratedFiltration (ξ • y) := h.isFinitelyGeneratedFiltration_of_subset fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [zero_smul_cone_point, ValuedFiltration.zero_filtration_step]
    split <;> simp
  · exact .inr (.inr ⟨_, (ValuedFiltration.smul_filtration_step hξ y a).symm⟩)
theorem IsFinitelyGeneratedFiltration.translateLevels (h : A.IsFinitelyGeneratedFiltration y) (c : ℝ) : A.IsFinitelyGeneratedFiltration (y.translateLevels c) :=
  h.isFinitelyGeneratedFiltration_of_subset fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFinitelyGeneratedFiltration.discretizeLevels (h : A.IsFinitelyGeneratedFiltration y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFinitelyGeneratedFiltration (y.discretizeLevels δ θ hδ) :=
  h.isFinitelyGeneratedFiltration_of_subset fun _ => .inr (.inr ⟨_, rfl⟩)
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
  simp [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_assoc, inf_left_comm]

end LocalMatrixDefect

/-- The log-weighted sum of p-adic valuations of a nonzero integer equals the log of its absolute value. -/
theorem hasSum_log_mul_padicValInt (q : ℤ) :
    HasSum (fun ℓ : Nat.Primes => Real.log ℓ * padicValInt ℓ q) (Real.log |(q : ℝ)|) := by
  rw [show |(q : ℝ)| = q.natAbs by aesop]
  have hf : HasSum (fun p : ℕ => (q.natAbs.factorization p : ℝ) * Real.log p) (Real.log q.natAbs) := by
    rw [Real.log_nat_eq_sum_factorization]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [Finsupp.notMem_support_iff.1 hp]
  refine ((Function.Injective.hasSum_iff (g := (Subtype.val : Nat.Primes → ℕ)) Subtype.val_injective (by simp_all)).2 hf).congr_fun ?_
  intro ℓ
  simp [padicValInt, Nat.factorization_def _ ℓ.2, mul_comm]

namespace ArithmeticShukta
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubspaceSystem SubspaceSystem.Sub SaturatedSubspaceRealization RankedSubspaceSystem

private theorem int_image_mul_eq_comp (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    S.map (castIntMatrix ℚ (s * t)) = integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) := by
  simp [integerMatrixSubspaceImage, cast_int_matrix_mul, subspace_map_map_eq_mul]
theorem local_subspace_map_top : A.localSubspaceOrderHom ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.localizationMorphism ℓ).local_subspace_map_top A.mass
theorem local_subspace_map_bot : A.localSubspaceOrderHom ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.localizationMorphism ℓ).local_subspace_map_bot
theorem local_subspace_map_inf (S S' : A.M.Sub ι) : A.localSubspaceOrderHom ℓ (S ⊓ S') = A.localSubspaceOrderHom ℓ S ⊓ A.localSubspaceOrderHom ℓ S' :=
  (A.localizationMorphism ℓ).local_subspace_map_inf S S'
private theorem loc_finset_inf_comap_eq {J : Type} [Fintype J] (f : J → κ → ι) (S : J → A.M.Sub κ)
    (covers : ∀ i, ∃ j k, f j k = i) :
    A.localSubspaceOrderHom ℓ (Finset.univ.inf fun j => (S j).pullbackTensorValuation (reindexMatrix ℚ (f j))) =
      Finset.univ.inf fun j => (A.localSubspaceOrderHom ℓ (S j)).pullbackTensorValuation (reindexMatrix ℤ (f j)) := by
  classical
  refine Eq.trans ?_ (inf_eq_right.2 (show _ ≤ (A.pl ℓ).T.o.pow ι from ?_))
  · generalize (Finset.univ : Finset J) = s
    induction s using Finset.induction_on with
    | empty => simpa using local_subspace_map_top ℓ
    | insert j s hj ih =>
      rw [Finset.inf_insert, Finset.inf_insert, inf_comm, ← cast_int_matrix_reindex_matrix,
        A.localization_inf_comap, ih]
      ac_rfl
  · intro x hx
    refine mem_subspace_coordinate_power.2 fun i => ?_
    obtain ⟨j, k, rfl⟩ := covers i
    exact mem_subspace_coordinate_power.1
      ((A.local_image_pure_and_rank_eq ℓ (S j)).1.2.1
        (mem_pullback_reindex_matrix.1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ j)))) k
theorem loc_int_kernel_part_eq (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localSubspaceOrderHom ℓ (integerMatrixKernelPart t S) = A.localSubspaceOrderHom ℓ S ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥ := by
  simpa [local_subspace_map_bot] using A.localization_inf_comap ℓ t S ⊥

theorem loc_pi_subspace_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.localSubspaceOrderHom ℓ (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) = SubspaceSystem.Sub.indexedSubspaceProduct fun j => A.localSubspaceOrderHom ℓ (S j) := by
  simp only [product_subspace_eq_inf_selector_comap]
  exact loc_finset_inf_comap_eq ℓ (fun j i => (i, j)) S fun (i, j) => ⟨j, i, rfl⟩

open Classical in
theorem loc_box_subspace_eq_inf_comap (U : ι → A.M.Sub Unit) : A.localSubspaceOrderHom ℓ (PolynomialFiltrations.coordinateProduct U) =
    Finset.univ.inf fun j => (A.localSubspaceOrderHom ℓ (U j)).pullbackTensorValuation fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [PolynomialFiltrations.coordinateProduct, ← Finset.inf_univ_eq_iInf]
  exact loc_finset_inf_comap_eq ℓ (fun j (_ : Unit) => j) U fun j => ⟨j, (), rfl⟩

theorem loc_int_image_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage t S) = (A.localSubspaceOrderHom ℓ S).map t := by
  classical
  have h' : castIntMatrix ℚ s * castIntMatrix ℚ t = 1 := by
    rw [← cast_int_matrix_mul, h]
    simp
  have e : integerMatrixSubspaceImage t S =
      (⊤ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ s)) ⊓ pullbackTensorValuation (castIntMatrix ℚ (1 - t * s)) ⊥ := by
    rw [integerMatrixSubspaceImage, matrix_map_eq_two_comaps h', top_inf_eq, inf_comm]
    congr 2
    simpa [cast_int_matrix_mul] using
      (map_sub (Int.castRingHom ℚ).mapMatrix (1 : Matrix κ κ ℤ) (t * s)).symm
  refine le_antisymm ?_ (A.local_matrix_image_le ℓ t S)
  rw [e, A.localization_inf_comap, A.localization_inf_comap, local_subspace_map_bot, matrix_map_eq_two_comaps h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)

theorem localMatrixDefect_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ t S = 0 := by
  simp [localMatrixDefectENNReal, loc_int_image_of_left_inv ℓ h, RelativeRankSubspaceSystem.rel_same_eq_zero]

/-- Exact composition identity for prime-local matrix defects including the kernel defect term. -/
theorem localMatrixDefect_mul_add_ker_eq (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (s * t) S + (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (integerMatrixKernelPart s (integerMatrixSubspaceImage t S))) ((A.localSubspaceOrderHom ℓ (integerMatrixKernelPart (s * t) S)).map t) =
      A.localMatrixDefectENNReal ℓ s (integerMatrixSubspaceImage t S) + A.localMatrixDefectENNReal ℓ t S := by
  have hK : (A.localSubspaceOrderHom ℓ (integerMatrixKernelPart (s * t) S)).map t = (A.localSubspaceOrderHom ℓ S).map t ⊓ pullbackTensorValuation s ⊥ := by
    rw [loc_int_kernel_part_eq, ← subspace_pullback_pullback_eq_mul, subspace_inf_pullback_map]
  have htX := A.local_matrix_image_le ℓ t S
  unfold localMatrixDefectENNReal
  rw [int_image_mul_eq_comp, hK, ← subspace_map_map_eq_mul, loc_int_kernel_part_eq,
    (A.pl ℓ).T.rel_add (subspace_map_mono s htX) (A.local_matrix_image_le ℓ s _), RelativeRankSubspaceSystem.rel_eq_rel_map_add_kernel _ s htX, add_assoc]
  congr 2
  exact RelativeRankSubspaceSystem.rel_eq_of_inf_eq _ (by simp [inf_assoc, inf_left_comm, inf_comm])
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
  rw [hK.2, hX.2, rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (subspace_rank_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (subspace_rank_nonneg _))] at e
  unfold localMatrixDefectENNReal
  rw [show castIntMatrix ℚ (q • t) = (q : ℚ) • castIntMatrix ℚ t by aesop, matrix_map_unit_smul (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0).isUnit,
    show (A.localSubspaceOrderHom ℓ S).map (q • t) = (A.pl ℓ).T.approx_tensor_pow (padicValInt ℓ q) ((A.localSubspaceOrderHom ℓ S).map t) by
      rw [← A.local_scalar_map_eq_valuation_shift ℓ _ hC q hq, subspace_map_map_eq_mul, Matrix.smul_mul, Matrix.one_mul],
    (A.pl ℓ).T.rel_add ((A.pl ℓ).T.shift_le_self_of_nonneg _ (Nat.cast_nonneg _) _ hC) (A.local_matrix_image_le ℓ t S), (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e]
theorem localMatrixDefect_fromBlocks_diag {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localMatrixDefectENNReal ℓ (Matrix.fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = A.localMatrixDefectENNReal ℓ t S + A.localMatrixDefectENNReal ℓ t' S' := by
  simp only [localMatrixDefectENNReal, cast_int_matrix_block_diag,
    matrix_map_direct_sum_fromBlocks, A.localization_preserves_direct_sum, RelativeRankSubspaceSystem.rel_direct_sum_direct_sum]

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
    simp only [reindexShuktaSubspace, integerMatrixSubspaceImage, reindexingPermutationMatrix_eq_reindexMatrix,
      cast_int_matrix_reindex_matrix]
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
  simp [localJoinDefect, localMatrixDefectReal, cast_int_matrix_from_cols,
    matrix_map_direct_sum_fromCols, subspace_map_one, A.localization_preserves_direct_sum]

theorem localMatrixDefectReal_eq_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localMatrixDefectReal ℓ t S = (A.localMatrixDefectENNReal ℓ t S).toReal :=
  rfl
theorem localMatrixDefect_ne_top_of_logSum {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) : A.localMatrixDefectENNReal ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem eq_of_dual_action_on_basis {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) : A.matrixDefectLogSum t S = (A.matrixDefectLogSumENNReal t S).toReal := by
  rw [matrixDefectLogSumENNReal, ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (localMatrixDefect_ne_top_of_logSum ℓ h)]
  simp only [matrixDefectLogSum, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localMatrixDefectReal_eq_toReal]

theorem summable_log_mul_localMatrixDefect {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localMatrixDefectReal ℓ t S := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localMatrixDefectReal_eq_toReal] using ENNReal.summable_toReal h

/-- Scaling an integer matrix by a nonzero integer adds rank times log |q| to the adelic defect sum. -/
theorem matrixDefectLogSum_smul_eq_add {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixDefectLogSumENNReal (q • t) S = A.matrixDefectLogSumENNReal t S + ENNReal.ofReal (RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |(q : ℝ)|) := by
  have hs := (hasSum_log_mul_padicValInt q).mul_left (subspaceRank (integerMatrixSubspaceImage t S))
  unfold matrixDefectLogSumENNReal
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (subspace_rank_nonneg _) (by positivity)) hs.summable, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [localMatrixDefect_smul_eq_add ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  field_simp

variable (P : Nat.Primes)
open ContinuousValuedLattice
private theorem red_map_le_of_map_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (castIntMatrix ℚ t) ≤ S') : (A.red P S).map (castIntMatrix _ t) ≤ A.red P S' :=
  (A.reduction_map_le_and_defect_le P t S).1.trans ((A.red P).monotone h)
private theorem red_finset_inf_selector_le {J : Type} (s : Finset J) (f : J → κ → ι) (S : J → A.M.Sub κ) :
    A.red P (s.inf fun j => (S j).pullbackTensorValuation (reindexMatrix ℚ (f j))) ≤
      s.inf fun j => (A.red P (S j)).pullbackTensorValuation (reindexMatrix _ (f j)) := by
  refine Finset.le_inf fun j hj => matrix_map_le_iff_le_comap.1 ?_
  rw [← cast_int_matrix_reindex_matrix]
  apply red_map_le_of_map_le P
  rw [cast_int_matrix_reindex_matrix]
  exact matrix_map_le_iff_le_comap.2 (Finset.inf_le hj)

theorem red_top_eq_top : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  eq_of_le_of_rank_ge le_top (by simp [A.reduction_preserves_rank, rank_top_eq_card_mul_system_rank, A.mass, (A.res P).mass])
theorem red_bot_eq_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (eq_of_le_of_rank_ge bot_le (by simp [A.reduction_preserves_rank, subspace_rank_bot])).symm
theorem red_box_subspace_eq (U : ι → A.M.Sub Unit) : A.red P (PolynomialFiltrations.coordinateProduct U) = PolynomialFiltrations.coordinateProduct fun j => A.red P (U j) := by
  classical
  refine eq_of_le_of_rank_ge ?_ ?_
  · simp only [PolynomialFiltrations.coordinateProduct, ← Finset.inf_univ_eq_iInf]
    exact red_finset_inf_selector_le P _ (fun j (_ : Unit) => j) U
  · simp [A.reduction_preserves_rank, PolynomialFiltrations.rank_coordinate_product_eq_sum]

theorem red_pi_subspace_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) = SubspaceSystem.Sub.indexedSubspaceProduct fun j => A.red P (S j) := by
  classical
  refine eq_of_le_of_rank_ge ?_ ?_
  · simp only [product_subspace_eq_inf_selector_comap]
    exact red_finset_inf_selector_le P _ (fun j i => (i, j)) S
  · simp [A.reduction_preserves_rank, subspace_rank_product_eq_sum]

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
  have := A.reduction_preserves_rank P (integerMatrixSubspaceImage t S)
  have := A.reduction_preserves_rank P (integerMatrixKernelPart t S)
  have := valuation_distance_triangle (A.red P (integerMatrixSubspaceImage t S)) (T.map c) (X.map c)
  simp only [integerMatrixSubspaceImage, localMatrixDefectReal_eq_toReal] at *
  linarith [ENNReal.toReal_mono h hrel, rel_toReal_eq_rank_sub_of_le hI, rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S, rank_eq_matrix_image_add_kernel c T, A.reduction_preserves_rank P S,
    RankedSubspaceSystem.valuation_distance_eq_sub_of_le hI, RankedSubspaceSystem.valuation_distance_eq_sub_of_le (red_bot_eq_bot (A := A) (ι := κ) P ▸ red_inf_comap_le P t S ⊥), valuation_distance_comm K (T ⊓ pullbackTensorValuation c ⊥),
    lattice_dist_map_add_kernel_le c T X, valuation_distance_triangle K (T ⊓ pullbackTensorValuation c ⊥) (X ⊓ pullbackTensorValuation c ⊥)]

end ArithmeticShukta
namespace EliminationEntropyBound
open SubspaceSystem.Sub
/-- Converts a column vector ι → R into an ι × Unit matrix. -/
def colVecMatrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

section
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem vector_image_le_pow {M : SubspaceSystem.{u} R} {U : M.Sub Unit} (v : ι → R) : U.localFiltrationBoxDefect v ≤ U.pow ι := by
  change U.map (colVecMatrix v) ≤ U.pow ι
  simpa only [subspace_pow_unit_eq] using matrix_map_pow_le (colVecMatrix v) U

/-- Split codimension-one exact sequence data (s, r, c, d) with s*r = 1, s*c = 0, and r*s + c*d = 1. -/
structure IsSplitCodimOne {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  proj_mul_section : s * r = 1
  proj_mul_kernel_col : s * colVecMatrix c = 0
  explicit_digit_interval_criteria : r * s + colVecMatrix c * d = 1

namespace IsSplitCodimOne
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem isSplitCodimOne_map_ringHom {R' : Type} [CommRing R'] (f : R →+* R') (h : IsSplitCodimOne s r c d) :
    IsSplitCodimOne (s.map f) (r.map f) (fun i => f (c i)) (d.map f) :=
  ⟨by simpa using congrArg (Matrix.map · f) h.1, (by simpa using congrArg (Matrix.map · f) h.2 : s.map f * (colVecMatrix c).map f = 0),
    (by simpa [Matrix.map_add] using congrArg (Matrix.map · f) h.3 : r.map f * s.map f + (colVecMatrix c).map f * d.map f = 1)⟩

section
variable {M : SubspaceSystem.{u} R} (U : M.Sub Unit)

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
  refine le_antisymm (fun x ⟨hx, hU⟩ => ⟨_, subspace_pow_unit_eq U ▸ matrix_map_pow_le d U ⟨_, hU, rfl⟩, ?_⟩)
    (le_inf (fun _ ⟨w, _, e⟩ => e ▸ mem_subspace_bot_iff.2 ?_) (vector_image_le_pow c))
  · change generated_subspace_action M.W (colVecMatrix c) _ = x
    simpa only [generated_subspace_action_add_apply, generated_subspace_action_mul, generated_subspace_action_one_apply,
      mem_subspace_bot_iff.1 hx, map_zero, zero_add] using congrArg (fun t => generated_subspace_action M.W t x) h.3
  · rw [← generated_subspace_action_mul]
    change generated_subspace_action M.W (s * colVecMatrix c) w = 0
    rw [h.2, generated_subspace_action_zero_apply]

end

theorem rel_pow_inf_comap_eq (h : IsSplitCodimOne s r c d) (M : RelativeRankSubspaceSystem.{u} R) (U : M.toSubspaceSystem.Sub Unit) {Y : M.toSubspaceSystem.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (U.pow ι ⊓ Y.pullbackTensorValuation s) (U.pow ι ⊓ B.pullbackTensorValuation s) = M.rel Y B := by
  rw [← M.rel_eq_rel_inf_right, ← inf_assoc, inf_eq_left.2 inf_le_left, M.rel_eq_rel_inf_right, ← M.rel_map, subspace_inf_pullback_map, matrix_map_pow_of_right_inverse h.1, inf_eq_right.2 hY, RelativeRankTheory.rel_sup_right_eq]

theorem rank_comap_eq_top_add_sub_sup (h : IsSplitCodimOne s r c d) (M : RankedSubspaceSystem.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : RankedSubspaceSystem.subspaceRank (M := M) (T.pullbackTensorValuation s) = RankedSubspaceSystem.subspaceRank T + M.totalValuation := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by simpa using matrix_map_pow_of_right_inverse h.1 (⊤ : M.Sub Unit)
  have e' := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) s (⊤ : M.Sub ι)
  rw [hsurj, top_inf_eq, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hc] at e'
  have e := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) s (T.pullbackTensorValuation s)
  rw [SubspaceSystem.Sub.map_pullback_eq_range_inf, hsurj, top_inf_eq, inf_eq_right.2 (subspace_pullback_mono s bot_le)] at e
  grind

end IsSplitCodimOne
end


section

theorem sum_negMulLog_le_add_mul_log_card {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) {N : ℕ} (hsN : s.card ≤ N) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤ Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log N := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < s.card := by simp_all
  have := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [hN.ne']) fun i _ => hw i
  simp [← Finset.mul_sum, Real.negMulLog_mul] at this
  refine (le_of_mul_le_mul_left (this.trans_eq ?_) (inv_pos.2 hN)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log hN (Nat.cast_le.2 hsN)) (Finset.sum_nonneg fun i _ => hw i)))
  simp [Real.negMulLog, Real.log_inv]; ring

/-- Number of nonzero entries in row j of an integer matrix. -/
def rowSupportCard {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ := ∑ i, if v j i = 0 then 0 else 1

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ}
  {w : Matrix ρ (ρ ⊕ κ) ℝ}

theorem matrix_entropy_bound_nonneg {w : Matrix ρ κ ℝ} (h : IsTransportWeight v sh w) : 0 ≤ weightedLogEntropy v w :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (h.nonneg j i) (by simpa using Real.log_natCast_nonneg (v j i).natAbs))
    (Real.negMulLog_nonneg (h.nonneg j i) ((Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)))

variable (h : IsTransportWeight (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h

theorem weight_left_diag_eq (j i : ρ) : w j (.inl i) = if i = j then u j else 0 := by
  split_ifs with hi
  · subst i
    simpa [Finset.sum_eq_single j fun j' _ hj' => h.supp j' (.inl j) (by simp_all)] using h.col (.inl j)
  · exact h.supp j (.inl i) (by simp [Matrix.one_apply_ne' hi])

theorem sum_weight_right_eq_one_sub (j : ρ) : ∑ i, w j (.inr i) = 1 - u j := by
  simpa [weight_left_diag_eq h, eq_sub_iff_add_eq'] using h.row j

theorem fromCols_one_entropy_decomp : weightedLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| +
      ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fintype.sum_sum_type, weight_left_diag_eq h, Matrix.one_apply, apply_ite, Finset.sum_add_distrib]

theorem row_entropy_le_binEntropy_add_log (c : ℕ) (j : ρ) : Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j) + Real.log (c + rowSupportCard v j : ℕ) := by
  set s := Finset.univ.filter fun i => v j i ≠ 0
  have hoff : ∀ i ∉ s, w j (.inr i) = 0 := fun i hi => h.supp j (.inr i) (by aesop)
  have hb := sum_negMulLog_le_add_mul_log_card s (fun i => w j (.inr i)) (fun i => h.nonneg j _) (N := c + rowSupportCard v j) (by simp [s, rowSupportCard, Finset.card_filter])
  rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi, sum_weight_right_eq_one_sub h, (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp_all)] at hb
  have : 0 ≤ u j := by simpa [weight_left_diag_eq h] using h.nonneg j (.inl j)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  nlinarith [Real.log_natCast_nonneg (c + rowSupportCard v j)]

theorem sum_weight_log_abs_le_duals {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) :
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
  have hcol := fun i => by simpa using h.col (.inr i)
  calc _ ≤ ∑ j, ∑ i, w j (.inr i) * (lam i - a j) := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        by_cases e : v j i = 0
        · simp [h.supp j (.inr i) (by simp_all)]
        · exact mul_le_mul_of_nonneg_left (hl j i e) (h.nonneg j _)
    _ = _ := by
        simp [mul_sub, Finset.sum_sub_distrib, ← hcol, ← sum_weight_right_eq_one_sub h, Finset.sum_mul, mul_comm (lam _), mul_comm (a _)]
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
/-- Prepends the pivot vector as column 0 in front of the lifted matrix columns. -/
def prependPivotCol {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (optionPivotVec e v k) fun i => (optionSomeInclusionMatrix e).mulVec (fun j => w j i) k

theorem sum_option_equiv_split [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end OptionPivotMatrices

variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ S') (A.localSubspaceOrderHom ℓ S ⊔ localFiltrationBoxDefect v (A.pl ℓ).T.o)

theorem localization_inf_comap (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.localSubspaceOrderHom ℓ (T.pullbackTensorValuation (castIntMatrix ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.localSubspaceOrderHom ℓ T).pullbackTensorValuation s := by
  simpa [local_subspace_map_top] using A.localization_inf_comap ℓ s ⊤ T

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
  have hq : IsSplitCodimOne (castIntMatrix ℚ s) (castIntMatrix ℚ (optionSomeInclusionMatrix e))
      (fun j => (optionPivotVec e u j : ℚ)) (castIntMatrix ℚ (optionNoneProjMatrix e)) :=
    hs.isSplitCodimOne_map_ringHom (Int.castRingHom ℚ)
  have hp (k : ι) : prependPivotCol e u v k 0 = optionPivotVec e u k := rfl
  have hcols (i : Fin n) (k : Option κ) :
      prependPivotCol e u v (e k) i.succ = k.elim 0 (fun j => v j i) := by
    cases k <;> simp [prependPivotCol, optionSomeInclusionMatrix, Matrix.mulVec, dotProduct, ite_mul]
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.val_zero, Fin.val_succ, prependPivotCol, Fin.cons_zero, Fin.cons_succ]
    · rw [h.first]
      simpa using hq.pullback_map_eq_sup_ker (M := A.M.toSubspaceSystem) ⊤ (Z := S) (by simp)
    · rw [h.next i]
      convert hq.pow_inf_comap_sup_col_defect (M := A.M.toSubspaceSystem) ⊤ (T i) (fun j => (v j i : ℚ)) using 3 <;>
        simp [funext_iff, Matrix.mulVec, dotProduct]
  · simp [h.last]
  · obtain ⟨o, rfl⟩ := e.surjective j
    have := h.correctedDistSq
    cases i using Fin.cases <;> cases o <;> simp_all [hp, optionPivotVec, hcols]
  · rw [h.ind, matrixDefectLogSumENNReal, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · change _ = index ℓ ((T 0).pullbackTensorValuation (castIntMatrix ℚ s)) S (optionPivotVec e u)
      rw [h.first, index, localization_inf_comap,
        ← hs.pullback_map_eq_sup_ker _ (A.local_image_pure_and_rank_eq ℓ S).1.2.1]
      exact (hs.rel_pow_inf_comap_eq _ _ (A.local_image_pure_and_rank_eq ℓ _).1.2.1 _).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ = index ℓ ((T (i + 1)).pullbackTensorValuation (castIntMatrix ℚ s))
        ((T i).pullbackTensorValuation (castIntMatrix ℚ s)) ((optionSomeInclusionMatrix e).mulVec fun j => v j i)
      rw [index, index, localization_inf_comap, localization_inf_comap, ← hs.pow_inf_comap_sup_col_defect]
      exact (hs.rel_pow_inf_comap_eq _ _ (A.local_image_pure_and_rank_eq ℓ _).1.2.1 _).symm
  · have hc : Fintype.card ι = Fintype.card κ + 1 := Fintype.card_congr e.symm |>.trans Fintype.card_option
    simp only [sum_option_equiv_split e, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      hq.rank_comap_eq_top_add_sub_sup A.M hc, A.mass, Nat.rec_zero]
    rw [h.first, h.score]
    simp [rowSupportCard, Fin.sum_univ_succ, hp, hcols, add_assoc, add_comm, add_left_comm, optionPivotVec] <;> ring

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
  simp [Finset.sum_add_distrib, mul_sub, mul_one] at *
  linarith

end EliminationEntropyBound
end Shukta
end
end
