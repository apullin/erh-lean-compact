module

public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems
public import Filtration.Partition.EntropyInputs
import RankedSubspace.IndependentSublattices
public import Mathlib

/-! Develops equivariant ranked morphisms and extensions, filtration parallelism, and centers of sequences with swap symmetry. -/

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K]
structure SubspaceSystemAction (G : Type) [Group G] (M : RankedSubspaceSystem.{0} K) extends SubspaceSystem.SubspaceSystemAction G M.toSubspaceSystem where
  subspaceRank : ∀ g ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) ((hom g).app ι S) = RankedSubspaceSystem.subspaceRank S
variable {G G' : Type} [Group G] [Group G'] {M N P : RankedSubspaceSystem.{0} K}
def SubspaceSystemAction.actOnFiltration2 (a : SubspaceSystemAction G M) (g : G) (x : M.F) : M.F := RankedSubspaceSystem.mapFiltration (a.hom g) (a.subspaceRank g Unit) x
def SubspaceSystemAction.comp (a : SubspaceSystemAction G M) (ρ : G' →* G) : SubspaceSystemAction G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  subspaceRank g := a.subspaceRank (ρ g)
@[simp] theorem SubspaceSystemAction.filtration_action_comp (a : SubspaceSystemAction G M) (ρ : G' →* G) (g x) :
    (a.comp ρ).actOnFiltration2 g x = a.actOnFiltration2 (ρ g) x := rfl
/-- A morphism of ranked subspace systems that intertwines the group actions on subspaces. -/
structure EquivariantRankMorphism (a : SubspaceSystemAction G M) (b : SubspaceSystemAction G N) extends RankedSubspaceSystem.RankPreservingSubspaceMorphism M N where
  commutes_with_action : ∀ g ι [Fintype ι] (S : M.Sub ι), gradedTarget ι ((a.hom g).app ι S) = (b.hom g).app ι (gradedTarget ι S)
/-- A rank-preserving homomorphism of subspace systems that intertwines the given group actions. -/
structure EquivariantRankEmbedding (a : SubspaceSystemAction G M) (b : SubspaceSystemAction G N) where
  hom : M.toSubspaceSystem.Hom N.toSubspaceSystem
  subspaceRank : ∀ ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N) (hom.app ι S) = RankedSubspaceSystem.subspaceRank S
  commutes_with_action : ∀ g ι [Fintype ι] (S : M.Sub ι),
    hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : SubspaceSystemAction G M} {b : SubspaceSystemAction G N} {c : SubspaceSystemAction G P}
def EquivariantRankMorphism.actOnFiltration2 (d : EquivariantRankMorphism a b) (x : M.F) : N.F := d.toRankPreservingSubspaceMorphism.actOnFiltration2 x
def EquivariantRankEmbedding.actOnFiltration2 (i : EquivariantRankEmbedding a b) (x : M.F) : N.F := RankedSubspaceSystem.mapFiltration i.hom (i.subspaceRank Unit) x
theorem hom_app_direct_sum_subspace (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) : φ.app (ι ⊕ κ) (A.degree_direct_sum_of_generated B) = (φ.app ι A).degree_direct_sum_of_generated (φ.app κ B) := φ.subspace_hom_app_direct_sum A B
def EquivariantRankEmbedding.inducedRankedMorphism (i : EquivariantRankEmbedding a b) : EquivariantRankMorphism a b where
  gradedTarget ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  preserves_subspace_rank := i.subspaceRank
  image_top_eq_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.app_map_eq t A).ge
  le_comap t B := (i.hom.app_pullback_eq t B).le
  image_direct_sum_eq A B := hom_app_direct_sum_subspace i.hom A B
  commutes_with_action := i.commutes_with_action
@[simp] theorem EquivariantRankEmbedding.induced_morphism_filtration_eq (i : EquivariantRankEmbedding a b) (x) : i.inducedRankedMorphism.actOnFiltration2 x = i.actOnFiltration2 x := rfl
def EquivariantRankMorphism.trans (d : EquivariantRankMorphism a b) (d' : EquivariantRankMorphism b c) : EquivariantRankMorphism a c where
  gradedTarget ι _ := (d'.gradedTarget ι).comp (d.gradedTarget ι)
  preserves_subspace_rank ι _ A := (d'.preserves_subspace_rank ι _).trans (d.preserves_subspace_rank ι A)
  image_top_eq_top ι _ := by simp [d.image_top_eq_top, d'.image_top_eq_top]
  map_le t A := (d'.map_le t _).trans ((d'.gradedTarget _).mono (d.map_le t A))
  le_comap t B := ((d'.gradedTarget _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  image_direct_sum_eq A B := by simp [d.image_direct_sum_eq, d'.image_direct_sum_eq]
  commutes_with_action g ι _ S := by simp [d.commutes_with_action, d'.commutes_with_action]
@[simp] theorem EquivariantRankMorphism.trans_filtration_map_apply (d : EquivariantRankMorphism a b) (d' : EquivariantRankMorphism b c) (x) :
    (d.trans d').actOnFiltration2 x = d'.actOnFiltration2 (d.actOnFiltration2 x) := rfl
def EquivariantRankEmbedding.trans (i : EquivariantRankEmbedding a b) (i' : EquivariantRankEmbedding b c) : EquivariantRankEmbedding a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           app_map_eq t A := by simp [i.hom.app_map_eq, i'.hom.app_map_eq]
           app_pullback_eq t A := by simp [i.hom.app_pullback_eq, i'.hom.app_pullback_eq] }
  subspaceRank ι _ S := (i'.subspaceRank ι _).trans (i.subspaceRank ι S)
  commutes_with_action g ι _ S := by simp [i.commutes_with_action, i'.commutes_with_action]
@[simp] theorem EquivariantRankEmbedding.trans_filtration_map_apply (i : EquivariantRankEmbedding a b) (i' : EquivariantRankEmbedding b c) (x) :
    (i.trans i').actOnFiltration2 x = i'.actOnFiltration2 (i.actOnFiltration2 x) := rfl
def EquivariantRankEmbedding.reductionChain_refl (a : SubspaceSystemAction G M) : EquivariantRankEmbedding a a where
  hom := { app ι _ := BoundedLatticeHom.id _, app_map_eq _ _ := rfl, app_pullback_eq _ _ := rfl }
  subspaceRank _ _ _ := rfl
  commutes_with_action _ _ _ _ := rfl
@[simp] theorem EquivariantRankEmbedding.refl_embedding_filtration_map (x) : (EquivariantRankEmbedding.reductionChain_refl a).actOnFiltration2 x = x := rfl
def EquivariantRankMorphism.transportData (d : EquivariantRankMorphism a b) (ρ : G' →* G) : EquivariantRankMorphism (a.comp ρ) (b.comp ρ) :=
  { d.toRankPreservingSubspaceMorphism with commutes_with_action := fun g => d.commutes_with_action (ρ g) }
def EquivariantRankEmbedding.transportData (i : EquivariantRankEmbedding a b) (ρ : G' →* G) : EquivariantRankEmbedding (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, subspaceRank := i.subspaceRank, commutes_with_action := fun g => i.commutes_with_action (ρ g) }
@[simp] theorem EquivariantRankMorphism.restrict_action_filtration_map_eq (d : EquivariantRankMorphism a b) (ρ : G' →* G) (x) : (d.transportData ρ).actOnFiltration2 x = d.actOnFiltration2 x := rfl
@[simp] theorem EquivariantRankEmbedding.restrict_action_filtration_map_eq (i : EquivariantRankEmbedding a b) (ρ : G' →* G) (x) : (i.transportData ρ).actOnFiltration2 x = i.actOnFiltration2 x := rfl

theorem SubspaceSystemAction.filtration_action_one2 (x : M.F) : a.actOnFiltration2 1 x = x := ValuedFiltration.ext <| funext fun s => a.one Unit (x.step s)
theorem SubspaceSystemAction.filtration_action_mul2 (g h) (x : M.F) : a.actOnFiltration2 (g * h) x = a.actOnFiltration2 g (a.actOnFiltration2 h x) :=
  ValuedFiltration.ext <| funext fun s => a.mul g h Unit (x.step s)
theorem EquivariantRankMorphism.filtration_map_commutes_with_action (d : EquivariantRankMorphism a b) (g x) : d.actOnFiltration2 (a.actOnFiltration2 g x) = b.actOnFiltration2 g (d.actOnFiltration2 x) :=
  ValuedFiltration.ext <| funext fun s => d.commutes_with_action g Unit (x.step s)
theorem EquivariantRankEmbedding.filtration_map_commutes_with_action (i : EquivariantRankEmbedding a b) (g x) : i.actOnFiltration2 (a.actOnFiltration2 g x) = b.actOnFiltration2 g (i.actOnFiltration2 x) :=
  ValuedFiltration.ext <| funext fun s => i.commutes_with_action g Unit (x.step s)
theorem ambient_rank_eq_of_rank_morphism (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) : N.totalValuation = M.totalValuation := d.totalValuation
section FiltrationTransport
variable (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (h : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
theorem isometry_rank_hom_filtration_map : Isometry (RankedSubspaceSystem.mapFiltration φ h) := RankedSubspaceSystem.isometry_map_filtration φ h
theorem isometric_hom_map_innerProd_eq (x y) : conePairing (RankedSubspaceSystem.mapFiltration φ h x) (RankedSubspaceSystem.mapFiltration φ h y) = conePairing x y := RankedSubspaceSystem.map_filtration_pairing φ h x y
theorem rank_hom_filtration_norm (x) : radialNorm (RankedSubspaceSystem.mapFiltration φ h x) = radialNorm x := by
  have e := (isometry_rank_hom_filtration_map φ h).dist_eq x 0
  rwa [RankedSubspaceSystem.map_filtration_zero] at e
theorem map_filtration_convolution (x y) : RankedSubspaceSystem.mapFiltration φ h (x ⊞₂ y) = RankedSubspaceSystem.mapFiltration φ h x ⊞₂ RankedSubspaceSystem.mapFiltration φ h y :=
  RankedSubspaceSystem.map_filtration_convolution φ h x y
theorem map_filtration_smul (t : ℝ≥0) (x) : RankedSubspaceSystem.mapFiltration φ h (t • x) = t • RankedSubspaceSystem.mapFiltration φ h x :=
  RankedSubspaceSystem.map_filtration_smul φ h t x
theorem map_filtration_zero : RankedSubspaceSystem.mapFiltration φ h 0 = 0 := RankedSubspaceSystem.map_filtration_zero φ h
theorem isometric_hom_map_mean_eq (x) : (RankedSubspaceSystem.mapFiltration φ h x).slopeMoment = x.slopeMoment := ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ x
theorem rank_hom_map_const_filtration (S) : RankedSubspaceSystem.mapFiltration φ h (ValuedFiltration.unitStep S) = ValuedFiltration.unitStep (φ.app Unit S) := ValuedFiltration.map_valuation_preserving_unit_step _ _ _ S
theorem map_filtration_truncate (A x) : RankedSubspaceSystem.mapFiltration φ h (ValuedFiltration.truncateRange A x) = ValuedFiltration.truncateRange A (RankedSubspaceSystem.mapFiltration φ h x) :=
  RankedSubspaceSystem.map_filtration_truncate φ h A x
theorem opposite_map_filtration {x y} : ValuedFiltration.IsOppositeFiltration (RankedSubspaceSystem.mapFiltration φ h x) (RankedSubspaceSystem.mapFiltration φ h y) ↔ ValuedFiltration.IsOppositeFiltration x y :=
  ⟨fun e => (isometry_rank_hom_filtration_map φ h).injective (by rwa [map_filtration_convolution, map_filtration_zero]), RankedSubspaceSystem.opposite_map_filtration φ h⟩
theorem isometric_hom_preserves_convolution {x y z} :
    ValuedFiltration.IsSplitAlongFiltration (RankedSubspaceSystem.mapFiltration φ h x) (RankedSubspaceSystem.mapFiltration φ h y) (RankedSubspaceSystem.mapFiltration φ h z) ↔ ValuedFiltration.IsSplitAlongFiltration x y z := by
  unfold ValuedFiltration.IsSplitAlongFiltration ValuedFiltration.IsSplitElement
  simp only [RankedSubspaceSystem.map_filtration_step, ← rank_hom_map_const_filtration φ h, isometric_hom_map_innerProd_eq]
end FiltrationTransport
section RankMorphism
variable (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N)
theorem pairing_le_rank_morphism_pairing (x y) : conePairing x y ≤ conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) := d.pairing_opposite_add_nonpos x y
theorem rank_morphism_filtration_norm (x) : radialNorm (d.actOnFiltration2 x) = radialNorm x := d.morphism_filtration_norm x
theorem lipschitz_rank_morphism_filtration_map : LipschitzWith 1 d.actOnFiltration2 := d.lipschitz_filtration_morphism
theorem rank_morphism_map_smul (t : ℝ≥0) (x) : d.actOnFiltration2 (t • x) = t • d.actOnFiltration2 x := d.filtration_morphism_smul t x
theorem rank_morphism_filtration_mean (x) : (d.actOnFiltration2 x).slopeMoment = x.slopeMoment := d.morphism_filtration_first_moment x
theorem rank_morphism_filtration_distribution (x) : (d.actOnFiltration2 x).slopeMeasure = x.slopeMeasure := d.morphism_filtration_slope_measure x
/-- A rank comparison map commutes with convolution when the pairing of the images is bounded above by the original pairing. -/
theorem map_box_eq_of_pairing_le {x y} (h : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) ≤ conePairing x y) :
    d.actOnFiltration2 (x ⊞₂ y) = d.actOnFiltration2 x ⊞₂ d.actOnFiltration2 y := d.filtration_action_convolution (h.antisymm (d.pairing_opposite_add_nonpos x y))
theorem is_opposite_of_map_is_opposite {x y} (h : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 y)) : ValuedFiltration.IsOppositeFiltration x y := by
  obtain ⟨hn, hi, -⟩ := opposite_box_norm_pairing_dist h
  exact box_eq_zero_of_eq_norm_pairing_le (by rw [← d.morphism_filtration_norm y, hn, d.morphism_filtration_norm x])
    (by rw [← d.morphism_filtration_norm x, ← hi]; exact d.pairing_opposite_add_nonpos x y)
/-- A rank comparison map preserves a compatible parallel filtration and its pairings when the images of the two directions remain opposite. -/
theorem map_parallel_and_pairing_eq {x x' z} (h : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x')) (hz : ValuedFiltration.IsSplitAlongFiltration x x' z) :
    ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x') (d.actOnFiltration2 z) ∧ conePairing (d.actOnFiltration2 z) (d.actOnFiltration2 x) = conePairing z x ∧
      conePairing (d.actOnFiltration2 z) (d.actOnFiltration2 x') = conePairing z x' := by
  have := ((is_opposite_of_map_is_opposite d h).is_split_along_iff_pairing_sum_zero z).1 hz
  refine ⟨(h.is_split_along_iff_pairing_sum_zero _).2 ?_, ?_, ?_⟩ <;> linarith [d.pairing_opposite_add_nonpos z x, d.pairing_opposite_add_nonpos z x', h.pairing_opposite_add_nonpos (d.actOnFiltration2 z)]
end RankMorphism
/-- If two opposite filtrations lie in the parallel set of a second opposite pair, then the reverse containment holds for the two directions. -/
theorem mutual_filtration_parallelism {L : Type*} [NormalizedCompleteValuedLattice L] {x x' n n' : ValuedFiltration L} (hx : ValuedFiltration.IsOppositeFiltration x x')
    (hn : ValuedFiltration.IsOppositeFiltration n n') (h : ValuedFiltration.IsSplitAlongFiltration n n' x) (h' : ValuedFiltration.IsSplitAlongFiltration n n' x') :
    ValuedFiltration.IsSplitAlongFiltration x x' n ∧ ValuedFiltration.IsSplitAlongFiltration x x' n' := by
  have e := (hn.is_split_along_iff_pairing_sum_zero x).1 h
  have e' := (hn.is_split_along_iff_pairing_sum_zero x').1 h'
  rw [cone_pairing_comm x n, cone_pairing_comm x n'] at e
  rw [cone_pairing_comm x' n, cone_pairing_comm x' n'] at e'
  exact ⟨(hx.is_split_along_iff_pairing_sum_zero n).2 (by linarith [hx.pairing_opposite_add_nonpos n, hx.pairing_opposite_add_nonpos n']),
    (hx.is_split_along_iff_pairing_sum_zero n').2 (by linarith [hx.pairing_opposite_add_nonpos n, hx.pairing_opposite_add_nonpos n'])⟩

/-- A ranked subspace system of ambient rank one together with a rank-preserving group action. -/
structure EquivariantRankedObject (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : RankedSubspaceSystem.{0} K
  a : SubspaceSystemAction G M
  one : M.totalValuation = 1
@[reducible] def EquivariantRankedObject.transportData (O : EquivariantRankedObject K G) (ρ : G' →* G) : EquivariantRankedObject K G' := ⟨O.M, O.a.comp ρ, O.one⟩
/-- Packages an equivariant rank morphism between two normalized equivariant ranked objects. -/
structure EquivariantRankArrow (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : EquivariantRankedObject K G
  tgt : EquivariantRankedObject K G
  d : EquivariantRankMorphism src.a tgt.a
@[reducible] def EquivariantRankArrow.transportData (S : EquivariantRankArrow K G) (ρ : G' →* G) : EquivariantRankArrow K G' :=
  ⟨S.src.transportData ρ, S.tgt.transportData ρ, S.d.transportData ρ⟩
/-- Uses the identity equivariant embedding to make an arrow from a ranked object to itself. -/
@[reducible] def EquivariantRankedObject.identityRankArrow (O : EquivariantRankedObject K G) : EquivariantRankArrow K G := ⟨O, O, (EquivariantRankEmbedding.reductionChain_refl O.a).inducedRankedMorphism⟩
structure Ext (S T : EquivariantRankArrow K G) where
  i : EquivariantRankEmbedding S.src.a T.src.a
  i' : EquivariantRankEmbedding S.tgt.a T.tgt.a
  comm : ∀ x, T.d.actOnFiltration2 (i.actOnFiltration2 x) = i'.actOnFiltration2 (S.d.actOnFiltration2 x)
def Ext.reductionChain_refl (S : EquivariantRankArrow K G) : Ext S S := ⟨EquivariantRankEmbedding.reductionChain_refl _, EquivariantRankEmbedding.reductionChain_refl _, fun _ => rfl⟩
def Ext.trans {S T U : EquivariantRankArrow K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.transportData {S T : EquivariantRankArrow K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.transportData ρ) (T.transportData ρ) :=
  ⟨E.i.transportData ρ, E.i'.transportData ρ, E.comm⟩
def IsCentralComplementPair (a : SubspaceSystemAction G M) : Prop :=
  ∀ u : M.F, (∀ g, a.actOnFiltration2 g u = u) → ∃ (N : RankedSubspaceSystem.{0} K) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N) (φ.app ι A) = RankedSubspaceSystem.subspaceRank A) (u' : N.F),
    ValuedFiltration.IsOppositeFiltration (RankedSubspaceSystem.mapFiltration φ (h Unit) u) u' ∧
      ∀ x, ValuedFiltration.IsSplitAlongFiltration (RankedSubspaceSystem.mapFiltration φ (h Unit) u) u' (RankedSubspaceSystem.mapFiltration φ (h Unit) x)

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

section Cone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [MetricSpace Y] [MetricCone Y]
  [CompleteCAT0Space Y]
/-- Every transposition of sequence indices is realized by a homogeneous isometry of the ambient cone. -/
def IsSwapInvariantSequence (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
/-- Takes the limit of the sequence of canonical averages. -/
def sequenceCenter (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (inductiveMean x)
/-- Iterates binary convolution over an initial segment of a sequence, starting at zero. -/
def partialConvolution (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partialConvolution x n ⊞₂ x n
theorem partial_convolution_eq_finite_box (x : ℕ → X) (n : ℕ) : partialConvolution x n = iteratedBoxSum x n := by
  induction n <;> simp_all [partialConvolution, iteratedBoxSum]
theorem sum_pairing_le_partial_convolution (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, conePairing (x i) ξ ≤ conePairing (partialConvolution x n) ξ := by
  simpa [cone_pairing_comm, partial_convolution_eq_finite_box] using sum_pairing_le_iterated_box_pairing ξ x n
variable {x : ℕ → X}

/-- A point is equidistant from the sequence and satisfies the squared-distance inequality for every eventual enclosing ball. -/
private structure IsSequenceVarianceCenter (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [CompleteCAT0Space X] in
theorem IsSwapInvariantSequence.realization_norm_eq (h : IsSwapInvariantSequence x) (i : ℕ) : radialNorm (x i) = radialNorm (x 0) := by
  rcases h 0 i with ⟨f, hf, hs, hx⟩
  have := hs 0 0
  grind [radialNorm, Isometry.dist_eq, zero_smul_cone_point]

/-- The squared distance from the sequence average to its center is bounded by the common squared radius divided by the sample size. -/
private theorem IsSequenceVarianceCenter.dist_sq_average_center_le {p : X} (hp : IsSequenceVarianceCenter x p) (h : IsSwapInvariantSequence x) (n : ℕ) :
    dist (inductiveMean x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine dist_sq_inductive_mean_le_div_count n (fun i _ ↦ by rw [dist_comm, hp.dist_eq]) fun i _ ↦ ?_
  rw [hp.dist_eq]
  refine hp.var _ _ $ (eventually_gt_atTop (i + 1)).mono fun j hj ↦ ?_
  rcases h j (i + 1) with ⟨f, hf, _, hx⟩
  rw [← hf.dist_eq, isometry_map_inductive_mean hf,
    inductive_mean_congr_prefix (y := x) i fun k hk ↦ by grind]
  grind
private theorem IsSwapInvariantSequence.sequence_center_has_variance_bound (h : IsSwapInvariantSequence x) : IsSequenceVarianceCenter x (sequenceCenter x) := by
  -- Finite swaps preserve the ultralimit of distances. Its square has a unique minimizer.
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let d y := realUltralimit u (dist y ∘ x)
  have t y := tendsto_real_ultralimit_of_bounded u (f := dist y ∘ x) (C := dist y 0 + radialNorm (x 0)) $
    .of_forall fun i ↦ by dsimp; rw [abs_of_nonneg dist_nonneg, ← h.realization_norm_eq i]; exact dist_triangle_right ..
  have l : LipschitzWith 1 d := .of_dist_le_mul fun y z ↦ by
    simpa using le_of_tendsto' ((t y).dist (t z)) fun _ ↦ dist_dist_dist_le_left ..
  have T y := (t y).pow 2
  have s : ConvexProjection.IsUnitStronglyGeodesicConvex (fun y ↦ d y ^ 2) := fun y z a ha ↦
    le_of_tendsto_of_tendsto' (T _) (.sub_const (.add (.const_mul _ (T y)) (.const_mul _ (T z))) _)
      fun i ↦ by simpa [dist_comm (x i)] using dist_sq_geodesic_interpolate_le y z (x i) ha
  rcases s.exists_minimizer_with_gap IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ
    (fun _ ↦ isClosed_le (l.continuous.pow 2) continuous_const) (fun _ ↦ sq_nonneg _) with ⟨p, -, hp⟩
  have e i : dist p (x i) = dist p (x 0) := by
    rcases h 0 i with ⟨f, hf, _, hx⟩
    have := tendsto_nhds_unique_of_eventuallyEq (t (f p)) (t p) $ Ultrafilter.of_le _ $
      (eventually_gt_atTop i).mono fun j hj ↦ by grind [Isometry.dist_eq]
    have := hp (f p) trivial
    grind [Isometry.dist_eq, ConvexProjection.eq_of_dist_sq_nonpos]
  have v : IsSequenceVarianceCenter x p := ⟨e, fun y r hr ↦ by
    rw [add_comm, dist_comm y, ← tendsto_nhds_unique ((t p).congr e) tendsto_const_nhds]
    exact (hp y trivial).trans $ le_of_tendsto (T _) $ Ultrafilter.of_le atTop $ hr.mono fun i hi ↦ by dsimp; gcongr⟩
  convert v
  apply Tendsto.limUnder_eq
  apply tendsto_iff_dist_tendsto_zero.2
  simpa [Real.sqrt_sq dist_nonneg] using (squeeze_zero (fun n ↦ sq_nonneg _) (v.dist_sq_average_center_le h)
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _)).sqrt
theorem IsSwapInvariantSequence.dist_sq_average_center_le (h : IsSwapInvariantSequence x) (n : ℕ) :
    dist (inductiveMean x n) (sequenceCenter x) ^ 2 ≤ dist (x 0) (sequenceCenter x) ^ 2 / (n + 1) := by
  simpa [dist_comm] using h.sequence_center_has_variance_bound.dist_sq_average_center_le h n
theorem IsSwapInvariantSequence.tendsto_defect_sequence (h : IsSwapInvariantSequence x) : Tendsto (inductiveMean x) atTop (𝓝 (sequenceCenter x)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  simpa [Real.sqrt_sq dist_nonneg] using (squeeze_zero (fun n ↦ sq_nonneg _) h.dist_sq_average_center_le
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _)).sqrt
theorem IsSwapInvariantSequence.sequence_center_fixed_of_tail_fixed (h : IsSwapInvariantSequence x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (sequenceCenter x) = sequenceCenter x :=
  ConvexProjection.eq_of_dist_sq_nonpos $ add_le_iff_nonpos_left.mp $
    h.sequence_center_has_variance_bound.var _ _ $ hx.mono fun i hi ↦ by
      rw [← hi, hf.dist_eq, h.sequence_center_has_variance_bound.dist_eq]
theorem IsSwapInvariantSequence.sequence_center_fixed_of_swap (h : IsSwapInvariantSequence x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (sequenceCenter x) = sequenceCenter x :=
  h.sequence_center_fixed_of_tail_fixed hf $ (eventually_gt_atTop (i + j)).mono fun n hn ↦ by
    grind
theorem IsSwapInvariantSequence.pairing_sequence_center_eq_norm_sq (h : IsSwapInvariantSequence x) (i : ℕ) : conePairing (x i) (sequenceCenter x) = radialNorm (sequenceCenter x) ^ 2 := by
  have v := h.sequence_center_has_variance_bound
  have key (a : ℝ≥0) := v.var (a • sequenceCenter x) (dist (a • sequenceCenter x) (x i)) $ .of_forall fun k ↦ by
    rcases h k i with ⟨f, hf, hs, hx⟩
    have := h.sequence_center_fixed_of_swap hf hx
    grind [Isometry.dist_eq]
  rw [cone_pairing_comm]
  simp [← v.dist_eq i, dist_sq_eq_norm_sq_sub_pairing, cone_pairing_smul_left, cone_pairing_self] at key
  have := key 2
  have := key 0
  norm_num at *
  linarith
theorem IsSwapInvariantSequence.dist_sq_to_sequence_center (h : IsSwapInvariantSequence x) (i : ℕ) :
    dist (x i) (sequenceCenter x) ^ 2 = radialNorm (x 0) ^ 2 - radialNorm (sequenceCenter x) ^ 2 := by
  simp [dist_sq_eq_norm_sq_sub_pairing, h.pairing_sequence_center_eq_norm_sq, h.realization_norm_eq]; ring
theorem IsSwapInvariantSequence.sequence_center_norm_le (h : IsSwapInvariantSequence x) : radialNorm (sequenceCenter x) ≤ radialNorm (x 0) :=
  le_of_sq_le_sq (by nlinarith [h.dist_sq_to_sequence_center 0]) (radial_norm_nonneg _)
/-- The center of a swap-invariant sequence lies in any closed convex set containing its tail. -/
theorem IsSwapInvariantSequence.sequence_center_mem_of_eventually_mem (h : IsSwapInvariantSequence x) {C : Set X} (hC : IsNonemptyClosedGeodesicConvex C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    sequenceCenter x ∈ C := by
  rcases proj_mem_and_pythagorean_le hC _ with ⟨hp, hq⟩
  have v := h.sequence_center_has_variance_bound
  convert hp
  symm
  refine ConvexProjection.eq_of_dist_sq_nonpos $ add_le_iff_nonpos_left.mp $ v.var _ _ $ hx.mono fun i hi ↦ ?_
  rw [← v.dist_eq i]
  exact le_of_sq_le_sq (by nlinarith [hq _ hi]) dist_nonneg
/-- A nonempty pairing superlevel set is closed and convex. -/
theorem closed_convex_pairing_superlevel {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ conePairing z ξ) : IsNonemptyClosedGeodesicConvex {z | t ≤ conePairing z ξ} := by
  refine ⟨isClosed_le continuous_const (continuous_cone_pairing.comp (.prodMk_left _)), fun u hu v hv s hs ↦ ?_, ne⟩
  simp [cone_pairing_comm _ ξ] at *
  nlinarith [geodesic_concave_cone_pairing ξ u v s hs]
/-- An eventual lower bound on the pairing with the sequence also bounds the pairing with its center. -/
theorem IsSwapInvariantSequence.le_pairing_sequence_center (h : IsSwapInvariantSequence x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ conePairing (x i) ξ) :
    t ≤ conePairing (sequenceCenter x) ξ :=
  h.sequence_center_mem_of_eventually_mem (closed_convex_pairing_superlevel ⟨_, ht.exists.choose_spec⟩) ht
/-- An injective subsequence remains swap invariant and has the same center. -/
theorem IsSwapInvariantSequence.sequence_center_comp_embedding (h : IsSwapInvariantSequence x) (ι : ℕ ↪ ℕ) : IsSwapInvariantSequence (x ∘ ι) ∧ sequenceCenter (x ∘ ι) = sequenceCenter x := by
  have h' : IsSwapInvariantSequence (x ∘ ι) := fun i j ↦ (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ ↦
    ⟨hf, hs, fun n ↦ by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  let p := sequenceCenter (x ∘ ι)
  let k := ι 0
  have a := h'.sequence_center_has_variance_bound.var _ _ $ .of_forall fun i ↦
    (h.sequence_center_has_variance_bound.dist_eq (ι i)).le
  have b := h.sequence_center_has_variance_bound.var p (dist p (x k)) $ .of_forall fun j ↦ by
    rcases h j k with ⟨f, hf, _, hx⟩
    have := h'.sequence_center_fixed_of_tail_fixed hf $
      (ι.injective.nat_tendsto_atTop.eventually_gt_atTop (k + j)).mono fun i hi ↦ by grind
    grind [Isometry.dist_eq]
  grind [dist_comm, ConvexProjection.eq_of_dist_sq_nonpos]
/-- A distance-preserving map carries the center to the center of the image sequence. -/
theorem IsSwapInvariantSequence.isometry_sequence_center (h : IsSwapInvariantSequence x) {f : X → Y} (hf : Isometry f) : f (sequenceCenter x) = sequenceCenter (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.tendsto_defect_sequence).congr $ isometry_map_inductive_mean hf x).limUnder_eq.symm
/-- A uniform lower bound on term pairings is nonpositive when squared norms of partial convolutions grow at most linearly. -/
theorem pairing_lower_bound_nonpos_of_growth {ξ : X} {C t : ℝ} (h : ∀ n, radialNorm (partialConvolution x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ conePairing (x i) ξ) :
    t ≤ 0 := by
  by_contra! hp
  rcases exists_nat_gt (C * radialNorm ξ ^ 2 / t ^ 2) with ⟨n, hn⟩
  have a := (Finset.sum_le_sum fun i _ ↦ ht i).trans $ sum_pairing_le_partial_convolution x n.succ ξ
  have b := h n.succ
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at a b
  have k := a.trans $ le_of_abs_le $ abs_cone_pairing_le_mul_norm ..
  nlinarith [mul_self_le_mul_self (by positivity) k]

section FlatLocus
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : FlatLocus n n' y) (hz : FlatLocus n n' z)
include o hy
include hz
private theorem box_smul_parallel_add (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← ((hy.box o ((mem_flat_locus_of_box_eq_zero o).smul a)).flat_locus_smul_directions t).box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero o t) (hz.flat_locus_smul_directions t),
    cone_box_comm _ z, ← FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero o a) (hz.flat_locus_smul_directions a) (hy.flat_locus_smul_directions a),
    cone_box_comm z y, ConeCalculus.box_smul_same_assoc]
end FlatLocus


namespace IsAsymptoticTranslationMap
end IsAsymptoticTranslationMap
end Cone
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}
theorem isNonemptyClosedGeodesicConvex_split {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') : IsNonemptyClosedGeodesicConvex {z | ValuedFiltration.IsSplitAlongFiltration n n' z} :=
  h.isNonemptyClosedGeodesicConvex_split
theorem closed_convex_pairing_nonneg (u : M.F) : IsNonemptyClosedGeodesicConvex {z | 0 ≤ conePairing z u} :=
  closed_convex_pairing_superlevel ⟨0, by simp⟩
/-- The squared norm of the partial sum of translated image filtrations is bounded by the length times the sequence variance. -/
theorem IsSwapInvariantSequence.translated_filtration_sum_norm_sq_le {H : ℕ → M.F} (h : IsSwapInvariantSequence H) {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {b' : N.F}
    (hc : RankedSubspaceSystem.IsAsymptoticFiltrationModel c (sequenceCenter H) b')
    (n : ℕ) : radialNorm (partialConvolution (fun i => c.actOnFiltration2 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (sequenceCenter H) ^ 2 := by
  let b := sequenceCenter H
  let d := c.actOnFiltration2
  let u i := d (H i) ⊞₂ b'
  have o := hc.opposite_pairs
  have p y := o.is_split_along_iff_flat_locus.1 (hc.pairwise_split y)
  have e y := eq_neg_of_add_eq_zero_right (p y)
  simp [hc.cone_pairing_eq_joint_moment] at e
  have E := (opposite_box_norm_pairing_dist o).1.trans (c.morphism_filtration_norm _)
  induction n with
  | zero => simp [partialConvolution]
  | succ n ih =>
    suffices conePairing (partialConvolution u n) (u n) ≤ 0 by
      simp [partialConvolution, radial_norm_sq_box, E, c.morphism_filtration_norm, e,
        h.pairing_sequence_center_eq_norm_sq, h.realization_norm_eq]
      linarith [h.dist_sq_to_sequence_center 0]
    -- The swaps fixing the first n terms define a convex set K containing the center.
    choose f hf hs hx using fun j ↦ h j n
    let K := {y | ∀ j > n, f j y = y}
    have S (r : ℝ≥0) {y} (hy : y ∈ K) : r • y ∈ K := fun j hj ↦ by grind
    have hb r := S r fun j _ ↦ h.sequence_center_fixed_of_swap (hf j) (hx j)
    have B {y z} (hy : y ∈ K) (hz : z ∈ K) : y ⊞₂ z ∈ K := fun j hj ↦ by
      rw [map_box_of_smul_and_dist_preserved (hf j).lipschitzWith (hs j) ((hf j).dist_eq ..), hy j hj, hz j hj]
    -- On the translated image of K the pairing is nonpositive. Pass to its closure for sums.
    let A := {w | ∃ y ∈ K, ∃ t : ℝ≥0, w = d y ⊞₂ t • b'}
    refine closure_minimal ?_
      (isClosed_le (continuous_cone_pairing.comp (.prodMk_left (u n))) continuous_const)
      ((fun m hm ↦ ?_ : ∀ m ≤ n, partialConvolution u m ∈ closure A) n le_rfl)
    · rintro _ ⟨y, hy, t, rfl⟩
      -- Project onto K before taking the model limit.
      have lim := ge_of_tendsto' ((hc.dist_eq (H n) y).pow 2) (b := dist (H n) b ^ 2 + dist y b ^ 2) fun r ↦ by
        have F z : dist (r • b ⊞₂ z) ((r + 1) • b) = dist z b := by
          rw [← smul_box_smul_same, one_smul, cone_box_comm, cone_box_comm _ b]
          apply RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add
          rw [cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_self, add_comm]
        rw [← F _, ← F _, dist_comm (_ ⊞₂ y)]
        refine ConvexProjection.IsUnitStronglyGeodesicConvex.add_dist_sq_le_of_minimizer
          (geodesic_convex_of_smul_box_closed (fun r _ ↦ S r) (fun _ a _ ↦ B a))
          (f := fun q ↦ dist _ q ^ 2) (fun a d _ ↦ dist_sq_geodesic_interpolate_le a d _)
          (hb _) ?_ (B (hb _) hy)
        intro q hq
        let w := (r + 1)⁻¹ • q
        have l := h.sequence_center_has_variance_bound.var w (dist w (H n)) $ (eventually_gt_atTop n).mono
          fun j hj ↦ by rw [← (hf j).dist_eq, S _ hq j hj]; grind
        rw [← h.sequence_center_has_variance_bound.dist_eq n] at l
        have d := mul_le_mul_of_nonneg_left (le_of_sq_le_sq (le_trans (le_add_of_nonneg_left $ sq_nonneg _) l) dist_nonneg)
          (NNReal.coe_nonneg (r + 1))
        rw [← dist_scale_cone_points _ w, smul_inv_smul₀ (by positivity)] at d
        have a := d.trans $ dist_triangle_left _ _ (r • b ⊞₂ H n)
        rw [← smul_box_smul_same, one_smul] at a
        rw [F]
        apply pow_le_pow_left₀ dist_nonneg
        have k := dist_box_le_sum_dist (r • b) (H n) (r • H n) (H n)
        simp [dist_scale_cone_points, dist_comm (H n)] at k a ⊢
        linarith
      have q := (p (H n)).symm
      simp [u]
      rw [cone_pairing_comm, FlatLocus.pairing_sum_le_pairing_box (o.symm.smul t)
        ((p y).symm.flat_locus_smul_directions _) ((q.box o.symm (mem_flat_locus_of_box_eq_zero o.symm)).flat_locus_smul_directions _),
        cone_pairing_comm _ (d y), q.pairing_sum_le_pairing_box o.symm (p y).symm, cone_pairing_smul_right,
        cone_pairing_comm (_ ⊞₂ _), cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_comm b', E, e, e, h.pairing_sequence_center_eq_norm_sq]
      simp [b, dist_sq_eq_norm_sq_sub_pairing, h.pairing_sequence_center_eq_norm_sq,
        c.morphism_filtration_norm, cone_pairing_comm _ (c.actOnFiltration2 y)] at lim
      linarith
    induction m with
    | zero => exact subset_closure ⟨_, hb 0, 0, by simp [partialConvolution, d, c.filtration_action_zero2]⟩
    | succ m im =>
      rw [partialConvolution, ← isClosed_closure.closure_eq]
      refine map_mem_closure₂ (t := A) continuous_cone_box (im (by omega))
        (subset_closure ⟨H m, fun j hj ↦ by grind, 1, by simp [u]⟩) ?_
      rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
      rw [box_smul_parallel_add o.symm (p y).symm (p z).symm]
      -- Translate both inputs together. The loss in squared distance tends to zero.
      refine mem_closure_of_tendsto
        (f := fun r ↦ d ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
        (b := atTop) (tendsto_iff_dist_tendsto_zero.2 ?_)
        $ .of_forall fun r ↦ ⟨_, B (B hy (hb r)) (B hz (hb r)), _, rfl⟩
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ ?_)
        (by simpa using (tendsto_sub_nhds_zero_iff.2 ((hc.dist_eq y z).pow 2)).sqrt)
      rw [← ConeCalculus.box_smul_same_assoc, ← FlatLocus.box_cancel_opposite_translation
        (o.smul (r + r)) (((p y).box o (p z)).flat_locus_smul_directions _)]
      iterate 2
        refine (dist_box_le_sum_dist ..).trans ?_
        rw [dist_self, add_zero]
      rw [← box_smul_parallel_add o (p y) (p z)]
      apply Real.le_sqrt_of_sq_le
      rw [← FlatLocus.dist_box_le_sum_dist (o.smul r)
        ((p y).flat_locus_smul_directions _) ((p z).flat_locus_smul_directions _),
        ← hc.model_map_convolution_direction, ← hc.model_map_convolution_direction,
        cone_box_comm _ y, cone_box_comm _ z]
      generalize y ⊞₂ r • b = a, z ⊞₂ r • b = w
      have L := c.pairing_opposite_add_nonpos (a ⊞₂ w)
      have k := (add_le_add (L a) (L w)).trans $ pairing_sum_le_pairing_box ..
      simp [d, dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_box, c.morphism_filtration_norm]
      grind [ConeCalculus.pairing_left_box, cone_box_comm, cone_pairing_comm]
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.LinearFrames

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Extend
variable (inc : W →ₗ[K] V) (pr : V →ₗ[K] W)

/-- Extends an endomorphism along a split inclusion by applying its difference from the identity through the projection and inclusion. -/
def extendSplitEndomorphism (f : W →ₗ[K] W) : V →ₗ[K] V :=
  LinearMap.id + inc ∘ₗ (f - LinearMap.id) ∘ₗ pr
theorem extend_endomorphism_apply (f : W →ₗ[K] W) (v : V) :
    extendSplitEndomorphism inc pr f v = v + inc (f (pr v) - pr v) := rfl

variable {inc pr}

theorem project_extend_endomorphism (h : ∀ w, pr (inc w) = w) (f : W →ₗ[K] W) (v : V) :
    pr (extendSplitEndomorphism inc pr f v) = f (pr v) := by
  rw [extend_endomorphism_apply, map_add, h, add_sub_cancel]
theorem extend_endomorphism_comp (h : ∀ w, pr (inc w) = w) (f g : W →ₗ[K] W) (v : V) :
    extendSplitEndomorphism inc pr f (extendSplitEndomorphism inc pr g v) = extendSplitEndomorphism inc pr (f ∘ₗ g) v := by
  rw [extend_endomorphism_apply inc pr f, project_extend_endomorphism h, extend_endomorphism_apply, extend_endomorphism_apply,
    LinearMap.comp_apply, add_assoc, ← map_add, sub_add_sub_cancel']
/-- A split inclusion extends linear automorphisms of its source to a group homomorphism into automorphisms of the ambient space. -/
theorem exists_extend_linear_equiv_hom (h : ∀ w, pr (inc w) = w) :
    ∃ ρ : (W ≃ₗ[K] W) →* (V ≃ₗ[K] V), ∀ g v, ρ g v = v + inc (g (pr v) - pr v) := by
  have inv : ∀ g : W ≃ₗ[K] W,
      extendSplitEndomorphism inc pr (g : W →ₗ[K] W) ∘ₗ extendSplitEndomorphism inc pr g.symm.toLinearMap =
        LinearMap.id := fun g => LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, extend_endomorphism_comp h, extend_endomorphism_apply]; simp
  refine ⟨{ toFun := fun g => .ofLinearMap _ _ (inv g) (by simpa using inv g.symm)
            map_one' := ?_, map_mul' := fun g k => ?_ }, fun _ _ => rfl⟩
  · ext v; simp [extend_endomorphism_apply]
  · ext v; exact (extend_endomorphism_comp h g k v).symm

end Extend

section Frames
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two mutually annihilating biorthogonal frames can be matched by an automorphism that also matches the dual frames. -/
theorem exists_equiv_of_biorthogonal_frames (v w : ι → V) (φ ψ : ι → Module.Dual K V)
    (hSourceBiorthogonal : ∀ i j, φ i (v j) = if i = j then 1 else 0)
    (hTargetBiorthogonal : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (hTargetDualAnnihilatesSource : ∀ i j, ψ i (v j) = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ i, g (v i) = w i) ∧ (∀ i x, φ i (g.symm x) = ψ i x) ∧
      ∀ x, (∀ i, φ i x = 0) → (∀ i, ψ i x = 0) → g x = x := by
  let f : V →ₗ[K] V := LinearMap.id + ∑ i, (φ i - ψ i).smulRight (w i - v i)
  have hf : ∀ x, f x = x + ∑ i, (φ i x - ψ i x) • (w i - v i) := fun x => by simp [f]
  have hφ : ∀ j x, φ j (f x) = ψ j x := fun j x => by simp [hf, hSourceBiorthogonal, hφw]
  have hψ : ∀ j x, ψ j (f x) = φ j x := fun j x => by simp [hf, hTargetDualAnnihilatesSource, hTargetBiorthogonal]
  have hinv : Function.Involutive f := fun x => by
    rw [hf (f x)]
    simp only [hφ, hψ]
    rw [hf x, add_assoc, ← Finset.sum_add_distrib, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← add_smul, sub_add_sub_cancel, sub_self, zero_smul]
  refine ⟨.ofInvolutive f hinv, fun i => ?_, fun i x => ?_, fun x h0 h1 => ?_⟩
  · simp [hf, hSourceBiorthogonal, hTargetDualAnnihilatesSource]
  · rw [(LinearEquiv.symm_apply_eq _).2 (hinv x).symm]; exact hφ i x
  · simp [hf, h0, h1]
omit [Fintype ι] in
/-- A linearly independent family of vectors admits linear forms with Kronecker-delta evaluations. -/
theorem exists_biorthogonal_linear_forms (v : ι → V) (statusFlagWeight : LinearIndependent K v) :
    ∃ φ : ι → Module.Dual K V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  choose φ hφ using fun i => LinearMap.exists_extend (Finsupp.lapply i ∘ₗ statusFlagWeight.repr)
  refine ⟨φ, fun i j => ?_⟩
  have := congr($(hφ i) ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩)
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this, LinearMap.comp_apply, statusFlagWeight.repr_eq_single j _ rfl, Finsupp.lapply_apply,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl
/-- A linearly independent family of linear forms admits vectors with the prescribed Kronecker-delta evaluations. -/
theorem exists_dual_frame_vectors (φ : ι → Module.Dual K V) (hφ : LinearIndependent K φ) :
    ∃ v : ι → V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  have hs : Function.Surjective (LinearMap.pi φ) := by
    by_contra hns
    rw [← LinearMap.range_eq_top, ← Ne, ← lt_top_iff_ne_top] at hns
    obtain ⟨c, hc0, hc⟩ := (LinearMap.range (LinearMap.pi φ)).exists_le_ker_of_lt_top hns
    have hrel : ∑ i, c (Pi.single i 1) • φ i = 0 := LinearMap.ext fun x => by
      have := hc ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← Finset.univ_sum_single (LinearMap.pi φ x), map_sum] at this
      rw [LinearMap.zero_apply, ← this, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
        ← Pi.single_smul', smul_eq_mul, mul_one, LinearMap.pi_apply]
    refine hc0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using Fintype.linearIndependent_iff.1 hφ _ hrel i
  choose v statusFlagWeight using fun j => hs (Pi.single j 1)
  exact ⟨v, fun i j => by simpa [Pi.single_apply] using congr_fun (statusFlagWeight j) i⟩

end Frames

end Shukta.DigitFiltrations.LinearFrames
end
end
end

section
@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace Shukta.DigitFiltrations.LinearFrames

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem projective_rep_infty : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem projective_rep_coe (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

/-- Computes the alternating determinant of two vectors in two coordinates. -/
def wedgeDeterminant (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem wedge_rep_eq_zero_iff {s t : OnePoint K} : wedgeDeterminant (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [wedgeDeterminant, sub_eq_zero]

theorem wedge_determinant_smul_left (r : K) (x y : Fin 2 → K) : wedgeDeterminant (r • x) y = r * wedgeDeterminant x y := by
  simp only [wedgeDeterminant, Pi.smul_apply, smul_eq_mul]; ring

theorem wedge_determinant_mulVec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    wedgeDeterminant (M *ᵥ x) (M *ᵥ y) = M.det * wedgeDeterminant x y := by
  simp [wedgeDeterminant, det_fin_two]; ring

private theorem projective_rep_ne_zero (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem gl_mulVec_projective_rep_ne_zero (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (projective_rep_ne_zero c)

variable [DecidableEq K]

private theorem equivProjectivization_eq_mk_rep (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (projective_rep_ne_zero c) := by
  cases c <;> rfl

private theorem invariant_decomposition_formula (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (gl_mulVec_projective_rep_ne_zero γ c) := by
  rw [OnePoint.equivProjectivization_smul, equivProjectivization_eq_mk_rep, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

/-- Acting on a chosen projective representative by an invertible matrix gives a nonzero multiple of the representative of the image point. -/
theorem exists_gl_mulVec_rep_eq_smul (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (invariant_decomposition_formula γ c).symm.trans (equivProjectivization_eq_mk_rep (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => gl_mulVec_projective_rep_ne_zero γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem projective_smul_eq_of_rep_eq_smul {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [invariant_decomposition_formula, equivProjectivization_eq_mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

/-- Every ordered triple of distinct projective points is the image of infinity, zero, and one under an invertible matrix. -/
theorem exists_gl_smul_infty_zero_one {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : wedgeDeterminant x y ≠ 0 := fun h => h₁ (wedge_rep_eq_zero_iff.1 h)
  set a := wedgeDeterminant (rep u) y / wedgeDeterminant x y; set b := wedgeDeterminant x (rep u) / wedgeDeterminant x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * wedgeDeterminant x y by simp [M, det_fin_two, wedgeDeterminant]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (wedge_rep_eq_zero_iff.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (wedge_rep_eq_zero_iff.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [wedgeDeterminant] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, projective_smul_eq_of_rep_eq_smul (r := a) ?_,
    projective_smul_eq_of_rep_eq_smul (r := b) ?_, projective_smul_eq_of_rep_eq_smul (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

/-- An invertible two-by-two matrix can carry any ordered triple of distinct projective points to another such triple. -/
theorem exists_gl_smul_projective_triples {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := exists_gl_smul_infty_zero_one h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := exists_gl_smul_infty_zero_one h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end Shukta.DigitFiltrations.LinearFrames
end
end
end
