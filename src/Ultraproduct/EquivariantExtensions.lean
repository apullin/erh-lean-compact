module

public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Equivariance.RankedActions
public import Filtration.Valued.ConvolutionMoments
public import Filtration.Valued.StepComparisons
public import PolynomialFiltration.DivisorData
public import DigitFiltration.Projective.RealizationOperations

/-! Constructs equivariant ranked ultralimits and reindexing extensions and compares reductions with retractions to integral opposite cells. -/

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.EquivariantUltralimits
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem ultralimit_class_eq_of_eventually_eq {N : I → RankedSubspaceSystem.{0} K} {Ω : RankedSubspaceSystem.{0} K} (U : RankedSystemUltralimit 𝒰 N Ω) (h : ∀ i, (N i).totalValuation = 1)
    {ι} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_ultralimit_realization h
  simpa only [← cls] using V.cls_eq_of_eventually_eq e
/-- A ranked-system ultralimit whose class map commutes with the group action. -/
structure EquivariantSystemUltralimit (𝒰 : Ultrafilter I) (O : I → EquivariantRankedObject K G) (P : EquivariantRankedObject K G)
    extends RankedSystemUltralimit 𝒰 (fun i ↦ (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A,
    (P.a.hom g).app ι (cls ι A) = cls ι fun i ↦ ((O i).a.hom g).app ι (A i)

/-- A family of equivariant ranked systems admits an equivariant ultralimit. -/
theorem exists_equivariant_system_ultralimit 𝒰 (O : I → EquivariantRankedObject K G) : ∃ P, Nonempty (EquivariantSystemUltralimit 𝒰 O P) := by
  have one := fun i ↦ (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_ranked_system_ultralimit 𝒰 (fun i ↦ (O i).M) one
  obtain ⟨a, ha⟩ := U.exists_equivariant_group_action one (fun _ ↦ ⊤) (fun _ ↦ by simp)
    fun i ↦ (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.totalValuation one⟩, ⟨{ U with
    act := fun g ι _ A ↦ (ha g ι A _ (.of_forall fun _ ↦ ⟨trivial, rfl⟩)).symm }⟩⟩
theorem exists_unique_extension_of_dense {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical
  exact ⟨fun i ↦ if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi ↦ dite_eq_left hi⟩
namespace EquivariantSystemUltralimit
variable {O : I → EquivariantRankedObject K G} {P : EquivariantRankedObject K G} (U : EquivariantSystemUltralimit 𝒰 O P)

theorem cls_eq_of_eventually_eq {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι}
    (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T :=
  ultralimit_class_eq_of_eventually_eq U.toRankedSystemUltralimit (fun i ↦ (O i).one) e
/-- Any map induced on subspace classes by equivariant maps commutes with the group action. -/
theorem ultralimit_class_map_equivariant {Q : EquivariantRankedObject K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T)
    g
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A))
    (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := exists_unique_extension_of_dense s fun i hi ↦ f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi ↦ by rw [hT i hi, hf]
/-- Equivariant reductions into an ultrafilter-large family induce a reduction into its limit, compatible with limits of image filtrations. -/
theorem exists_equivariant_ultralimit_reduction {Q : EquivariantRankedObject K G} {s : Set I} (hs : s ∈ 𝒰)
    (d : ∀ i ∈ s, EquivariantRankMorphism Q.a (O i).a) :
    ∃ D : EquivariantRankMorphism Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F),
      (∀ i (hi : i ∈ s), y i = (d i hi).actOnFiltration2 x) →
      CAT0SegmentEquality 𝒰 y ∧ D.actOnFiltration2 x = U.lim y := by
  obtain ⟨D, gradedTarget, actOnFiltration2⟩ := U.toRankedSystemUltralimit.exists_ultraproduct_morphism (fun i ↦ (O i).one) s hs fun i hi ↦ (d i hi).toRankPreservingSubspaceMorphism
  exact ⟨⟨D, fun g ι _ S ↦ U.ultralimit_class_map_equivariant _ _ (gradedTarget ι) g (fun i hi ↦ (d i hi).commutes_with_action g ι) S⟩, actOnFiltration2⟩
end EquivariantSystemUltralimit

open RankedSubspaceSystem in
/-- Rank preserving morphisms defined on an ultrafilter-large set induce a morphism into the ultralimit. -/
theorem exists_rank_preserving_ultralimit_hom {M Ω : RankedSubspaceSystem.{0} K} {N : I → RankedSubspaceSystem.{0} K} (U : RankedSystemUltralimit 𝒰 N Ω)
    (h : ∀ i, (N i).totalValuation = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubspaceSystem.Hom (N i).toSubspaceSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι),
      subspaceRank (M := N i) ((φ i hi).app ι S) = subspaceRank S) :
    ∃ (Φ : M.toSubspaceSystem.Hom Ω.toSubspaceSystem)
      (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), subspaceRank (M := Ω) (Φ.app ι S) = subspaceRank S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F),
        (∀ i (hi : i ∈ s), y i = mapFiltration (φ i hi) (hφ i hi Unit) x) →
        CAT0SegmentEquality 𝒰 y ∧ mapFiltration Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.exists_rank_preserving_hom h s hs φ hφ
  refine ⟨Φ, fun ι _ S ↦ (hΦ ι S).1, fun ι _ S ↦ (hΦ ι S).2, fun x y e ↦ ?_⟩
  have hImageFamilyTight : CAT0SegmentEquality 𝒰 y := fun ε hε ↦
    (CAT0SegmentEquality.const (𝒰 := 𝒰) x ε hε).imp fun A hA ↦ by
    filter_upwards [hA, hs] with i hi hi'
    rwa [e i hi', ← map_filtration_truncate, (isometry_rank_hom_filtration_map _ _).dist_eq]
  refine ⟨hImageFamilyTight, ValuedFiltration.ext (funext fun t ↦ (ValuedFiltration.left _ t).trans ?_)⟩
  rw [U.filtration_ultralimit_step_eq y hImageFamilyTight]
  exact biInf_congr fun r _ ↦ (hΦ Unit (x.step r)).2 _ fun i hi ↦ by rw [e i hi, map_filtration_step]
/-- Rank preserving equivariant embeddings on an ultrafilter-large set induce an embedding into the equivariant ultralimit. -/
theorem EquivariantSystemUltralimit.exists_equivariant_ultralimit_embedding {O : I → EquivariantRankedObject K G} {P Q : EquivariantRankedObject K G} (U : EquivariantSystemUltralimit 𝒰 O P) {s : Set I}
    (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, EquivariantRankEmbedding Q.a (O i).a) : ∃ J : EquivariantRankEmbedding Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι),
        (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).actOnFiltration2 x) →
        CAT0SegmentEquality 𝒰 y ∧ J.actOnFiltration2 x = U.lim y := by
  obtain ⟨Φ, hΦ, cls, actOnFiltration2⟩ :=
    exists_rank_preserving_ultralimit_hom U.toRankedSystemUltralimit (fun i ↦ (O i).one) hs (fun i hi ↦ (j i hi).hom) fun i hi ↦ (j i hi).subspaceRank
  exact ⟨⟨Φ, hΦ, fun g ι _ S ↦ U.ultralimit_class_map_equivariant _ _ (cls ι) g (fun i hi ↦ (j i hi).commutes_with_action g ι) S⟩,
    cls, actOnFiltration2⟩
theorem exists_transported_maximizer {O P : EquivariantRankedObject K G} (U : EquivariantSystemUltralimit 𝒰 (fun _ ↦ O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : EquivariantRankEmbedding O.a (P.a.comp ρ), ∀ x, CAT0SegmentEquality 𝒰 (N := fun _ ↦ O.M) (fun n ↦ O.a.actOnFiltration2 (c n) x) ∧
      j.actOnFiltration2 x = U.lim fun n ↦ O.a.actOnFiltration2 (c n) x := by
  obtain ⟨Φ, hΦ, cls, actOnFiltration2⟩ := exists_rank_preserving_ultralimit_hom U.toRankedSystemUltralimit (fun _ ↦ O.one) univ_mem
    (fun n _ ↦ O.a.hom (c n)) fun n _ ↦ O.a.subspaceRank (c n)
  refine ⟨⟨Φ, hΦ, fun g ι _ A ↦ ?_⟩, fun x ↦ actOnFiltration2 x _ fun _ _ ↦ rfl⟩
  show _ = (P.a.hom (ρ g)).app ι _
  rw [cls ι _ _ fun _ _ ↦ rfl, cls ι _ _ fun _ _ ↦ rfl, U.act]
  refine U.cls_eq_of_eventually_eq ((hc g).mono fun n hn ↦ ?_)
  simp only [← O.a.mul, ← hn, inv_mul_cancel_right]
end Shukta.DigitFiltrations.EquivariantUltralimits
namespace Shukta.DigitFiltrations.EquivariantUltralimits
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {G : Type} [Group G]
theorem Ici_mem_nat_hyperfilter n : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section RankPreservingSubspaceMorphism
variable {O : ℕ → EquivariantRankedObject K G} (d : ∀ n, EquivariantRankMorphism (O n).a (O (n + 1)).a)
/-- Composes successive reduction maps between any two ordered stages of a chain. -/
def reductionChain {n m : ℕ} (h : n ≤ m) : EquivariantRankMorphism (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ ↦ EquivariantRankMorphism (O n).a (O m).a) (EquivariantRankEmbedding.reductionChain_refl _).inducedRankedMorphism
    (fun k _ D ↦ D.trans (d k)) h
theorem reduction_chain_refl_apply (n : ℕ) (x) : (reductionChain d (le_refl n)).actOnFiltration2 x = x := by
  simp [reductionChain, Nat.leRec_self]
theorem reduction_chain_to_succ_apply {n m : ℕ} (h : n ≤ m) (x) :
    (reductionChain d (h.trans m.le_succ)).actOnFiltration2 x = (d m).actOnFiltration2 ((reductionChain d h).actOnFiltration2 x) := by
  simp only [reductionChain, Nat.leRec_succ _ _ h]; rfl
theorem compatible_filtration_eq_chain_image {n} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).actOnFiltration2 (x m)) {m}
    (h : n ≤ m) : x m = (reductionChain d h).actOnFiltration2 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [reduction_chain_refl_apply]
  | succ m h ih => rw [reduction_chain_to_succ_apply, hx m h, ih]
theorem reduction_chain_from_succ_apply {n m} (h : n + 1 ≤ m) (x) :
    (reductionChain d (n.le_succ.trans h)).actOnFiltration2 x = (reductionChain d h).actOnFiltration2 ((d n).actOnFiltration2 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [reduction_chain_to_succ_apply d le_rfl, reduction_chain_refl_apply, reduction_chain_refl_apply]
  | succ m h ih => rw [reduction_chain_to_succ_apply d (n.le_succ.trans h), reduction_chain_to_succ_apply d h, ih]

end RankPreservingSubspaceMorphism

theorem degree_comparison_of_maximality (O : ℕ → EquivariantRankedObject K G) (d : ∀ n, EquivariantRankMorphism (O n).a (O (n + 1)).a) :
    ∃ (Ω : EquivariantRankedObject K G) (l : ∀ n, EquivariantRankMorphism (O n).a Ω.a),
      (∀ n x, (l (n + 1)).actOnFiltration2 ((d n).actOnFiltration2 x) = (l n).actOnFiltration2 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).actOnFiltration2 (x m) ∧ y (m + 1) = (d m).actOnFiltration2 (y m) ∧ conePairing (x m) (y m) = t) →
        conePairing ((l n).actOnFiltration2 (x n)) ((l n).actOnFiltration2 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_equivariant_system_ultralimit (hyperfilter ℕ) O
  choose l hl using fun n ↦ U.exists_equivariant_ultralimit_reduction (Ici_mem_nat_hyperfilter n) fun m hm ↦ reductionChain d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x ↦ ?_, fun n x y t h ↦ ?_⟩
  · let z : ∀ m, (O m).M.F := fun m ↦ if hm : n ≤ m then (reductionChain d hm).actOnFiltration2 x else 0
    rw [(hl n x z fun m hm ↦ dite_eq_left hm).2, (hl (n + 1) _ z fun m hm ↦ ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (reduction_chain_from_succ_apply d hm x)
  · obtain ⟨hTriangleOrConvergence, hx⟩ := hl n (x n) x fun m hm ↦ compatible_filtration_eq_chain_image d (fun k hk ↦ (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm ↦ compatible_filtration_eq_chain_image d (fun k hk ↦ (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toRankedSystemUltralimit.ultralimit_extensionality (fun m ↦ (O m).one) hTriangleOrConvergence ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ici_mem_nat_hyperfilter n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → EquivariantRankArrow K G} (E : ∀ n, Ext (S n) (S (n + 1)))
/-- Composes successive equivariant extensions between two ordered stages. -/
def extensionChain {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ ↦ Ext (S n) (S m)) (Ext.reductionChain_refl _) (fun k _ D ↦ D.trans (E k)) h
theorem extension_chain_refl_eq (n : ℕ) : extensionChain E (le_refl n) = Ext.reductionChain_refl _ := by
  simp [extensionChain, Nat.leRec_self]
theorem extension_chain_to_succ {n m : ℕ} (h : n ≤ m) :
    extensionChain E (h.trans m.le_succ) = (extensionChain E h).trans (E m) := by
  simp only [extensionChain, Nat.leRec_succ _ _ h]
theorem extension_chain_from_succ {n m} (h : n + 1 ≤ m) :
    extensionChain E (n.le_succ.trans h) = (E n).trans (extensionChain E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [extension_chain_to_succ E le_rfl, extension_chain_refl_eq, extension_chain_refl_eq]; rfl
  | succ m h ih => rw [extension_chain_to_succ E (n.le_succ.trans h), extension_chain_to_succ E h, ih]; rfl

end Ext

/-- A chain of extensions admits a common target with compatible maps on both source and target subspaces. -/
theorem exists_compatible_extension_limit (S : ℕ → EquivariantRankArrow K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : EquivariantRankArrow K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exists_equivariant_system_ultralimit (hyperfilter ℕ) fun n ↦ (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := exists_equivariant_system_ultralimit (hyperfilter ℕ) fun n ↦ (S n).tgt
  obtain ⟨D, hgr, hFiltrationUltralimitSpec⟩ :=
    U.toRankedSystemUltralimit.exists_reduction_between_ultralimits (fun n ↦ (S n).src.one) U'.toRankedSystemUltralimit fun n ↦ (S n).d.toRankPreservingSubspaceMorphism
  have commutes_with_action : ∀ g ι [Fintype ι] A,
      D.gradedTarget ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.gradedTarget ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n ↦ (S n).d.commutes_with_action g ι (B n))
  let T : EquivariantRankArrow K G := ⟨P, P', { D with commutes_with_action }⟩
  choose J shift_scale_tendsto_atTop using fun n ↦ U.exists_equivariant_ultralimit_embedding (Ici_mem_nat_hyperfilter n) fun m hm ↦ (extensionChain E hm).i
  choose J' hJ' using fun n ↦ U'.exists_equivariant_ultralimit_embedding (Ici_mem_nat_hyperfilter n) fun m hm ↦ (extensionChain E hm).i'
  refine ⟨T, fun n ↦ ⟨J n, J' n, fun x ↦ ?_⟩, fun n ↦ ⟨fun ι _ A ↦ ?_, fun ι _ A ↦ ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m ↦ if hm : n ≤ m then (extensionChain E hm).i.actOnFiltration2 x else 0
    obtain ⟨ty, hy⟩ := (shift_scale_tendsto_atTop n).2 x y fun m hm ↦ dite_eq_left hm
    refine (congrArg D.actOnFiltration2 hy).trans ((hFiltrationUltralimitSpec y ty).trans ((hJ' n).2 _ _ fun m hm ↦ ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((extensionChain E hm).comm x)
  · rw [(shift_scale_tendsto_atTop n).1 ι A _ fun m hm ↦ dite_eq_left (c := n ≤ m) (e := fun _ ↦ ⊤) hm,
      (shift_scale_tendsto_atTop (n + 1)).1 ι _ _ fun m hm ↦ ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [extension_chain_from_succ]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm ↦ dite_eq_left (c := n ≤ m) (e := fun _ ↦ ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm ↦ ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [extension_chain_from_succ]; rfl)

end Shukta.DigitFiltrations.EquivariantUltralimits
namespace Shukta.DigitFiltrations.OppositeFiltrationReduction
open MetricCone CompleteCAT0Space

section Lattice
variable {L} [NormalizedCompleteValuedLattice L]

/-- Every step of the first filtration is either an extreme subspace or a step of the second filtration. -/
def HasStepsFrom (z b : ValuedFiltration L) := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem truncate_has_steps_from (A : ℝ≥0) (x : ValuedFiltration L) : HasStepsFrom (x.truncateRange A) x := by
  intro a; rw [ValuedFiltration.step_truncate_range]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

open ValuedFiltration in
theorem HasStepsFrom.pairwise_split {z b n n' : ValuedFiltration L} (h : HasStepsFrom z b) (hn : IsOppositeFiltration n n')
    (hb : IsSplitAlongFiltration n n' b) : IsSplitAlongFiltration n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.split_elements_form_closed_sublattice
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

open ContinuousValuedLattice in
theorem subspace_compatible_of_step_comparable {z z' : ValuedFiltration L} (h : ValuedFiltration.IsOppositeFiltration z z') {A}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : ValuedFiltration.IsSplitElement z z' A := by
  refine (h.is_split_element_iff_step_decomposition A).2 fun a ha ↦ ?_
  have c := h.isCompl_steps_of_atomless_level ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (eq_of_le_of_val_le (sup_le l inf_le_left) ?_).symm
  have m₁ := val_sup_add_val_inf (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, NormalizedCompleteValuedLattice.val_bot] at m₁
  have m₂ := val_sup_add_val_inf (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, NormalizedCompleteValuedLattice.val_bot] at m₂
  linarith [val_sup_add_val_inf A (z'.step (-a)), val_le_val_of_le (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

open ValuedFiltration in
/-- Convolution with a bounded filtration places each output step between the two shifted steps of the other filtration. -/
theorem box_step_between_shifted_steps {x : ValuedFiltration L} {B} (hx : HasPrimeSupportInClosedInterval x B) y s :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, box_step_le_of_step_inf_le (z := y.translateLevels B) (fun a b ↦ ?_) s⟩
  · have e := step_inf_le_box_step_add x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [step_translate_levels]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

open ValuedFiltration in
theorem opposite_eq_of_compatible_opposite {z z' w : ValuedFiltration L} (h : IsOppositeFiltration z z') (hw : IsOppositeFiltration z w) (hk : IsSplitAlongFiltration z z' w) :
    w = z' := h.box_cancel_opposite_translation hk h.is_split_along_opposite_right (Eq.trans hw.symm (Eq.symm h.symm))

open ValuedFiltration in
/-- Simultaneously taking compatible opposite filtrations preserves the distance between the two given filtrations. -/
theorem dist_eq_of_opposite_compatible_pairs {b b' z z' : ValuedFiltration L} (hb : IsOppositeFiltration b b') (hz : IsOppositeFiltration z z') (h : IsSplitAlongFiltration b b' z')
    (h' : IsSplitAlongFiltration z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.is_split_along_iff_pairing_sum_zero z').1 h; have e₂ := (hz.is_split_along_iff_pairing_sum_zero b).1 h'
  obtain ⟨n₁, -, -⟩ := opposite_box_norm_pairing_dist hb; obtain ⟨n₂, -, -⟩ := opposite_box_norm_pairing_dist hz
  simp only [conePairing, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem truncate_smul_eq_smul_truncate {k} (hk : k ≠ 0) A (x : ValuedFiltration L) :
    (k • x).truncateRange (k * A) = k • x.truncateRange A := by
  have hk' := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  simp only [ValuedFiltration.step_truncate_range, ValuedFiltration.smul_filtration_step hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

open ValuedFiltration in
theorem HasStepsFrom.cone_pairing_associated_graded_eq (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) {x b z : M.F} (h : HasStepsFrom z b)
    (hx : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 b) ≤ conePairing x b) : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 z) = conePairing x z := by
  have l := joint_slope_measure_map_of_pairing_le _ _ _ hx
  rw [cone_pairing_eq_joint_moment, cone_pairing_eq_joint_moment, joint_slope_measure_eq_of_rectangle x z (μ := jointSlopeMeasure (d.actOnFiltration2 x) (d.actOnFiltration2 z)) fun s t ↦ ?_]
  simp only [joint_slope_real_Ici_prod_Ici, RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.image_top_eq_top, inf_top_eq]; exact d.preserves_subspace_rank Unit _
  · simp only [d.morphism_image_bot, inf_bot_eq, NormalizedCompleteValuedLattice.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [joint_slope_real_Ici_prod_Ici] at this; exact this

theorem HasStepsFrom.inducedRankedMorphism (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) {b z : M.F} (h : HasStepsFrom z b) :
    HasStepsFrom (d.actOnFiltration2 z) (d.actOnFiltration2 b) := by
  intro a; simp only [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.image_top_eq_top Unit), .inr (.inl d.morphism_image_bot), .inr (.inr ⟨t, rfl⟩)]

open ValuedFiltration in
theorem opposite_ultraproduct_morphism_eventually (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) {x x' : M.F} (h : IsOppositeFiltration x x')
    (e : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 x') ≤ conePairing x x') : IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x') := by
  rw [IsOppositeFiltration, ← map_box_eq_of_pairing_le d e, h, d.filtration_action_zero2]

section ChainFromFiltration
variable {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V : M.F} {V'} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c V V')
include h

open ValuedFiltration in
/-- A reduction satisfying the specified opposite extension relation preserves compatible opposite pairs and their compatibility with the distinguished opposite filtration. -/
theorem reduction_preserves_compatible_opposites {x x' : M.F} (ho : IsOppositeFiltration x x') (hk : IsSplitAlongFiltration x x' V) :
    IsOppositeFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') ∧ IsSplitAlongFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') (c.actOnFiltration2 V) ∧
      IsSplitAlongFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') V' := by
  have o := c.opposite_morphism_of_dist_eq ho (h.model_dist_eq_of_pairing_add (by
    rw [show x ⊞₂ x' = 0 from ho, cone_pairing_zero_right, (ho.is_split_along_iff_pairing_sum_zero V).1 hk]))
  have k := (map_parallel_and_pairing_eq c o hk).1
  have e₁ := (h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (h.pairwise_split x); have e₂ := (h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (h.pairwise_split x')
  have e₃ := (o.is_split_along_iff_pairing_sum_zero _).1 k
  refine ⟨o, k, (o.is_split_along_iff_pairing_sum_zero _).2 ?_⟩
  rw [cone_pairing_comm (c.actOnFiltration2 V), cone_pairing_comm (c.actOnFiltration2 V)] at e₃; rw [cone_pairing_comm V', cone_pairing_comm V']; linarith

end ChainFromFiltration

end Shukta.DigitFiltrations.OppositeFiltrationReduction
namespace Shukta.DigitFiltrations.OppositeFiltrationReduction
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} (c : PolynomialFiltrations.IntegralOppositePair M)

theorem cell_retract_filtration_compatible x : ValuedFiltration.IsSplitAlongFiltration c.z c.z' (c.inducedRankedMorphism.actOnFiltration2 x) := fun a ↦ c.associated_graded_compatible (x.step a)

theorem cell_retract_eq_of_compatible {x : M.F} (h : ValuedFiltration.IsSplitAlongFiltration c.z c.z' x) : c.inducedRankedMorphism.actOnFiltration2 x = x :=
  ValuedFiltration.ext (funext fun a ↦ c.associated_graded_eq_of_compatible (h a))

open ValuedFiltration in
/-- Convolving with a sufficiently large multiple of the forward cell filtration gives a filtration compatible with the cell. -/
theorem compatible_box_large_smul {x : M.F} {B} (hx : HasPrimeSupportInClosedInterval x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : IsSplitAlongFiltration c.z c.z' (x ⊞₂ Λ • c.z) := fun s ↦ by
  have pos := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := box_step_between_shifted_steps hx (Λ • c.z) s
  rw [smul_filtration_step h₀] at lo hi
  have scaledMidpointDistance : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine subspace_compatible_of_step_comparable c.opposite_pairs fun a ↦ ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

/-- After convolution with a sufficiently large multiple of the forward cell filtration, retraction leaves the result unchanged. -/
theorem retract_box_large_smul_eq {x : M.F} {B} (hx : ValuedFiltration.HasPrimeSupportInClosedInterval x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.inducedRankedMorphism.actOnFiltration2 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := cell_retract_eq_of_compatible c c.opposite_pairs.is_split_along_opposite_left
  rw [← cell_retract_eq_of_compatible c (compatible_box_large_smul c hx h₀ hΛ), map_box_eq_of_pairing_le, rank_morphism_map_smul, hz]
  rw [rank_morphism_map_smul, hz, cone_pairing_smul_right, cone_pairing_smul_right, c.cone_pairing_associated_graded_eq]

open ValuedFiltration in
/-- If reduction preserves the specified inner product and yields compatible filtrations, cell retraction does not change the reduced image. -/
theorem reduction_retract_eq_of_inner_eq (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : IsOppositeFiltration (d.actOnFiltration2 c.z) (d.actOnFiltration2 c.z'))
    {x : M.F} {B : ℝ≥0} (hx : HasPrimeSupportInClosedInterval x B) (hip : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 c.z) = conePairing x c.z)
    (hk : IsSplitAlongFiltration (d.actOnFiltration2 c.z) (d.actOnFiltration2 c.z') (d.actOnFiltration2 x)) : d.actOnFiltration2 (c.inducedRankedMorphism.actOnFiltration2 x) = d.actOnFiltration2 x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := map_parallel_and_pairing_eq d hd (cell_retract_filtration_compatible c x)
  have e := congrArg d.actOnFiltration2 (retract_box_large_smul_eq c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [map_box_eq_of_pairing_le d (by rw [rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right, kin.2.1]),
    map_box_eq_of_pairing_le d (by rw [rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right, hip]), rank_morphism_map_smul] at e
  exact (hd.smul Λ).box_cancel_opposite_translation (hd.is_split_along_scale_pair kin.1 Λ) (hd.is_split_along_scale_pair hk Λ) e

open ValuedFiltration in
/-- A one-sided inner product bound and compatibility of the reduced image with the reduced opposite pair suffice for the reduction to ignore retraction. -/
theorem reduction_retract_eq_of_inner_le (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : IsOppositeFiltration (d.actOnFiltration2 c.z) (d.actOnFiltration2 c.z')) {x : M.F}
    (hip : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 c.z) ≤ conePairing x c.z)
    (hk : IsSplitAlongFiltration (d.actOnFiltration2 c.z) (d.actOnFiltration2 c.z') (d.actOnFiltration2 x)) : d.actOnFiltration2 (c.inducedRankedMorphism.actOnFiltration2 x) = d.actOnFiltration2 x := by
  have lim :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using tendsto_dist_truncate_nat x)
  have e (n : ℕ) : d.actOnFiltration2 (c.inducedRankedMorphism.actOnFiltration2 (x.truncateRange n)) = d.actOnFiltration2 (x.truncateRange n) := by
    have hs := truncate_has_steps_from (n : ℝ≥0) x
    refine reduction_retract_eq_of_inner_eq c d hd (bounded_support_truncate_range x n) ?_ ((hs.inducedRankedMorphism d).pairwise_split hd hk)
    rw [cone_pairing_comm, hs.cone_pairing_associated_graded_eq d (by rwa [cone_pairing_comm, cone_pairing_comm c.z]), cone_pairing_comm]
  have l₁ := (((lipschitz_rank_morphism_filtration_map d).continuous.comp (lipschitz_rank_morphism_filtration_map c.inducedRankedMorphism).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((lipschitz_rank_morphism_filtration_map d).continuous.tendsto x).comp lim)

open PolynomialFiltrations in
/-- A group element fixing both cell filtrations commutes with the cell retraction on subspaces. -/
theorem cell_retract_comm_group_action {G : Type} [Group G] (a : SubspaceSystemAction G M) (g : G) (h : a.actOnFiltration2 g c.z = c.z)
    (h' : a.actOnFiltration2 g c.z' = c.z') ι [Fintype ι] (S : M.Sub ι) :
    c.inducedRankedMorphism.gradedTarget ι ((a.hom g).app ι S) = (a.hom g).app ι (c.inducedRankedMorphism.gradedTarget ι S) := by
  have groupActionCoordinate (A : M.Sub Unit) : (a.hom g).app ι (coordinateProduct fun _ : ι ↦ A) =
      coordinateProduct fun _ ↦ (a.hom g).app Unit A := by
    rw [coordinateProduct, coordinateProduct, ← SubspaceSystem.SubspaceSystemAction.subspace_action_order_iso_apply, OrderIso.map_iInf]
    exact iInf_congr fun j ↦ (a.hom g).app_pullback_eq _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (ValuedFiltration.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (ValuedFiltration.step · m) h'
  show c.localAssociatedGradedSubspace ι _ = a.toSubspaceSystemAction.subspaceActionOrderIso g ι (c.localAssociatedGradedSubspace ι S)
  simp only [IntegralOppositePair.localAssociatedGradedSubspace, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    SubspaceSystem.SubspaceSystemAction.subspace_action_order_iso_apply, groupActionCoordinate, hz, hz']

/-- A bounded integral cell approximates an opposite pair by rounding one scaled filtration while preserving compatibility with the pair. -/
structure IsOppositeGridApproximation (b b' : M.F) (k : ℕ) (c : PolynomialFiltrations.IntegralOppositePair M) : Prop where
  z : c.z = PolynomialFiltrations.truncateToIntegralFiltration (k * k) ((k : ℝ≥0) • b)
  pairwise_split : ∀ x, ValuedFiltration.IsSplitAlongFiltration b b' x → ValuedFiltration.IsSplitAlongFiltration c.z c.z' x

/-- An opposite pair admits an integral grid approximation at each nonzero natural scale. -/
theorem exists_opposite_grid_approximation {b b' : M.F} (h : ValuedFiltration.IsOppositeFiltration b b') {k} (hk : k ≠ 0) :
    ∃ c, IsOppositeGridApproximation b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := PolynomialFiltrations.exists_common_cell_realization h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, ValuedFiltration.translate_levels_zero], fun x hx a ↦ hk' _ (hx a)⟩

open PolynomialFiltrations in
private theorem round_step_map_of_extremes {x} {y} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) R a :
    (truncateToIntegralFiltration R y).step a = f ((truncateToIntegralFiltration R x).step a) := by
  simp only [truncateToIntegralFiltration, ValuedFiltration.step_discretize_levels, ValuedFiltration.step_truncate_range, h]
  split_ifs <;> simp [ht, hb]

theorem reduction_comm_bounded_round (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) R x :
    d.actOnFiltration2 (PolynomialFiltrations.truncateToIntegralFiltration R x) = PolynomialFiltrations.truncateToIntegralFiltration R (d.actOnFiltration2 x) :=
  ValuedFiltration.ext (funext fun a ↦ (round_step_map_of_extremes _ (d.image_top_eq_top Unit) d.morphism_image_bot (fun _ ↦ rfl) R a).symm)

namespace IsOppositeGridApproximation
variable {c} {b b' : M.F} {k : ℕ} (hc : IsOppositeGridApproximation b b' k c) (h : ValuedFiltration.IsOppositeFiltration b b') (hk : k ≠ 0)
include hc hk

open ValuedFiltration in
theorem stepSubspaceImage : HasStepsFrom c.z b := fun a ↦ by
  rw [hc.z]
  simp only [PolynomialFiltrations.truncateToIntegralFiltration, step_discretize_levels, step_truncate_range]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, smul_filtration_step (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem dist_le_of_near_minimizers : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.totalValuation / k + dist b (b.truncateRange k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have tendsto_of_approximation : dist ((k : ℝ≥0)⁻¹ • c.z) (b.truncateRange k) ≤ √M.totalValuation / k := by
    rw [← inv_smul_smul₀ hk' (b.truncateRange k), dist_scale_cone_points, hc.z, PolynomialFiltrations.truncateToIntegralFiltration, Nat.cast_mul,
      truncate_smul_eq_smul_truncate hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.truncateRange k) b, dist_comm b (b.truncateRange k)]

omit hk in
include h in
/-- Records compatibility of the paired objects with the designated filtration constraints. -/
theorem pairCompatibility : ValuedFiltration.IsSplitAlongFiltration b b' c.z ∧ ValuedFiltration.IsSplitAlongFiltration b b' c.z' :=
  mutual_filtration_parallelism h c.opposite_pairs (hc.pairwise_split b h.is_split_along_opposite_left) (hc.pairwise_split b' h.is_split_along_opposite_right)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_eq_of_opposite_compatible_pairs h (c.opposite_pairs.smul _) (h.is_split_along_smul (hc.pairCompatibility h).2 _)
    (c.opposite_pairs.is_split_along_scale_pair (hc.pairwise_split b h.is_split_along_opposite_left) _)

theorem inducedRankedMorphism (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 b) (d.actOnFiltration2 b')) :
    ∃ e, IsOppositeGridApproximation (d.actOnFiltration2 b) (d.actOnFiltration2 b') k e ∧ e.z = d.actOnFiltration2 c.z ∧ e.z' = d.actOnFiltration2 c.z' := by
  have hRoundedCompatible := map_parallel_and_pairing_eq d hd (hc.pairCompatibility (is_opposite_of_map_is_opposite d hd)).2
  obtain ⟨e, he⟩ := exists_opposite_grid_approximation hd hk
  have hForwardImageEq : e.z = d.actOnFiltration2 c.z := by rw [he.z, hc.z, reduction_comm_bounded_round, rank_morphism_map_smul]
  refine ⟨e, he, hForwardImageEq, (opposite_eq_of_compatible_opposite e.opposite_pairs ?_ (he.pairwise_split _ hRoundedCompatible.1)).symm⟩
  rw [hForwardImageEq]
  exact opposite_ultraproduct_morphism_eventually d c.opposite_pairs (by rw [cone_pairing_comm, (hc.stepSubspaceImage hk).cone_pairing_associated_graded_eq d hRoundedCompatible.2.1.le, cone_pairing_comm])

theorem reduction_retract_eq_of_inner_le (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 b) (d.actOnFiltration2 b')) {x : M.F}
    (hip : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 b) ≤ conePairing x b) (hx : ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 b) (d.actOnFiltration2 b') (d.actOnFiltration2 x)) :
    d.actOnFiltration2 (c.inducedRankedMorphism.actOnFiltration2 x) = d.actOnFiltration2 x := by
  obtain ⟨e, he, hForwardImageEq, hOppositeImageEq⟩ := hc.inducedRankedMorphism hk d hd
  have ho := e.opposite_pairs
  have hk' := he.pairwise_split _ hx
  rw [hForwardImageEq, hOppositeImageEq] at ho hk'
  exact OppositeFiltrationReduction.reduction_retract_eq_of_inner_le c d ho ((hc.stepSubspaceImage hk).cone_pairing_associated_graded_eq d hip).le hk'

open SubspaceSystemAction in
omit hk in
include h in
theorem center_fixed_of_eventually_fixed {G : Type} [Group G] (a : SubspaceSystemAction G M) (g : G) (hb : a.actOnFiltration2 g b = b)
    (hb' : a.actOnFiltration2 g b' = b') : a.actOnFiltration2 g c.z = c.z ∧ a.actOnFiltration2 g c.z' = c.z' := by
  have hScaledFiltrationFixed : a.actOnFiltration2 g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [actOnFiltration2, map_filtration_smul, ← actOnFiltration2, hb]
  have hz : a.actOnFiltration2 g c.z = c.z := by
    rw [hc.z]
    exact ValuedFiltration.ext (funext fun s ↦ (round_step_map_of_extremes _ (SubspaceSystem.Hom.subspace_hom_app_top _) (SubspaceSystem.Hom.subspace_hom_app_bot _)
      (fun t ↦ (congrArg (ValuedFiltration.step · t) hScaledFiltrationFixed).symm) _ s).symm)
  have hw := (isometric_hom_preserves_convolution (a.hom g) (a.subspaceRank g Unit)).2 (hc.pairCompatibility h).2
  rw [← actOnFiltration2, ← actOnFiltration2, ← actOnFiltration2, hb, hb'] at hw
  refine ⟨hz, opposite_eq_of_compatible_opposite c.opposite_pairs ?_ (hc.pairwise_split _ hw)⟩
  rw [← hz]
  exact (opposite_map_filtration (a.hom g) (a.subspaceRank g Unit)).2 c.opposite_pairs

end IsOppositeGridApproximation

end Shukta.DigitFiltrations.OppositeFiltrationReduction
namespace Shukta.DigitFiltrations.OppositeFiltrationReduction
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {G : Type} [Group G]

/-- Testing a bounded family against a convergent sequence differs from testing against its limit by a term tending to zero. -/
private theorem tendsto_inner_sub_of_bounded_norm {M : RankedSubspaceSystem.{0} K} {y u : ℕ → M.F} {v} {B : ℝ}
    (hy : ∀ n, radialNorm (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n ↦ conePairing (y n) (u n) - conePairing (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n ↦ ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := cone_pairing_four_point_bound (y n) 0 (u n) v
  have h₂ := cone_pairing_four_point_bound (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [cone_pairing_zero_left, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section IsBoundedGridFiltration
variable {M : RankedSubspaceSystem.{0} K} {b b' : M.F} {c : ℕ → PolynomialFiltrations.IntegralOppositePair M}
  (hc : ∀ n, IsOppositeGridApproximation b b' (n + 1) (c n))
include hc
theorem tendsto_rescaled_grid_dist_zero :
    Tendsto (fun n : ℕ ↦ dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have insertGroupTagCoordinate := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.totalValuation)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((ValuedFiltration.tendsto_truncate_range_atTop b).comp insertGroupTagCoordinate))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hc n).dist_le_of_near_minimizers n.succ_ne_zero) lim
/-- The pairings of the grid retractions against the two opposite filtrations converge to opposite values. -/
theorem tendsto_grid_retract_pairings (h : ValuedFiltration.IsOppositeFiltration b b') (x : M.F) :
    Tendsto (fun n ↦ conePairing ((c n).inducedRankedMorphism.actOnFiltration2 x) b) atTop (𝓝 (conePairing x b)) ∧
      Tendsto (fun n ↦ conePairing ((c n).inducedRankedMorphism.actOnFiltration2 x) b') atTop (𝓝 (-conePairing x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (tendsto_rescaled_grid_dist_zero hc)
  have hw' :=
    tendsto_iff_dist_tendsto_zero.2 ((tendsto_rescaled_grid_dist_zero hc).congr fun n ↦ ((hc n).dist_le' h).symm)
  have pointwise_bound n : radialNorm ((c n).inducedRankedMorphism.actOnFiltration2 x) ≤ radialNorm x := ((c n).inducedRankedMorphism.morphism_filtration_norm x).le
  have sum n := ((c n).opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (cell_retract_filtration_compatible (c n) x)
  have tendsto_of_approximation := (tendsto_inner_sub_of_bounded_norm (y := fun _ ↦ x) (fun _ ↦ le_rfl) hw).add_const (conePairing x b)
  simp only [sub_add_cancel, zero_add] at tendsto_of_approximation
  have l₁ := tendsto_of_approximation.sub (tendsto_inner_sub_of_bounded_norm pointwise_bound hw)
  have l₂ := tendsto_of_approximation.neg.sub (tendsto_inner_sub_of_bounded_norm pointwise_bound hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n ↦ ?_, l₂.congr fun n ↦ ?_⟩ <;>
    simp only [cone_pairing_smul_right, eq_neg_of_add_eq_zero_right (sum n), (c n).cone_pairing_associated_graded_eq] <;> ring
/-- The distance under a compatible reduction is bounded by the distance under retraction to each grid approximation. -/
theorem reduction_dist_le_grid_retract_dist (h : ValuedFiltration.IsOppositeFiltration b b') {N : RankedSubspaceSystem.{0} K} {g : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V' : N.F}
    (hg : RankedSubspaceSystem.IsAsymptoticFiltrationModel g b V') (n : ℕ) x y :
    dist (g.actOnFiltration2 x) (g.actOnFiltration2 y) ≤ dist ((c n).inducedRankedMorphism.actOnFiltration2 x) ((c n).inducedRankedMorphism.actOnFiltration2 y) := by
  have opposite_pairs := opposite_ultraproduct_morphism_eventually g h (by rw [cone_pairing_comm, hg.cone_pairing_eq_joint_moment, cone_pairing_comm])
  have eq_of_matching_invariants z : g.actOnFiltration2 ((c n).inducedRankedMorphism.actOnFiltration2 z) = g.actOnFiltration2 z := (hc n).reduction_retract_eq_of_inner_le n.succ_ne_zero g opposite_pairs
    (hg.cone_pairing_eq_joint_moment z).le (opposite_eq_of_compatible_opposite hg.opposite_pairs opposite_pairs (hg.pairwise_split b') ▸ hg.pairwise_split z)
  simpa [eq_of_matching_invariants] using g.lipschitz_filtration_morphism.dist_le_mul ((c n).inducedRankedMorphism.actOnFiltration2 x) ((c n).inducedRankedMorphism.actOnFiltration2 y)

end IsBoundedGridFiltration

open RankedSubspaceSystem in
/-- A reduction inherits the opposite extension property from a comparison reduction when the stated distance, pairing, and compatibility conditions hold. -/
theorem opposite_extension_of_dist_dominates {M N P : RankedSubspaceSystem.{0} K} {g : RankPreservingSubspaceMorphism M N} {D}
    {V : M.F} {V' : N.F} {W : P.F} (hg : IsAsymptoticFiltrationModel g V V') (opposite_pairs : ValuedFiltration.IsOppositeFiltration (D.actOnFiltration2 V) W)
    (pairwise_split : ∀ x, ValuedFiltration.IsSplitAlongFiltration (D.actOnFiltration2 V) W (D.actOnFiltration2 x)) (cone_pairing_eq_joint_moment : ∀ x, conePairing (D.actOnFiltration2 x) (D.actOnFiltration2 V) = conePairing x V)
    (le : ∀ x y, dist (g.actOnFiltration2 x) (g.actOnFiltration2 y) ≤ dist (D.actOnFiltration2 x) (D.actOnFiltration2 y)) :
    IsAsymptoticFiltrationModel D V W := by
  have shift (t : ℝ≥0) z : D.actOnFiltration2 (z ⊞₂ t • V) = D.actOnFiltration2 z ⊞₂ t • D.actOnFiltration2 V := by
    rw [D.filtration_action_convolution, D.filtration_morphism_smul]
    rw [D.filtration_morphism_smul, cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_eq_joint_moment]
  have ge x y : dist (D.actOnFiltration2 x) (D.actOnFiltration2 y) ≤ dist (g.actOnFiltration2 x) (g.actOnFiltration2 y) := by
    refine hg.model_dist_eq_iInf_convolution_dist x y ▸ le_ciInf fun t ↦ ?_
    rw [← (opposite_pairs.smul t).dist_box_le_sum_dist (opposite_pairs.is_split_along_scale_pair (pairwise_split x) t) (opposite_pairs.is_split_along_scale_pair (pairwise_split y) t),
      ← shift, ← shift]
    simpa using D.lipschitz_filtration_morphism.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨opposite_pairs, pairwise_split, cone_pairing_eq_joint_moment, fun x y ↦ le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
open ValuedFiltration in
/-- An equivariant system admits an extension realizing the stated opposite pair relation and a compatible retraction commuting with reduction under the given conditions. -/
theorem exists_extension_with_opposite_retract (S : EquivariantRankArrow K G) (b b' : S.src.M.F) (h : IsOppositeFiltration (S.d.actOnFiltration2 b) (S.d.actOnFiltration2 b'))
    (hb : ∀ g, S.src.a.actOnFiltration2 g b = b) (hb' : ∀ g, S.src.a.actOnFiltration2 g b' = b') :
    ∃ (T : EquivariantRankArrow K G) (E : Ext S T) (c : EquivariantRankMorphism S.src.a T.src.a),
      RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism b (E.i.actOnFiltration2 b') ∧ (∀ x, IsSplitAlongFiltration b b' x → c.actOnFiltration2 x = E.i.actOnFiltration2 x) ∧
      ∀ x, conePairing (S.d.actOnFiltration2 x) (S.d.actOnFiltration2 b) ≤ conePairing x b → IsSplitAlongFiltration (S.d.actOnFiltration2 b) (S.d.actOnFiltration2 b') (S.d.actOnFiltration2 x) →
        T.d.actOnFiltration2 (c.actOnFiltration2 x) = E.i'.actOnFiltration2 (S.d.actOnFiltration2 x) := by
  have hInducedComparison := is_opposite_of_map_is_opposite S.d.toRankPreservingSubspaceMorphism h
  choose c hc using fun n : ℕ ↦ exists_opposite_grid_approximation hInducedComparison n.succ_ne_zero
  have hEventuallyAboveIndex := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.totalValuation = 1 := fun _ ↦ S.src.one
  obtain ⟨D, hgr, hFiltrationUltralimitSpec⟩ := E.U.exists_ultraproduct_morphism one Set.univ univ_mem fun n _ ↦ (c n).inducedRankedMorphism
  have lim x := hFiltrationUltralimitSpec x _ fun _ _ ↦ rfl
  have pairCompatibility x (hx : IsSplitAlongFiltration b b' x) : D.actOnFiltration2 x = E.i.actOnFiltration2 x := by
    rw [(lim x).2, E.source_embedding_eq_ultralimit]
    exact congrArg _ (funext fun n ↦ cell_retract_eq_of_compatible (c n) ((hc n).pairwise_split x hx))
  have hDistinguishedImageEq := pairCompatibility b hInducedComparison.is_split_along_opposite_left
  have hOppositePairingLimits x : conePairing (D.actOnFiltration2 x) (E.i.actOnFiltration2 b) = conePairing x b ∧ conePairing (D.actOnFiltration2 x) (E.i.actOnFiltration2 b') = -conePairing x b := by
    have l := tendsto_grid_retract_pairings hc hInducedComparison x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left hEventuallyAboveIndex),
      tendsto_nhds_unique ?_ (l.2.mono_left hEventuallyAboveIndex)⟩ <;>
      rw [(lim x).2, E.source_embedding_eq_ultralimit] <;> exact E.U.ultralimit_extensionality one (lim x).1 (CAT0SegmentEquality.const _)
  obtain ⟨N, g, V', hg⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model S.src.M b
  have opposite_pairs : IsOppositeFiltration (D.actOnFiltration2 b) (E.i.actOnFiltration2 b') := hDistinguishedImageEq ▸ (opposite_map_filtration _ _).2 hInducedComparison
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A ↦ ?_⟩,
    opposite_extension_of_dist_dominates hg opposite_pairs (fun x ↦ (opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 ?_) (fun x ↦ hDistinguishedImageEq ▸ (hOppositePairingLimits x).1)
      (fun x y ↦ ?_), pairCompatibility, fun x hip hk ↦ ?_⟩
  · rw [hgr ι _ _ fun _ _ ↦ rfl, hgr ι A _ fun _ _ ↦ rfl, E.act]
    refine congrArg _ (funext fun n ↦ ?_)
    have fix := (hc n).center_fixed_of_eventually_fixed hInducedComparison _ g (hb g) (hb' g)
    exact cell_retract_comm_group_action _ _ g fix.1 fix.2 ι A
  · rw [hDistinguishedImageEq, (hOppositePairingLimits x).1, (hOppositePairingLimits x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.ultralimit_map_compatibility one (lim x).1 (lim y).1)
      (.of_forall fun n ↦ reduction_dist_le_grid_retract_dist hc hInducedComparison hg n x y)
  · show T.d.actOnFiltration2 (D.actOnFiltration2 x) = _
    rw [(lim x).2, E.reduction_comm_ultralimit (lim x).1, E.target_embedding_eq_ultralimit]
    exact congrArg _ (funext fun n ↦ (hc n).reduction_retract_eq_of_inner_le n.succ_ne_zero S.d.toRankPreservingSubspaceMorphism h hip hk)
/-- An invariant filtration admits an equivariant reduction to an extension with an invariant opposite filtration. -/
theorem exists_equivariant_opposite_extension (O : EquivariantRankedObject K G) V (hV : ∀ g, O.a.actOnFiltration2 g V = V) :
    ∃ (O' : EquivariantRankedObject K G) (c : EquivariantRankMorphism O.a O'.a) (V' : O'.M.F),
      RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism V V' ∧ ∀ g, O'.a.actOnFiltration2 g V' = V' := by
  obtain ⟨N, d, V', a', gradedTarget, commutes_with_action, fix, -⟩ := RankedSubspaceSystem.exists_equivariant_asymptotic_model O.M V ⟨O.a.toSubspaceSystemAction, O.a.subspaceRank⟩ hV
  exact ⟨⟨N, ⟨a'.toSubspaceSystemAction, a'.subspaceRank⟩, (ambient_rank_eq_of_rank_morphism d).trans O.one⟩, ⟨d, commutes_with_action⟩, V', gradedTarget, fix⟩

end Shukta.DigitFiltrations.OppositeFiltrationReduction
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → finitaryDigitAutomorphisms p := (scalar_extension_compatibility ι).choose
/-- An ordinary and a reindexed extension realize the eventual source and target pairings of an approximating sequence of group elements. -/
structure ApproximateReindexingExtension (ι : ℕ ↪ ℕ) (S T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) where
  E : Ext S T
  E' : Ext S (T.transportData (reindexFinitaryAutomorphism p ι))
  source_eventual_pairing_eq : ∀ x y t, (∀ᶠ n in atTop, conePairing (S.src.a.actOnFiltration2 (approx p ι n) x) y = t) →
    conePairing (E'.i.actOnFiltration2 x) (E.i.actOnFiltration2 y) = t
  target_eventual_pairing_eq : ∀ x y t, (∀ᶠ n in atTop, conePairing (S.tgt.a.actOnFiltration2 (approx p ι n) x) y = t) →
    conePairing (E'.i'.actOnFiltration2 x) (E.i'.actOnFiltration2 y) = t
private theorem ultralimit_inner_eq_of_eventually_const {M Ω : RankedSubspaceSystem.{0} K} (U : RankedSystemUltralimit (hyperfilter ℕ) (fun _ ↦ M) Ω) (one : M.totalValuation = 1)
    {x : ℕ → M.F} (hx : CAT0SegmentEquality (hyperfilter ℕ) (N := fun _ ↦ M) x) y {t : ℝ}
    (h : ∀ᶠ n in atTop, conePairing (x n) y = t) : conePairing (U.lim x) (U.lim fun _ ↦ y) = t :=
  tendsto_nhds_unique (U.ultralimit_extensionality (fun _ ↦ one) hx (CAT0SegmentEquality.const y))
    (tendsto_const_nhds.congr' (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ e ↦ e.symm))
/-- An index embedding and an equivariant system admit an extension realizing the associated eventual pairings. -/
theorem exists_reindexing_extension (ι : ℕ ↪ ℕ) (S : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) : ∃ T, Nonempty (ApproximateReindexingExtension ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) S
  have hc (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      approx p ι n * g * (approx p ι n)⁻¹ = reindexFinitaryAutomorphism p ι g := Nat.hyperfilter_le_atTop
        ((scalar_extension_compatibility ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := EquivariantUltralimits.exists_transported_maximizer ⟨E.U, E.act⟩ (approx p ι) (reindexFinitaryAutomorphism p ι) hc
  obtain ⟨j', hj'⟩ := EquivariantUltralimits.exists_transported_maximizer ⟨E.U', E.act'⟩ (approx p ι) (reindexFinitaryAutomorphism p ι) hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x ↦ ?_⟩, fun x y t h ↦ ?_, fun x y t h ↦ ?_⟩⟩
  · change T.d.actOnFiltration2 (j.actOnFiltration2 x) = j'.actOnFiltration2 (S.d.actOnFiltration2 x)
    rw [(hj x).2, E.reduction_comm_ultralimit (hj x).1, (hj' _).2]
    simp only [EquivariantRankMorphism.filtration_map_commutes_with_action]
  · show conePairing (j.actOnFiltration2 x) _ = t
    rw [(hj x).2, E.source_embedding_eq_ultralimit]; exact ultralimit_inner_eq_of_eventually_const E.U S.src.one (hj x).1 y h
  · show conePairing (j'.actOnFiltration2 x) _ = t
    rw [(hj' x).2, E.target_embedding_eq_ultralimit]; exact ultralimit_inner_eq_of_eventually_const E.U' S.tgt.one (hj' x).1 y h
section ReindexedEmbeddingCompatibility
variable {ι : ℕ ↪ ℕ} {O P : EquivariantRankedObject K (finitaryDigitAutomorphisms p)} (i : EquivariantRankEmbedding O.a P.a)
  (j : EquivariantRankEmbedding O.a (P.a.comp (reindexFinitaryAutomorphism p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, conePairing (O.a.actOnFiltration2 (approx p ι n) x) y = t) → conePairing (j.actOnFiltration2 x) (i.actOnFiltration2 y) = t)
include h
private theorem reindexed_image_eq_of_eventually_act {x y} (e : ∀ᶠ n in atTop, O.a.actOnFiltration2 (approx p ι n) x = y) :
    j.actOnFiltration2 x = i.actOnFiltration2 y := by
  obtain ⟨n, hn⟩ := e.exists
  have hxy := h x y _ (e.mono fun m hm ↦ by rw [hm])
  have hx : conePairing (j.actOnFiltration2 x) (j.actOnFiltration2 x) = conePairing y y :=
    (isometric_hom_map_innerProd_eq _ _ x x).trans (hn ▸ (isometric_hom_map_innerProd_eq _ _ x x).symm)
  have hy : conePairing (i.actOnFiltration2 y) (i.actOnFiltration2 y) = conePairing y y := isometric_hom_map_innerProd_eq _ _ y y
  simp only [conePairing, dist_self] at hx hy hxy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
private theorem embedded_family_equivalent_reindex (X : ProjectiveDigitRealization O.a) : (X.mapAlongEmbedding j).Eqv ((X.mapAlongEmbedding i).transportData ι) := by
  refine ⟨reindexed_image_eq_of_eventually_act i j h ?_, reindexed_image_eq_of_eventually_act i j h ?_⟩ <;> unfold approx
  · filter_upwards [(scalar_extension_compatibility ι).choose_spec.1 (e p 0)] with n hn
    rw [X.vector_equivariant _ _ (digit_basis_vector_ne_zero 0), hn]
  · filter_upwards [(scalar_extension_compatibility ι).choose_spec.2.1 _ (coordinate_covector_is_finite (p := p) 0)] with n hn
    rw [X.covector_equivariant _ _ (coordinate_covector_is_finite 0)]
    exact congrArg X.H hn
end ReindexedEmbeddingCompatibility
private theorem inner_act_left_eq_inner_act_inv_right {M : RankedSubspaceSystem.{0} K} (a : SubspaceSystemAction G M) g x y :
    conePairing (a.actOnFiltration2 g x) y = conePairing x (a.actOnFiltration2 g⁻¹ y) := by
  conv_lhs => rw [← a.filtration_action_one2 y, ← mul_inv_cancel g, a.filtration_action_mul2]
  exact isometric_hom_map_innerProd_eq _ _ x _
namespace ApproximateReindexingExtension
variable {ι : ℕ ↪ ℕ} {S T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (σ : ApproximateReindexingExtension ι S T)
theorem eqv_box_of_is_box (X : ProjectiveDigitRealization S.src.a) : (X.mapAlongEmbedding σ.E'.i).Eqv ((X.mapAlongEmbedding σ.E.i).transportData ι) :=
  embedded_family_equivalent_reindex σ.E.i σ.E'.i σ.source_eventual_pairing_eq X
theorem target_reindexed_family_equivalent (X : ProjectiveDigitRealization S.tgt.a) : (X.mapAlongEmbedding σ.E'.i').Eqv ((X.mapAlongEmbedding σ.E.i').transportData ι) :=
  embedded_family_equivalent_reindex σ.E.i' σ.E'.i' σ.target_eventual_pairing_eq X
open ValuedFiltration in
theorem preserves_compatible_subspaces (X : ProjectiveDigitRealization S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, coordinateCovector p n v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → IsSplitElement (X.F v) (X.H ψ) A) (v ψ)
    (statusFlagWeight : coordinateCovector p (ι n) v = 0) (hψ : IsFiniteNonzeroCovector p ψ) (h' : ψ v ≠ 0) :
    IsSplitElement ((X.mapAlongEmbedding σ.E.i).F v) ((X.mapAlongEmbedding σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have zero : ∀ᶠ m in atTop, conePairing (S.src.a.actOnFiltration2 (approx p ι m) (unitStep A)) (X.F v) = 0 ∧
      conePairing (S.src.a.actOnFiltration2 (approx p ι m) (unitStep A)) (X.H ψ) = 0 := by
    unfold approx
    filter_upwards [(scalar_extension_compatibility ι).choose_spec.2.1 _ (coordinate_covector_is_finite (p := p) n)] with m hm
    generalize (scalar_extension_compatibility (p := p) ι).choose m = g at hm ⊢
    have hComponentIdentity : v ≠ 0 := fun e ↦ h' (by rw [e, map_zero])
    have hw : coordinateCovector p n ((g⁻¹ : finitaryDigitAutomorphisms p).1 v) = 0 := by
      change contragredientAction g (coordinateCovector p n) v = 0
      rw [hm, embed_coordinate_covector, statusFlagWeight]
    have hw' : contragredientAction g⁻¹ ψ ((g⁻¹ : finitaryDigitAutomorphisms p).1 v) ≠ 0 := by
      change ψ ((g⁻¹ : finitaryDigitAutomorphisms p).1.symm ((g⁻¹ : finitaryDigitAutomorphisms p).1 v)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [inner_act_left_eq_inner_act_inv_right, inner_act_left_eq_inner_act_inv_right, X.vector_equivariant _ _ hComponentIdentity, X.covector_equivariant _ _ hψ]
    exact X.const_pairings_zero_of_stabilized_pairs (.inr (coordinate_covector_is_finite n)) h hw (hψ.contragredientAction _) hw'
  have hA : unitStep (σ.E'.i.hom.app Unit A) = σ.E'.i.actOnFiltration2 (unitStep A) := (rank_hom_map_const_filtration _ _ A).symm
  change conePairing _ (σ.E.i.actOnFiltration2 _) + conePairing _ (σ.E.i.actOnFiltration2 _) = 0
  rw [hA, σ.source_eventual_pairing_eq _ _ _ (zero.mono fun _ e ↦ e.1),
    σ.source_eventual_pairing_eq _ _ _ (zero.mono fun _ e ↦ e.2), add_zero]
end ApproximateReindexingExtension
/-- Moves the action twist from the source to the target while retaining the underlying embedding or extension. -/
def EquivariantRankEmbedding.transferActionTwist {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
    (i : EquivariantRankEmbedding (a.comp (matrixDefectLogSum p)) b) : EquivariantRankEmbedding a (b.comp (matrixDefectLogSum p)) where
  hom := i.hom
  subspaceRank := i.subspaceRank
  commutes_with_action g ι _ S := by
    have h := i.commutes_with_action (matrixDefectLogSum p g) ι S
    simp only [SubspaceSystemAction.comp, contragredient_transpose_involutive] at h
    exact h
def Ext.transferActionTwist {S T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext (S.transportData (matrixDefectLogSum p)) T) : Ext S (T.transportData (matrixDefectLogSum p)) :=
  ⟨E.i.transferActionTwist, E.i'.transferActionTwist, E.comm⟩
theorem exists_equivariant_opposite_extension (O : EquivariantRankedObject K G) V (hV : ∀ g, O.a.actOnFiltration2 g V = V) :
    ∃ (O' : EquivariantRankedObject K G) (c : EquivariantRankMorphism O.a O'.a) (V' : O'.M.F),
      RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism V V' ∧ ∀ g, O'.a.actOnFiltration2 g V' = V' :=
  OppositeFiltrationReduction.exists_equivariant_opposite_extension O V hV
open ValuedFiltration in
theorem reduction_preserves_compatible_opposites {M N : RankedSubspaceSystem.{0} K} {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V V'} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c V V')
    {x x' : M.F} (ho : IsOppositeFiltration x x') (hk : IsSplitAlongFiltration x x' V) : IsOppositeFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') ∧
      IsSplitAlongFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') (c.actOnFiltration2 V) ∧ IsSplitAlongFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') V' :=
  OppositeFiltrationReduction.reduction_preserves_compatible_opposites h ho hk
open ValuedFiltration in
theorem exists_extension_with_opposite_retract S b b' (h : IsOppositeFiltration (S.d.actOnFiltration2 b) (S.d.actOnFiltration2 b'))
    (hb : ∀ g, S.src.a.actOnFiltration2 g b = b) (hb' : ∀ g, S.src.a.actOnFiltration2 g b' = b') :
    ∃ (T : EquivariantRankArrow K G) (E : Ext S T) (c : EquivariantRankMorphism S.src.a T.src.a),
      RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism b (E.i.actOnFiltration2 b') ∧ (∀ x, IsSplitAlongFiltration b b' x → c.actOnFiltration2 x = E.i.actOnFiltration2 x) ∧
      ∀ x, conePairing (S.d.actOnFiltration2 x) (S.d.actOnFiltration2 b) ≤ conePairing x b → IsSplitAlongFiltration (S.d.actOnFiltration2 b) (S.d.actOnFiltration2 b') (S.d.actOnFiltration2 x) →
        T.d.actOnFiltration2 (c.actOnFiltration2 x) = E.i'.actOnFiltration2 (S.d.actOnFiltration2 x) :=
  OppositeFiltrationReduction.exists_extension_with_opposite_retract S b b' h hb hb'
theorem degree_comparison_of_maximality (O : ℕ → EquivariantRankedObject K G) (d : ∀ n, EquivariantRankMorphism (O n).a (O (n + 1)).a) :
    ∃ (Ω : EquivariantRankedObject K G) (l : ∀ n, EquivariantRankMorphism (O n).a Ω.a),
      (∀ n x, (l (n + 1)).actOnFiltration2 ((d n).actOnFiltration2 x) = (l n).actOnFiltration2 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).actOnFiltration2 (x m) ∧ y (m + 1) = (d m).actOnFiltration2 (y m) ∧ conePairing (x m) (y m) = t) →
        conePairing ((l n).actOnFiltration2 (x n)) ((l n).actOnFiltration2 (y n)) = t :=
  EquivariantUltralimits.degree_comparison_of_maximality O d
theorem exists_compatible_extension_limit (S : ℕ → EquivariantRankArrow K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : EquivariantRankArrow K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  EquivariantUltralimits.exists_compatible_extension_limit S E

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations

/-- The squared norm after convolving with scaled opposite directions equals the quadratic expression in the difference of their coefficients. -/
theorem norm_sq_box_opposite_smul {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) (a b : ℝ≥0) : radialNorm (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      radialNorm x ^ 2 + 2 * (a - b) * conePairing x n + (a - b) ^ 2 * radialNorm n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := opposite_box_norm_pairing_dist h
  have hn' : FlatLocus n n' n' := (mem_flat_locus_of_box_eq_zero (by rw [cone_box_comm]; exact h)).symm
  have e := FlatLocus.pairing_sum_le_pairing_box (smul_box_eq_zero_of_box_eq_zero h a) (hx.flat_locus_smul_directions a) (hn'.flat_locus_smul_directions a)
  have hxn : conePairing x n' = -conePairing x n := by unfold FlatLocus at hx; linarith
  rw [cone_pairing_smul_right, cone_pairing_comm n' n, h2, cone_pairing_comm n' x, hxn] at e
  rw [radial_norm_sq_box, radial_norm_sq_box, radial_norm_smul, radial_norm_smul, cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_comm _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → DigitFiltration M} {n n' : DigitFiltration M}

omit [Infinite K] in
theorem is_split_along_iff_flat_locus (h : ValuedFiltration.IsOppositeFiltration n n') {x : DigitFiltration M} : ValuedFiltration.IsSplitAlongFiltration n n' x ↔ FlatLocus n n' x :=
  h.is_split_along_iff_flat_locus

/-- Pairing a section with a common compatible opposite direction equals the sum of the corresponding test pairings. -/
theorem inner_section_eq_sum_of_compatible (h : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ N, ValuedFiltration.IsSplitAlongFiltration n n' (z v)) (s) :
    conePairing (projectiveConv p N z s) n = ∑ v ∈ N, conePairing (z v) n := by
  have hp := h.is_split_along_iff_flat_locus.1 (compatible_projective_conv p N z s h hk)
  have h3 : ∑ v ∈ N, conePairing (z v) n + ∑ v ∈ N, conePairing (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v statusFlagWeight ↦ h.is_split_along_iff_flat_locus.1 (hk v statusFlagWeight)
  unfold FlatLocus at hp; linarith [sum_pairing_le_projective_conv p N z s n, sum_pairing_le_projective_conv p N z s n']

/-- Convolving the tests with multiples of a common opposite pair changes the squared section norm by a quadratic in the difference of the weight sums. -/
theorem section_norm_sq_box_opposite_smul (h : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ N, ValuedFiltration.IsSplitAlongFiltration n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    radialNorm (projectiveConv p N (fun v ↦ z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = radialNorm (projectiveConv p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, conePairing (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * radialNorm n ^ 2 := by
  have hk' := fun v statusFlagWeight ↦
    (h.is_split_along_box (hk v statusFlagWeight) (h.is_split_along_smul h.is_split_along_opposite_left (a v))).symm
  rw [projective_conv_box_smul_common p N _ s h.symm hk' b, projective_conv_box_smul_common p N z s h hk a,
    norm_sq_box_opposite_smul h (h.is_split_along_iff_flat_locus.1 (compatible_projective_conv p N z s h hk)), inner_section_eq_sum_of_compatible h hk]

section ShiftedSectionNorms
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sum_indicator_one_of_mem (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
open Finset in
omit [Field K] [Infinite K] in
private theorem sum_const_except_eq_card_sub_one_mul (ha : a ∈ N) c :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← add_sum_erase N _ ha, sum_congr rfl fun v statusFlagWeight ↦
    show (if v = a then 0 else c) = c by simp [ne_of_mem_erase statusFlagWeight]]
  simp [card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (card_pos.2 ⟨a, ha⟩))]

open ValuedFiltration Finset in
/-- If one selected test equals a compatible opposite direction, the section norm is bounded by the sum of the shifted norms at the remaining points. -/
theorem section_norm_le_sum_erase_shifted (h : IsOppositeFiltration n n') (hk : ∀ v ∈ N, IsSplitAlongFiltration n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    radialNorm (projectiveConv p N z s) ≤ ∑ v ∈ N.erase a, radialNorm (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, IsSplitAlongFiltration n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v statusFlagWeight ↦
    (h.is_split_along_box (hk v statusFlagWeight) (h.is_split_along_smul h.is_split_along_opposite_left _)).symm
  have e := projective_conv_box_smul_common p N _ s h.symm hk' fun v ↦ if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [sum_const_except_eq_card_sub_one_mul ha c] using hc)
  rw [projective_conv_box_smul_common p N z s h hk, sum_indicator_one_of_mem ha, hw, one_smul, one_smul,
    h.box_box_opposite_cancel (compatible_projective_conv p N z s h hk)] at e
  rw [← e]; refine (norm_projective_conv_le_sum p N _ s).trans (le_of_eq ?_); rw [← add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', box_zero_right, one_smul, h0, radial_norm_zero, zero_add]
  exact sum_congr rfl fun v statusFlagWeight ↦ by simp [ne_of_mem_erase statusFlagWeight, box_zero_right]

open Finset in
/-- Equal squared norms and common off-diagonal pairings yield the stated quadratic upper bound on the squared section norm. -/
theorem section_norm_sq_le_of_constant_gram {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, radialNorm (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → conePairing (z v) (z v') = t) (s) :
    radialNorm (projectiveConv p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M (z a)
  have hScalarSignOrAnnihilation : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have hScaleTimesCardEq : (q : ℝ) * c = 1 := by simp [c, hScalarSignOrAnnihilation.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, radialNorm (d.actOnFiltration2 (z v) ⊞₂ c • d.actOnFiltration2 (z a)) ^ 2 = X := fun v statusFlagWeight ↦ by
    obtain ⟨hva, statusFlagWeight⟩ := mem_erase.1 statusFlagWeight
    rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, d.morphism_filtration_norm, d.morphism_filtration_norm, g.cone_pairing_eq_joint_moment, mul_pow, hm a ha,
      hm v statusFlagWeight, ht v statusFlagWeight a ha hva]; ring
  have hX := hsq b hb ▸ sq_nonneg _
  have hle := (norm_conv_le_norm_conv_map p N z s d s).trans (section_norm_le_sum_erase_shifted (z := fun v ↦ d.actOnFiltration2 (z v)) g.opposite_pairs
    (fun v _ ↦ g.pairwise_split _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using hScaleTimesCardEq) s)
  rw [sum_congr rfl fun v statusFlagWeight ↦
    show radialNorm _ = √X by rw [← hsq v statusFlagWeight, Real.sqrt_sq (radial_norm_nonneg _)], sum_const,
    card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc radialNorm (projectiveConv p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * hScaleTimesCardEq

/-- The signed shifts by an orthogonal opposite direction increase the squared section norm by the stated cardinality-weighted squared norm. -/
theorem section_norm_sq_box_signed_shift (h : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ N, ValuedFiltration.IsSplitAlongFiltration n n' (z v))
    (h0 : ∀ v ∈ N, conePairing (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    radialNorm (projectiveConv p N y s) ^ 2 = radialNorm (projectiveConv p N z s) ^ 2 + (N.card - 2) ^ 2 * radialNorm n ^ 2 := by
  have e := section_norm_sq_box_opposite_smul (p := p) h hk (fun v ↦ if v = a then 1 else 0)
    (fun v ↦ if v = a then 0 else 1) s
  rw [sum_indicator_one_of_mem ha, sum_const_except_eq_card_sub_one_mul ha, Finset.sum_eq_zero h0] at e
  rw [projective_conv_congr_nodes p N y _ s fun v statusFlagWeight ↦ ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, box_zero_right]
  · simp [hy v statusFlagWeight hva, hva, box_zero_right]

end ShiftedSectionNorms
open RankedSubspaceSystem in
omit [Infinite K] in
/-- An opposite pair in a unit ambient rank system can be extended along a rank preserving morphism. -/
theorem exists_extension_with_flat_opposites (hM : M.totalValuation = 1) {b b' : DigitFiltration M} (h : ValuedFiltration.IsOppositeFiltration b b') :
    ∃ (M' : RankedSubspaceSystem.{0} K) (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
      (hφ : ∀ A : M.Sub Unit, subspaceRank (M := M') (φ.app Unit A) = subspaceRank A)
      (c : RankPreservingSubspaceMorphism M M'), IsAsymptoticFiltrationModel c b (mapFiltration φ hφ b') ∧
        ∀ x, ValuedFiltration.IsSplitAlongFiltration b b' x → c.actOnFiltration2 x = mapFiltration φ hφ x := by
  let a : SubspaceSystemAction Unit M :=
    { hom := fun _ ↦ SubspaceSystem.Hom.identityHom _
      one := fun _ _ _ ↦ rfl
      mul := fun _ _ _ _ _ ↦ rfl
      subspaceRank := fun _ _ _ _ ↦ rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := exists_extension_with_opposite_retract (⟨M, a, hM⟩ : EquivariantRankedObject K Unit).identityRankArrow b b' h
    (fun _ ↦ SubspaceSystemAction.filtration_action_one2 _) fun _ ↦ SubspaceSystemAction.filtration_action_one2 _
  exact ⟨_, E.i.hom, E.i.subspaceRank Unit, c.toRankPreservingSubspaceMorphism, hg, hk⟩

open RankedSubspaceSystem in
/-- Convolution with an orthogonal equal-norm opposite family increases the squared section norm by at most the squared cardinality factor times its common norm squared. -/
theorem section_box_norm_sq_le_of_orthogonal (hM : M.totalValuation = 1) {m} (hy : IsEqualNormOppositeFamily N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, conePairing (z v) (y v') = 0) (s) :
    radialNorm (projectiveConv p N (fun v ↦ z v ⊞₂ y v) s) ^ 2 ≤
      radialNorm (projectiveConv p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := exists_extension_with_flat_opposites hM (hy.opposite_pairs a ha b hb hab)
  have embedTransportSlot : ∀ x, conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 (y a)) + conePairing (c.actOnFiltration2 x) (mapFiltration φ hφ (y b)) = 0 := fun x ↦
    hg.opposite_pairs.is_split_along_iff_flat_locus.1 (hg.pairwise_split x)
  have hNormNonneg : ∀ v ∈ N, conePairing (c.actOnFiltration2 (z v)) (c.actOnFiltration2 (y a)) = 0 := fun v statusFlagWeight ↦ by
    rw [hg.cone_pairing_eq_joint_moment, h0 v statusFlagWeight a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.actOnFiltration2 (y v) = mapFiltration φ hφ (y b) := fun v statusFlagWeight hva ↦ by
    have e1 := hg.cone_pairing_eq_joint_moment (y v)
    rw [cone_pairing_comm (y v), (opposite_box_norm_pairing_dist (hy.opposite_pairs a ha v statusFlagWeight (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := embedTransportSlot (y v)
    have hFirstDerivedBound : radialNorm (mapFiltration φ hφ (y b)) = m := by rw [(opposite_box_norm_pairing_dist hg.opposite_pairs).1, c.morphism_filtration_norm, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [dist_sq_eq_norm_sq_sub_pairing, c.morphism_filtration_norm, hy.norm v statusFlagWeight, hFirstDerivedBound]; linarith
  have e := section_norm_sq_box_signed_shift (p := p) (z := fun v ↦ c.actOnFiltration2 (z v))
    (y := fun v ↦ c.actOnFiltration2 (z v ⊞₂ y v)) hg.opposite_pairs (fun v _ ↦ hg.pairwise_split _) hNormNonneg ha
    (c.filtration_action_convolution (hg.cone_pairing_eq_joint_moment (z a))) (fun v statusFlagWeight hva ↦ by
      rw [c.filtration_action_convolution, hyv v statusFlagWeight hva]; rw [hyv v statusFlagWeight hva, h0 v statusFlagWeight v statusFlagWeight]
      linarith [embedTransportSlot (z v), hNormNonneg v statusFlagWeight]) s
  rw [projective_conv_congr_nodes p N _ (fun v ↦ mapFiltration φ hφ (z v)) s fun v statusFlagWeight ↦ hc _
      ((hy.opposite_pairs a ha b hb hab).is_split_along_iff_flat_locus.2 (by simp [FlatLocus, h0 v statusFlagWeight a ha, h0 v statusFlagWeight b hb])),
    projective_conv_map_hom, rank_hom_filtration_norm, c.morphism_filtration_norm, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (radial_norm_nonneg _) (norm_conv_le_norm_conv_map p N _ s c s) 2).trans e.le

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}

open Fintype in
theorem standard_triple_card : card (OnePoint (ZMod p)) = p + 1 :=
  (card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [card_option, ZMod.card])

open OnePoint in
theorem exists_two_other_projective_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨infty, (0 : ZMod p), h, h', by simp⟩

theorem SubspaceSystemAction.dist_group_act_eq {G : Type} [Group G] (a : SubspaceSystemAction G M) g x y :
    dist (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = dist x y := (isometry_rank_hom_filtration_map _ _).dist_eq x y

namespace ProjectiveDigitRealization
variable {X Y : ProjectiveDigitRealization a}
/-- The group action transports a midpoint using its action on the vector and the dual action on the covector. -/
theorem act_projective_midpoint_eq (X : ProjectiveDigitRealization a) g (s) :
    a.actOnFiltration2 g (X.projectivePointFiltration s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (projectiveDigitVector s)) ⊞₂ X.H (contragredientAction g (projectiveDigitCovector s))) := by
  rw [contragredientAction, ← X.vector_equivariant g _ (projective_vector_ne_zero s), ← X.covector_equivariant g _ (projective_covector_is_finite s)]
  simp only [projectivePointFiltration, SubspaceSystemAction.actOnFiltration2, map_filtration_smul, map_filtration_convolution]

/-- Group elements act transitively on the projective indices of midpoint filtrations, uniformly in the filtration family. -/
theorem exists_act_midpoint_eq (s s' : OnePoint (ZMod p)) :
    ∃ g : finitaryDigitAutomorphisms p, ∀ X : ProjectiveDigitRealization a, a.actOnFiltration2 g (X.projectivePointFiltration s) = X.projectivePointFiltration s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_projective_points s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_projective_triple_map h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, statusFlagWeight⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X ↦ by rw [act_projective_midpoint_eq, projectivePointFiltration, statusFlagWeight, hf, X.vector_smul_invariant r _ hr, X.covector_smul_invariant r' _ hr', hs]⟩

theorem dist_midpoint_eq_of_points (X Y : ProjectiveDigitRealization a) (s s') :
    dist (X.projectivePointFiltration s) (Y.projectivePointFiltration s) = dist (X.projectivePointFiltration s') (Y.projectivePointFiltration s') := by
  obtain ⟨g, hg⟩ := exists_act_midpoint_eq (a := a) s s'
  rw [← hg X, ← hg Y, SubspaceSystemAction.dist_group_act_eq]

theorem midpoint_norm_sq (X : ProjectiveDigitRealization a) (s) : radialNorm (X.projectivePointFiltration s) ^ 2 = radialNorm (X.f 0) ^ 2 / 2 := by
  classical simpa [cone_pairing_self, basisVectorPairing] using (realizations_compatible_self X).projective_pairing_eq_if s s

theorem norm_midpoint_eq_of_points (X : ProjectiveDigitRealization a) (s s') : radialNorm (X.projectivePointFiltration s) = radialNorm (X.projectivePointFiltration s') := by
  rw [← pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero, midpoint_norm_sq, midpoint_norm_sq]

theorem AreCompatibleRealizations.inner_midpoint_eq_half_of_compatible (h : AreCompatibleRealizations X Y) (s) : conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration s) = basisVectorPairing X Y / 2 := by
  classical simpa using h.projective_pairing_eq_if s s

theorem AreCompatibleRealizations.cross_pairing_eq_zero_of_orthogonal (h : AreCompatibleRealizations X Y) (h0 : basisVectorPairing X Y = 0) (s t) :
    conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration t) = 0 := by classical simp [h.projective_pairing_eq_if s t, h0]

theorem direction_norm_sq_eq_two_mul (X : ProjectiveDigitRealization a) : radialNorm X.V ^ 2 = 2 * radialNorm (X.f 0) ^ 2 := by
  rw [V, radial_norm_sq_box, X.basis_vector_pairing_zero, X.vector_realization_norm_eq (digit_basis_vector_ne_zero 1)]; ring

theorem midpoint_inner_half_direction_eq_zero (X : ProjectiveDigitRealization a) (s) : conePairing (X.projectivePointFiltration s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := radial_norm_sq_box (X.projectivePointFiltration s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.point_box_half_plane_eq_components s).1, X.vector_realization_norm_eq (projective_vector_ne_zero s), midpoint_norm_sq, radial_norm_smul, mul_pow, direction_norm_sq_eq_two_mul] at h
  push_cast at h; linarith

theorem dist_midpoint_le_half_add_dist (X Y : ProjectiveDigitRealization a) (s) :
    dist (X.projectivePointFiltration s) (Y.projectivePointFiltration s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← SubspaceSystemAction.dist_group_act_eq a (finitaryBasisSwap p 0 1) (X.f 0), X.vector_equivariant _ _ (digit_basis_vector_ne_zero 0), Y.vector_equivariant _ _ (digit_basis_vector_ne_zero 0)]
    simp [finitaryBasisSwap]
  have h := dist_box_le_sum_dist (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_midpoint_eq_of_points X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [dist_scale_cone_points]; push_cast; linarith

/-- One group element realizes the effect of the index embedding on the projective midpoint filtrations. -/
theorem exists_act_eq_reindex_midpoint (ι : ℕ ↪ ℕ) :
    ∃ g : finitaryDigitAutomorphisms p, ∀ (X : ProjectiveDigitRealization a) s, (X.transportData ι).projectivePointFiltration s = a.actOnFiltration2 g (X.projectivePointFiltration s) := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![e p (ι 0), e p (ι 1)] ![coordinateCovector p (ι 0), coordinateCovector p (ι 1)]
    (fun i ↦ by fin_cases i <;> exact coordinate_covector_is_finite _)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s ↦ ?_⟩
  have statusFlagWeight : g.1 (projectiveDigitVector s) = embedDigitVector ι (projectiveDigitVector s) := by
    cases s using OnePoint.rec <;> simp [projectiveDigitVector, hg]
  have hf : contragredientAction g (projectiveDigitCovector s) = embedDigitCovector ι (projectiveDigitCovector s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (embed_coordinate_covector ι 0).symm
    | coe c =>
      change c • contragredientAction g (coordinateCovector p 0) - contragredientAction g (coordinateCovector p 1) =
        c • embedDigitCovector ι (coordinateCovector p 0) - embedDigitCovector ι (coordinateCovector p 1)
      simp [hg]
  rw [act_projective_midpoint_eq, statusFlagWeight, hf]; rfl

end ProjectiveDigitRealization

end Shukta.DigitFiltrations
end
end
end
