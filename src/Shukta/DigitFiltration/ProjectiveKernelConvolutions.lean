module

public import Shukta.DigitFiltration.ProjectiveDivisorConvolution
public import Shukta.DigitFiltration.ProjectiveCoordinateGradings
public import Shukta.PolynomialFiltration.LocalGaussianFiltrations

/-! Constructs equivariant ranked ultralimits and shifted kernel pairs, computes off-diagonal and mixed-line convolutions, and derives sharp three-point norm and degree comparisons from common slope witnesses. -/

section
section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.EquivariantUltralimits
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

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
namespace EquivariantSystemUltralimit
variable {O : I → EquivariantRankedObject K G} {P : EquivariantRankedObject K G} (U : EquivariantSystemUltralimit 𝒰 O P)

/-- Any map induced on subspace classes by equivariant maps commutes with the group action. -/
theorem ultralimit_class_map_equivariant {Q : EquivariantRankedObject K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T)
    g
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A))
    (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ : ∃ T : ∀ i, (O i).M.Sub ι, ∀ i hi, T i = f i hi A := by classical exact ⟨fun i ↦ if hi : i ∈ s then f i hi A else ⊤, fun i hi ↦ dif_pos hi⟩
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
  obtain ⟨V, hV, -⟩ := U.exists_ultralimit_realization fun _ ↦ O.one
  simpa only [← hV] using V.cls_eq_of_eventually_eq ((hc g).mono fun n hn ↦ by simp only [← O.a.mul, ← hn, inv_mul_cancel_right])
theorem Ici_mem_nat_hyperfilter n : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section RankPreservingSubspaceMorphism
variable {O : ℕ → EquivariantRankedObject K G} (d : ∀ n, EquivariantRankMorphism (O n).a (O (n + 1)).a)
/-- Composes successive reduction maps between any two ordered stages of a chain. -/
def reductionChain {n m : ℕ} (h : n ≤ m) : EquivariantRankMorphism (O n).a (O m).a :=
  Nat.decreasingInduction (motive := fun n _ ↦ EquivariantRankMorphism (O n).a (O m).a) (fun k _ D ↦ (d k).trans D) (EquivariantRankEmbedding.reductionChain_refl _).inducedRankedMorphism h
theorem compatible_filtration_eq_chain_image {n} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).actOnFiltration2 (x m)) {m}
    (h : n ≤ m) : x m = (reductionChain d h).actOnFiltration2 (x n) := by
  induction h using Nat.decreasingInduction with
  | self => simp [reductionChain]
  | of_succ k h ih =>
    rw [ih fun j hj ↦ hx j (by omega), hx k le_rfl]
    simp only [reductionChain, Nat.decreasingInduction_succ_left _ _ h] <;> rfl
end RankPreservingSubspaceMorphism
section Ext
variable {S : ℕ → EquivariantRankArrow K G} (E : ∀ n, Ext (S n) (S (n + 1)))
/-- Composes successive equivariant extensions between two ordered stages. -/
def extensionChain {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.decreasingInduction (motive := fun n _ ↦ Ext (S n) (S m)) (fun k _ D ↦ (E k).trans D) (Ext.reductionChain_refl _) h
end Ext


end Shukta.DigitFiltrations.EquivariantUltralimits
namespace Shukta.DigitFiltrations.OppositeFiltrationReduction
open MetricCone CompleteCAT0Space

section Lattice
variable {L} [NormalizedCompleteValuedLattice L]

/-- Every step of the first filtration is either an extreme subspace or a step of the second filtration. -/
def HasStepsFrom (z b : ValuedFiltration L) := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem truncate_has_steps_from A (x : ValuedFiltration L) : HasStepsFrom (x.truncateRange A) x := by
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




section
variable (c : PolynomialFiltrations.IntegralOppositePair M)

theorem cell_retract_filtration_compatible x : ValuedFiltration.IsSplitAlongFiltration c.z c.z' (c.inducedRankedMorphism.actOnFiltration2 x) := fun a ↦ c.associated_graded_compatible (x.step a)

theorem cell_retract_eq_of_compatible {x} (h : ValuedFiltration.IsSplitAlongFiltration c.z c.z' x) : c.inducedRankedMorphism.actOnFiltration2 x = x :=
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
/-- A one-sided inner product bound and compatibility of the reduced image with the reduced opposite pair suffice for the reduction to ignore retraction. -/
theorem reduction_retract_eq_of_inner_le (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : IsOppositeFiltration (d.actOnFiltration2 c.z) (d.actOnFiltration2 c.z')) {x}
    (hip : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 c.z) ≤ conePairing x c.z)
    (hk : IsSplitAlongFiltration (d.actOnFiltration2 c.z) (d.actOnFiltration2 c.z') (d.actOnFiltration2 x)) : d.actOnFiltration2 (c.inducedRankedMorphism.actOnFiltration2 x) = d.actOnFiltration2 x := by
  have lim :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using tendsto_dist_truncate_nat x)
  have e (n : ℕ) : d.actOnFiltration2 (c.inducedRankedMorphism.actOnFiltration2 (x.truncateRange n)) = d.actOnFiltration2 (x.truncateRange n) := by
    have hs := truncate_has_steps_from (n : ℝ≥0) x
    have hip : conePairing (d.actOnFiltration2 (x.truncateRange n)) (d.actOnFiltration2 c.z) = conePairing (x.truncateRange n) c.z := by
      rw [cone_pairing_comm, hs.cone_pairing_associated_graded_eq d (by rwa [cone_pairing_comm, cone_pairing_comm c.z]), cone_pairing_comm]
    set Λ : ℝ≥0 := 2 * n + 1
    have kin := map_parallel_and_pairing_eq d hd (cell_retract_filtration_compatible c (x.truncateRange n))
    have e := congrArg d.actOnFiltration2 (retract_box_large_smul_eq c (bounded_support_truncate_range x n) (Λ := Λ) (by positivity) (by simp [Λ]))
    rw [map_box_eq_of_pairing_le d (by rw [rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right, kin.2.1]),
      map_box_eq_of_pairing_le d (by rw [rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right, hip]), rank_morphism_map_smul] at e
    exact (hd.smul Λ).box_cancel_opposite_translation (hd.is_split_along_scale_pair kin.1 Λ) (hd.is_split_along_scale_pair ((hs.inducedRankedMorphism d).pairwise_split hd hk) Λ) e
  have l₁ := (((lipschitz_rank_morphism_filtration_map d).continuous.comp (lipschitz_rank_morphism_filtration_map c.inducedRankedMorphism).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((lipschitz_rank_morphism_filtration_map d).continuous.tendsto x).comp lim)

open PolynomialFiltrations in
/-- A group element fixing both cell filtrations commutes with the cell retraction on subspaces. -/
theorem cell_retract_comm_group_action {G : Type} [Group G] (a : SubspaceSystemAction G M) (g : G) (h : a.actOnFiltration2 g c.z = c.z)
    (h' : a.actOnFiltration2 g c.z' = c.z') ι [Fintype ι] (S : M.Sub ι) :
    c.inducedRankedMorphism.gradedTarget ι ((a.hom g).app ι S) = (a.hom g).app ι (c.inducedRankedMorphism.gradedTarget ι S) := by
  have groupActionCoordinate (A : M.Sub Unit) : (a.hom g).app ι (PolynomialFiltrations.coordinateProduct fun _ : ι ↦ A) =
      PolynomialFiltrations.coordinateProduct fun _ ↦ (a.hom g).app Unit A := by
    rw [PolynomialFiltrations.coordinateProduct, PolynomialFiltrations.coordinateProduct, ← SubspaceSystem.SubspaceSystemAction.subspace_action_order_iso_apply, OrderIso.map_iInf]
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
theorem pairCompatibility : ValuedFiltration.IsSplitAlongFiltration b b' c.z' :=
  (mutual_filtration_parallelism h c.opposite_pairs (hc.pairwise_split b h.is_split_along_opposite_left) (hc.pairwise_split b' h.is_split_along_opposite_right)).2

theorem reduction_retract_eq_of_inner_le (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 b) (d.actOnFiltration2 b')) {x}
    (hip : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 b) ≤ conePairing x b) (hx : ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 b) (d.actOnFiltration2 b') (d.actOnFiltration2 x)) :
    d.actOnFiltration2 (c.inducedRankedMorphism.actOnFiltration2 x) = d.actOnFiltration2 x := by
  have r := map_parallel_and_pairing_eq d hd (hc.pairCompatibility (is_opposite_of_map_is_opposite d hd))
  obtain ⟨e, he⟩ := exists_opposite_grid_approximation hd hk
  have h₁ : e.z = d.actOnFiltration2 c.z := by rw [he.z, hc.z, reduction_comm_bounded_round, rank_morphism_map_smul]
  have s := hc.stepSubspaceImage hk
  have ho := opposite_ultraproduct_morphism_eventually d c.opposite_pairs (by rw [cone_pairing_comm, s.cone_pairing_associated_graded_eq d r.2.1.le, cone_pairing_comm])
  have h₂ := opposite_eq_of_compatible_opposite e.opposite_pairs (h₁ ▸ ho) (he.pairwise_split _ r.1)
  exact OppositeFiltrationReduction.reduction_retract_eq_of_inner_le c d ho (s.cone_pairing_associated_graded_eq d hip).le (h₁ ▸ h₂ ▸ he.pairwise_split _ hx)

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
  have hw := (isometric_hom_preserves_convolution (a.hom g) (a.subspaceRank g Unit)).2 (hc.pairCompatibility h)
  rw [← actOnFiltration2, ← actOnFiltration2, ← actOnFiltration2, hb, hb'] at hw
  refine ⟨hz, opposite_eq_of_compatible_opposite c.opposite_pairs ?_ (hc.pairwise_split _ hw)⟩
  rw [← hz]
  exact (opposite_map_filtration (a.hom g) (a.subspaceRank g Unit)).2 c.opposite_pairs

end IsOppositeGridApproximation
end
variable {G : Type} [Group G]

/-- Testing a bounded family against a convergent sequence differs from testing against its limit by a term tending to zero. -/
private theorem tendsto_inner_sub_of_bounded_norm {y u : ℕ → M.F} {v} {B : ℝ}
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
variable {b b' : M.F} {c : ℕ → PolynomialFiltrations.IntegralOppositePair M}
  (hc : ∀ n, IsOppositeGridApproximation b b' (n + 1) (c n))
include hc
theorem tendsto_rescaled_grid_dist_zero :
    Tendsto (fun n : ℕ ↦ dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := (tendsto_const_nhds (x := √M.totalValuation)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((ValuedFiltration.tendsto_truncate_range_atTop b).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1))))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hc n).dist_le_of_near_minimizers n.succ_ne_zero) lim
/-- The pairings of the grid retractions against the two opposite filtrations converge to opposite values. -/
theorem tendsto_grid_retract_pairings (h : ValuedFiltration.IsOppositeFiltration b b') (x : M.F) :
    Tendsto (fun n ↦ conePairing ((c n).inducedRankedMorphism.actOnFiltration2 x) b) atTop (𝓝 (conePairing x b)) ∧
      Tendsto (fun n ↦ conePairing ((c n).inducedRankedMorphism.actOnFiltration2 x) b') atTop (𝓝 (-conePairing x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (tendsto_rescaled_grid_dist_zero hc)
  have hw' :=
    tendsto_iff_dist_tendsto_zero.2 ((tendsto_rescaled_grid_dist_zero hc).congr fun n ↦ (dist_eq_of_opposite_compatible_pairs h ((c n).opposite_pairs.smul _) (h.is_split_along_smul ((hc n).pairCompatibility h) _)
      ((c n).opposite_pairs.is_split_along_scale_pair ((hc n).pairwise_split b h.is_split_along_opposite_left) _)).symm)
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
theorem reduction_dist_le_grid_retract_dist (h : ValuedFiltration.IsOppositeFiltration b b') {g : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V' : N.F}
    (hg : RankedSubspaceSystem.IsAsymptoticFiltrationModel g b V') (n : ℕ) x y :
    dist (g.actOnFiltration2 x) (g.actOnFiltration2 y) ≤ dist ((c n).inducedRankedMorphism.actOnFiltration2 x) ((c n).inducedRankedMorphism.actOnFiltration2 y) := by
  have opposite_pairs := opposite_ultraproduct_morphism_eventually g h (by rw [cone_pairing_comm, hg.cone_pairing_eq_joint_moment, cone_pairing_comm])
  have eq_of_matching_invariants z : g.actOnFiltration2 ((c n).inducedRankedMorphism.actOnFiltration2 z) = g.actOnFiltration2 z := (hc n).reduction_retract_eq_of_inner_le n.succ_ne_zero g opposite_pairs
    (hg.cone_pairing_eq_joint_moment z).le (opposite_eq_of_compatible_opposite hg.opposite_pairs opposite_pairs (hg.pairwise_split b') ▸ hg.pairwise_split z)
  simpa [eq_of_matching_invariants] using g.lipschitz_filtration_morphism.dist_le_mul ((c n).inducedRankedMorphism.actOnFiltration2 x) ((c n).inducedRankedMorphism.actOnFiltration2 y)

end IsBoundedGridFiltration


end Shukta.DigitFiltrations.OppositeFiltrationReduction
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space EquivariantUltralimits OppositeFiltrationReduction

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
  have hc g := Nat.hyperfilter_le_atTop ((scalar_extension_compatibility (p := p) ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := exists_transported_maximizer ⟨E.U, E.act⟩ (approx p ι) _ hc
  obtain ⟨j', hj'⟩ := exists_transported_maximizer ⟨E.U', E.act'⟩ (approx p ι) _ hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x ↦ ?_⟩, fun x y t h ↦ ?_, fun x y t h ↦ ?_⟩⟩
  · change T.d.actOnFiltration2 (j.actOnFiltration2 x) = j'.actOnFiltration2 (S.d.actOnFiltration2 x)
    rw [(hj x).2, E.reduction_comm_ultralimit (hj x).1, (hj' _).2]
    simp only [EquivariantRankMorphism.filtration_map_commutes_with_action]
  · rw [(hj x).2, E.source_embedding_eq_ultralimit]; exact ultralimit_inner_eq_of_eventually_const E.U S.src.one (hj x).1 y h
  · rw [(hj' x).2, E.target_embedding_eq_ultralimit]; exact ultralimit_inner_eq_of_eventually_const E.U' S.tgt.one (hj' x).1 y h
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
    have hComponentIdentity : v ≠ 0 := fun e ↦ h' (e ▸ map_zero ψ)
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
      RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism V V' ∧ ∀ g, O'.a.actOnFiltration2 g V' = V' := by
  obtain ⟨N, d, V', a', gradedTarget, commutes_with_action, fix, -⟩ := RankedSubspaceSystem.exists_equivariant_asymptotic_model O.M V ⟨O.a.toSubspaceSystemAction, O.a.subspaceRank⟩ hV
  exact ⟨⟨N, ⟨a'.toSubspaceSystemAction, a'.subspaceRank⟩, (ambient_rank_eq_of_rank_morphism d).trans O.one⟩, ⟨d, commutes_with_action⟩, V', gradedTarget, fix⟩
open ValuedFiltration in
theorem reduction_preserves_compatible_opposites {M N : RankedSubspaceSystem.{0} K} {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V V'} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c V V')
    {x x' : M.F} (ho : IsOppositeFiltration x x') (hk : IsSplitAlongFiltration x x' V) : IsOppositeFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') ∧
      IsSplitAlongFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') (c.actOnFiltration2 V) ∧ IsSplitAlongFiltration (c.actOnFiltration2 x) (c.actOnFiltration2 x') V' := by
  have o := c.opposite_morphism_of_dist_eq ho (h.model_dist_eq_of_pairing_add (by
    rw [show x ⊞₂ x' = 0 from ho, cone_pairing_zero_right, (ho.is_split_along_iff_pairing_sum_zero V).1 hk]))
  have k := (map_parallel_and_pairing_eq c o hk).1
  have e₁ := (h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (h.pairwise_split x); have e₂ := (h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (h.pairwise_split x')
  have e₃ := (o.is_split_along_iff_pairing_sum_zero _).1 k
  refine ⟨o, k, (o.is_split_along_iff_pairing_sum_zero _).2 ?_⟩
  rw [cone_pairing_comm (c.actOnFiltration2 V), cone_pairing_comm (c.actOnFiltration2 V)] at e₃; rw [cone_pairing_comm V', cone_pairing_comm V']; linarith
open ValuedFiltration in
theorem exists_extension_with_opposite_retract S b b' (h : IsOppositeFiltration (S.d.actOnFiltration2 b) (S.d.actOnFiltration2 b'))
    (hb : ∀ g, S.src.a.actOnFiltration2 g b = b) (hb' : ∀ g, S.src.a.actOnFiltration2 g b' = b') :
    ∃ (T : EquivariantRankArrow K G) (E : Ext S T) (c : EquivariantRankMorphism S.src.a T.src.a),
      RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism b (E.i.actOnFiltration2 b') ∧ (∀ x, IsSplitAlongFiltration b b' x → c.actOnFiltration2 x = E.i.actOnFiltration2 x) ∧
      ∀ x, conePairing (S.d.actOnFiltration2 x) (S.d.actOnFiltration2 b) ≤ conePairing x b → IsSplitAlongFiltration (S.d.actOnFiltration2 b) (S.d.actOnFiltration2 b') (S.d.actOnFiltration2 x) →
        T.d.actOnFiltration2 (c.actOnFiltration2 x) = E.i'.actOnFiltration2 (S.d.actOnFiltration2 x) := by
  have hInducedComparison := is_opposite_of_map_is_opposite S.d.toRankPreservingSubspaceMorphism h
  choose c hc using fun n : ℕ ↦ exists_opposite_grid_approximation hInducedComparison n.succ_ne_zero
  have hEventuallyAboveIndex := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) S
  have one (_ : ℕ) := S.src.one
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
  have ps x : IsSplitAlongFiltration (D.actOnFiltration2 b) (E.i.actOnFiltration2 b') (D.actOnFiltration2 x) := (opposite_pairs.is_split_along_iff_pairing_sum_zero _).2
    (by rw [hDistinguishedImageEq, (hOppositePairingLimits x).1, (hOppositePairingLimits x).2, add_neg_cancel])
  have cp x : conePairing (D.actOnFiltration2 x) (D.actOnFiltration2 b) = conePairing x b := hDistinguishedImageEq ▸ (hOppositePairingLimits x).1
  have le x y : dist (g.actOnFiltration2 x) (g.actOnFiltration2 y) ≤ dist (D.actOnFiltration2 x) (D.actOnFiltration2 y) := by
    rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.ultralimit_map_compatibility one (lim x).1 (lim y).1)
      (.of_forall fun n ↦ reduction_dist_le_grid_retract_dist hc hInducedComparison hg n x y)
  have shift (t : ℝ≥0) z : D.actOnFiltration2 (z ⊞₂ t • b) = D.actOnFiltration2 z ⊞₂ t • D.actOnFiltration2 b := by
    rw [D.filtration_action_convolution, D.filtration_morphism_smul]
    rw [D.filtration_morphism_smul, cone_pairing_smul_right, cone_pairing_smul_right, cp]
  have ge x y : dist (D.actOnFiltration2 x) (D.actOnFiltration2 y) ≤ dist (g.actOnFiltration2 x) (g.actOnFiltration2 y) := by
    refine hg.model_dist_eq_iInf_convolution_dist x y ▸ le_ciInf fun t ↦ ?_
    rw [← (opposite_pairs.smul t).dist_box_le_sum_dist (opposite_pairs.is_split_along_scale_pair (ps x) t) (opposite_pairs.is_split_along_scale_pair (ps y) t), ← shift, ← shift]
    simpa using D.lipschitz_filtration_morphism.dist_le_mul (x ⊞₂ t • b) (y ⊞₂ t • b)
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A ↦ ?_⟩, ⟨opposite_pairs, ps, cp, fun x y ↦ le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩, pairCompatibility, fun x hip hk ↦ ?_⟩
  · rw [hgr ι _ _ fun _ _ ↦ rfl, hgr ι A _ fun _ _ ↦ rfl, E.act]
    refine congrArg _ (funext fun n ↦ ?_)
    have fix := (hc n).center_fixed_of_eventually_fixed hInducedComparison _ g (hb g) (hb' g)
    exact cell_retract_comm_group_action _ _ g fix.1 fix.2 ι A
  · show T.d.actOnFiltration2 (D.actOnFiltration2 x) = _
    rw [(lim x).2, E.reduction_comm_ultralimit (lim x).1, E.target_embedding_eq_ultralimit]
    exact congrArg _ (funext fun n ↦ (hc n).reduction_retract_eq_of_inner_le n.succ_ne_zero S.d.toRankPreservingSubspaceMorphism h hip hk)
theorem degree_comparison_of_maximality (O : ℕ → EquivariantRankedObject K G) (d : ∀ n, EquivariantRankMorphism (O n).a (O (n + 1)).a) :
    ∃ (Ω : EquivariantRankedObject K G) (l : ∀ n, EquivariantRankMorphism (O n).a Ω.a),
      (∀ n x, (l (n + 1)).actOnFiltration2 ((d n).actOnFiltration2 x) = (l n).actOnFiltration2 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).actOnFiltration2 (x m) ∧ y (m + 1) = (d m).actOnFiltration2 (y m) ∧ conePairing (x m) (y m) = t) →
        conePairing ((l n).actOnFiltration2 (x n)) ((l n).actOnFiltration2 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_equivariant_system_ultralimit (hyperfilter ℕ) O
  choose l hl using fun n ↦ U.exists_equivariant_ultralimit_reduction (Ici_mem_nat_hyperfilter n) fun m hm ↦ reductionChain d hm
  refine ⟨Ω, l, fun n x ↦ ?_, fun n x y t h ↦ ?_⟩
  · let z : ∀ m, (O m).M.F := fun m ↦ if hm : n ≤ m then (reductionChain d hm).actOnFiltration2 x else 0
    rw [(hl n x z fun m hm ↦ dite_eq_left hm).2, (hl (n + 1) _ z fun m hm ↦ ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by simp only [reductionChain, Nat.decreasingInduction_succ_left _ _ hm] <;> rfl)
  · obtain ⟨hTriangleOrConvergence, hx⟩ := hl n (x n) x fun m hm ↦ compatible_filtration_eq_chain_image d (fun k hk ↦ (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm ↦ compatible_filtration_eq_chain_image d (fun k hk ↦ (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toRankedSystemUltralimit.ultralimit_extensionality (fun m ↦ (O m).one) hTriangleOrConvergence ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ici_mem_nat_hyperfilter n] with m hm using ((h m hm).2.2).symm
theorem exists_compatible_extension_limit (S : ℕ → EquivariantRankArrow K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : EquivariantRankArrow K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exists_equivariant_system_ultralimit (hyperfilter ℕ) fun n ↦ (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := exists_equivariant_system_ultralimit (hyperfilter ℕ) fun n ↦ (S n).tgt
  obtain ⟨D, hgr, hFiltrationUltralimitSpec⟩ :=
    U.toRankedSystemUltralimit.exists_reduction_between_ultralimits (fun n ↦ (S n).src.one) U'.toRankedSystemUltralimit fun n ↦ (S n).d.toRankPreservingSubspaceMorphism
  choose J shift_scale_tendsto_atTop using fun n ↦ U.exists_equivariant_ultralimit_embedding (Ici_mem_nat_hyperfilter n) fun m hm ↦ (extensionChain E hm).i
  choose J' hJ' using fun n ↦ U'.exists_equivariant_ultralimit_embedding (Ici_mem_nat_hyperfilter n) fun m hm ↦ (extensionChain E hm).i'
  refine ⟨⟨P, P', { D with commutes_with_action := fun g ι _ A ↦ ?_ }⟩, fun n ↦ ⟨J n, J' n, fun x ↦ ?_⟩, fun n ↦ ⟨fun ι _ A ↦ ?_, fun ι _ A ↦ ?_⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n ↦ (S n).d.commutes_with_action g ι (B n))
  · let y : ∀ m, (S m).src.M.F := fun m ↦ if hm : n ≤ m then (extensionChain E hm).i.actOnFiltration2 x else 0
    obtain ⟨ty, hy⟩ := (shift_scale_tendsto_atTop n).2 x y fun m hm ↦ dite_eq_left hm
    refine (congrArg D.actOnFiltration2 hy).trans ((hFiltrationUltralimitSpec y ty).trans ((hJ' n).2 _ _ fun m hm ↦ ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((extensionChain E hm).comm x)
  all_goals first
    | rw [(shift_scale_tendsto_atTop n).1 ι A _ fun m hm ↦ dite_eq_left (c := n ≤ m) (e := fun _ ↦ ⊤) hm,
      (shift_scale_tendsto_atTop (n + 1)).1 ι _ _ fun m hm ↦ ?_]
    | rw [(hJ' n).1 ι A _ fun m hm ↦ dite_eq_left (c := n ≤ m) (e := fun _ ↦ ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm ↦ ?_]
  all_goals exact (dite_eq_left (n.le_succ.trans hm)).trans (by simp only [extensionChain, Nat.decreasingInduction_succ_left _ _ hm] <;> rfl)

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
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have hScaleTimesCardEq : (q : ℝ) * c = 1 := by simp [c, h0.ne']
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
  obtain ⟨T, E, c, hg, hk, -⟩ := exists_extension_with_opposite_retract (⟨M, { SubspaceSystemAction.triv Unit M with }, hM⟩ : EquivariantRankedObject K Unit).identityRankArrow b b' h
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
end

section
section
@[expose] public section

open Module Submodule
noncomputable section
namespace Shukta.DigitFiltrations.Top
open MetricCone DigitRealizationLemmas

section
variable {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

/-- Two convolutions on the left commute when each of two specified pairings satisfies its subadditivity bound. -/
theorem conv_left_comm_of_inner_prod_le {x y z : X} (hy : conePairing y (x ⊞₂ z) ≤ conePairing y x + conePairing y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine ConeCalculus.eq_of_norm_sq_sum_le_pairing ?_
  linarith [pairing_sum_le_pairing_box (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z),
    pairing_sum_le_pairing_box (x ⊞₂ (y ⊞₂ z)) x z, ConeCalculus.pairing_left_box x (y ⊞₂ z), pairing_sum_le_pairing_box y x (y ⊞₂ z), ConeCalculus.pairing_left_box y z,
    pairing_sum_le_pairing_box z x (y ⊞₂ z), pairing_sum_le_pairing_box z y z, cone_pairing_self z, radial_norm_sq_box x (y ⊞₂ z), radial_norm_sq_box y z,
    radial_norm_sq_box y (x ⊞₂ z), radial_norm_sq_box x z,
    cone_pairing_comm x z, cone_pairing_comm y z, cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) x, cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) y,
    cone_pairing_comm (x ⊞₂ (y ⊞₂ z)) z]
theorem pairing_box_self_add (x y : X) : conePairing (x ⊞₂ y) (x ⊞₂ y) = conePairing (x ⊞₂ y) x + conePairing (x ⊞₂ y) y := by
  rw [cone_pairing_comm _ x, cone_pairing_comm _ y, ConeCalculus.pairing_left_box, cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_self, radial_norm_sq_box, cone_pairing_comm x]
  ring


variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  (Q : PrimalDigitRealization a)

def subquotientSystem := radialNorm (Q.F (e p 0)) ^ 2


theorem vector_realization_norm_eq {d} (hd : d ≠ 0) : radialNorm (Q.F d) ^ 2 = subquotientSystem Q := by
  obtain ⟨g, hg, -⟩ := exists_translate_dist_sq_eq_two_norm_sq (B := ⊥) (d := d) (by simp_all)
  rw [subquotientSystem, ← hg, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0)]
  exact congrArg (· ^ 2) (rank_hom_filtration_norm _ _ _)

theorem coordinate_inner_prod_nonneg {u v} (hu : u ≠ 0) (statusFlagWeight : v ≠ 0) : 0 ≤ conePairing (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ projectiveLineSubspace u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.vector_smul_invariant c u fun hc ↦ statusFlagWeight (by simp_all), cone_pairing_self]
    positivity
  obtain ⟨g, h0, h1⟩ := exists_common_covering_system hu huv
  rw [← h0, ← h1, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 1), cone_pairing_comm]
  exact ((isometric_hom_map_innerProd_eq _ _ _ _).trans Q.basis_vector_pairing_zero).ge

theorem flat {u v} (statusFlagWeight : v ≠ 0) (hu : u ∉ projectiveLineSubspace v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := exists_common_covering_system statusFlagWeight hu
  have := congrArg (a.actOnFiltration2 g) Q.vector_basis_shear_box
  rwa [filtration_action_convolution, filtration_action_convolution, Q.vector_equivariant g _ fun h ↦ by simpa using congrArg (coordinateCovector p 0) h,
    Q.vector_equivariant g _ (digit_basis_vector_ne_zero 1), Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0),
    map_add, h0, h1] at this

/-- Relates a finite dimensional coordinate subspace to a convolution built by adjoining independent coordinate lines. -/
inductive IsSubspaceConvolution : CoordinateSubspace p → M.F → Prop
  | bot : IsSubspaceConvolution ⊥ 0
  | step {B x d} : IsSubspaceConvolution B x → d ∉ B → IsSubspaceConvolution (projectiveLineSubspace d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B B' C : CoordinateSubspace p} {x y ξ : M.F} {d : DigitVector p}
theorem ne_zero_of_not_mem_subspace (hd : d ∉ B) : d ≠ 0 := by
  aesop

theorem exists_subspace_conv_of_finite (Q : PrimalDigitRealization a) (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] : ∃ x, IsSubspaceConvolution Q B x :=
  finite_subspace_induction_on_span (P := fun D ↦ ∃ x, IsSubspaceConvolution Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ ↦
    ⟨_, hx.step hd⟩

namespace IsSubspaceConvolution
theorem fin (h : IsSubspaceConvolution Q B x) : FiniteDimensional (ZMod p) B := by
  induction h <;> infer_instance

theorem map (h : IsSubspaceConvolution Q B x) g : IsSubspaceConvolution Q (B.map g.1.toLinearMap) (a.actOnFiltration2 g x) := by
  induction h with
  | bot => simpa [show a.actOnFiltration2 g 0 = 0 from map_filtration_zero _ _] using bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, filtration_action_convolution,
      Q.vector_equivariant g d (ne_zero_of_not_mem_subspace hd)]
    exact ih.step fun hm ↦ hd (by simp_all)

theorem center_fixed_of_eventually_fixed (h : IsSubspaceConvolution Q B x) {g} (hg : ∀ v ∈ B, g.1 v = v) : a.actOnFiltration2 g x = x := by
  induction h with
  | bot => exact map_filtration_zero _ _
  | @step B x d h hd ih =>
    rw [filtration_action_convolution, Q.vector_equivariant g d (ne_zero_of_not_mem_subspace hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw ↦ hg w (mem_sup_right hw)]

/-- Derives a lower bound on a pairing from the individual bounds for the constituent filtrations. -/
theorem lower_bound_le_inner_prod (h : IsSubspaceConvolution Q B x) {t} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ conePairing ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [finrank_line_sup_of_not_mem hd]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (ne_zero_of_not_mem_subspace hd),
      ih fun w hw ↦ ht w (mem_sup_right hw), pairing_sum_le_pairing_box ξ (Q.F d) x]

theorem coordinate_inner_prod_subspace_nonneg (h : IsSubspaceConvolution Q B x) (hd : d ≠ 0) : 0 ≤ conePairing (Q.F d) x := by
  simpa using h.lower_bound_le_inner_prod fun w _ hw ↦ coordinate_inner_prod_nonneg Q hd hw

variable (hQ : Q.HasNonpositivePairingOnFixedTail)
include hQ
theorem mul_eq_zero_of_ne (h : IsSubspaceConvolution Q B x) (hd : d ∉ B) : conePairing (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.coordinate_inner_prod_subspace_nonneg (ne_zero_of_not_mem_subspace hd))
  obtain ⟨g, hg, hTailIndexCondition⟩ := exists_translate_dist_sq_eq_two_norm_sq hd
  rw [← hg, ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← a.filtration_action_one2 x, ← mul_inv_cancel g, a.filtration_action_mul2]
  exact (isometric_hom_map_innerProd_eq _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [hTailIndexCondition] with n hn using (h.map g⁻¹).center_fixed_of_eventually_fixed hn

theorem radial_norm_sq_eq_weighted_rank_sum (h : IsSubspaceConvolution Q B x) : radialNorm x ^ 2 = subquotientSystem Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [radial_norm_sq_box, ih, vector_realization_norm_eq Q (ne_zero_of_not_mem_subspace hd), h.mul_eq_zero_of_ne hQ hd, finrank_line_sup_of_not_mem hd]
    ring

private theorem subspace_conv_eq_of_line_pairing_ge (h : IsSubspaceConvolution Q B x) (lines : ∀ u ∈ B, u ≠ 0 → subquotientSystem Q ≤ conePairing x (Q.F u))
    (h' : IsSubspaceConvolution Q B y) : x = y :=
  ConeCalculus.eq_of_norm_sq_sum_le_pairing (by linarith [h'.lower_bound_le_inner_prod lines, h.radial_norm_sq_eq_weighted_rank_sum hQ, h'.radial_norm_sq_eq_weighted_rank_sum hQ])

theorem norm_sq_le_inner_prod_of_mem_subspace (h : IsSubspaceConvolution Q B x) : ∀ d ∈ B, d ≠ 0 → subquotientSystem Q ≤ conePairing x (Q.F d) := by
  induction' hn : finrank (ZMod p) B using Nat.strong_induction_on with n ih generalizing B x
  intro w hw hw0
  cases h with
  | bot => simp_all
  | @step B x v h hv =>
  have := h.fin
  have hv0 := ne_zero_of_not_mem_subspace hv
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrank_line_sup_of_not_mem hv]
    linarith
  have key : ∀ u Y, u ≠ 0 → subquotientSystem Q ≤ conePairing Y (Q.F w) → subquotientSystem Q ≤ conePairing (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY ↦ by
    rw [cone_pairing_comm] at hY ⊢
    linarith [pairing_sum_le_pairing_box (Q.F w) (Q.F u) Y, coordinate_inner_prod_nonneg Q hw0 hu]
  by_cases hwB : w ∈ B
  · grind
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := by aesop
  by_cases ht0 : t = 0
  · rw [ht0, add_zero, Q.vector_smul_invariant r v hr, cone_pairing_comm, ConeCalculus.pairing_left_box, vector_realization_norm_eq Q hv0]
    linarith [h.coordinate_inner_prod_subspace_nonneg hv0]
  by_cases hle : B ≤ projectiveLineSubspace t
  · obtain rfl := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    rw [subspace_conv_eq_of_line_pairing_ge hQ h (ih _ hlt h rfl) (by simpa using bot.step (Q := Q) (d := t) (by simpa using ht0)), ← Q.vector_smul_invariant r v hr,
      ← flat Q ht0 fun hm ↦ hwB (add_mem hm (mem_span_singleton_self t)), cone_pairing_comm, ConeCalculus.pairing_left_box, vector_realization_norm_eq Q hw0]
    linarith [coordinate_inner_prod_nonneg Q hw0 ht0]
  obtain ⟨w', hw', hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := exists_dual_eval_eq_one hwt
  have hφ1 := hφ ▸ one_ne_zero
  have hsup := line_sup_inf_ker_eq_of_apply_ne_zero hw' hφ1
  set D := B ⊓ LinearMap.ker φ
  have hw'D : w' ∉ D := by aesop
  have hvD : v ∉ D := by aesop
  obtain ⟨z, hz⟩ := exists_subspace_conv_of_finite Q D
  rw [subspace_conv_eq_of_line_pairing_ge hQ h (ih _ hlt h rfl) (hsup ▸ hz.step hw'D), conv_left_comm_of_inner_prod_le]
  refine key w' _ (ne_zero_of_not_mem_subspace hw'D) (ih _ ?_ (hz.step hvD) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrank_line_sup_of_not_mem hvD, ← finrank_inf_ker_add_one hw' hφ1]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left hs) (mem_sup_right ⟨ht, hφt t (mem_span_singleton_self t)⟩)
  linarith [coordinate_inner_prod_nonneg Q (ne_zero_of_not_mem_subspace hw'D) hv0, hz.coordinate_inner_prod_subspace_nonneg (ne_zero_of_not_mem_subspace hw'D),
    (hz.step hvD).mul_eq_zero_of_ne hQ (not_mem_line_sup_of_independent hw'D (hsup ▸ hv))]

theorem eq_of_same_limit_data (h : IsSubspaceConvolution Q B x) (h' : IsSubspaceConvolution Q B y) : x = y :=
  subspace_conv_eq_of_line_pairing_ge hQ h (h.norm_sq_le_inner_prod_of_mem_subspace hQ) h'

end IsSubspaceConvolution

def integratedStepPenalty (Q : PrimalDigitRealization a) B := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (IsSubspaceConvolution Q B)

theorem is_subspace_convolution_choice [FiniteDimensional (ZMod p) B] : IsSubspaceConvolution Q B (integratedStepPenalty Q B) :=
  Classical.epsilon_spec (exists_subspace_conv_of_finite Q B)

variable (hQ : Q.HasNonpositivePairingOnFixedTail)
include hQ
theorem subspace_conv_bot : integratedStepPenalty Q ⊥ = 0 := is_subspace_convolution_choice.eq_of_same_limit_data hQ .bot
theorem subspace_conv_line_sup [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    integratedStepPenalty Q (projectiveLineSubspace d ⊔ B) = Q.F d ⊞₂ integratedStepPenalty Q B := is_subspace_convolution_choice.eq_of_same_limit_data hQ (is_subspace_convolution_choice.step hd)
theorem subspace_conv_span_singleton (hd : d ≠ 0) : integratedStepPenalty Q (projectiveLineSubspace d) = Q.F d := by
  simpa [subspace_conv_bot hQ] using subspace_conv_line_sup hQ (B := ⊥) (by simp_all)
theorem act_subspace_convolution (g : finitaryDigitAutomorphisms p) (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] :
    a.actOnFiltration2 g (integratedStepPenalty Q B) = integratedStepPenalty Q (B.map g.1.toLinearMap) := (is_subspace_convolution_choice.map g).eq_of_same_limit_data hQ is_subspace_convolution_choice
theorem norm_sq_subspace_conv_eq_mul_finrank [FiniteDimensional (ZMod p) B] :
    radialNorm (integratedStepPenalty Q B) ^ 2 = subquotientSystem Q * finrank (ZMod p) B := is_subspace_convolution_choice.radial_norm_sq_eq_weighted_rank_sum hQ
theorem inner_prod_subspace_sub_rank_mono [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    conePairing ξ (integratedStepPenalty Q C) - t * finrank (ZMod p) C ≤ conePairing ξ (integratedStepPenalty Q B) - t * finrank (ZMod p) B := by
  refine finite_subspace_induction_on_span (P := fun D ↦ _ ≤ conePairing ξ (integratedStepPenalty Q D) - t * finrank (ZMod p) D) le le_rfl fun D d boxBoundB hAdjoinWitness basisIndexDecidableEq ih ↦ ?_
  have := finiteDimensional_of_le boxBoundB
  rw [subspace_conv_line_sup hQ basisIndexDecidableEq, finrank_line_sup_of_not_mem basisIndexDecidableEq]
  linarith [pairing_sum_le_pairing_box ξ (Q.F d) (integratedStepPenalty Q D), ht d hAdjoinWitness (ne_zero_of_not_mem_subspace basisIndexDecidableEq)]
theorem inner_prod_subspace_eq_of_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    conePairing (integratedStepPenalty Q C) (integratedStepPenalty Q B) = subquotientSystem Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (is_subspace_convolution_choice (B := B)).norm_sq_le_inner_prod_of_mem_subspace hQ
  linarith [inner_prod_subspace_sub_rank_mono hQ le lines, cone_pairing_self (integratedStepPenalty Q B), norm_sq_subspace_conv_eq_mul_finrank hQ (B := B),
    (is_subspace_convolution_choice (B := C)).lower_bound_le_inner_prod fun u hu u0 ↦ lines u (le hu) u0, cone_pairing_comm (integratedStepPenalty Q C) (integratedStepPenalty Q B)]
open ValuedFiltration in
theorem supported_conv_compatible_of_basis {n n' : M.F} (h : IsOppositeFiltration n n') (hk : ∀ i, IsSplitAlongFiltration n n' (Q.F (e p i)))
    (s : Finset ℕ) : IsSplitAlongFiltration n n' (integratedStepPenalty Q (tensorFunctional p s)) := by
  induction s using Finset.induction_on with
  | empty => simp [supported_empty_eq_bot, subspace_conv_bot hQ, h.is_split_along_iff_pairing_sum_zero]
  | insert i s hi ih =>
    rw [supported_insert_eq_line_sup, subspace_conv_line_sup hQ (basis_mem_supported_iff.not.2 hi)]
    exact h.is_split_along_box (hk i) ih
omit hQ in
theorem line_compatible_of_lifted_relation {G} (h : Q.IsParallelCompatible G) i : G.IsParallelToDigitBasis 0 (Q.F (e p i)) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact h.1
  let g := finitaryBasisSwap p 1 i
  have ⟨e0, s0, e1⟩ : g.1 (e p 0) = e p 0 ∧ contragredientAction g (coordinateCovector p 0) = coordinateCovector p 0 ∧ g.1 (e p 1) = e p i := by
    simp [g, finitaryBasisSwap, Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm]
  show ValuedFiltration.IsSplitAlongFiltration (G.F _) (G.H _) _
  rw [← e0, ← s0, ← e1, ← G.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← G.covector_equivariant g _ (coordinate_covector_is_finite 0),
    ← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 1)]
  exact (isometric_hom_preserves_convolution _ _).2 h.2

end
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V' : N.F}

section
variable {V : M.F} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c V V')
include h
theorem inner_prod_map_opposite_shift x : conePairing (c.actOnFiltration2 x) V' = -conePairing x V := by
  linarith [(h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (h.pairwise_split x), h.cone_pairing_eq_joint_moment x]
theorem inner_prod_map_shift_eq_sub x y : conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 y ⊞₂ V') = conePairing (c.actOnFiltration2 x) (c.actOnFiltration2 y) - conePairing x V := by
  linarith [h.opposite_pairs.symm.pairing_sum_le_pairing_box (h.pairwise_split y).symm (h.pairwise_split x).symm, inner_prod_map_opposite_shift h x]
open ValuedFiltration in
/-- A shift along the image of an opposite filtration preserves the opposite pair and the compatibility of the shifted image. -/
theorem shift_preserves_opposite_compatibility {n n' x : M.F} (ho : IsOppositeFiltration n n') (hV : IsSplitAlongFiltration n n' V)
    (hx : IsSplitAlongFiltration n n' x) :
    IsOppositeFiltration (c.actOnFiltration2 n) (c.actOnFiltration2 n') ∧ IsSplitAlongFiltration (c.actOnFiltration2 n) (c.actOnFiltration2 n') (c.actOnFiltration2 x ⊞₂ V') := by
  obtain ⟨o, -, eventually_base_compatible_with_extension⟩ := reduction_preserves_compatible_opposites h ho hV
  exact ⟨o, o.is_split_along_box (map_parallel_and_pairing_eq c o hx).1 eventually_base_compatible_with_extension⟩

end

variable {p : ℕ} [Fact p.Prime] {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {Q : PrimalDigitRealization a} (hQ : Q.HasNonpositivePairingOnFixedTail) {E B B' C : CoordinateSubspace p}
  [FiniteDimensional (ZMod p) E] (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel c (integratedStepPenalty Q E) V') {u v : DigitVector p} {φ ψ : DigitCovector p}
include hQ h
theorem norm_sq_shift_eq_rank_difference (le : B ≤ E) :
    radialNorm (c.actOnFiltration2 (integratedStepPenalty Q B) ⊞₂ V') ^ 2 = subquotientSystem Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [radial_norm_sq_box, rank_morphism_filtration_norm, (opposite_box_norm_pairing_dist h.opposite_pairs).1, rank_morphism_filtration_norm, norm_sq_subspace_conv_eq_mul_finrank hQ, norm_sq_subspace_conv_eq_mul_finrank hQ, inner_prod_map_opposite_shift h, inner_prod_subspace_eq_of_le hQ le]
  ring
/-- Bounds the pairing of shifted subspace images from below by the corresponding inclusion and exclusion expression in their dimensions. -/
theorem shifted_subspace_inner_prod_ge_rank (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    subquotientSystem Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      conePairing (c.actOnFiltration2 (integratedStepPenalty Q B) ⊞₂ V') (c.actOnFiltration2 (integratedStepPenalty Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  have o := h.opposite_pairs.symm
  have hy := (h.pairwise_split (integratedStepPenalty Q B')).symm
  rw [cone_pairing_comm, o.pairing_sum_le_pairing_box (h.pairwise_split _).symm (o.is_split_along_box hy o.is_split_along_opposite_left), cone_pairing_comm _ (c.actOnFiltration2 (integratedStepPenalty Q B)), inner_prod_map_shift_eq_sub h,
    cone_pairing_comm _ V', o.pairing_sum_le_pairing_box hy o.is_split_along_opposite_left, cone_pairing_self, (opposite_box_norm_pairing_dist h.opposite_pairs).1, rank_morphism_filtration_norm, cone_pairing_comm V', inner_prod_map_opposite_shift h,
    norm_sq_subspace_conv_eq_mul_finrank hQ, inner_prod_subspace_eq_of_le hQ le, inner_prod_subspace_eq_of_le hQ le']
  linarith [pairing_le_rank_morphism_pairing c (integratedStepPenalty Q B) (integratedStepPenalty Q B'), inner_prod_subspace_eq_of_le hQ hC, cone_pairing_comm (integratedStepPenalty Q C) (integratedStepPenalty Q B),
    inner_prod_subspace_sub_rank_mono hQ hC' (ξ := integratedStepPenalty Q B) (t := 0) fun u _ u0 ↦
      (cone_pairing_comm _ _).trans_ge ((is_subspace_convolution_choice (B := B)).coordinate_inner_prod_subspace_nonneg u0)]
open LinearMap in
theorem coordinate_opposite_shifted_kernel (hu : u ∈ E) (hφ : φ u ≠ 0) :
    ValuedFiltration.IsOppositeFiltration (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V') := by
  rw [← line_sup_inf_ker_eq_of_apply_ne_zero hu hφ, subspace_conv_line_sup hQ (by simp_all : u ∉ E ⊓ ker φ)] at h
  unfold ValuedFiltration.IsOppositeFiltration
  rw [← h.opposite_pairs.symm.box_assoc_of_split_along (h.pairwise_split _).symm (h.pairwise_split _).symm, ← map_box_eq_of_pairing_le c]
  · exact h.opposite_pairs
  simp only [conePairing, rank_morphism_filtration_norm, h.model_dist_eq_of_pairing_add (pairing_box_self_add _ _), le_refl]
/-- An incidence configuration gives two vanishing pairings, one with the second coordinate image and one with the shifted kernel filtration. -/
theorem inner_prod_zero_of_kernel_incidence (hu : u ∈ E) (statusFlagWeight : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (Q.F v)) = 0 ∧
      conePairing (c.actOnFiltration2 (Q.F u)) (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have hl := (span_singleton_le_iff_mem u (E ⊓ LinearMap.ker ψ)).2 ⟨hu, h₀⟩
  have h1 := inner_prod_subspace_eq_of_le hQ hl
  have h2 := inner_prod_subspace_eq_of_le hQ (hl.trans inf_le_left)
  rw [subspace_conv_span_singleton hQ u0] at h1 h2
  have := (coordinate_opposite_shifted_kernel hQ h statusFlagWeight h₁).pairing_opposite_add_nonpos (c.actOnFiltration2 (Q.F u))
  rw [inner_prod_map_shift_eq_sub h] at this ⊢
  constructor <;> linarith [pairing_le_rank_morphism_pairing c (Q.F u) (integratedStepPenalty Q (E ⊓ LinearMap.ker ψ)),
    (coordinate_inner_prod_nonneg Q u0 fun e : v = 0 ↦ h₁ (e ▸ map_zero ψ)).trans (pairing_le_rank_morphism_pairing c (Q.F u) (Q.F v))]
open LinearMap in
/-- Under the incidence hypotheses, shifted kernel filtrations are orthogonal and convolve to the shifted intersection filtration. -/
theorem kernel_shift_conv_eq_inter (hu : u ∈ E) (statusFlagWeight : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V')
             (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V') = 0 ∧
      (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker φ)) ⊞₂ V') ⊞₂
          (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V') =
        c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ ⊓ ker φ)) ⊞₂ V' := by
  have h1 : E ⊓ ker φ ≤ E := inf_le_left
  have h2 : E ⊓ ker ψ ≤ E := inf_le_left
  have h3 : E ⊓ ker ψ ⊓ ker φ ≤ E := inf_le_left.trans h2
  have h4 := inf_le_inf_right (ker φ) h2
  have lo := shifted_subspace_inner_prod_ge_rank hQ h h1 h2 h4 inf_le_left
  have a1 := shifted_subspace_inner_prod_ge_rank hQ h h3 h1 le_rfl h4
  have a2 := shifted_subspace_inner_prod_ge_rank hQ h h3 h2 le_rfl inf_le_left
  have n1 := norm_sq_shift_eq_rank_difference hQ h h3
  have n2 := norm_sq_shift_eq_rank_difference hQ h h1
  have n3 := norm_sq_shift_eq_rank_difference hQ h h2
  have hs := (coordinate_opposite_shifted_kernel hQ h hu hφ).pairing_opposite_add_nonpos (c.actOnFiltration2 (integratedStepPenalty Q (E ⊓ ker ψ)) ⊞₂ V')
  have h0 := (inner_prod_zero_of_kernel_incidence hQ h hu statusFlagWeight (fun e ↦ hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [finrank_inf_ker_add_one hu hφ, finrank_inf_ker_add_one (show u ∈ E ⊓ ker ψ by simp_all) hφ] at lo a1 a2 n1 n2 n3
  rw [cone_pairing_comm] at h0
  rw [h0, zero_add, cone_pairing_comm] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (ConeCalculus.eq_box_of_norm_sq_and_pairing_bounds (n1.trans_le ?_) ?_).symm⟩ <;> rw [radial_norm_sq_box] <;> linarith
end Shukta.DigitFiltrations.Top
end
end
end
end

section
section
@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone ValuedFiltration
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

namespace Top
open RankedSubspaceSystem hiding SubspaceSystemAction
open LinearMap (ker ker_smul)
open DigitRealizationLemmas (coordinate_covector_basis_self_ne_zero)

/-- Packages stagewise shifted embeddings and an equivariant ultralimit used to construct the dual filtrations. -/
structure EquivariantLimitData (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (Q : PrimalDigitRealization O.a) where
  N : ℕ → RankedSubspaceSystem.{0} K
  c : ∀ n, RankPreservingSubspaceMorphism O.M (N n)
  V' : ∀ n, (N n).F
  transportByMap : ∀ n, IsAsymptoticFiltrationModel (c n) (integratedStepPenalty Q (A p n)) (V' n)
  Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)
  U : LatticeUltralimit (hyperfilter ℕ) N Ω.M
  commutes_with_action : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    let d := U.inducedRankedMorphism c
    d.gradedTarget ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι (d.gradedTarget ι S)
  act_shifted_ultralimit : ∀ g x,
    let shift (y : ℕ → O.M.F) n := (c n).actOnFiltration2 (y n) ⊞₂ V' n
    IsUltrafilterTight (hyperfilter ℕ) (shift x) →
      Ω.a.actOnFiltration2 g (U.filtrationUltralimit (shift x)) =
        U.filtrationUltralimit (shift fun n ↦ O.a.actOnFiltration2 g (x n))

variable {O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)} {Q : PrimalDigitRealization O.a}
theorem nonempty_equivariant_limit_data (hQ : Q.HasNonpositivePairingOnFixedTail) : Nonempty (EquivariantLimitData O Q) := by
  classical
  let S n := partitionStabilizer (A p n)
  let a n := O.a.comp (S n).subtype
  have fix n (g : S n) : (a n).actOnFiltration2 g (integratedStepPenalty Q (A p n)) = integratedStepPenalty Q (A p n) := by
    rw [SubspaceSystemAction.filtration_action_comp, act_subspace_convolution hQ]
    exact congrArg (integratedStepPenalty Q) (map_subspace_eq_of_mem_stabilizer g.2)
  choose N c V' b hc using fun n ↦
    exists_equivariant_asymptotic_model O.M (integratedStepPenalty Q (A p n))
      ⟨(a n).toSubspaceSystemAction, (a n).subspaceRank⟩ (fix n)
  have mass n := (c n).totalValuation.trans O.one
  obtain ⟨M, ⟨W⟩⟩ := exists_ranked_system_ultralimit (hyperfilter ℕ) N mass
  obtain ⟨U, cls, -⟩ := W.exists_ultralimit_realization mass
  have hg (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g ∈ S n :=
    Nat.hyperfilter_le_atTop (eventually_mem_initial_span_stabilizer g)
  let bn n : SubspaceSystemAction (S n) (N n) := ⟨(b n).toSubspaceSystemAction, (b n).subspaceRank⟩
  obtain ⟨B, hB⟩ := W.exists_equivariant_group_action mass S hg bn
  refine ⟨⟨N, c, V', fun n ↦ (hc n).1, ⟨M, B, W.totalValuation mass⟩, U, ?_, ?_⟩⟩
  · intro g ι _ T
    change U.inducedValuation _ = (B.hom g).app ι (U.inducedValuation _)
    simp only [cls]
    exact hB g ι _ _ ((hg g).mono fun n hn ↦ ⟨hn, (hc n).2.1 ⟨g, hn⟩ ι T⟩)
  · intro g x shift hx
    let π n : S n := if h : g ∈ S n then ⟨g, h⟩ else 1
    refine (U.action_ultraproduct_filtration (b := ⟨B.toSubspaceSystemAction, B.subspaceRank⟩)
      (φ := fun n ↦ (b n).hom (π n)) (fun n ↦ (b n).subspaceRank (π n)) ?_ hx).trans
      ((U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr ?_)
    · intro T
      simpa only [cls] using (hB g Unit T _ ((hg g).mono fun n hn ↦ ⟨hn, by simp [π, hn, bn]⟩)).symm
    · refine (hg g).mono fun n hn ↦ ?_
      change (b n).actOnFiltration2 (π n) ((c n).actOnFiltration2 (x n) ⊞₂ V' n) = _
      rw [show π n = ⟨g, hn⟩ by simp [π, hn],
        RankedSubspaceSystem.SubspaceSystemAction.filtration_action_convolution, (hc n).2.2.1]
      exact congrArg (· ⊞₂ V' n) (ValuedFiltration.ext (funext fun t ↦
        ((hc n).2.1 ⟨g, hn⟩ Unit ((x n).step t)).symm))

namespace EquivariantLimitData
variable (T : EquivariantLimitData O Q)
def d : EquivariantRankMorphism O.a T.Ω.a := ⟨T.U.inducedRankedMorphism T.c, T.commutes_with_action⟩
def low (φ : DigitCovector p) n := (T.c n).actOnFiltration2 (integratedStepPenalty Q (A p n ⊓ ker φ)) ⊞₂ T.V' n
def H φ := T.U.filtrationUltralimit (T.low φ)
theorem map_filtration_eq_ultralimit_images (x : O.M.F) : T.d.actOnFiltration2 x = T.U.filtrationUltralimit fun n ↦ (T.c n).actOnFiltration2 x := T.U.induced_morphism_filtration_eq T.c x
private theorem ultralimit_admissible_stage_image x : IsUltrafilterTight (hyperfilter ℕ) fun n ↦ (T.c n).actOnFiltration2 x :=
  LatticeUltralimit.ultrafilter_bounded_morphism_filtration T.c x
private theorem inner_prod_ultralimit_eq_zero {x y : ∀ n, (T.N n).F} (hx : IsUltrafilterTight (hyperfilter ℕ) x)
    (hy : IsUltrafilterTight (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, conePairing (x n) (y n) = 0) :
    conePairing (T.U.filtrationUltralimit x) (T.U.filtrationUltralimit y) = 0 :=
  tendsto_nhds_unique_of_eventuallyEq ((T.U.subspaceLatticeUltraproduct Unit).ultralimit_extensionality hx hy)
    tendsto_const_nhds (Nat.hyperfilter_le_atTop h)
variable (hQ : Q.HasNonpositivePairingOnFixedTail) {u v : DigitVector p} {φ ψ : DigitCovector p}
include hQ
theorem coordinate_opposite_shifted_kernel (h : φ u ≠ 0) : ∀ᶠ n in atTop, IsOppositeFiltration ((T.c n).actOnFiltration2 (Q.F u)) (T.low φ n) :=
  (eventually_mem_initial_coordinate_span u).mono fun n hn ↦ Top.coordinate_opposite_shifted_kernel hQ (T.transportByMap n) hn h
theorem ultralimit_admissible_shifted_kernel (h : φ ≠ 0) : IsUltrafilterTight (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by simpa [Ne, LinearMap.ext_iff] using h
  refine .tight_of_eventually_fixed_slope_measure (μ := (Q.F u).slopeMeasure.map Neg.neg) (Nat.hyperfilter_le_atTop ((T.coordinate_opposite_shifted_kernel hQ hu).mono fun n hn ↦ ?_))
  rw [hn.slopeMeasure, (T.c n).morphism_filtration_slope_measure]
theorem inner_prod_zero_of_kernel_incidence (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (T.d.actOnFiltration2 (Q.F u)) (T.d.actOnFiltration2 (Q.F v)) = 0 ∧ conePairing (T.d.actOnFiltration2 (Q.F u)) (T.H ψ) = 0 := by
  have ev := ((eventually_mem_initial_coordinate_span u).and (eventually_mem_initial_coordinate_span v)).mono fun n hn ↦
    Top.inner_prod_zero_of_kernel_incidence hQ (T.transportByMap n) hn.1 hn.2 u0 h₀ h₁
  simp only [map_filtration_eq_ultralimit_images]
  exact ⟨inner_prod_ultralimit_eq_zero T (ultralimit_admissible_stage_image T _) (ultralimit_admissible_stage_image T _) (ev.mono fun _ h ↦ h.1),
    inner_prod_ultralimit_eq_zero T (ultralimit_admissible_stage_image T _) (T.ultralimit_admissible_shifted_kernel hQ (by aesop)) (ev.mono fun _ h ↦ h.2)⟩
/-- The coordinate images and limiting shifted kernels form a projective pair. -/
theorem is_projective_pair_of_kernel_limits :
    IsProjectiveDigitRealization T.Ω.a (fun v ↦ T.d.actOnFiltration2 (Q.F v)) T.H := by
  let L := T.U.subspaceLatticeUltraproduct Unit
  let u := e p 0
  let v := e p 1
  let φ := coordinateCovector p 0
  let ψ := coordinateCovector p 1
  have u0 : u ≠ 0 := digit_basis_vector_ne_zero 0
  have hu : ψ u = 0 := by simp [ψ, u]
  have hv : ψ v ≠ 0 := coordinate_covector_basis_self_ne_zero 1
  have pair := T.inner_prod_zero_of_kernel_incidence hQ u0 hu hv
  have kernels (θ : DigitCovector p) (hθ : θ u ≠ 0) :
      conePairing (T.H θ) (T.H ψ) = 0 ∧ T.H θ ⊞₂ T.H ψ =
        L.filtrationUltralimit (fun n ↦
          (T.c n).actOnFiltration2 (integratedStepPenalty Q (A p n ⊓ ker ψ ⊓ ker θ)) ⊞₂ T.V' n) := by
    have ev := ((eventually_mem_initial_coordinate_span u).and (eventually_mem_initial_coordinate_span v)).mono
      fun n hn ↦ Top.kernel_shift_conv_eq_inter hQ (T.transportByMap n) hn.1 hn.2 hθ hu hv
    have ht := T.ultralimit_admissible_shifted_kernel hQ (mt (congrArg (· u)) hθ)
    have hs := T.ultralimit_admissible_shifted_kernel hQ (coordinate_covector_is_finite 1).1
    exact ⟨inner_prod_ultralimit_eq_zero T ht hs (ev.mono fun _ h ↦ h.1),
      (L.filtration_ultralimit_box ht hs).2.symm.trans
        (L.filtration_ultralimit_congr (Nat.hyperfilter_le_atTop (ev.mono fun _ h ↦ h.2)))⟩
  have base := kernels φ (coordinate_covector_basis_self_ne_zero 0)
  -- A vanishing pairing of the images makes the rank morphism preserve this box.
  have mapBox {x y : DigitVector p} {θ : DigitCovector p}
      (x0 : x ≠ 0) (hx : θ x = 0) (hy : θ y ≠ 0) :
      T.d.actOnFiltration2 (Q.F x ⊞₂ Q.F y) =
        T.d.actOnFiltration2 (Q.F x) ⊞₂ T.d.actOnFiltration2 (Q.F y) :=
    map_box_eq_of_pairing_le T.d.toRankPreservingSubspaceMorphism
      ((T.inner_prod_zero_of_kernel_incidence hQ x0 hx hy).1.le.trans
        (coordinate_inner_prod_nonneg Q x0 fun e ↦ hy ((congrArg θ e).trans (map_zero θ))))
  exact {
    vector_equivariant := fun g w hw ↦ by simp [← T.d.filtration_map_commutes_with_action, Q.vector_equivariant g w hw]
    covector_equivariant := fun g θ hθ ↦ by
      refine (T.act_shifted_ultralimit g _ (T.ultralimit_admissible_shifted_kernel hQ hθ.1)).trans
        (L.filtration_ultralimit_congr ?_)
      refine Eventually.mono (Nat.hyperfilter_le_atTop (eventually_mem_initial_span_stabilizer g)) fun n hn ↦ ?_
      simp [low, act_subspace_convolution hQ, map_inf_ker_of_mem_stabilizer hn]
    vector_smul_invariant := fun c w h ↦ by simp [Q.vector_smul_invariant c w h]
    covector_smul_invariant := fun c θ h ↦
      congrArg T.U.filtrationUltralimit (funext fun n ↦ by simp [low, ker_smul θ c h])
    mean := (T.d.toRankPreservingSubspaceMorphism.morphism_filtration_first_moment _).trans Q.mean
    opposite_pairs := by
      rw [T.map_filtration_eq_ultralimit_images]
      exact L.opposite_ultraproduct_of_eventually (ultralimit_admissible_stage_image T _)
        (T.ultralimit_admissible_shifted_kernel hQ (coordinate_covector_is_finite 0).1)
        (Nat.hyperfilter_le_atTop (T.coordinate_opposite_shifted_kernel hQ (by simp)))
    basis_vector_pairing_zero := pair.1
    basis_vector_dual_pairing_zero := pair.2
    basis_dual_pairing_zero := base.1
    vector_basis_shear_box := by
      rw [← mapBox (θ := coordinateCovector p 1 - coordinateCovector p 0)
        (fun h ↦ by simpa using congrArg (coordinateCovector p 0) h) (by simp) (by simp),
        ← mapBox u0 hu hv, Q.vector_basis_shear_box]
    dual_basis_shear_box := by
      have k : ker ψ ⊓ ker (φ + ψ) = ker ψ ⊓ ker φ := by
        ext z
        simp +contextual
      rw [(kernels (φ + ψ) (by simp [φ, ψ, u])).2, base.2]
      simp only [inf_assoc, k] }
end EquivariantLimitData
end Top

open ProjectiveDigitRealization _root_.Shukta.DigitFiltrations.Top

theorem PrimalDigitRealization.exists_extend_lines_to_projective_pair (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (Q : PrimalDigitRealization O.a) (hQ : Q.HasNonpositivePairingOnFixedTail) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (P : ProjectiveDigitRealization O'.a),
      (∀ v ≠ 0, P.F v = d.actOnFiltration2 (Q.F v)) ∧
      ∀ G : ProjectiveDigitRealization O.a, Q.IsParallelCompatible G → ∃ G' : ProjectiveDigitRealization O'.a, d.RelatesRealizations G G' ∧ AreCompatibleRealizations G' P := by
  obtain ⟨T⟩ := nonempty_equivariant_limit_data (O := O) hQ
  let d := T.d
  refine ⟨T.Ω, d, (T.is_projective_pair_of_kernel_limits hQ).linearProductPullback, fun _ _ ↦ rfl, fun G hG ↦ ?_⟩
  have lines := line_compatible_of_lifted_relation hG
  have ho := G.opposite_pairs
  have supported := supported_conv_compatible_of_basis hQ ho lines
  have stage i n := shift_preserves_opposite_compatibility (T.transportByMap n) ho
    (supported (Finset.range n))
    (x := integratedStepPenalty Q (A p n ⊓ LinearMap.ker (coordinateCovector p i)))
    (by rw [supported_inf_coord_ker]; exact supported _)
  have o := T.U.opposite_ultraproduct_morphism_eventually T.c (.of_forall fun n ↦ (stage 0 n).1)
  have split i : IsSplitAlongFiltration (T.d.actOnFiltration2 (G.f 0)) (T.d.actOnFiltration2 (G.h 0))
      (T.H (coordinateCovector p i)) := by
    rw [T.map_filtration_eq_ultralimit_images, T.map_filtration_eq_ultralimit_images]
    exact AtomlessApproximation.compatible_filtration_ultralimit (T.U.subspaceLatticeUltraproduct Unit)
      (T.ultralimit_admissible_stage_image _) (T.ultralimit_admissible_stage_image _)
      (T.ultralimit_admissible_shifted_kernel hQ (coordinate_covector_is_finite i).1)
      (fun n ↦ (stage i n).1) fun n ↦ (stage i n).2
  have parallel i := (map_parallel_and_pairing_eq _ o (lines i)).1
  exact ⟨G.map d o, ⟨rfl, rfl⟩, AreCompatibleRealizations.symm ⟨parallel 0, split 0, parallel 1, split 1⟩⟩
end Shukta.DigitFiltrations
end
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveComparison
open MetricCone CompleteCAT0Space ProjectiveDigitRealization
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {X Y Z : ProjectiveDigitRealization a}
theorem onePoint_zero_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := nofun
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := by simp
theorem onePoint_infty_ne_one : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := nofun
theorem standard_line_zero_eq_basis : projectiveDigitVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveDigitVector]
theorem projective_vector_one : projectiveDigitVector ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by simp [projectiveDigitVector]
theorem projective_functional_one : projectiveDigitCovector ((1 : ZMod p) : OnePoint (ZMod p)) = coordinateCovector p 0 - coordinateCovector p 1 := by
  simp [projectiveDigitCovector]
theorem dual_projective_zero_eq_second (X : ProjectiveDigitRealization a) :
    X.H (projectiveDigitCovector ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  simpa [projectiveDigitCovector, neg_one_smul (ZMod p) (coordinateCovector p 1)] using covector_smul_invariant X (-1) (coordinateCovector p 1)
/-- A single group element sends three distinct projective directions to any other three distinct directions in every configuration. -/
theorem exists_act_projective_triple {s t u s' t' u'} (h₁ : s ≠ t) (h₂ : s ≠ u)
    (h₃ : t ≠ u) (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : finitaryDigitAutomorphisms p, ∀ X : ProjectiveDigitRealization a,
      a.actOnFiltration2 g (X.projectivePointFiltration s) = X.projectivePointFiltration s' ∧ a.actOnFiltration2 g (X.projectivePointFiltration t) = X.projectivePointFiltration t' ∧
        a.actOnFiltration2 g (X.projectivePointFiltration u) = X.projectivePointFiltration u' := by
  rcases finitaryDigitAutomorphisms.exists_finitary_projective_triple_map h₁ h₂ h₃ h₁' h₂' h₃' with ⟨g, -, π, rfl, rfl, rfl, -, -, hg⟩
  choose a q hq f using hg
  choose r hr e using a
  use g
  simp_all [↓act_projective_midpoint_eq, vector_smul_invariant, covector_smul_invariant, projectivePointFiltration]
theorem filtration_action_convolution g x y : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y := by
  apply map_filtration_convolution
theorem action_preserves_filtration_pairing g x y : conePairing (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = conePairing x y := by apply isometric_hom_map_innerProd_eq

theorem inner_prod_projective_lines_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration t) = -basisVectorPairing X Y / 2 := by
  classical simp [h.projective_pairing_eq_if, hst]
theorem line_compatible_with_first_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : FlatLocus (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration s) := by
  classical simp [FlatLocus, h.projective_pairing_eq_if, hst, neg_div]
theorem line_compatible_with_second_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : FlatLocus (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration t) :=
  (line_compatible_with_first_of_ne h hst.symm).symm
/-- States that for each fixed first projective direction, the convolution is constant over the other directions. -/
def IsOffDiagonalConvConstant (Z X : ProjectiveDigitRealization a) :=
  ∀ s t u, s ≠ t → s ≠ u → Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration u
/-- A bound on the negative pairing with the third line forces equality of the corresponding off diagonal convolutions. -/
theorem off_diagonal_conv_eq_of_pairing_le (h : AreCompatibleRealizations Z X) {s t u} (hst : s ≠ t) (hThirdDirectionNe : s ≠ u)
    (hN : -conePairing (X.projectivePointFiltration u) (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t) ≤ (basisVectorPairing Z X - basisVectorPairing X X) / 2) :
    Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration u := by
  have o := projective_point_filtrations_opposite X hst.symm
  have l := (h.point_filtrations_mem_parallel_set hst.symm).2
  have k := projective_point_filtrations_opposite X hThirdDirectionNe
  nth_rw 2 [← o.box_box_opposite_cancel l]
  symm
  apply k.box_box_opposite_cancel
  apply k.mem_parallel_set_of_pairing_add_nonneg
  rw [cone_pairing_comm] at *
  rw [o.pairing_sum_le_pairing_box l o.is_split_along_opposite_right, cone_pairing_comm, h.inner_midpoint_eq_half_of_compatible, inner_prod_projective_lines_of_ne X.realizations_compatible_self hst]
  linarith
theorem IsOffDiagonalConvConstant.dual_isDominated (h : IsOffDiagonalConvConstant Z X) : IsOffDiagonalConvConstant Z.dual_isDominated X.dual_isDominated := fun s t u x y ↦ by
  cases @exists_gl_dual_projective_point K _ p _
  simp_all
  apply h
  simpa
  simpa
end Shukta.DigitFiltrations.ProjectiveComparison
end
end
end

section
@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveComparison
open MetricCone ProjectiveDigitRealization DigitRealizationLemmas
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {X Z : ProjectiveDigitRealization a}

theorem line_compatible_with_half_span_pair (h : AreCompatibleRealizations Z X) (s) {c : ℝ≥0} :
    FlatLocus (c • X.V) (c • X.V') (Z.projectivePointFiltration s) :=
  (X.plane_filtrations_are_opposite.to_param_constraints (h.plane_parallel_set_contains_point_data s).1).flat_locus_smul_directions _

theorem half_spans_compatible_with_half_pair (h : AreCompatibleRealizations Z X) (c : ℝ≥0) :
    FlatLocus (c • X.V') (c • X.V) (c • Z.V) ∧ FlatLocus (c • X.V') (c • X.V) (c • Z.V') := by
  have k := fun s ↦ (h.plane_parallel_set_contains_point_data s).2
  have k₀ := k (0 : ZMod p)
  rw [standard_line_zero_eq_basis, dual_projective_zero_eq_second] at k₀
  constructor <;> refine (((X.plane_filtrations_are_opposite.to_param_constraints (X.plane_filtrations_are_opposite.is_split_along_box ?_ ?_)).smul c).flat_locus_smul_directions c).symm
  exacts [k₀.1, (k OnePoint.infty).1, (k OnePoint.infty).2, k₀.2]

/-- Convolves half the primal span of the first configuration with half the dual span of the second. -/
abbrev mixedSpanShift (Z X : ProjectiveDigitRealization a) := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem primal_conv_dual_eq_line_conv_shift (h : AreCompatibleRealizations Z X) (s t) :
    Z.F (projectiveDigitVector s) ⊞₂ X.H (projectiveDigitCovector t) = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t ⊞₂ mixedSpanShift Z X := by
  rw [← (Z.point_box_half_plane_eq_components s).1, ← (X.point_box_half_plane_eq_components t).2, FlatLocus.box_translate_swap_middle (Z.plane_filtrations_are_opposite.smul _)
    (X.plane_filtrations_are_opposite.symm.smul _) (line_compatible_with_half_span_pair Z.realizations_compatible_self s) (line_compatible_with_half_span_pair h.symm t) (line_compatible_with_half_span_pair h s).symm
    (line_compatible_with_half_span_pair X.realizations_compatible_self t).symm (half_spans_compatible_with_half_pair h _).1]

/-- Convolves a primal filtration at the vector with a dual filtration chosen to pair nontrivially with that vector. -/
def mixedProjectiveLine (Z X : ProjectiveDigitRealization a) d := Z.F d ⊞₂ X.H (Classical.epsilon fun φ ↦ IsFiniteNonzeroCovector p φ ∧ φ d ≠ 0)

section
variable (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X)
include hf h
theorem IsOffDiagonalConvConstant.constraintProjection {d φ φ'}
    (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ') (hd : φ d = 1) (hd' : φ' d = 1) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rcases eq_or_ne φ φ' with rfl | ne
  · rfl
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 ne
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d, (φ v - φ' v)⁻¹ • (v - φ v • d)] ![φ, φ - φ'] (Fin.forall_fin_two.2 ⟨hφ, sub_ne_zero.2 ne, (ProjectivePlanePairs.finiteCovectorSubmodule p).sub_mem hφ.2 hφ'.2⟩)
    (by simp [Fin.forall_fin_two, hd, hd', sub_ne_zero.2 hv])
  have h₀ : g.1 (e p 0) = d := (hg 0).1
  have e₁ : X.H φ = _ := (congrArg X.H (hg 0).2.symm).trans (X.covector_equivariant g (projectiveDigitCovector OnePoint.infty) (projective_covector_is_finite _)).symm
  have e₂ : X.H φ' = a.actOnFiltration2 g (X.H (projectiveDigitCovector (1 : ZMod p))) := by
    rw [X.covector_equivariant g _ (projective_covector_is_finite _), projective_functional_one]
    simpa [LinearMap.sub_comp] using congrArg X.H (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).symm
  rw [e₁, e₂, ← h₀, ← Z.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← filtration_action_convolution, ← filtration_action_convolution, ← standard_line_zero_eq_basis,
    primal_conv_dual_eq_line_conv_shift h, primal_conv_dual_eq_line_conv_shift h, hf _ _ _ onePoint_zero_ne_infty zero_ne_one']

theorem IsOffDiagonalConvConstant.mixed_line_eq_of_functional_nonzero {d φ} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) :
    mixedProjectiveLine Z X d = Z.F d ⊞₂ X.H φ := by
  have k := Classical.epsilon_spec (p := fun φ ↦ IsFiniteNonzeroCovector p φ ∧ φ d ≠ 0) ⟨φ, hφ, hd⟩
  rw [mixedProjectiveLine, ← X.covector_smul_invariant _ φ (inv_ne_zero hd), ← X.covector_smul_invariant _ _ (inv_ne_zero k.2)]
  exact hf.constraintProjection h (k.1.smul (inv_ne_zero k.2)) (hφ.smul (inv_ne_zero hd)) (by simp [k.2]) (by simp [hd])

theorem IsOffDiagonalConvConstant.mixed_line_basis_eq (i) : mixedProjectiveLine Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.mixed_line_eq_of_functional_nonzero h (coordinate_covector_is_finite i) (by simp)
def IsOffDiagonalConvConstant.sumThresholdSup : PrimalDigitRealization a where
  F := mixedProjectiveLine Z X
  vector_equivariant g d hd := by
    obtain ⟨n, hn⟩ := exists_coord_ne_zero_of_vector_ne_zero hd
    rw [hf.mixed_line_eq_of_functional_nonzero h (coordinate_covector_is_finite n) hn, filtration_action_convolution, Z.vector_equivariant g d hd, X.covector_equivariant g _ (coordinate_covector_is_finite n),
      hf.mixed_line_eq_of_functional_nonzero h ((coordinate_covector_is_finite n).contragredientAction g) (by simpa using hn)]
  vector_smul_invariant c d hc := by simp [mixedProjectiveLine, hc, Z.vector_smul_invariant c d hc]
  mean := by simp [hf.mixed_line_basis_eq h, ValuedFiltration.slope_moment_box_add, Z.mean, X.dual_realization_mean_zero (coordinate_covector_is_finite 0)]
  basis_vector_pairing_zero := by
    simp only [hf.mixed_line_basis_eq h]
    exact pairing_box_box_eq_zero_of_cross_zero Z.opposite_pairs X.opposite_pairs.symm h.1.symm Z.realizations_compatible_self.2.2.1 h.symm.2.2.2 h.2.2.1.symm X.realizations_compatible_self.2.2.2.symm
      Z.basis_vector_pairing_zero (basis_mixed_pairing_eq_zero_of_ne h zero_ne_one) (by rw [cone_pairing_comm, basis_mixed_pairing_eq_zero_of_ne h one_ne_zero]) X.basis_dual_pairing_zero
  vector_basis_shear_box := by
    have B := box_opposite_pairs_in_common_flat (X.plane_filtrations_are_opposite.symm.smul (1 / 2)) (Z.plane_filtrations_are_opposite.smul _) (half_spans_compatible_with_half_pair h _).1 (half_spans_compatible_with_half_pair h _).2
    have k' := fun s t ↦ B.2 _ ((line_compatible_with_half_span_pair h s).box (X.plane_filtrations_are_opposite.smul _) (line_compatible_with_half_span_pair X.realizations_compatible_self t)).symm
      ((line_compatible_with_half_span_pair Z.realizations_compatible_self s).box (Z.plane_filtrations_are_opposite.smul _) (line_compatible_with_half_span_pair h.symm t))
    have k : ∀ s t, s ≠ t → mixedProjectiveLine Z X (projectiveDigitVector s) ⊞₂ mixedProjectiveLine Z X (projectiveDigitVector t) = _ :=
      fun s t hst ↦ by
        rw [hf.mixed_line_eq_of_functional_nonzero h (projective_covector_is_finite t) (mt projective_covector_eval_eq_zero_iff.1 hst.symm),
          hf.mixed_line_eq_of_functional_nonzero h (projective_covector_is_finite s) (mt projective_covector_eval_eq_zero_iff.1 hst), primal_conv_dual_eq_line_conv_shift h,
          primal_conv_dual_eq_line_conv_shift h, FlatLocus.box_translate_swap_middle B.1 B.1 (k' s t) (k' t s) (k' s t) (k' t s) (mem_flat_locus_of_box_eq_zero B.1),
          (box_opposite_pairs_in_common_flat (X.projective_point_filtrations_opposite hst.symm) (Z.projective_point_filtrations_opposite hst) (line_compatible_with_second_of_ne h hst.symm)
            (line_compatible_with_first_of_ne h hst.symm)).1, box_zero_left]
    rw [← projective_vector_one, ← standard_line_zero_eq_basis]
    exact (k _ _ onePoint_infty_ne_one.symm).trans (k _ _ onePoint_zero_ne_infty).symm
end

theorem IsOffDiagonalConvConstant.le (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X) : Le X Z := by
  have hQ : ∀ i, (hf.sumThresholdSup h).F (e p i) = _ := hf.mixed_line_basis_eq h
  have hQ' : ∀ i, (hf.dual_isDominated.sumThresholdSup h.dual_isDominated).F (e p i) = Z.h i ⊞₂ X.f i := fun i ↦ (hf.dual_isDominated.mixed_line_basis_eq h.dual_isDominated i).trans (by simp)
  have c := X.realizations_compatible_self
  obtain ⟨D, hF, hH⟩ := exists_realization_of_primal_and_dual (hf.sumThresholdSup h) (hf.dual_isDominated.sumThresholdSup h.dual_isDominated)
    (hQ 0 ▸ hQ' 0 ▸ X.opposite_pairs.symm.box Z.opposite_pairs h.1.symm h.2.1.symm)
    (hQ 0 ▸ hQ' 1 ▸ pairing_box_box_eq_zero_of_cross_zero Z.opposite_pairs X.opposite_pairs.symm h.1.symm Z.realizations_compatible_self.2.2.2 h.symm.2.2.1 h.2.2.2.symm
        c.2.2.1.symm Z.basis_vector_dual_pairing_zero (basis_vector_pairing_eq_zero_of_ne h zero_ne_one) (basis_dual_pairing_eq_zero_of_ne h.symm zero_ne_one)
        (by rw [cone_pairing_comm, basis_mixed_pairing_eq_zero_of_ne c one_ne_zero]))
  have hD : ∀ i, D.f i = _ := fun i ↦ (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = _ := fun i ↦ (hH _ (coordinate_covector_is_finite i)).trans (by rw [coeff_vector_coordinate_covector, hQ'])
  exact ⟨D, IsRealizationBox.symm ⟨⟨hD 0 ▸ X.opposite_pairs.is_split_along_box h.1 c.2.1, hD' 0 ▸ X.opposite_pairs.is_split_along_box h.2.1 c.1,
    hD 1 ▸ X.opposite_pairs.is_split_along_box h.2.2.1 c.2.2.2, hD' 1 ▸ X.opposite_pairs.is_split_along_box h.2.2.2 c.2.2.1⟩,
    by rw [hD, X.opposite_pairs.symm.box_box_opposite_cancel h.1.symm], by rw [hD', X.opposite_pairs.box_box_opposite_cancel h.2.1]⟩⟩

end Shukta.DigitFiltrations.ProjectiveComparison
end
end
end

section
section
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone
variable {K : Type} [Field K]
section
open Finset OnePoint Function RankedSubspaceSystem.RankPreservingSubspaceMorphism
open Nat (succ_le_succ le_of_succ_le)

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open Classical in
/-- Evaluates the section built from filtrations indexed by all projective points over the prime field. -/
def primeFieldSection (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  projectiveConv p (Finset.univ.map (primePointEmbedding p)) (fun v ↦ z (Function.invFun (primePointEmbedding p) v)) t
/-- The norm of the prime-field section evaluated at infinity. -/
def primeFieldSectionNorm (z : OnePoint (ZMod p) → M.F) : ℝ := radialNorm (primeFieldSection z OnePoint.infty)
namespace ProjectiveDigitRealization
def star (X : ProjectiveDigitRealization a) (l : ℝ≥0) (t : OnePoint K) : M.F := primeFieldSection (fun s ↦ l • X.projectivePointFiltration s) t
def S (X : ProjectiveDigitRealization a) : ℝ := radialNorm (X.star 1 OnePoint.infty)
/-- The star norm attains the bound given by the prime minus one times the midpoint norm. -/
def IsSharpStar (X : ProjectiveDigitRealization a) : Prop :=
  radialNorm (X.star 1 OnePoint.infty) = (p - 1) * radialNorm (X.projectivePointFiltration OnePoint.infty)
/-- The section at infinity built from the vector-indexed filtrations on the standard projective line. -/
def vectorLineSection (X : ProjectiveDigitRealization a) : M.F := primeFieldSection (fun s ↦ X.F (projectiveDigitVector s)) OnePoint.infty
def thetaSeries (X : ProjectiveDigitRealization a) : ℝ := radialNorm X.vectorLineSection ^ 2
/-- Measures the distance between projective midpoint filtrations scaled by the point count and by two. -/
def scaledMidpointDistance (X L : ProjectiveDigitRealization a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.projectivePointFiltration OnePoint.infty) ((2 : ℝ≥0) • L.projectivePointFiltration OnePoint.infty)
/-- A compatible sharp family realizes the original star norm as the distance between their scaled midpoints. -/
structure HasSharpStarComparison (X P : ProjectiveDigitRealization a) : Prop where
  compat : AreCompatibleRealizations X P
  conv_triple_eq_self : P.IsSharpStar
  eq : X.S = scaledMidpointDistance X P
end ProjectiveDigitRealization

section NodeProfiles
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFun_prime_field_point_apply (s : OnePoint (ZMod p)) : Function.invFun (primePointEmbedding (K := K) p) (primePointEmbedding p s) = s := leftInverse_invFun (primePointEmbedding p).injective s

theorem map_univ_prime_field_points : (Finset.univ.map (primePointEmbedding (K := K) p)).card = p + 1 := by simp [standard_triple_card]

private theorem three_le_card_prime_field_image : 3 ≤ (univ.map (primePointEmbedding (K := K) p)).card := by
  rw [map_univ_prime_field_points]
  exact succ_le_succ (Nat.Prime.two_le Fact.out)

private theorem ProjectiveDigitRealization.midpoints_equal_norm_opposite (X : ProjectiveDigitRealization a) : IsEqualNormOppositeFamily (univ.map (primePointEmbedding p))
    (fun v ↦ X.projectivePointFiltration (invFun (primePointEmbedding p) v)) (radialNorm (X.projectivePointFiltration infty)) :=
  ⟨by simpa [invFun_prime_field_point_apply] using fun _ _ ↦ X.projective_point_filtrations_opposite,
    by simpa [invFun_prime_field_point_apply] using fun s ↦ X.norm_midpoint_eq_of_points s infty⟩

end NodeProfiles
theorem projective_norm_eq_support_norm (z : OnePoint (ZMod p) → M.F) :
    primeFieldSectionNorm z = radialNorm (complexPlaceFourierKernel p (Finset.univ.map (primePointEmbedding p)) fun v ↦ z (Function.invFun (primePointEmbedding p) v)) := (norm_projective_support_eq_section_norm
        p _ _ infty).symm

theorem projective_line_norm_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (h : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) =
    RankedSubspaceSystem.subspaceRank A)
    (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ RankedSubspaceSystem.mapFiltration φ h (z s)) = primeFieldSectionNorm z := by simp [primeFieldSectionNorm, primeFieldSection, projective_conv_map_hom, rank_hom_filtration_norm]

theorem projective_line_norm_gl (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ z (γ • s)) =
    primeFieldSectionNorm z := by
  classical
  let A := γ.map (algebraMap (ZMod p) K)
  let f := primePointEmbedding (K := K) p
  have hf s : A • f s = f (γ • s) := (OnePoint.map_smul _ γ s).symm
  unfold primeFieldSectionNorm primeFieldSection
  rw [← projective_conv_gl_action p _ _ _ A, norm_projective_conv_eq p _ _ _ infty, map_eq_image, image_comm hf,
    image_univ_of_surjective (MulAction.surjective γ), ← map_eq_image]
  apply congrArg radialNorm
  apply projective_conv_congr_nodes
  intro v hv
  obtain ⟨s, -, rfl⟩ := mem_map.1 hv
  rw [show A⁻¹ • f s = f (γ⁻¹ • s) by rw [inv_smul_eq_iff, hf, smul_inv_smul]]
  simp [f, invFun_prime_field_point_apply]

theorem projective_line_norm_prime_smul (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ (p : ℝ≥0) • z s) = p * primeFieldSectionNorm z := by
  unfold primeFieldSectionNorm primeFieldSection
  rw [norm_projective_conv_eq p _ _ _ (inverseIterate p 1 infty), ← pow_one (p : ℝ≥0), projective_conv_prime_nodes_smul]
  simp [radial_norm_smul]

theorem ProjectiveDigitRealization.star_norm_eq_projective_line_norm (X : ProjectiveDigitRealization a) : X.S = primeFieldSectionNorm X.projectivePointFiltration := by simp [S, star, primeFieldSectionNorm]

theorem ProjectiveDigitRealization.is_sharp_star_iff_star_norm_eq (X : ProjectiveDigitRealization a) : X.IsSharpStar ↔ X.S = (p - 1) * radialNorm (X.projectivePointFiltration
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem projective_line_norm_le_reduction (hM : M.totalValuation = 1) (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (z : OnePoint (ZMod p) → M.F) :
    primeFieldSectionNorm z ≤ primeFieldSectionNorm fun s ↦ d.actOnFiltration2 (z s) := norm_conv_le_norm_conv_map p _ _ _ d _

theorem projective_norm_le_add_sum_dist (hM : M.totalValuation = 1) (z z' : OnePoint (ZMod p) → M.F) :
    primeFieldSectionNorm z ≤ primeFieldSectionNorm z' + ∑ s, dist (z s) (z' s) := by
  unfold primeFieldSectionNorm radialNorm
  refine (dist_triangle _ (primeFieldSection z' infty) _).trans ?_
  rw [add_comm]
  gcongr
  refine (dist_projective_conv_le ..).trans_eq ?_
  simp [invFun_prime_field_point_apply]

/-- Equal squared norms and common off-diagonal pairings bound the square of the prime-field section norm. -/
theorem projective_norm_sq_le_constant_gram (hM : M.totalValuation = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, radialNorm
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → conePairing (z s) (z s') = t) : primeFieldSectionNorm z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine section_norm_sq_le_of_constant_gram map_univ_prime_field_points (Nat.Prime.pos Fact.out) ?_ ?_ _
  all_goals simpa [invFun_prime_field_point_apply]

/-- Convolving all tests with a common compatible orthogonal direction increases the squared norm by its squared norm times the squared point count. -/
theorem projective_norm_sq_box_common_shift (hM : M.totalValuation = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration
    n n')
    (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s)) (h0 : ∑ s, conePairing (z s) n = 0) :
    primeFieldSectionNorm (fun s ↦ z s ⊞₂ n) ^ 2 = primeFieldSectionNorm z ^ 2 + (p + 1) ^ 2 * radialNorm n ^ 2 := by
  simpa [primeFieldSectionNorm, primeFieldSection, standard_triple_card,
    invFun_prime_field_point_apply, h0] using
    section_norm_sq_box_opposite_smul h
      (N := univ.map (primePointEmbedding p)) (fun v _ ↦ hk (invFun (primePointEmbedding p) v))
      (fun _ ↦ 1) (fun _ ↦ 0) infty

/-- An equal-norm opposite family attaining the prime-field section bound vanishes in section norm under the stated rescaling. -/
theorem projective_norm_rescale_eq_zero (hM : M.totalValuation = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → ValuedFiltration.IsOppositeFiltration (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, radialNorm (z s) = n) (h : (p - 1) * n ≤ primeFieldSectionNorm z) : primeFieldSectionNorm (fun s ↦ (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [projective_norm_eq_support_norm]
  refine IsEqualNormOppositeFamily.rescale_support_norm_eq_zero_of_sharp (n := n) ?_ three_le_card_prime_field_image ?_ ?_
  · constructor <;> simpa [invFun_prime_field_point_apply]
  · norm_num [standard_triple_card, ← sub_sub_eq_add_sub, ← projective_norm_eq_support_norm]
    simp_all
  · rw [map_univ_prime_field_points]
    push_cast
    field_simp

namespace ProjectiveDigitRealization
variable {X Y Z L : ProjectiveDigitRealization a} (hM : M.totalValuation = 1)
include hM
theorem star_smul_input_eq (X : ProjectiveDigitRealization a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp [star, projective_point_filtration_smul]

theorem norm_star_eq_star_norm_smul (X : ProjectiveDigitRealization a) (l : ℝ≥0) (t) : radialNorm (X.star l t) = (l • X).S := by
  rw [star_smul_input_eq hM]
  apply norm_projective_conv_eq

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp [ProjectiveDigitRealization.star, h.projectivePointFiltration]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg radialNorm (h.star hM 1 _)

theorem star_embedding_eq (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) (l t) : (X.mapAlongEmbedding i).star l t = i.actOnFiltration2 (X.star l t)
    := by
  simp [star, primeFieldSection, map_embedding_projective_point, EquivariantRankEmbedding.actOnFiltration2, ← map_filtration_smul, projective_conv_map_hom]

theorem star_norm_embedding_eq (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).S = X.S := by simp [S, star_embedding_eq hM, EquivariantRankEmbedding.actOnFiltration2, rank_hom_filtration_norm]

theorem star_norm_dual_eq (X : ProjectiveDigitRealization a) : X.dual_isDominated.S = X.S := by
  obtain ⟨γ, h⟩ := exists_gl_dual_projective_point (K := K) (p := p)
  simp [star_norm_eq_projective_line_norm, funext (h X), projective_line_norm_gl]

theorem star_norm_reindex_eq (X : ProjectiveDigitRealization a) (ι) : (X.transportData ι).S = X.S := by
  obtain ⟨g, h⟩ := exists_act_eq_reindex_midpoint (a := a) ι
  simp [star_norm_eq_projective_line_norm, funext (h X)]
  exact projective_line_norm_hom _ _ _

theorem star_norm_le_of_reduction {d : EquivariantRankMorphism a b} {X' : ProjectiveDigitRealization b} (h : d.RelatesRealizations X X') : X.S ≤ X'.S := by
  simp [star_norm_eq_projective_line_norm, funext h.projectivePointFiltration]
  exact projective_line_norm_le_reduction hM d.toRankPreservingSubspaceMorphism _

/-- The squared norm of the vector-line section splits into the stated basis norm term and the squared star norm. -/
theorem vector_line_norm_sq_eq_star_add (X : ProjectiveDigitRealization a) : X.thetaSeries = (p + 1) ^ 2 * radialNorm (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  unfold thetaSeries vectorLineSection
  rw [funext fun s ↦ (X.point_box_half_plane_eq_components s).1.symm]
  change primeFieldSectionNorm _ ^ 2 = _
  push_cast [projective_norm_sq_box_common_shift hM _ (X.plane_filtrations_are_opposite.smul _)
    (fun s ↦ X.plane_filtrations_are_opposite.is_split_along_scale_pair
      ((realizations_compatible_self X).plane_parallel_set_contains_point_data s).1 _)
    (sum_eq_zero fun s _ ↦ X.midpoint_inner_half_direction_eq_zero s),
    ← star_norm_eq_projective_line_norm, radial_norm_smul, mul_pow, direction_norm_sq_eq_two_mul]
  ring

/-- The star norm increases by at most the projective point count times the distance between the midpoint filtrations. -/
theorem star_norm_le_add_midpoint_dist (X Y : ProjectiveDigitRealization a) : X.S ≤ Y.S + (p + 1) * dist (X.projectivePointFiltration OnePoint.infty) (Y.projectivePointFiltration
    OnePoint.infty) := by
  simpa [star_norm_eq_projective_line_norm, dist_midpoint_eq_of_points X Y _ infty, standard_triple_card] using
    projective_norm_le_add_sum_dist hM X.projectivePointFiltration Y.projectivePointFiltration


omit [IsAlgClosed K] hM in
/-- For compatible families the squared distance between the scaled midpoints is given by their norms and pairing. -/
theorem scaled_midpoint_dist_sq_eq (h : AreCompatibleRealizations X L) : scaledMidpointDistance X L ^ 2 =
    ((p + 1) ^ 2 * radialNorm (X.f 0) ^ 2 - 4 * (p + 1) * basisVectorPairing X L + 4 * radialNorm (L.f 0) ^ 2) / 2 := by
  push_cast [scaledMidpointDistance, dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_smul,
    mul_pow, midpoint_norm_sq, h.inner_midpoint_eq_half_of_compatible]
  ring

theorem IsSharpStar.rescaled_sharp_star_norm_zero (h : L.IsSharpStar) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [star_norm_eq_projective_line_norm, funext (projective_point_filtration_smul _ L)]
  refine projective_norm_rescale_eq_zero hM _ (fun _ _ ↦ L.projective_point_filtrations_opposite)
    (L.norm_midpoint_eq_of_points · infty)
    ?_
  rw [← star_norm_eq_projective_line_norm]
  exact h.ge

/-- The star norm is bounded by the distance to the suitably scaled midpoint of a sharp family. -/
theorem star_norm_le_scaled_midpoint_dist (X : ProjectiveDigitRealization a) (h : L.IsSharpStar) : X.S ≤ scaledMidpointDistance X L := by
  refine (star_norm_le_add_midpoint_dist hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.rescaled_sharp_star_norm_zero hM, zero_add, projective_point_filtration_smul, scaledMidpointDistance,
    ← NNReal.coe_natCast, ← NNReal.coe_one, ← NNReal.coe_add, ← dist_scale_cone_points, _root_.smul_smul]
  field_simp

theorem is_sharp_star_of_le (h : (p - 1) * radialNorm (X.projectivePointFiltration OnePoint.infty) ≤ X.S) : X.IsSharpStar :=
    le_antisymm (show X.S ≤ _ by
  rw [star_norm_eq_projective_line_norm, projective_norm_eq_support_norm]
  convert X.midpoints_equal_norm_opposite.support_norm_le_card_sub_two_mul
    (le_of_succ_le three_le_card_prime_field_image) using 1
  norm_num [standard_triple_card, ← sub_sub_eq_add_sub]) h

theorem is_sharp_star_of_sq_le (h : (p - 1) ^ 2 * radialNorm (X.projectivePointFiltration OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.IsSharpStar := by
  apply is_sharp_star_of_le hM
  apply le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg
  rwa [mul_pow]

open Classical in
/-- Recovers the filtration from its restriction to three projective points under the stated compatibility conditions. -/
theorem IsSharpStar.recoverAtThreePoints (h : X.IsSharpStar) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    projectiveConv p (T.map (primePointEmbedding p)) (fun v ↦ X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)) (primePointEmbedding p s) = X.projectivePointFiltration s := by
  obtain ⟨w, hw⟩ := X.midpoints_equal_norm_opposite.exists_extremizer_of_support_bound three_le_card_prime_field_image
    (by norm_num [standard_triple_card, ← sub_sub_eq_add_sub, ← projective_norm_eq_support_norm, ← star_norm_eq_projective_line_norm]
        exact h.ge)
  have hs := map_subset_map (f := primePointEmbedding (K := K) p) |>.2 (subset_univ T)
  rw [← eval_projective_support_eq_section, (hw.mono hs).projective_support_eq_smul_extremizer
    (X.midpoints_equal_norm_opposite.mono hs) (by simp_all)]
  norm_num [hT]
  rw [hw.evaluationFiber, invFun_prime_field_point_apply]
  · simp
  · exact X.norm_midpoint_eq_of_points _ _

theorem IsSharpStar.congr (h : X.IsSharpStar) (e : Eqv X Y) : Y.IsSharpStar := by
  unfold IsSharpStar at *
  rwa [← Eqv.star hM e, ← e.projectivePointFiltration]

theorem is_sharp_star_prime_smul_iff : ((p : ℝ≥0) • X).IsSharpStar ↔ X.IsSharpStar := by
  simp [is_sharp_star_iff_star_norm_eq, star_norm_eq_projective_line_norm, funext (projective_point_filtration_smul _ X), projective_line_norm_prime_smul, radial_norm_smul, mul_left_comm ((p : ℝ) - 1) p, (Fact.out : p.Prime).ne_zero]

theorem IsSharpStar.is_sharp_star_prime_zpow_smul (h : X.IsSharpStar) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).IsSharpStar := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero Fact.out)
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, digit_realization_one_smul]
  | succ n ih =>
    rwa [zpow_add_one₀ hp, mul_comm, ← digit_realization_smul_smul, is_sharp_star_prime_smul_iff hM]
  | pred n ih =>
    apply (is_sharp_star_prime_smul_iff hM).1
    rwa [digit_realization_smul_smul, mul_comm, ← zpow_add_one₀ hp, sub_add_cancel]

theorem is_sharp_star_zero_smul (X : ProjectiveDigitRealization a) : ((0 : ℝ≥0) • X).IsSharpStar := by simp [IsSharpStar, star, primeFieldSection, projective_point_filtration_smul, projective_conv_zero]

theorem IsSharpStar.realization_le_of_tendsto {X : ℕ → ProjectiveDigitRealization a} (h : ∀ n, (X n).IsSharpStar)
    (hf : Tendsto (fun n ↦ (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n ↦ (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.IsSharpStar := by
  have hd := squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_midpoint_le_half_add_dist (X n) Y infty)
    (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2)
  refine is_sharp_star_of_le hM (le_of_tendsto_of_tendsto' (((tendsto_iff_dist_tendsto_zero.2 hd).dist tendsto_const_nhds).const_mul _)
    (by simpa using (hd.const_mul ((p : ℝ) + 1)).const_add Y.S) fun n ↦ (h n).ge.trans (star_norm_le_add_midpoint_dist hM _ _))

theorem IsSharpStar.preserves_extremality {d : EquivariantRankMorphism a b} {X' : ProjectiveDigitRealization b} (h : X.IsSharpStar) (hd : d.RelatesRealizations X X') :
    X'.IsSharpStar := by
  refine is_sharp_star_of_le (d.toRankPreservingSubspaceMorphism.totalValuation.trans hM) ?_
  rw [hd.projectivePointFiltration, EquivariantRankMorphism.actOnFiltration2, morphism_filtration_norm]
  exact h.ge.trans (star_norm_le_of_reduction hM hd)

theorem is_sharp_star_embedding_iff (i : EquivariantRankEmbedding a b) : (X.mapAlongEmbedding i).IsSharpStar ↔ X.IsSharpStar := by simp [is_sharp_star_iff_star_norm_eq, star_norm_embedding_eq hM, map_embedding_projective_point,
    EquivariantRankEmbedding.actOnFiltration2, rank_hom_filtration_norm]

theorem IsSharpStar.dual_isDominated (h : X.IsSharpStar) : X.dual_isDominated.IsSharpStar := by
  obtain ⟨γ, g⟩ := exists_gl_dual_projective_point (K := K) (p := p)
  rwa [is_sharp_star_iff_star_norm_eq, star_norm_dual_eq hM, g, X.norm_midpoint_eq_of_points _ infty]

theorem IsSharpStar.transportData (h : X.IsSharpStar) (ι) : (X.transportData ι).IsSharpStar := by
  obtain ⟨g, hg⟩ := exists_act_eq_reindex_midpoint (a := a) ι
  rwa [is_sharp_star_iff_star_norm_eq, star_norm_reindex_eq hM, hg, SubspaceSystemAction.actOnFiltration2,
    rank_hom_filtration_norm]

theorem IsSharpStar.joinVal (h : IsRealizationBox X Y Z) (h0 : basisVectorPairing X Y = 0) (hX : X.IsSharpStar) (hY : Y.IsSharpStar) :
    Z.IsSharpStar := by
  have ex (W : ProjectiveDigitRealization a) (hw : W.IsSharpStar) :=
    W.midpoints_equal_norm_opposite.exists_extremizer_of_support_bound three_le_card_prime_field_image
      (by norm_num [standard_triple_card, ← sub_sub_eq_add_sub, ← projective_norm_eq_support_norm, ← star_norm_eq_projective_line_norm]
          exact hw.ge)
  obtain ⟨_, hx⟩ := ex X hX
  obtain ⟨_, hy⟩ := ex Y hY
  apply is_sharp_star_of_sq_le hM
  convert (hx.support_box_norm_sq_ge_of_orthogonal hy X.midpoints_equal_norm_opposite Y.midpoints_equal_norm_opposite three_le_card_prime_field_image fun _ _ _ _ ↦ h.1.cross_pairing_eq_zero_of_orthogonal h0 _ _) using 1
  all_goals norm_num [star_norm_eq_projective_line_norm, projective_norm_eq_support_norm, standard_triple_card, ← sub_sub_eq_add_sub, h.projectivePointFiltration, radial_norm_sq_box, h.1.cross_pairing_eq_zero_of_orthogonal h0]

theorem IsSharpStar.selectedGradedLayers (h : IsRealizationBox X Y Z) (h0 : basisVectorPairing X Y = 0) (integerNodeProjectiveConv : Z.IsSharpStar) : X.IsSharpStar := by
  have key : primeFieldSectionNorm (fun s ↦ X.projectivePointFiltration s ⊞₂ Y.projectivePointFiltration s) ^ 2 ≤
      primeFieldSectionNorm X.projectivePointFiltration ^ 2 + _ := section_box_norm_sq_le_of_orthogonal hM
    Y.midpoints_equal_norm_opposite (le_of_succ_le three_le_card_prime_field_image)
    (fun _ _ _ _ ↦ h.1.cross_pairing_eq_zero_of_orthogonal h0 _ _) infty
  norm_num [standard_triple_card, ← funext h.projectivePointFiltration, ← star_norm_eq_projective_line_norm, (is_sharp_star_iff_star_norm_eq Z).1 integerNodeProjectiveConv, mul_pow, h.projectivePointFiltration, radial_norm_sq_box, h.1.cross_pairing_eq_zero_of_orthogonal h0] at key
  exact is_sharp_star_of_sq_le hM (by linarith)

/-- A lower bound on the projective line squared norm implies that the star norm attains its upper bound. -/
theorem is_sharp_star_of_line_norm_sq_ge (h : (p ^ 2 + 1) * radialNorm (X.f 0) ^ 2 ≤ X.thetaSeries) : X.IsSharpStar := by
  apply is_sharp_star_of_sq_le hM
  rw [midpoint_norm_sq]
  nlinarith [vector_line_norm_sq_eq_star_add hM X]

theorem HasSharpStarComparison.preserves_extremality {d : EquivariantRankMorphism a b} {P : ProjectiveDigitRealization a} {X' P' : ProjectiveDigitRealization b} (h : HasSharpStarComparison X P) (hX :
    d.RelatesRealizations X X')
    (hP : d.RelatesRealizations P P') : HasSharpStarComparison X' P' := by
  have hP' := h.conv_triple_eq_self.preserves_extremality hM hP
  refine ⟨(hX.compat_of_isDominated hP h.compat).1, hP', le_antisymm
    (star_norm_le_scaled_midpoint_dist (d.toRankPreservingSubspaceMorphism.totalValuation.trans hM) X' hP') ?_⟩
  refine le_trans ?_ (h.eq.symm.trans_le (star_norm_le_of_reduction hM hX))
  simp [scaledMidpointDistance, hX.projectivePointFiltration, hP.projectivePointFiltration,
  EquivariantRankMorphism.actOnFiltration2, ← filtration_morphism_smul]
  simpa using d.toRankPreservingSubspaceMorphism.lipschitz_filtration_morphism.dist_le_mul _ _

end ProjectiveDigitRealization

end
open MeasureTheory CompleteCAT0Space PolynomialFiltrations ValuedFiltration CompletedSubspaceFamily CompletedFamilyFiltration ContinuousValuedLattice SaturatedGradedFamily RankedSubspaceSystem Finset SubspaceSystem.Sub IntegralOppositePair
namespace EquivariantFiltrationGeometry
variable {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : SubspaceSystemAction Γ M) (g : Γ)
theorem inner_group_act_eq (x y : M.F) : conePairing (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = conePairing x y := isometric_hom_map_innerProd_eq _ _ x y
theorem norm_group_act_eq (x : M.F) : radialNorm (a.actOnFiltration2 g x) = radialNorm x := rank_hom_filtration_norm _ _ x
theorem group_act_box (x y : M.F) : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y := map_filtration_convolution _ _ x y
theorem generated_subspace_action_smul_apply (t : ℝ≥0) (x : M.F) : a.actOnFiltration2 g (t • x) = t • a.actOnFiltration2 g x := map_filtration_smul _ _ t x
theorem mean_group_act_eq (x : M.F) : (a.actOnFiltration2 g x).slopeMoment = x.slopeMoment := isometric_hom_map_mean_eq _ _ x
theorem group_act_preserves_compatibility {x y z : M.F} (h : ValuedFiltration.IsSplitAlongFiltration x y z) :
    ValuedFiltration.IsSplitAlongFiltration (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) (a.actOnFiltration2 g z) := (isometric_hom_preserves_convolution _ _).2 h

end Action

theorem exists_renaming_weightedCopies_move {v : DigitVector p} (statusFlagWeight : v ≠ 0) : ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors ![v] (linearIndependent_unique_iff.2 (by simpa))
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![v] ![φ 0] (Fin.forall_fin_one.2 (hφ 0)) (by simp_all)
  aesop
/-- A normalized covector and an independent kernel vector determine a group element with the stated images of two basis vectors and a coordinate covector. -/
theorem exists_act_basis_pair_and_dual {j v : DigitVector p} {ψ : DigitCovector p} (hj : j ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ contragredientAction g (coordinateCovector p 1) = ψ := by
  obtain ⟨φ, hφ, hd⟩ := exists_finite_biorthogonal_covectors ![j, v] (LinearIndependent.pair_iff.2 fun s t hst ↦ by
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    simp_all)
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![j, v] ![φ 0, ψ] (Fin.forall_fin_two.2 ⟨hφ 0, hψ⟩)
    (by simp_all)
  aesop
/-- Distinct projective points give representatives that are images of the first two basis vectors under a single group element. -/
theorem exists_act_basis_projective_pair {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = projectiveDigitVector s ∧ g.1 (e p 1) = projectiveDigitVector t := by
  have ht : projectiveDigitCovector s (projectiveDigitVector (p := p) t) ≠ 0 := fun h' ↦ h (projective_covector_eval_eq_zero_iff.1 h')
  exact (exists_act_basis_pair_and_dual (j := projectiveDigitVector s) (v := projectiveDigitVector t) (fun h0 ↦ (fun h' ↦ h (projective_covector_eval_eq_zero_iff.1 h').symm) (by simp_all))
    ((projective_covector_is_finite s).smul (inv_ne_zero ht)) (by simp [projective_covector_eval_eq_zero_iff.2 rfl]) (by simp_all)).imp fun _ h ↦ ⟨h.1, h.2.1⟩
theorem zero_not_mem_shift_range : 0 ∉ Set.range succIndexEmbedding := by simp
@[simp] theorem act_swap_basis_vector (i j n : ℕ) : (finitaryBasisSwap p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  finitary_permutation_apply_basis _ _ n
@[simp] theorem dual_act_swap_coord (i j n : ℕ) :
    contragredientAction (finitaryBasisSwap p i j) (coordinateCovector p n) = coordinateCovector p (Equiv.swap i j n) := rfl

variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (G : ProjectiveDigitRealization a)
theorem act_shifted_basis_filtration (g : finitaryDigitAutomorphisms p) (i : ℕ) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.f (i + 1)) = G.F (embedDigitVector succIndexEmbedding (g.1 (e p i))) := by
  have := G.vector_equivariant (reindexFinitaryAutomorphism p succIndexEmbedding g) _ ((map_ne_zero_iff _ (embed_digit_vector_injective succIndexEmbedding)).2 (digit_basis_vector_ne_zero (p := p) i))
  rw [reindex_finitary_apply_embed] at this
  simp_all
theorem act_shifted_basis_dual_filtration (g : finitaryDigitAutomorphisms p) (i : ℕ) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.h (i + 1)) = G.H (embedDigitCovector succIndexEmbedding (contragredientAction g (coordinateCovector p i))) := by
  simpa only [embed_coordinate_covector, succ_index_embedding_apply] using (G.covector_equivariant _ _ ((coordinate_covector_is_finite (p := p) i).embedDigitCovector succIndexEmbedding)).trans (congrArg G.H (embed_covector_action succIndexEmbedding g _))
theorem shifted_action_fixes_first_vector_step (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.f 0) = G.f 0 :=
  (G.vector_equivariant _ _ (digit_basis_vector_ne_zero 0)).trans (congrArg G.F (reindex_finitary_fixes_basis_off_range succIndexEmbedding g zero_not_mem_shift_range))
theorem shifted_action_fixes_first_dual_step (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.h 0) = G.h 0 :=
  (G.covector_equivariant _ _ (coordinate_covector_is_finite 0)).trans (congrArg G.H (reindex_finitary_fixes_covector_off_range succIndexEmbedding g zero_not_mem_shift_range))
theorem is_opposite_basis_filtrations (i : ℕ) : ValuedFiltration.IsOppositeFiltration (G.f i) (G.h i) := G.reversed_directions_are_opposite (coordinate_covector_is_finite i) (by simp)
theorem shifted_filtrations_opposite_of_eval_ne {v : DigitVector p} {ψ : DigitCovector p} (hψ : IsFiniteNonzeroCovector p ψ) (h : ψ v ≠ 0) :
    ValuedFiltration.IsOppositeFiltration (G.F (embedDigitVector succIndexEmbedding v)) (G.H (embedDigitCovector succIndexEmbedding ψ)) := G.reversed_directions_are_opposite (hψ.embedDigitCovector succIndexEmbedding) (by simp_all)
theorem shifted_vector_filtration_normalize {v : DigitVector p} {ψ : DigitCovector p} (h : ψ v ≠ 0) :
    G.F (embedDigitVector succIndexEmbedding ((ψ v)⁻¹ • v)) = G.F (embedDigitVector succIndexEmbedding v) := by
  rw [map_smul, G.vector_smul_invariant _ _ (inv_ne_zero h)]
theorem basis_filtration_compatible_off_index {i j : ℕ} (h : i ≠ j) : G.IsParallelToDigitBasis i (G.f j) :=
  G.realizations_compatible_self.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (digit_basis_vector_ne_zero j) (.inl (by simp_all))
theorem _root_.Shukta.DigitFiltrations.ProjectiveDigitRealization.AreCompatibleRealizations.dual_filtration_compatible_off_index {X : ProjectiveDigitRealization a} (hc : X.AreCompatibleRealizations G)
    {i j : ℕ} (h : j ≠ i) : G.IsParallelToDigitBasis i (X.h j) :=
  hc.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (coordinate_covector_is_finite j) (.inl (by simp_all))
/-- A constant pairing along infinitely many compatible indexed tests must vanish. -/
theorem pairing_eq_zero_of_const_on_subsequence (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.IsParallelToDigitBasis (ι i) ξ)
    (ht : ∀ i, conePairing ξ (G.h (ι i)) = t) : t = 0 := by
  have up := pairing_lower_bound_nonpos_of_growth (fun n ↦ (G.reindexed_basis_sum_norm_sq ι n).2.le) fun i ↦ by
    rw [cone_pairing_comm, ht]
  have down : -t ≤ 0 := pairing_lower_bound_nonpos_of_growth (fun n ↦ (G.reindexed_basis_sum_norm_sq ι n).1.le) fun i ↦ by
    linarith [(is_opposite_basis_filtrations G (ι i)).pairing_opposite_eq_neg (hk i), ht i, cone_pairing_comm ξ (G.f (ι i))]
  linarith
end EquivariantFiltrationGeometry
namespace EquivariantEmbeddingLemmas
variable {M N : RankedSubspaceSystem.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : SubspaceSystemAction Γ M} {b : SubspaceSystemAction Γ N} (i : EquivariantRankEmbedding a b)
theorem isometry_equivariant_embedding : Isometry i.actOnFiltration2 := isometry_rank_hom_filtration_map _ _
theorem inner_embedding_eq (x y : M.F) : conePairing (i.actOnFiltration2 x) (i.actOnFiltration2 y) = conePairing x y := isometric_hom_map_innerProd_eq _ _ x y
theorem radial_norm_act_on_filtration_eq (x : M.F) : radialNorm (i.actOnFiltration2 x) = radialNorm x := rank_hom_filtration_norm _ _ x
theorem embedding_filtration_box (x y : M.F) : i.actOnFiltration2 (x ⊞₂ y) = i.actOnFiltration2 x ⊞₂ i.actOnFiltration2 y := map_filtration_convolution _ _ x y
theorem embedding_filtration_smul (t : ℝ≥0) (x : M.F) : i.actOnFiltration2 (t • x) = t • i.actOnFiltration2 x := map_filtration_smul _ _ t x
theorem mean_embedding_eq (x : M.F) : (i.actOnFiltration2 x).slopeMoment = x.slopeMoment := isometric_hom_map_mean_eq _ _ x
theorem embedding_filtration_truncate (A : ℝ≥0) (x : M.F) : i.actOnFiltration2 (x.truncateRange A) = (i.actOnFiltration2 x).truncateRange A := map_filtration_truncate _ _ A x
theorem dist_embedding_truncate_eq (A : ℝ≥0) (x : M.F) : dist (i.actOnFiltration2 x) ((i.actOnFiltration2 x).truncateRange A) = dist x (x.truncateRange A) := by
  rw [← embedding_filtration_truncate, (isometry_equivariant_embedding i).dist_eq]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
theorem prime_field_section_norm_map (i : EquivariantRankEmbedding a b) (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ i.actOnFiltration2 (z s)) = primeFieldSectionNorm z :=
  projective_line_norm_hom _ _ z
theorem vector_line_section_embedding (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).vectorLineSection = i.actOnFiltration2 X.vectorLineSection := by
  simp [ProjectiveDigitRealization.vectorLineSection, primeFieldSection, EquivariantRankEmbedding.actOnFiltration2, projective_conv_map_hom]
theorem vector_line_norm_sq_embedding (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).thetaSeries = X.thetaSeries := by
  simp [ProjectiveDigitRealization.thetaSeries, vector_line_section_embedding, radial_norm_act_on_filtration_eq]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem embedding_opposite_direction_eq (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).V' = i.actOnFiltration2 X.V' :=
  (embedding_filtration_box i _ _).symm
end EquivariantEmbeddingLemmas
section
variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime]
theorem inv_prime_pow_ne_zero (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 := by
  simp [(Fact.out : p.Prime).ne_zero]
/-- Chooses an integral cell approximating an opposite pair at the given prime-power scale, shift, and cutoff. -/
def primePowerGridCell {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : PolynomialFiltrations.IntegralOppositePair M :=
  (exists_common_cell_realization h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose
def gradedSlice (e : PolynomialFiltrations.IntegralOppositePair M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
/-- A cell is assembled from a family of cells when both filtrations agree with the prescribed component on each graded piece of the splitting cell. -/
structure IsCellwiseAssembly (e c : PolynomialFiltrations.IntegralOppositePair M) (cs : ℤ → PolynomialFiltrations.IntegralOppositePair M) : Prop where
  pairwise_split : ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z ∧ ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ gradedSlice e m = (cs m).z.step t ⊓ gradedSlice e m ∧
    c.z'.step t ⊓ gradedSlice e m = (cs m).z'.step t ⊓ gradedSlice e m
/-- Each pair is opposite and both filtrations in the second pair are compatible with the first pair. -/
structure AreCompatibleOppositePairs (α α' β β' : M.F) : Prop where
  first_pair_opposite : ValuedFiltration.IsOppositeFiltration α α'
  second_pair_opposite : ValuedFiltration.IsOppositeFiltration β β'
  pairwise_split : ValuedFiltration.IsSplitAlongFiltration α α' β ∧ ValuedFiltration.IsSplitAlongFiltration α α' β'
end
section
variable {M : RankedSubspaceSystem.{0} K} (e : IntegralOppositePair M) {S T : M.Sub Unit}

/-- The integer indices from the negative cell radius through the positive cell radius. -/
def cellGradeIndices (e : PolynomialFiltrations.IntegralOppositePair M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem idempotent_fixes_image {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (hf : f * f = f) {x}
    (hx : x ∈ (endomorphismImage f (⊤ : M.Sub Unit)).1) : (fun i ↦ f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i ↦ LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem exists_projection_pythagorean : ∃ π : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra,
    (∀ m S, S ⊓ gradedSlice e m ≤ S.endomorphismImage (π m)) ∧
    (∀ m (S : M.Sub Unit), S.endomorphismImage (π m) ≤ gradedSlice e m) ∧
    (∀ m S, S ≤ gradedSlice e m → S.endomorphismImage (π m) ≤ S) ∧
    (∀ m m' S, m ≠ m' → S ≤ gradedSlice e m' → S.endomorphismImage (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (cellGradeIndices e).sup fun m ↦ S.endomorphismImage (π m)) ∧
    ∀ S : M.Sub Unit, IsSplitElement e.z e.z' S ↔ ∀ m, S.endomorphismImage (π m) ≤ S := by
  obtain ⟨π, idem, mul_eq_zero_of_ne, sum, hr, -, -, pairwise_split⟩ := e.exists_idempotent_of_opposite_steps
  have mem m x (hx : x ∈ (gradedSlice e m).1) : x ∈ (endomorphismImage (π m) (⊤ : M.Sub Unit)).1 := by rwa [hr]
  refine ⟨π, fun m S x hx ↦ ⟨x, hx.1, idempotent_fixes_image (idem m) (mem m x hx.2)⟩,
    fun m S ↦ (endomorphism_image_mono _ le_top).trans (hr m).le, fun m S hS ↦ ?_,
    fun m m' S hmm hS ↦ ?_, fun S ↦ ?_, pairwise_split⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i ↦ (π m).1 (x i)) ∈ S.1
    rwa [idempotent_fixes_image (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    exact mem_subspace_bot_iff.2 (funext fun i ↦ LinearMap.congr_fun (congrArg Subtype.val (mul_eq_zero_of_ne m m' hmm)) (y i))
  · have key (s : Finset ℤ) : S.endomorphismImage (∑ m ∈ s, π m) ≤ s.sup fun m ↦ S.endomorphismImage (π m) :=
      Finset.induction_on s (by simp [endomorphism_image_zero]) fun a s ha ih ↦ by
        rw [sum_insert ha, sup_insert]
        exact (endomorphism_image_add_le_sup _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ cellGradeIndices e, π m = 1 from sum, endomorphism_image_one] using key (cellGradeIndices e)

variable {e}
/-- A subspace compatible with a cell is the join of its intersections with all the cell grades. -/
theorem eq_sup_inf_cell_grades (hS : IsSplitElement e.z e.z' S) :
    S = (cellGradeIndices e).sup fun m ↦ S ⊓ gradedSlice e m := by
  obtain ⟨π, -, integerMatrixSubspaceImage, -, -, cover, pairwise_split⟩ := exists_projection_pythagorean e
  exact le_antisymm ((cover S).trans (sup_mono_fun fun m _ ↦ le_inf ((pairwise_split S).1 hS m)
    (integerMatrixSubspaceImage m S))) (Finset.sup_le fun m _ ↦ inf_le_left)

section GradeSubspaceJoins
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ gradedSlice e m)
include hA
theorem sup_grades_inf_grade_eq_ite (m : ℤ) : s.sup A ⊓ gradedSlice e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, mul_eq_zero_of_ne, -, -⟩ := exists_projection_pythagorean e
  refine le_antisymm ((sub m _).trans ((endomorphism_image_preimage_gc _).l_le (Finset.sup_le fun k hk ↦ (endomorphism_image_preimage_gc _).le_u ?_))) ?_
  · obtain rfl | hIndexEq := eq_or_ne k m
    exacts [by simp_all, (mul_eq_zero_of_ne m k _ hIndexEq.symm (hA k)).trans bot_le]
  · split_ifs with hm
    exacts [le_inf (le_sup hm) (hA m), bot_le]

theorem sup_grade_subspaces_compatible : IsSplitElement e.z e.z' (s.sup A) := by
  obtain ⟨π, -, -, self, mul_eq_zero_of_ne, -, pairwise_split⟩ := exists_projection_pythagorean e
  exact e.opposite_pairs.parallel_subspace_finset_sup s fun m _ ↦ (pairwise_split _).2 fun k ↦ (eq_or_ne k m).elim (fun h ↦ h ▸ self k _ (hA k)) fun h ↦ (mul_eq_zero_of_ne k m _ h (hA m)).trans bot_le

theorem val_sup_grade_subspaces_eq_sum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert a s ha ih =>
    rw [sup_insert, sum_insert ha, ← ih]
    simpa [(le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using sup_grades_inf_grade_eq_ite s hA a)), NormalizedCompleteValuedLattice.val_bot] using val_sup_add_val_inf (A a) (s.sup A)

end GradeSubspaceJoins

theorem sup_cell_grades_eq_top : (cellGradeIndices e).sup (gradedSlice e) = ⊤ := by
  simpa using (eq_sup_inf_cell_grades e.opposite_pairs.top_mem_parallel_subspaces).symm

theorem val_eq_sum_val_inf_cell_grades (hS : IsSplitElement e.z e.z' S) :
    val S = ∑ m ∈ cellGradeIndices e, val (S ⊓ gradedSlice e m) :=
  (congrArg val (eq_sup_inf_cell_grades hS)).trans (val_sup_grade_subspaces_eq_sum _ fun m ↦ inf_le_right)

theorem eq_of_inf_cell_grades_eq (hS : IsSplitElement e.z e.z' S) (hT : IsSplitElement e.z e.z' T)
    (h : ∀ m ∈ cellGradeIndices e, S ⊓ gradedSlice e m = T ⊓ gradedSlice e m) : S = T :=
  (eq_sup_inf_cell_grades hS).trans ((sup_congr rfl h).trans (eq_sup_inf_cell_grades hT).symm)

/-- Forms the complement of the chosen cell grade by joining all the other grades. -/
def cellGradeComplement (e : IntegralOppositePair M) (m : ℤ) : M.Sub Unit := ((cellGradeIndices e).erase m).sup (gradedSlice e)

theorem cell_grade_inf_complement_eq_bot (e : IntegralOppositePair M) (m : ℤ) : gradedSlice e m ⊓ cellGradeComplement e m = ⊥ := by
  simpa [cellGradeComplement, inf_comm] using sup_grades_inf_grade_eq_ite ((cellGradeIndices e).erase m) (fun k ↦ le_refl (gradedSlice e k)) m

theorem eq_inf_grade_sup_inf_complement (hS : IsSplitElement e.z e.z' S) (m : ℤ) :
    S = (S ⊓ gradedSlice e m) ⊔ (S ⊓ cellGradeComplement e m) := by
  refine le_antisymm ((eq_sup_inf_cell_grades hS).le.trans (Finset.sup_le fun k hk ↦ ?_))
    (sup_le inf_le_left inf_le_left)
  obtain rfl | hIndexEq := eq_or_ne k m
  exacts [le_sup_left, (inf_le_inf_left S (Finset.le_sup (f := gradedSlice e) (mem_erase.2 ⟨hIndexEq, hk⟩))).trans le_sup_right]

theorem cell_grade_compatible_with_pair {c : IntegralOppositePair M} (hc : IsSplitAlongFiltration e.z e.z' c.z ∧ IsSplitAlongFiltration e.z e.z' c.z') (m : ℤ) :
    IsSplitElement c.z c.z' (gradedSlice e m) ∧ IsSplitElement c.z c.z' (cellGradeComplement e m) :=
  have r := c.opposite_pairs.parallel_set_reciprocal_of_opposites e.opposite_pairs hc.1 hc.2
  ⟨(c.opposite_pairs.is_split_element_sup_inf (r.1 _) (r.2 _)).2, c.opposite_pairs.parallel_subspace_finset_sup _ fun k _ ↦ (c.opposite_pairs.is_split_element_sup_inf (r.1 _) (r.2 _)).2⟩

/-- The pairing of a compatible subspace with a compatible filtration is the sum of its pairings on the graded components. -/
theorem inner_single_step_eq_sum_grades (hS : IsSplitElement e.z e.z' S) {x : M.F} (hx : IsSplitAlongFiltration e.z e.z' x) :
    conePairing (unitStep S) x = ∑ m ∈ cellGradeIndices e, conePairing (unitStep (S ⊓ gradedSlice e m)) x := by
  simp [pairing_unit_step_eq_integral_val_inf]
  rw [← integral_finsetSum _ fun m _ ↦ integrable_centered_val_inf_step _ _]
  congr 1 with a
  rw [sum_sub_distrib, val_eq_sum_val_inf_cell_grades (e.opposite_pairs.is_split_element_sup_inf hS (hx a)).2]
  congr 1
  · grind
  · split_ifs
    exacts [val_eq_sum_val_inf_cell_grades hS, sum_const_zero.symm]

theorem inner_single_step_eq_of_inf_steps_eq {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    conePairing (unitStep S) x = conePairing (unitStep S) y := by
  simp [pairing_unit_step_eq_integral_val_inf, inf_comm S, h]
end
section
variable {M N : RankedSubspaceSystem.{0} K}

/-- A cell is obtained by bounded rounding after scaling and shifting one side of an opposite pair while preserving compatible subspaces. -/
structure IsScaledGridCell (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : IntegralOppositePair M) : Prop where
  opposite_pairs : IsOppositeFiltration n n'
  range : c.R = R
  z : c.z = truncateToIntegralFiltration R ((κ • n).translateLevels θ)
  preserves_compatible_subspaces : ∀ S, IsSplitElement n n' S → IsSplitElement c.z c.z' S
/-- An opposite pair admits a bounded integral cell at any nonzero scale and chosen shift, preserving compatibility of subspaces. -/
theorem exists_scaled_shifted_grid_cell {n n' : M.F} (h : IsOppositeFiltration n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, IsScaledGridCell n n' κ θ R c :=
  let ⟨c, hR, hz, hk⟩ := exists_common_cell_realization h (inv_ne_zero hκ) θ R
  ⟨c, h, hR, by simp_all, hk⟩
theorem is_prime_power_grid_cell (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : IsOppositeFiltration n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : IsScaledGridCell n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (primePowerGridCell p h j θ ϱ) :=
  let ⟨hR, hz, hk⟩ := (exists_common_cell_realization h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose_spec
  ⟨h, hR, hz.trans (by simp), hk⟩
/-- A top and valuation preserving order map commutes with bounded rounding of a scaled and shifted filtration. -/
theorem map_bounded_round_smul_shift (f : M.Sub Unit →o N.Sub Unit) (statusFlagWeight ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : mapValuationPreserving f statusFlagWeight ht (truncateToIntegralFiltration R ((κ • n).translateLevels θ)) =
      truncateToIntegralFiltration R ((κ • mapValuationPreserving f statusFlagWeight ht n).translateLevels θ) := by
  rw [truncateToIntegralFiltration, truncateToIntegralFiltration, ← map_valuation_preserving_smul]
  ext a
  simp [step_discretize_levels, step_truncate_range, step_translate_levels, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
namespace IsScaledGridCell
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : IntegralOppositePair M} (h : IsScaledGridCell n n' κ θ R c)
include h
theorem pairwise_split {x} (hx : IsSplitAlongFiltration n n' x) : IsSplitAlongFiltration c.z c.z' x := fun a ↦ h.preserves_compatible_subspaces _ (hx a)
theorem pairCompatibility : IsSplitAlongFiltration n n' c.z ∧ IsSplitAlongFiltration n n' c.z' :=
  h.opposite_pairs.parallel_set_reciprocal_of_opposites c.opposite_pairs (h.pairwise_split h.opposite_pairs.is_split_along_opposite_left) (h.pairwise_split h.opposite_pairs.is_split_along_opposite_right)
theorem grid_cell_compatible_with_common_pair {u u'} (hu : IsOppositeFiltration u u') (h₁ : IsSplitAlongFiltration u u' n) (h₂ : IsSplitAlongFiltration u u' n') :
    IsSplitAlongFiltration u u' c.z ∧ IsSplitAlongFiltration u u' c.z' :=
  (fun k ↦ hu.parallel_set_reciprocal_of_opposites c.opposite_pairs (h.pairwise_split k.1) (h.pairwise_split k.2)) (h.opposite_pairs.parallel_set_reciprocal_of_opposites hu h₁ h₂)
theorem opposite_grid_side_unique {y} (hy : IsOppositeFiltration c.z y) (hk : IsSplitAlongFiltration n n' y) : c.z' = y :=
  (c.opposite_pairs.opposite_eq_of_mem_parallel_set hy (h.pairwise_split hk)).symm
theorem grid_step_is_extreme_or_source_step (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, truncateToIntegralFiltration, step_discretize_levels, step_truncate_range]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, by rw [step_translate_levels, smul_filtration_step hκ]⟩), .inr (.inl rfl)]
theorem dist_le_of_near_minimizers (hM : M.totalValuation = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.truncateRange ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.truncateRange ϱ) + 2 / κ := by
  have hm : totalValuation (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := by positivity
  have r : dist c.z (((κ • n).translateLevels θ).truncateRange R) ≤ 1 := by
    have := dist_discretize_le_grid_mul_sqrt_val (θ := 0) one_pos (((κ • n).translateLevels θ).truncateRange R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← truncateToIntegralFiltration, ← h.z] at this
  have hc : (κ • n).truncateRange R = κ • n.truncateRange ϱ := by rw [hR, truncate_smul_mul_eq hκ]
  have l := (lipschitzWith_truncate_range (L := M.Sub Unit) R).dist_le_mul ((κ • n).translateLevels θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).translateLevels θ).truncateRange R) ((κ • n).truncateRange R) (κ • n)
  rw [NNReal.coe_one, one_mul, dist_translate_self_of_total_val_one hm, hc] at l
  rw [hc, dist_scale_cone_points] at t
  refine ⟨?_, ((c.opposite_pairs.smul κ⁻¹).dist_eq_scaled_dist h.opposite_pairs (h.opposite_pairs.is_split_along_smul h.pairCompatibility.2 κ⁻¹)
    fun a ↦ (h.pairwise_split h.opposite_pairs.is_split_along_opposite_left a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, dist_scale_cone_points, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.truncateRange ϱ) n] at this
    linarith
end IsScaledGridCell

section GradedFiltrationAssembly
variable (e : IntegralOppositePair M) {x : ℤ → M.F} {R : ℕ}
/-- Uniformly integrally bounded filtrations can be assembled into a compatible filtration with the prescribed steps on each grade. -/
private theorem exists_filtration_assembled_on_grades (hx : ∀ m, IsBoundedIntegralFiltration (x m) R) : ∃ y : M.F, IsBoundedIntegralFiltration y R ∧
    IsSplitAlongFiltration e.z e.z' y ∧ ∀ m t, y.step t ⊓ gradedSlice e m = (x m).step t ⊓ gradedSlice e m := by
  set s : ℝ → M.Sub Unit := fun a ↦ (cellGradeIndices e).sup fun m ↦ gradedSlice e m ⊓ (x m).step a
  have hAssembledStepVal a : val (s a) = ∑ m ∈ cellGradeIndices e, val (gradedSlice e m ⊓ (x m).step a) :=
    val_sup_grade_subspaces_eq_sum _ fun _ ↦ inf_le_left
  have bot : s (R + 1) = ⊥ := (Finset.sup_eq_bot_iff _ _).2 fun m _ ↦ le_bot_iff.1 (inf_le_right.trans (hx m).2.2.le)
  have int a : s a = s (⌈a⌉ : ℤ) := sup_congr rfl fun m _ ↦ by rw [(hx m).1 a]
  refine ⟨ofSubspaceFamily s (is_filtration_of_summed_val_bounds (fun j : cellGradeIndices e ↦ x j)
    (fun a b hab ↦ sup_mono_fun fun m _ ↦ inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_)), ⟨int, ((sup_congr rfl fun m _ ↦ by rw [(hx m).2.1, inf_top_eq]).trans sup_cell_grades_eq_top), bot⟩,
    fun a ↦ sup_grade_subspaces_compatible (cellGradeIndices e) fun m ↦ inf_le_left, fun m t ↦ ?_⟩
  · simp only [sum_coe_sort (cellGradeIndices e) fun m ↦ val ((x m).step a) - val ((x m).step b)]
    rw [hAssembledStepVal, hAssembledStepVal, ← sum_sub_distrib]
    exact sum_le_sum fun m _ ↦ val_inf_increment_le _ ((x m).anti hab)
  · simp only [sum_coe_sort (cellGradeIndices e) fun m ↦ val ((x m).step a)]
    rw [hAssembledStepVal]
    exact sum_le_sum fun m _ ↦ ContinuousValuedLattice.val_le_val_of_le inf_le_right
  · have := sum_le_sum fun m (_ : m ∈ cellGradeIndices e) ↦
      val_inf_increment_le (gradedSlice e m) (le_top : (x m).step a ≤ ⊤)
    rw [sum_sub_distrib, ← hAssembledStepVal] at this
    simp only [inf_top_eq, ← val_sup_grade_subspaces_eq_sum _ fun _ ↦ le_rfl, sup_cell_grades_eq_top] at this
    simpa only [sum_coe_sort (cellGradeIndices e) fun m ↦ totalValuation (M.Sub Unit) - val ((x m).step a)]
  · rw [sup_grades_inf_grade_eq_ite (cellGradeIndices e) (A := fun m ↦ gradedSlice e m ⊓ (x m).step t) (fun m ↦ inf_le_left)]
    split_ifs with hm
    · grind
    · rw [show gradedSlice e m = ⊥ by simpa [sup_cell_grades_eq_top, hm] using sup_grades_inf_grade_eq_ite (cellGradeIndices e) (fun k ↦ le_refl (gradedSlice e k)) m, inf_bot_eq]
/-- Cells compatible with a fixed splitting cell and uniformly bounded in radius can be assembled grade by grade. -/
theorem exists_cellwise_assembly (cs : ℤ → IntegralOppositePair M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, IsSplitAlongFiltration e.z e.z' (cs m).z ∧ IsSplitAlongFiltration e.z e.z' (cs m).z') :
    ∃ c, IsCellwiseAssembly e c cs := by
  obtain ⟨y, hy, hFiltrationCompatibility, projectiveDenominator⟩ := exists_filtration_assembled_on_grades e fun m ↦ (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hAssembledOppositeSteps⟩ := exists_filtration_assembled_on_grades e fun m ↦ (cs m).second_filtration_is_integral.mono (hR m)
  refine ⟨⟨y, y', R, is_opposite_of_inf_bot_and_mean_nonneg (fun a b hab ↦ ?_) ?_, hy⟩, ⟨hFiltrationCompatibility, ky'⟩, fun m t ↦ ⟨projectiveDenominator m t, hAssembledOppositeSteps m t⟩⟩
  · refine eq_of_inf_cell_grades_eq (e.opposite_pairs.is_split_element_sup_inf (hFiltrationCompatibility a) (ky' b)).2 (bot_mem_parallel_subspaces _ _)
      fun m _ ↦ ?_
    rw [bot_inf_eq, inf_inf_distrib_right, projectiveDenominator, hAssembledOppositeSteps, ← inf_inf_distrib_right,
      (cs m).opposite_pairs.step_inf_filtrations hab, bot_inf_eq]
  rw [← pairing_unit_step_top_eq_moment, ← pairing_unit_step_top_eq_moment, inner_single_step_eq_sum_grades e.opposite_pairs.top_mem_parallel_subspaces hFiltrationCompatibility,
    inner_single_step_eq_sum_grades e.opposite_pairs.top_mem_parallel_subspaces ky', ← sum_add_distrib]
  refine (sum_eq_zero fun m _ ↦ ?_).ge
  rw [top_inf_eq, inner_single_step_eq_of_inf_steps_eq (projectiveDenominator m), inner_single_step_eq_of_inf_steps_eq (hAssembledOppositeSteps m)]
  exact (cell_grade_compatible_with_pair (hk m) m).1
end GradedFiltrationAssembly
/-- Shifts the two cell filtrations by opposite integers and increases the radius by the absolute value of the shift. -/
def shiftGridCell (c : IntegralOppositePair M) (k : ℤ) : IntegralOppositePair M :=
  ⟨c.z.translateLevels k, c.z'.translateLevels (-k), c.R + k.natAbs, c.opposite_pairs.translateLevels k, c.int.translateLevels k⟩
theorem shift_cell_preserves_compatibility {c : IntegralOppositePair M} {n n' : M.F}
    (h : IsSplitAlongFiltration n n' c.z ∧ IsSplitAlongFiltration n n' c.z') (k : ℤ) :
    IsSplitAlongFiltration n n' (shiftGridCell c k).z ∧ IsSplitAlongFiltration n n' (shiftGridCell c k).z' :=
  ⟨fun a ↦ h.1 (a - k), fun a ↦ h.2 (a - -k)⟩
end
section
variable {M : RankedSubspaceSystem.{0} K} {A B : M.Sub Unit}

/-- Both cells are compatible with the subspace and their corresponding filtration steps agree after intersecting with it. -/
structure CellsAgreeOnSubspace (A : M.Sub Unit) (c c' : IntegralOppositePair M) : Prop where
  pairwise_split : IsSplitElement c.z c.z' A
  second_cell_compatible : IsSplitElement c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace CellsAgreeOnSubspace
variable {c c' : IntegralOppositePair M} (h : CellsAgreeOnSubspace A c c')
include h
theorem symm : CellsAgreeOnSubspace A c' c := ⟨h.second_cell_compatible, h.pairwise_split, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : CellsAgreeOnSubspace A (c.smul n) (c'.smul n) := by
  refine ⟨h.pairwise_split.smul _, h.second_cell_compatible.smul _, ?_, ?_⟩ <;>
    simp only [IntegralOppositePair.smul, smul_filtration_step (Nat.cast_ne_zero.2 hn), h.z, h.z', implies_true]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedGradedFamily M} (hApproximationComparison : 𝔟 ≤ .const A)
include hg hApproximationComparison
private theorem graded_piece_inf_eq_of_cells_agree {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.shiftedMeet g c.z R j ⊓ A = 𝔟.shiftedMeet g c'.z R j ⊓ A := by
  have hCoordinateImageBound : 𝔟.jetFiber g (2 * R + 1) ≤ PolynomialFiltrations.coordinateProduct fun _ ↦ A :=
    (jet_fiber_mono hApproximationComparison g _).trans (jet_fiber_const A hg _).le
  have lead (Z : Fin (2 * R + 1) → M.Sub Unit) :
      (𝔟.jetFiber g (2 * R + 1) ⊓ PolynomialFiltrations.coordinateProduct Z).map (tensorFunctional K (2 * R + 1) j) ≤ A := by
    refine subspace_map_le_iff_le_pullback.2 (inf_le_left.trans (hCoordinateImageBound.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1
    funext _ i
    grind [tensorFunctional]
  unfold shiftedMeet
  rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  rw [← inf_eq_left.2 hCoordinateImageBound, inf_assoc, inf_assoc, coordinate_product_inf, coordinate_product_inf]
  simp [inf_comm A, h.z]

private theorem specialization_le_of_radius_eq (hR : c.R = c'.R) : 𝔟.gradedJetEvaluation g c ≤ 𝔟.gradedJetEvaluation g c' := by
  refine iSup_le fun ⟨j, hj⟩ ↦ le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((cell_specialization_mono c hApproximationComparison).trans_eq
    ((cell_specialization_const hg c A).trans (c.associated_graded_eq_of_compatible h.pairwise_split)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.graded_piece_inf_eq_of_cells_agree hg hApproximationComparison (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

/-- Cells agreeing on a subspace give the same specialization of every level family bounded by that constant subspace. -/
theorem specialization_eq_of_cells_agree : 𝔟.gradedJetEvaluation g c = 𝔟.gradedJetEvaluation g c' := by
  let c₁ : IntegralOppositePair M := ⟨c.z, c.z', max c.R c'.R, c.opposite_pairs, c.int.mono (le_max_left _ _)⟩
  let c₂ : IntegralOppositePair M := ⟨c'.z, c'.z', max c.R c'.R, c'.opposite_pairs, c'.int.mono (le_max_right _ _)⟩
  have h₁ : CellsAgreeOnSubspace A c₁ c₂ := ⟨h.pairwise_split, h.second_cell_compatible, h.z, h.z'⟩
  rw [← cell_specialization_congr hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by aesop) (by aesop),
    ← cell_specialization_congr hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by aesop) (by aesop)]
  exact le_antisymm (h₁.specialization_le_of_radius_eq hg hApproximationComparison rfl) (h₁.symm.specialization_le_of_radius_eq hg hApproximationComparison rfl)

end CellsAgreeOnSubspace

private theorem det_fin_two_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := by simp [projective_chart_det_eq_one]

variable [Infinite K] {Λ : IsAdmissibleReindexing K} (j : ℕ) (s : OnePoint K) {e c c' : IntegralOppositePair M}

private theorem exists_near_generator_from_level (x : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, valuationDistance x (gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, hApproximationComparison, tendsto_of_approximation⟩ := x.2 ε hε
  obtain ⟨𝔞, ha, e⟩ : ∃ 𝔞 ha, gen Λ (f + j) 𝔞 ha = gen Λ f 𝔟 hApproximationComparison :=
    j.rec ⟨𝔟, hApproximationComparison, rfl⟩ fun n ⟨𝔞, ha, e⟩ ↦ ⟨_, _, (gen_pull_succ_eq (f + n) ha).trans e⟩
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]
                      exact (family_dist_le_iff_pointwise _ _ _).2 tendsto_of_approximation⟩

private theorem const_family_eq_gen_const (f : ℕ) : constantLift Λ A = gen Λ f (.const A)
    (const_family_bounded_zero_defect A).1 := ext fun _ ↦ (evaluation_fiber_const A _).symm

private theorem cell_order_map_const_eq_of_compatible (h : IsSplitElement c.z c.z' A) :
    cellSpecializationOrderMap j s c (constantLift Λ A) = A := by
  rw [const_family_eq_gen_const j]
  exact (cell_specialization_order_map_gen j s c 0 _ _).trans
    ((cell_specialization_const (det_fin_two_ne_zero _) _ A).trans ((c.smul _).associated_graded_eq_of_compatible (h.smul _)))

theorem CellsAgreeOnSubspace.cellSpecializationOrderMap (h : CellsAgreeOnSubspace A c c') {y : CompletedSubspaceFamily Λ M} (hy : y ≤ constantLift Λ A) :
    CompletedSubspaceFamily.cellSpecializationOrderMap j s c y = CompletedSubspaceFamily.cellSpecializationOrderMap j s c' y := by
  refine eq_of_valuation_distance_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (valuation_distance_nonneg ..))
  obtain ⟨i, 𝔟, hApproximationComparison, tendsto_of_approximation⟩ := exists_near_generator_from_level j y (half_pos hε)
  generalize hRepresentationEq : gen Λ (j + i) _ (hApproximationComparison.meet_closed (const_family_bounded_zero_defect A).1) = G
  have hG : valuationDistance y G ≤ ε / 2 := by
    rw [← hRepresentationEq, gen_inf_eq _ hApproximationComparison (const_family_bounded_zero_defect A).1, ← const_family_eq_gen_const, ← inf_eq_left.2 hy]
    exact (valuation_distance_inf_inf_le _ _ _).trans tendsto_of_approximation
  have d₁ := valuation_distance_image_le (CompletedSubspaceFamily.cellSpecializationOrderMap j s c).mono (val_cell_specialization_order_map j s c) y G
  rw [show CompletedSubspaceFamily.cellSpecializationOrderMap j s c G = CompletedSubspaceFamily.cellSpecializationOrderMap j s c' G by
    rw [← hRepresentationEq, cell_specialization_order_map_gen, cell_specialization_order_map_gen]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).specialization_eq_of_cells_agree (det_fin_two_ne_zero _)
      (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right)] at d₁
  linarith [valuation_distance_triangle (CompletedSubspaceFamily.cellSpecializationOrderMap j s c y) (CompletedSubspaceFamily.cellSpecializationOrderMap j s c' G) (CompletedSubspaceFamily.cellSpecializationOrderMap j s c' y),
    valuation_distance_comm y G, valuation_distance_image_le (CompletedSubspaceFamily.cellSpecializationOrderMap j s c').mono (val_cell_specialization_order_map j s c') G y]

/-- Specializing the intersection with a compatible summand equals intersecting the specialization with the summand for a pointwise split family. -/
theorem cell_order_map_inf_const_of_split (hAB : A ⊓ B = ⊥) (hc : IsSplitElement c.z c.z' A ∧ IsSplitElement c.z c.z' B) {x : CompletedSubspaceFamily Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    cellSpecializationOrderMap j s c x ⊓ A = cellSpecializationOrderMap j s c (x ⊓ constantLift Λ A) := by
  set F := cellSpecializationOrderMap (Λ := Λ) j s c
  have hSpecializedLeftLe : F (x ⊓ constantLift Λ A) ≤ A := (F.mono inf_le_right).trans (cell_order_map_const_eq_of_compatible j s hc.1).le
  have hSpecializedRightLe : F (x ⊓ constantLift Λ B) ≤ B := (F.mono inf_le_right).trans (cell_order_map_const_eq_of_compatible j s hc.2).le
  have split {P Q : M.Sub Unit} (hP : P ≤ A) (hQ : Q ≤ B) : val (P ⊔ Q) = val P + val Q := by
    have := val_sup_add_val_inf P Q
    rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), NormalizedCompleteValuedLattice.val_bot, add_zero] at this
  have rayClassCharacterData : val x = val (x ⊓ constantLift Λ A) + val (x ⊓ constantLift Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((tendsto_subspace_inf x _).add (tendsto_subspace_inf x _)).congr fun t ↦ ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, val_eval_eq_family_val]
  have hsup : F (x ⊓ constantLift Λ A) ⊔ F (x ⊓ constantLift Λ B) = F x := by
    refine eq_of_le_of_val_le (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split hSpecializedLeftLe hSpecializedRightLe, val_cell_specialization_order_map, val_cell_specialization_order_map, val_cell_specialization_order_map, rayClassCharacterData]
  rw [← hsup, sup_inf_assoc_of_le _ hSpecializedLeftLe,
    le_bot_iff.1 ((inf_le_inf_right A hSpecializedRightLe).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

/-- Agreement of two compatible cells on a grade implies agreement of the specialized steps on that grade. -/
theorem specialization_inf_grade_eq (ξ : CompletedFamilyFiltration Λ M) (hξ : ∀ t, IsSplitAlongFiltration e.z e.z' (ξ.evaluationFiber t))
    (hc : IsSplitAlongFiltration e.z e.z' c.z ∧ IsSplitAlongFiltration e.z e.z' c.z')
    (hc' : IsSplitAlongFiltration e.z e.z' c'.z ∧ IsSplitAlongFiltration e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ gradedSlice e m = c'.z.step t ⊓ gradedSlice e m ∧
      c.z'.step t ⊓ gradedSlice e m = c'.z'.step t ⊓ gradedSlice e m) (t : ℝ) :
    (ξ.gradedJetEvaluation j s c).step t ⊓ gradedSlice e m = (ξ.gradedJetEvaluation j s c').step t ⊓ gradedSlice e m := by
  have hx u :=
    eq_inf_grade_sup_inf_complement (hξ u t) m
  show cellSpecializationOrderMap j s c (ξ.step t) ⊓ _ = cellSpecializationOrderMap j s c' (ξ.step t) ⊓ _
  rw [cell_order_map_inf_const_of_split j s (cell_grade_inf_complement_eq_bot e m) (cell_grade_compatible_with_pair hc m) hx,
    cell_order_map_inf_const_of_split j s (cell_grade_inf_complement_eq_bot e m) (cell_grade_compatible_with_pair hc' m) hx]
  exact CellsAgreeOnSubspace.cellSpecializationOrderMap j s ⟨(cell_grade_compatible_with_pair hc m).1, (cell_grade_compatible_with_pair hc' m).1, fun u ↦ (h u).1, fun u ↦ (h u).2⟩ inf_le_right

/-- Shifting the assembled cells by independent integers on the grades preserves specialization of compatible completed filtrations. -/
theorem specialization_eq_of_cellwise_shifts {cs : ℤ → IntegralOppositePair M} {k : ℤ → ℤ}
    (hc : IsCellwiseAssembly e c cs) (hc' : IsCellwiseAssembly e c' fun m ↦ shiftGridCell (cs m) (k m)) (ξ : CompletedFamilyFiltration Λ M)
    (hξ : ∀ t, IsSplitAlongFiltration e.z e.z' (ξ.evaluationFiber t)) (hk : ∀ m, IsSplitAlongFiltration e.z e.z' (cs m).z ∧
      IsSplitAlongFiltration e.z e.z' (cs m).z') : ξ.gradedJetEvaluation j s c' = ξ.gradedJetEvaluation j s c := by
  refine ValuedFiltration.ext (funext fun t ↦ eq_of_inf_cell_grades_eq
    (ξ.filtration_specialization_compatible j s c' e.opposite_pairs hξ hc'.pairwise_split.1 hc'.pairwise_split.2 t)
    (ξ.filtration_specialization_compatible j s c e.opposite_pairs hξ hc.pairwise_split.1 hc.pairwise_split.2 t) fun m _ ↦ ?_)
  rw [specialization_inf_grade_eq j s ξ hξ hc'.pairwise_split (shift_cell_preserves_compatibility hc.pairwise_split (k m)) (fun u ↦
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    ξ.cell_specialization_congr j s c (shiftGridCell c (k m)) (k m) rfl rfl]
end
section
open Set ValuedFiltration.Flat

/-- Clamps a real number to the symmetric interval determined by a natural radius and takes the integer floor. -/
def clampedFloor (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem le_clamped_floor_iff {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ clampedFloor R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [clampedFloor, Int.le_floor, le_max_iff, le_min_iff]

theorem clamped_floor_mem_Icc (R : ℕ) (x : ℝ) : clampedFloor R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_clamped_floor_iff.2 (.inl (by simp)), ?_⟩
  rw [clampedFloor, Int.floor_le_iff]
  push_cast
  grind

theorem clamped_floor_eq_floor_of_abs_le {R : ℕ} {x : ℝ} (h : |x| ≤ R) : clampedFloor R x = ⌊x⌋ := by
  rw [clampedFloor, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_clamped_floor (R : ℕ) : Measurable fun x ↦ (clampedFloor R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {M : RankedSubspaceSystem.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : ValuedFiltration.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem flat_rep_bounded_round {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω ↦ clampedFloor R (f ω)) (truncateToIntegralFiltration R x) := by
  have hm := (measurable_clamped_floor R).comp (Φ.profile_measurable hx)
  refine flat_rep_of_superlevel_steps hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω ↦ ?_)) fun a ↦ ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (clamped_floor_mem_Icc R (f ω)))
  simp [truncateToIntegralFiltration, step_discretize_levels, step_truncate_range, zero_add, one_mul, sub_zero, div_one]
  split_ifs with h₁ h₂ <;> [refine Φ.represents_univ_top.congr ?_; refine (represents_superlevel_step hx _).congr ?_;
    refine Φ.represents_empty_bot.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, le_clamped_floor_iff]

/-- An integer-valued function represents a cell when its superlevel sets and those of its negative represent the two families of steps. -/
structure HasGridCellFlatRepresentation (Φ : ValuedFiltration.Flat (M.Sub Unit) ν) (c : IntegralOppositePair M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.RepresentsMeasurableSet {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.RepresentsMeasurableSet {ω | t ≤ -μ ω} (c.z'.step t)

/-- A flat representation of the constituent data gives a representation of the resulting grid cell by an integer-valued function. -/
theorem IsScaledGridCell.has_grid_cell_flat_representation {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : IntegralOppositePair M}
    (h : IsScaledGridCell n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω ↦ -f ω) n') :
    HasGridCellFlatRepresentation Φ c fun ω ↦ clampedFloor R (κ * f ω + θ) := by
  have hz := h.z ▸ flat_rep_bounded_round (Flat.translateLevels (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.profile_measurable hz).neg (Φ.memLp hz).neg
  exact ⟨Flat.represents_superlevel_step hz, fun t ↦ h.opposite_grid_side_unique (Flat.opposite_pairs hz hu) (Flat.pairwise_split hn hn' hu) ▸ Flat.represents_superlevel_step hu t⟩

variable {e c c' : IntegralOppositePair M} {μ φ ψ : Ω → ℤ}
theorem HasGridCellFlatRepresentation.gradedSlice (h : HasGridCellFlatRepresentation Φ e μ) (m : ℤ) : Φ.RepresentsMeasurableSet {ω | μ ω = m} (gradedSlice e m) :=
  ((h.z m).meet_closed (h.z' (-m))).congr (by ext
                                              simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem HasGridCellFlatRepresentation.shift (h : HasGridCellFlatRepresentation Φ c φ) (k : ℤ) : HasGridCellFlatRepresentation Φ (shiftGridCell c k) fun ω ↦ φ ω + k := by
  refine ⟨fun t ↦ (h.z _).congr ?_, fun t ↦ (h.z' _).congr ?_⟩ <;>
    ext <;> simp <;> constructor <;> intro <;> linarith

/-- The assembled step represents the superlevel set obtained by choosing the appropriate function on each grade. -/
private theorem represents_assembled_superlevel_set (he : HasGridCellFlatRepresentation Φ e μ) (hμ : ∀ ω, μ ω ∈ cellGradeIndices e) {x : M.F} {xs : ℤ → M.F}
    (hx : IsSplitAlongFiltration e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ gradedSlice e m = (xs m).step t ⊓ gradedSlice e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.RepresentsMeasurableSet {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.RepresentsMeasurableSet {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [eq_sup_inf_cell_grades (hx t), sup_congr rfl fun m _ ↦ eq m]
  refine (RepresentsMeasurableSet.generated_finset_sup _ fun m _ ↦ (hg m).meet_closed (he.gradedSlice m)).congr ?_
  aesop

theorem IsCellwiseAssembly.has_grid_cell_flat_representation {cs : ℤ → IntegralOppositePair M} (h : IsCellwiseAssembly e c cs) (he : HasGridCellFlatRepresentation Φ e μ) (hμ : ∀ ω, μ ω ∈ cellGradeIndices e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, HasGridCellFlatRepresentation Φ (cs m) (φ m)) : HasGridCellFlatRepresentation Φ c fun ω ↦ φ (μ ω) ω :=
  ⟨fun t ↦ represents_assembled_superlevel_set he hμ h.pairwise_split.1 (fun m ↦ (h.eq m t).1) fun m ↦ (hcs m).z t,
    fun t ↦ represents_assembled_superlevel_set he hμ h.pairwise_split.2 (fun m ↦ (h.eq m t).2) fun m ↦ (hcs m).z' t⟩

/-- If the integer representatives of two cells agree outside a measurable set, the specialized step distance is at most four times its measure. -/
theorem HasGridCellFlatRepresentation.specialization_step_dist_le_measure [Infinite K] {Λ : IsAdmissibleReindexing K} (h : HasGridCellFlatRepresentation Φ c φ) (h' : HasGridCellFlatRepresentation Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : CompletedFamilyFiltration Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : valuationDistance ((ξ.gradedJetEvaluation j s c).step a) ((ξ.gradedJetEvaluation j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exists_subspace_rep_measurable_set hB.compl
  obtain ⟨T, hT⟩ := Φ.exists_subspace_rep_measurable_set hB
  have hT' : Φ.RepresentsMeasurableSet Bᶜᶜ T := by simp_all
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.RepresentsMeasurableSet {ω | t ≤ u ω} U → Φ.RepresentsMeasurableSet {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv ↦
    (hU.meet_closed hS).eq_of_same_limit_data ((hV.meet_closed hS).congr (by aesop))
  refine (ξ.specialization_dist_le_four_mul_rank j s c c' (hS.isCompl_steps_of_atomless_level hT') (fun a ↦ ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩) (fun a ↦ ⟨off (h.z a) (h'.z a) fun ω hω ↦ by simp_all,
      off (h.z' a) (h'.z' a) fun ω hω ↦ by simp_all⟩) a).trans_eq ?_
  rw [← lattice_val_eq_subspace_rank, hT.stepBoxUnion_val_eq_measure]
end
section
open Set
/-- The pairs of real values for which the shifted floors disagree at the selected subdivision index. -/
private def roundingMismatchSet (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem measurableSet_rounding_mismatch (J i : ℕ) : MeasurableSet (roundingMismatchSet J i) :=
  (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem exists_integer_in_mismatch_interval {J i : ℕ} (shift_scale_tendsto_atTop : 0 < J) {q : ℝ × ℝ} (h : q ∈ roundingMismatchSet J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := by simp_all
  set d := (J : ℝ) * (q.1 - q.2)
  have scaledMidpointDistance : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    grind
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := by bound
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h))) hJ', mul_lt_mul_of_pos_left hi hJ', mul_one_div_cancel hJ'.ne', mul_div_cancel₀ (i : ℝ) hJ'.ne']
private theorem pairwise_disjoint_rounding_mismatch {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J ↦ roundingMismatchSet J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' ↦ ne ?_
  obtain ⟨k, hk, hk'⟩ := exists_integer_in_mismatch_interval i.pos h
  obtain ⟨l, hl, hl'⟩ := exists_integer_in_mismatch_interval i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast
    linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast
    linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | hReverseComparison
  · nlinarith
  · omega
  nlinarith
/-- Outside the rounding mismatch set, the clamped floors agree after applying the stated integer correction. -/
private theorem clamped_floor_shift_eq_of_no_mismatch {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ roundingMismatchSet J i) {m : ℤ} (hm : m = clampedFloor R' (Q * J * (a + b) + 0)) :
    clampedFloor R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      clampedFloor R (Q * -b + (i : ℕ) / J) := by
  have shift_scale_tendsto_atTop : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have hScaleNonneg : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg hScaleNonneg (sub_nonneg.2 a₂)) (mul_nonneg hScaleNonneg (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg hScaleNonneg (sub_nonneg.2 b₂)) (mul_nonneg hScaleNonneg (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, clamped_floor_eq_floor_of_abs_le]
    rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 shift_scale_tendsto_atTop.le, mul_nonneg pb.1 shift_scale_tendsto_atTop.le,
      mul_nonneg pa.2 shift_scale_tendsto_atTop.le, mul_nonneg pb.2 shift_scale_tendsto_atTop.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one shift_scale_tendsto_atTop).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [clamped_floor_eq_floor_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    clamped_floor_eq_floor_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [roundingMismatchSet, not_not] at h
  grind
variable {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] {Λ : IsAdmissibleReindexing K}
  {α α' β β' : M.F}
theorem AreCompatibleOppositePairs.box_opposite_pairs_in_common_flat (H : AreCompatibleOppositePairs α α' β β') : ValuedFiltration.IsOppositeFiltration (α ⊞₂ β) (α' ⊞₂ β') ∧
    ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') α ∧ ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨u, v⟩ := h2.parallel_set_reciprocal_of_opposites h1 h3.1 h3.2
  have par := fun z ↦ (h2.is_split_along_iff_pairing_sum_zero z).1
  obtain ⟨o, sum⟩ := MetricCone.box_opposite_pairs_in_common_flat h2 h1 (par _ u) (par _ v)
  exact ⟨o, (IsOppositeFiltration.is_split_along_iff_pairing_sum_zero o _).2 (sum _ (par _ u) ((h1.is_split_along_iff_pairing_sum_zero _).1 h1.is_split_along_opposite_left)),
    (IsOppositeFiltration.is_split_along_iff_pairing_sum_zero o _).2 (sum _ (par _ v) ((h1.is_split_along_iff_pairing_sum_zero _).1 h1.is_split_along_opposite_right))⟩
theorem AreCompatibleOppositePairs.prime_grid_directions_compatible (H : AreCompatibleOppositePairs α α' β β') {κ θ R e}
    (he : IsScaledGridCell (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    IsSplitAlongFiltration e.z e.z' (primePowerGridCell p H.first_pair_opposite j τ ϱ).z ∧ IsSplitAlongFiltration e.z e.z' (primePowerGridCell p H.first_pair_opposite j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.box_opposite_pairs_in_common_flat
  exact ((is_prime_power_grid_cell p H.first_pair_opposite j τ ϱ).grid_cell_compatible_with_common_pair o k k').imp he.pairwise_split he.pairwise_split
variable [Infinite K]
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {a b : Ω → ℝ}
/-- The union of the sets where either function exceeds the absolute cutoff. -/
private def tailExceptionalSet (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem measurableSet_tail_exception (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (tailExceptionalSet a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem tendsto_measure_tail_exception_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ ↦ ν.real (tailExceptionalSet a b ϱ)) atTop (𝓝 0) := by
  have empty : ⋂ ϱ, tailExceptionalSet a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp [tailExceptionalSet, mem_union, mem_ofPred_eq] at this
    grind
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n ↦ (measurableSet_tail_exception ha hb n).nullMeasurableSet) (fun m n hmn ω hω ↦ by
    have : (m : ℝ) ≤ n := by simp_all
    simp [tailExceptionalSet, mem_union, mem_ofPred_eq] at hω ⊢
    grind) ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  simpa
private theorem sqrt_four_mul_le_div_add {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ), div_mul_cancel₀ x hτ.ne']⟩
/-- For every sufficiently large cutoff and every level, assembled cells can be chosen with total specialization error bounded by the subdivision count times the tolerance. -/
theorem exists_assembled_grid_dist_sum_le (hM : M.totalValuation = 1) (H : AreCompatibleOppositePairs α α' β β') (hβ : IsOppositeFiltration β' β)
    (ξ : CompletedFamilyFiltration Λ M) (hξ : ∀ t, IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ cutoffThreshold J : ℕ, 0 < J ∧ ∀ ϱ ≥ cutoffThreshold, ∀ j, ∃ (e : IntegralOppositePair M) (c : Fin J → IntegralOppositePair M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ IsScaledGridCell (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, IsCellwiseAssembly e (c i) fun m ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.gradedJetEvaluation j s (c i)) (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have ⟨h1, h2, h3⟩ := H
  have comm : IsCompatibleOppositeFamily (fun i : Bool ↦ cond i α β) fun i ↦ cond i α' β' := by
    refine ⟨fun i ↦ by aesop, fun i i' ↦ ?_⟩
    cases i <;> cases i'
    exacts [⟨h2.is_split_along_opposite_left, h2.is_split_along_opposite_right⟩, h2.parallel_set_reciprocal_of_opposites h1 h3.1 h3.2, h3, ⟨h1.is_split_along_opposite_left, h1.is_split_along_opposite_right⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.exists_common_flat_of_opposite_families
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((tendsto_dist_truncate_nat ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have hScaledErrorBudget : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
                                                 nlinarith
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) shift_scale_tendsto_atTop
  obtain ⟨cutoffThreshold, hTailBoundEventually⟩ := eventually_atTop.1 ((tendsto_measure_tail_exception_zero (ν := ν) (Φ.profile_measurable ha)
    (Φ.profile_measurable hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨cutoffThreshold, J, Nat.cast_pos.1 hJ₀, fun ϱ hShiftNonneg j ↦ ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by linarith)
  obtain ⟨e, he⟩ := exists_scaled_shifted_grid_cell H.box_opposite_pairs_in_common_flat.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J ↦ exists_cellwise_assembly e
    (fun m ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m ↦ (is_prime_power_grid_cell p H.first_pair_opposite j _ ϱ).range.le) fun m ↦ H.prime_grid_directions_compatible he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J ↦ (fun ω ↦ ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    roundingMismatchSet J i
  have localMetricSpace : ∀ i, MeasurableSet (B i) := fun i ↦
    (measurableSet_rounding_mismatch J i).preimage (by have := Φ.profile_measurable ha
                                                       have := Φ.profile_measurable hb
                                                       fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := univ) (t := B)
      (fun i _ ↦ localMetricSpace i) fun i _ i' _ ne ↦ (pairwise_disjoint_rounding_mismatch ne).preimage _
    rwa [Φ.real_mass_eq_total_rank, show totalValuation (M.Sub Unit) = 1 from hM] at this
  have hPointwiseSpecializationBound : ∀ i, dist (ξ.gradedJetEvaluation j s (c i)) (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i ↦ by
    have d := dist_le_truncation_add_step_error (fun t ↦ show valuationDistance ((ξ.gradedJetEvaluation j s (c i)).step t) ((ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)).step t) ≤ 4 * ν.real (tailExceptionalSet (f true) (f false) ϱ ∪ B i) by
      set cs := fun m : ℤ ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
      set k : ℤ → ℤ := fun m ↦ if m ∈ cellGradeIndices e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
      have hShiftAbsLeMax := fun m ↦ by
        by_cases hm : m ∈ cellGradeIndices e
        exacts [le_sup (f := fun m ↦ (k m).natAbs) hm, by simp [k, hm]]
      have hCellwiseCompatibility := fun m : ℤ ↦ H.prime_grid_directions_compatible (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
      obtain ⟨c', hc'⟩ := exists_cellwise_assembly e (fun m ↦ shiftGridCell (cs m) (k m))
        (fun m ↦ add_le_add (is_prime_power_grid_cell p H.first_pair_opposite j _ ϱ).range.le (hShiftAbsLeMax m))
        fun m ↦ shift_cell_preserves_compatibility (hCellwiseCompatibility m) _
      rw [← specialization_eq_of_cellwise_shifts j s (hc i) hc' ξ (fun t ↦ he.pairwise_split (hξ t)) hCellwiseCompatibility]
      have hClampedFloorInGradeRange : ∀ x, clampedFloor (2 * J * (ϱ * p ^ j)) x ∈ cellGradeIndices e := fun x ↦ by
        rw [cellGradeIndices, he.range]
        exact clamped_floor_mem_Icc _ x
      refine (hc'.has_grid_cell_flat_representation (he.has_grid_cell_flat_representation (Φ.add ha hb) (by simpa only [neg_add, cond_true, cond_false] using Φ.add ha' hb'))
        (fun ω ↦ hClampedFloorInGradeRange _) fun m ↦ ((is_prime_power_grid_cell p H.first_pair_opposite j _ ϱ).has_grid_cell_flat_representation ha ha').shift (k m)).specialization_step_dist_le_measure
        ((is_prime_power_grid_cell p hβ j ((i : ℕ) / J) ϱ).has_grid_cell_flat_representation hb' (by simp_all))
        ((measurableSet_tail_exception (Φ.profile_measurable ha) (Φ.profile_measurable hb) ϱ).union (localMetricSpace i)) (fun ω hω ↦ ?_) ξ j s t
      simp [tailExceptionalSet, mem_ofPred_eq, not_or, not_lt] at hω
      simp only [k, hClampedFloorInGradeRange]
      exact clamped_floor_shift_eq_of_no_mismatch (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by simp)
        (by simp) i hω.1.1 hω.1.2 hω.2 rfl) A
    rw [dist_truncation_eq_of_distribution_eq (ξ.law_cell_specialization_eq j s _), dist_truncation_eq_of_distribution_eq (ξ.law_cell_specialization_eq j s _),
      NNReal.coe_natCast] at d
    have r := (sqrt_four_mul_le_div_add measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      ((measureReal_union_le _ (B i)).trans (add_le_add_left (hTailBoundEventually ϱ hShiftNonneg) _)) hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith
  refine (sum_le_sum fun i _ ↦ hPointwiseSpecializationBound i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at shift_scale_tendsto_atTop
    nlinarith
  simp [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  nlinarith
end
section
variable {M N : RankedSubspaceSystem.{0} K}
/-- Reduction commutes with intersection by the corresponding grade under the stated compatibility conditions. -/
theorem reduction_inf_cell_grade {e : IntegralOppositePair M} {e' : IntegralOppositePair N} (d : RankPreservingSubspaceMorphism M N) (hR : e'.R = e.R)
    (hz : e'.z = d.actOnFiltration2 e.z) (hz' : e'.z' = d.actOnFiltration2 e.z') {S : M.Sub Unit}
    (hS : IsSplitElement e.z e.z' S)
    (hS' : IsSplitElement e'.z e'.z' (d.gradedTarget Unit S)) {m : ℤ} (hm : m ∈ cellGradeIndices e') :
    d.gradedTarget Unit S ⊓ gradedSlice e' m = d.gradedTarget Unit (S ⊓ gradedSlice e m) := by
  have g := (d.gradedTarget Unit).mono
  have le : ∀ m, d.gradedTarget Unit (S ⊓ gradedSlice e m) ≤ d.gradedTarget Unit S ⊓ gradedSlice e' m := fun m ↦ by
    unfold gradedSlice
    rw [hz, hz']
    exact le_inf (g inf_le_left) ((g inf_le_right).trans (g.map_inf_le _ _))
  have hr : cellGradeIndices e' = cellGradeIndices e := by grind [cellGradeIndices]
  exact (ContinuousValuedLattice.eq_of_le_of_val_le (le m)
    ((sum_eq_sum_iff_of_le fun m _ ↦ ContinuousValuedLattice.val_le_val_of_le (le m)).1 (by
    rw [← hr, ← val_eq_sum_val_inf_cell_grades hS', hr, show val (d.gradedTarget Unit S) = val S from d.preserves_subspace_rank Unit S,
      val_eq_sum_val_inf_cell_grades hS]
    exact sum_congr rfl fun m _ ↦ d.preserves_subspace_rank Unit _) m (hr ▸ hm)).ge).symm
/-- Permuting the family independently on each grade preserves the sum of pairings with a compatible filtration. -/
theorem sum_inner_eq_of_grade_permutations {ι : Type} [Fintype ι] {e : IntegralOppositePair M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, IsSplitAlongFiltration e.z e.z' (x i)) (hy : ∀ i, IsSplitAlongFiltration e.z e.z' (y i))
    (hz : IsSplitAlongFiltration e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ cellGradeIndices e, ∀ t, (x i).step t ⊓ gradedSlice e m = (y (σ m i)).step t ⊓ gradedSlice e m) :
    ∑ i, conePairing (x i) z = ∑ i, conePairing (y i) z := by
  have step : ∀ a, ∑ i, conePairing (unitStep ((x i).step a)) z = ∑ i, conePairing (unitStep ((y i).step a)) z :=
    fun a ↦ by
    simp [inner_single_step_eq_sum_grades (hx _ a) hz, inner_single_step_eq_sum_grades (hy _ a) hz]
    refine sum_comm.trans ((sum_congr rfl fun m hm ↦ ?_).trans sum_comm)
    refine (sum_congr rfl fun i _ ↦ ?_).trans ((Equiv.ofBijective _ (hσ m)).sum_comp _)
    simp_all
  simp [pairing_eq_integral_centered_step (x _), pairing_eq_integral_centered_step (y _)]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_centered_weighted_tail _ _,
    ← integral_finsetSum _ fun i _ ↦ integrable_centered_weighted_tail _ _]
  simp_all
private theorem exists_finitary_perm_agrees_on_prefix {J : ℕ} (shift_scale_tendsto_atTop : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by simp_all
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i ↦ ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i ↦ ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by simp_all⟩,
    Finite.injective_iff_bijective.1 fun i i' e ↦ Fin.ext ?_, fun i ↦ ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    simp_all
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by simp,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : IsOppositeFiltration n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem prime_power_grid_cell_forward_eq :
    (primePowerGridCell p h j θ ϱ).z = truncateToIntegralFiltration (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).translateLevels θ) :=
  (is_prime_power_grid_cell p h j θ ϱ).z
theorem compatible_with_prime_grid_of_pair {x} (hx : ValuedFiltration.IsSplitAlongFiltration n n' x) :
    ValuedFiltration.IsSplitAlongFiltration (primePowerGridCell p h j θ ϱ).z (primePowerGridCell p h j θ ϱ).z' x :=
  (is_prime_power_grid_cell p h j θ ϱ).pairwise_split hx
theorem prime_grid_directions_compatible : ValuedFiltration.IsSplitAlongFiltration n n' (primePowerGridCell p h j θ ϱ).z ∧ ValuedFiltration.IsSplitAlongFiltration n n' (primePowerGridCell p h j θ ϱ).z' :=
  (is_prime_power_grid_cell p h j θ ϱ).pairCompatibility
theorem prime_grid_compatible_with_common_pair {u u'} (hu : ValuedFiltration.IsOppositeFiltration u u') (h₁ : ValuedFiltration.IsSplitAlongFiltration u u' n)
    (h₂ : ValuedFiltration.IsSplitAlongFiltration u u' n') :
    ValuedFiltration.IsSplitAlongFiltration u u' (primePowerGridCell p h j θ ϱ).z ∧ ValuedFiltration.IsSplitAlongFiltration u u' (primePowerGridCell p h j θ ϱ).z' :=
  (is_prime_power_grid_cell p h j θ ϱ).grid_cell_compatible_with_common_pair hu h₁ h₂
theorem prime_power_grid_cell_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (h' : IsOppositeFiltration (mapFiltration φ hφ n) (mapFiltration φ hφ n')) :
    (primePowerGridCell p h' j θ ϱ).z = mapFiltration φ hφ (primePowerGridCell p h j θ ϱ).z ∧
      (primePowerGridCell p h' j θ ϱ).z' = mapFiltration φ hφ (primePowerGridCell p h j θ ϱ).z' := by
  have hz : (primePowerGridCell p h' j θ ϱ).z = mapFiltration φ hφ (primePowerGridCell p h j θ ϱ).z := by
    rw [prime_power_grid_cell_forward_eq, prime_power_grid_cell_forward_eq]
    exact (map_bounded_round_smul_shift _ hφ _ _ _ _ _).symm
  refine ⟨hz, (is_prime_power_grid_cell p h' j θ ϱ).opposite_grid_side_unique ?_ ((isometric_hom_preserves_convolution φ hφ).2 (prime_grid_directions_compatible h j θ ϱ).2)⟩
  exact hz ▸ (opposite_map_filtration φ hφ).2 (opposite_pairs _)
/-- The two rescaled grid filtrations approximate the opposite pair within the truncation errors plus twice the inverse prime-power scale. -/
theorem dist_rescaled_prime_grid_le (hM : M.totalValuation = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (primePowerGridCell p h j θ ϱ).z) n ≤ dist n (n.truncateRange ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (primePowerGridCell p h j θ ϱ).z') n' ≤ dist n (n.truncateRange ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (is_prime_power_grid_cell p h j θ ϱ).dist_le_of_near_minimizers hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by linarith)
/-- A uniform step distance bound controls the filtration distance up to the two truncation errors. -/
theorem dist_le_truncation_add_sqrt_step_dist (hTotalValuationOne : M.totalValuation = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, ContinuousValuedLattice.valuationDistance (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.truncateRange A) + dist y (y.truncateRange A) + 2 * A * √η :=
  dist_le_truncation_add_step_error hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
/-- Compatible assembled cells approximate the target specializations on average, with a bounded rounded convolution as the splitting filtration. -/
theorem exists_prime_grid_assembly_approx (hM : M.totalValuation = 1) (H : AreCompatibleOppositePairs α α' β β') (hβ : ValuedFiltration.IsOppositeFiltration β' β)
    (ξ : FrobeniusFamilyFiltration p M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ cutoffThreshold J : ℕ, 0 < J ∧ ∀ ϱ ≥ cutoffThreshold, ∀ j, ∃ (e : PolynomialFiltrations.IntegralOppositePair M) (c : Fin J → PolynomialFiltrations.IntegralOppositePair M),
      (∀ S, ValuedFiltration.IsSplitElement (α ⊞₂ β) (α' ⊞₂ β') S → ValuedFiltration.IsSplitElement e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = truncateToIntegralFiltration R (κ • (α ⊞₂ β))) ∧
      (∀ i, IsCellwiseAssembly e (c i) fun m ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.gradedJetEvaluation j s (c i)) (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨cutoffThreshold, J, shift_scale_tendsto_atTop, main⟩ := exists_assembled_grid_dist_sum_le (p := p) hM H hβ ξ hξ s hε
  exact ⟨cutoffThreshold, J, shift_scale_tendsto_atTop, fun ϱ hShiftNonneg j ↦ let ⟨e, c, κ, R, _, he, hc, tendsto_of_approximation⟩ := main ϱ hShiftNonneg j
    ⟨e, c, he.preserves_compatible_subspaces, ⟨κ, R, by rw [he.z, translate_levels_zero]⟩, hc, tendsto_of_approximation⟩⟩
/-- At every level and sufficiently large cutoff, shifts can be chosen so the reduced pairing for the second pair is bounded by the first plus tolerance. -/
theorem exists_shifts_pairing_comparison (hM : M.totalValuation = 1) (H : AreCompatibleOppositePairs α α' β β') (hβ : ValuedFiltration.IsOppositeFiltration β' β)
    (ξ : FrobeniusFamilyFiltration p M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K)
    (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 (α ⊞₂ β)) (d.actOnFiltration2 (α' ⊞₂ β'))) (z : N.F)
    (hz : ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 (α ⊞₂ β)) (d.actOnFiltration2 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ cutoffThreshold : ℕ, ∀ ϱ ≥ cutoffThreshold, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      conePairing (d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j θ' ϱ))) z - ε ≤
        conePairing (d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p H.first_pair_opposite j θ ϱ))) z := by
  have n0 := radial_norm_nonneg z
  obtain ⟨cutoffThreshold, J, shift_scale_tendsto_atTop, tendsto_of_approximation⟩ := exists_assembled_grid_dist_sum_le (p := p) hM H hβ ξ hξ s (ε := ε / (radialNorm z + 1))
    (div_pos hε (by linarith))
  refine ⟨cutoffThreshold, fun ϱ hShiftNonneg j ↦ ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, spliceConfig, hsum⟩ := tendsto_of_approximation ϱ hShiftNonneg j
  obtain ⟨e', hBasisEmbeddingOrPos⟩ := exists_scaled_shifted_grid_cell hd hκ 0 R
  have hz₁ : e'.z = d.actOnFiltration2 e.z := by rw [hBasisEmbeddingOrPos.z, he.z]
                                                 exact (map_bounded_round_smul_shift _ _ _ R κ 0 (α ⊞₂ β)).symm
  have hRoundedCompatible := map_parallel_and_pairing_eq d hd he.pairCompatibility.2
  have hip :=
    mapped_pairing_eq_of_steps_from_chain _ _ _ (by rw [cone_pairing_comm]
                                                    exact (hRoundedCompatible.2.1.trans (cone_pairing_comm _ _)).le)
      (he.grid_step_is_extreme_or_source_step hκ)
  have hz₂ := hBasisEmbeddingOrPos.opposite_grid_side_unique (by rw [hz₁]
                                                                 exact (d.filtration_action_convolution hip).symm.trans ((congrArg d.actOnFiltration2 e.opposite_pairs).trans d.filtration_action_zero2)) hRoundedCompatible.1
  have ke : ∀ {X}, IsSplitAlongFiltration e.z e.z' X → IsSplitAlongFiltration e'.z e'.z' (d.actOnFiltration2 X) := fun hX ↦ by
    rw [hz₁, hz₂]
    exact (map_parallel_and_pairing_eq d (hz₁ ▸ hz₂ ▸ e'.opposite_pairs) hX).1
  have hLeftEndpointFormula := fun t ↦ he.pairwise_split (hξ t)
  have hForwardGridCompatibility := fun τ ↦ H.prime_grid_directions_compatible (p := p) he j τ ϱ
  have hReducedCellCompatibility := fun {c} (hc : _ ∧ _) ↦
    ξ.filtration_specialization_compatible j s c e.opposite_pairs hLeftEndpointFormula hc.1 hc.2
  choose σ hσ hfr using exists_finitary_perm_agrees_on_prefix shift_scale_tendsto_atTop
  have perm := sum_inner_eq_of_grade_permutations (x := fun i ↦ d.actOnFiltration2 (ξ.gradedJetEvaluation j s (c i)))
    (y := fun k : Fin J ↦ d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p H.first_pair_opposite j ((k : ℕ) / J) ϱ)))
    (fun i ↦ ke (hReducedCellCompatibility (spliceConfig i).pairwise_split)) (fun k ↦ ke (hReducedCellCompatibility (hForwardGridCompatibility _))) (hBasisEmbeddingOrPos.pairwise_split hz) hσ fun i m hm t ↦ by
      have gp := fun {c : IntegralOppositePair M} hc ↦ reduction_inf_cell_grade d (hBasisEmbeddingOrPos.range.trans he.range.symm) hz₁ hz₂
        (hReducedCellCompatibility (c := c) hc t) (ke (hReducedCellCompatibility hc) t) hm
      rw [RankPreservingSubspaceMorphism.filtration_action_step2, RankPreservingSubspaceMorphism.filtration_action_step2, gp (spliceConfig i).pairwise_split, gp (hForwardGridCompatibility _),
        specialization_inf_grade_eq j s ξ hLeftEndpointFormula (spliceConfig i).pairwise_split (hForwardGridCompatibility _)
          (fun t ↦ by simpa only [hfr m i] using (spliceConfig i).eq m t) t]
  have bound : ∀ x y, conePairing (d.actOnFiltration2 x) z ≤ conePairing (d.actOnFiltration2 y) z + radialNorm z * dist y x := fun x y ↦ by
    have := d.lipschitz_filtration_morphism.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [cone_pairing_comm, cone_pairing_comm (d.actOnFiltration2 y)]
    nlinarith [cone_pairing_sub_le_norm_mul_dist z (d.actOnFiltration2 x) (d.actOnFiltration2 y), dist_comm x y]
  have q : radialNorm z * (J * (ε / (radialNorm z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := sum_lt_sum_of_nonempty ⟨⟨0, shift_scale_tendsto_atTop⟩, mem_univ _⟩ fun (i : Fin J) _ ↦
    (fun θ hθ ↦ hn θ hθ θ hθ) ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by simp_all)).2 (by simp)⟩
  have hs := sum_le_sum fun (i : Fin J) (_ : i ∈ univ) ↦
    bound (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) (ξ.gradedJetEvaluation j s (c i))
  rw [sum_add_distrib, ← mul_sum, perm] at hs
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  nlinarith
end
section
open Polynomial
open scoped ENNReal
variable {M : RankedSubspaceSystem.{0} K}

/-- The triples of natural exponents with the prescribed total degree. -/
abbrev TernaryDegreeIndices (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
/-- The coefficient matrix of the substitution by a three by three matrix on homogeneous ternary polynomials. -/
def ternarySymPowerMatrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (TernaryDegreeIndices n) (TernaryDegreeIndices n) K := fun m m' ↦
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
/-- Maps the product of filtration steps indexed by ternary exponents through the homogeneous substitution matrix. -/
def ternaryFilteredSubspace (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (TernaryDegreeIndices n) :=
  (PolynomialFiltrations.coordinateProduct fun m : TernaryDegreeIndices n ↦ z.step (R - m.1 0)).map (ternarySymPowerMatrix g n)
/-- Subtracts the filtration mean from the cutoff times the ambient rank. -/
def totalRankDeficit (x : M.F) (c : ℝ) : ℝ := c * M.totalValuation - x.slopeMoment
/-- Computes the first weighted moment of the bounded filtration rank deficit from its mean and squared norm. -/
def weightedRankDeficit (x : M.F) (c : ℝ) : ℝ := (radialNorm x ^ 2 - (2 * c - 1) * x.slopeMoment + c * (c - 1) * M.totalValuation) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
/-- Constructs the three by three coordinate matrix for a prime-field direction and intercept. -/
def planeIncidenceMatrix (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s ↦ !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
/-- The finite set of projective points in the image of the prime-field embedding. -/
def primeFieldProjectivePoints (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (primePointEmbedding p)
/-- Assigns a test filtration to each projective point using a chosen inverse of the prime-field point embedding. -/
def extendPrimeFieldTests (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v ↦ y (Function.invFun (primePointEmbedding p) v)
end
section
variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {a₂ : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
/-- Parametrizes the projective line spanned by the first basis vector and the shifted input vector. -/
def shiftedLineRepresentative (v : DigitVector p) : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => embedDigitVector succIndexEmbedding v
  | (s : ZMod p) => e p 0 + s • embedDigitVector succIndexEmbedding v
open Classical in
/-- Constructs the objective support for the full prime-field projective line. -/
def primeFieldFiltrationSupport (z : OnePoint (ZMod p) → M.F) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.map (primePointEmbedding p)) fun v ↦ z (Function.invFun (primePointEmbedding p) v)
/-- Specializes the support of the shifted projective line in the chosen prime-power grid cell. -/
def ProjectiveDigitRealization.specializedShiftedLineSupport (X : ProjectiveDigitRealization a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : DigitVector p) : M.F :=
  (primeFieldFiltrationSupport fun s ↦ X.F (shiftedLineRepresentative v s)).gradedJetEvaluation j (0 : K) (primePowerGridCell p X.opposite_pairs j θ ϱ)
namespace ProjectivePlaneEnergy

section NodeProfiles
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem standard_triple_card : Fintype.card (OnePoint (ZMod p)) = p + 1 := Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem sum_const_prime_field_projective_line (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by simp [standard_triple_card]
theorem extend_prime_field_tests_apply (z : OnePoint (ZMod p) → M.F) (s) : extendPrimeFieldTests p z (primePointEmbedding (K := K) p s) = z s := congrArg z (invFun_prime_field_point_apply s)
theorem sum_prime_field_image_eq {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ primeFieldProjectivePoints p K, F v = ∑ s, F (primePointEmbedding p s) :=
  sum_map _ _ _
theorem forall_prime_field_projective_points {P : OnePoint K → Prop} (h : ∀ s, P (primePointEmbedding p s)) : ∀ v ∈ primeFieldProjectivePoints p K, P v :=
  fun _ statusFlagWeight ↦ by obtain ⟨s, -, rfl⟩ := mem_map.1 statusFlagWeight
                              simp_all
theorem prime_point_zero : primePointEmbedding p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem prime_point_infty : primePointEmbedding p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem prime_field_point_map_gl_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    primePointEmbedding (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • primePointEmbedding (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem card_prime_field_projective_points : (primeFieldProjectivePoints p K).card = p + 1 := map_univ_prime_field_points
end NodeProfiles

variable (z z' : OnePoint (ZMod p) → M.F)
theorem eval_prime_field_support_eq_section (t : OnePoint K) : (primeFieldFiltrationSupport z).evaluationFiber t = primeFieldSection z t := eval_projective_support_eq_section p _ _ t
theorem prime_field_support_is_objective_support : CompletedFamilyFiltration.IsDegreeRealizingFiltration (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) (primeFieldFiltrationSupport z) := projective_limit_is_objective_support p _ _
theorem norm_prime_field_support_eq_section : radialNorm (primeFieldFiltrationSupport z) = primeFieldSectionNorm z := norm_projective_support_eq_section_norm p _ _ OnePoint.infty
theorem dist_prime_field_support_le_sum_dist : dist (primeFieldFiltrationSupport z) (primeFieldFiltrationSupport z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_prime_field_image_eq, extend_prime_field_tests_apply] using (prime_field_support_is_objective_support z).dist_le_of_near_minimizers (prime_field_support_is_objective_support z')
theorem projective_line_norm_le_sum_norm : primeFieldSectionNorm z ≤ ∑ s, radialNorm (z s) := by
  have h := norm_projective_conv_le_sum p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) OnePoint.infty
  simp [sum_prime_field_image_eq, extend_prime_field_tests_apply] at h
  simpa
theorem section_norm_le_add_sum_test_dist : primeFieldSectionNorm z ≤ primeFieldSectionNorm z' + ∑ s, dist (z s) (z' s) := by
  rw [← norm_prime_field_support_eq_section z, ← norm_prime_field_support_eq_section z']
  unfold radialNorm
  linarith [dist_triangle (primeFieldFiltrationSupport z) (primeFieldFiltrationSupport z') 0, dist_prime_field_support_le_sum_dist z z']
theorem mean_prime_field_section_eq_sum (t : OnePoint K) : (primeFieldSection z t).slopeMoment = ∑ s, (z s).slopeMoment := by
  have h := degree_projective_conv p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) t
  simp [sum_prime_field_image_eq, extend_prime_field_tests_apply] at h
  simpa
/-- The sum of pairings with the tests is bounded by the pairing with the prime-field support and a constant filtration. -/
theorem sum_inner_le_prime_support_inner (y : M.F) : ∑ s, conePairing (z s) y ≤ conePairing (primeFieldFiltrationSupport z) (constantLift _ y) := by
  have h := (prime_field_support_is_objective_support z).le (constantLift _ y) (by simp [HasFiniteFiltrationDegree, extended_degree_const_filtration])
  rw [filtration_objective_const, sum_prime_field_image_eq] at h
  simp [extend_prime_field_tests_apply] at h
  exact h.trans_eq (cone_pairing_comm _ _)
theorem prime_field_support_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    primeFieldFiltrationSupport (fun s ↦ mapFiltration φ hφ (z s)) = (primeFieldFiltrationSupport z).hom φ hφ :=
  projective_support_hom p _ _ φ hφ
theorem prime_field_support_gl [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    primeFieldFiltrationSupport (fun s ↦ z (γ • s)) = (primeFieldFiltrationSupport z).changeProjectiveCoordinates (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun t ↦ ?_
  rw [CompletedFamilyFiltration.change_coordinates_evaluation_fiber, eval_prime_field_support_eq_section, eval_prime_field_support_eq_section]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • primePointEmbedding (K := K) p u = primePointEmbedding p (γ⁻¹ • u) := fun u ↦ by rw [prime_field_point_map_gl_smul, map_inv]
  have hImageSetIdentity : (primeFieldProjectivePoints p K).image (γ' • ·) = primeFieldProjectivePoints p K := by
    rw [primeFieldProjectivePoints, map_eq_image, image_comm fun s ↦ (prime_field_point_map_gl_smul γ s).symm, image_univ_of_surjective (MulAction.surjective γ)]
  have h := projective_conv_gl_action p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p fun s ↦ z (γ • s)) t γ'
  rw [hImageSetIdentity] at h
  refine h.symm.trans (projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_)
  obtain ⟨u, -, rfl⟩ := mem_map.1 statusFlagWeight
  simp [hinv, extend_prime_field_tests_apply, invFun_prime_field_point_apply]
theorem prime_field_support_box_common_shift {n n' : M.F} (hn : IsOppositeFiltration n n') (hk : ∀ s, IsSplitAlongFiltration n n' (z s)) (t : ℝ≥0) :
    primeFieldFiltrationSupport (fun s ↦ z s ⊞₂ t • n) = primeFieldFiltrationSupport z ⊞₂ constantLift _ (((p + 1) * t) • n) := by
  have h := projective_support_box_common_direction p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) hn
    (forall_prime_field_projective_points fun s ↦ by aesop) (fun _ ↦ t)
  simp [card_prime_field_projective_points] at h
  simpa
theorem prime_field_section_box_common_shift {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    primeFieldSection (fun s ↦ z s ⊞₂ t • n) v = primeFieldSection z v ⊞₂ ((p + 1) * t) • n := by
  have h := projective_conv_box_smul_common p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) v hn
    (forall_prime_field_projective_points fun s ↦ by aesop) (fun _ ↦ t)
  simp [card_prime_field_projective_points] at h
  simpa
theorem projective_line_norm_gl (γ : GL (Fin 2) (ZMod p)) : primeFieldSectionNorm (fun s ↦ z (γ • s)) = primeFieldSectionNorm z :=
  DigitFiltrations.projective_line_norm_gl γ z
theorem prime_field_section_norm_map (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    primeFieldSectionNorm (fun s ↦ mapFiltration φ hφ (z s)) = primeFieldSectionNorm z :=
  projective_line_norm_hom φ hφ z

omit [Infinite K] in
theorem cell_retract_compatible_eq_self (c : IntegralOppositePair M) {y : M.F} (h : ValuedFiltration.IsSplitAlongFiltration c.z c.z' y) : c.inducedRankedMorphism.actOnFiltration2 y = y :=
  eq_of_step_eq_on_dense dense_univ fun a _ ↦ c.associated_graded_eq_of_compatible (h a)
omit [Infinite K] in
theorem cell_retraction_map_compatible (c : IntegralOppositePair M) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    ∃ c' : IntegralOppositePair N, c'.z = RankedSubspaceSystem.mapFiltration φ hφ c.z ∧ c'.z' = RankedSubspaceSystem.mapFiltration φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨mapFiltration φ hφ c.z, mapFiltration φ hφ c.z', c.R, RankedSubspaceSystem.opposite_map_filtration φ hφ c.opposite_pairs,
    fun a ↦ ?_, ?_, ?_⟩, rfl, rfl⟩ <;> simp only [RankedSubspaceSystem.map_filtration_step, h₂, h₃, SubspaceSystem.Hom.subspace_hom_app_top, SubspaceSystem.Hom.subspace_hom_app_bot]
  simp_all
theorem cell_retraction_image_eq_of_compatible (c : IntegralOppositePair M) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (c' : IntegralOppositePair N)
    (hz : c'.z = RankedSubspaceSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = RankedSubspaceSystem.mapFiltration φ hφ c.z') (y : M.F) :
    RankedSubspaceSystem.mapFiltration φ hφ (c.inducedRankedMorphism.actOnFiltration2 y) = c'.inducedRankedMorphism.actOnFiltration2 (RankedSubspaceSystem.mapFiltration φ hφ y) := by
  have e : (constantLift (IsAdmissibleReindexing.trivialObject K) y).hom φ hφ = constantLift _ (mapFiltration φ hφ y) :=
    rfl
  have h := cell_specialization_hom (constantLift (IsAdmissibleReindexing.trivialObject K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, cell_specialization_const_filtration, cell_specialization_const_filtration, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M)
theorem specialize_prime_field_support_gl (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (primeFieldFiltrationSupport fun s ↦ z (γ • s)).gradedJetEvaluation j (primePointEmbedding p u) c = (primeFieldFiltrationSupport z).gradedJetEvaluation j (primePointEmbedding p (γ • u)) c := by
  classical
  rw [prime_field_support_gl, CompletedFamilyFiltration.cell_specialization_gl_equivariant, prime_field_point_map_gl_smul]
theorem specialized_prime_field_support_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (c' : IntegralOppositePair N) (hz : c'.z = mapFiltration φ hφ c.z) (hz' : c'.z' = mapFiltration φ hφ c.z') :
    mapFiltration φ hφ ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) =
      (primeFieldFiltrationSupport fun s ↦ mapFiltration φ hφ (z s)).gradedJetEvaluation j s c' := by
  rw [prime_field_support_hom z φ hφ, cell_specialization_hom _ _ _ _ φ hφ c' hz hz']
theorem law_specialized_prime_field_support : ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c).slopeMeasure = (primeFieldSection z OnePoint.infty).slopeMeasure := by
  rw [law_cell_specialization_eq, ← eval_prime_field_support_eq_section, law_completed_filtration_eval]
theorem norm_specialized_prime_field_support : radialNorm ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) = primeFieldSectionNorm z := by
  rw [norm_cell_specialization_eq, norm_prime_field_support_eq_section]
variable {c}
omit [Algebra (ZMod p) K] in
theorem inner_const_le_specialization_inner (ξ : FrobeniusFamilyFiltration p M) {y : M.F} (hy : IsSplitAlongFiltration c.z c.z' y) :
    conePairing ξ (constantLift _ y) ≤ conePairing (ξ.gradedJetEvaluation j s c) y := by
  simpa only [cell_specialization_const_filtration, cell_retract_compatible_eq_self c hy] using inner_le_cell_specialization_inner ξ (constantLift _ y) j s c
/-- Against a cell-compatible test, the specialized support pairs at least as strongly as the sum of the original projective tests. -/
theorem sum_inner_le_specialized_support_inner {y : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration c.z c.z' y) :
    ∑ s, conePairing (z s) y ≤ conePairing ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) y :=
  (sum_inner_le_prime_support_inner z y).trans (inner_const_le_specialization_inner j s (primeFieldFiltrationSupport z) hy)
variable {z} {n n' : M.F}
/-- The specialized support and the support paired with a constant filtration both realize the sum of pairings in a common compatible direction. -/
theorem specialized_support_pairing_common (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s))
    (h₁ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n) (h₂ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n') :
    conePairing ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) n = ∑ s, conePairing (z s) n ∧
      conePairing (primeFieldFiltrationSupport z) (CompletedFamilyFiltration.constantLift _ n) = ∑ s, conePairing (z s) n ∧ FlatLocus n n' ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) := by
  have : ∑ s, conePairing (z s) n + ∑ s, conePairing (z s) n' = 0 := sum_add_distrib.symm.trans (sum_eq_zero fun u _ ↦ (hn.is_split_along_iff_pairing_sum_zero (z u)).1 (hk u))
  have := sum_inner_le_specialized_support_inner z j s h₂
  have := hn.pairing_opposite_add_nonpos ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c)
  have := inner_const_le_specialization_inner j s (primeFieldFiltrationSupport z) h₁
  have := sum_inner_le_prime_support_inner z n
  grind [FlatLocus]
/-- Convolving with a common compatible direction before specialization is cancelled by adding the corresponding multiple of its opposite afterward. -/
theorem specialized_support_shift_cancel (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s))
    (h₁ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n) (h₂ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n') (t : ℝ≥0) :
    (primeFieldFiltrationSupport fun s ↦ z s ⊞₂ t • n).gradedJetEvaluation j s c ⊞₂ ((p + 1) * t) • n' =
      (primeFieldFiltrationSupport z).gradedJetEvaluation j s c := by
  obtain ⟨e₁, e₂, embedTransportSlot⟩ := specialized_support_pairing_common j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (constantLift (IsAdmissibleReindexing.frobeniusAction K p) (m • n)).gradedJetEvaluation j s c = m • n := by
    rw [cell_specialization_const_filtration, cell_retract_compatible_eq_self c (c.opposite_pairs.is_split_along_smul h₁ m)]
  have hip : conePairing ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) ((constantLift (IsAdmissibleReindexing.frobeniusAction K p) (m • n)).gradedJetEvaluation j s c) =
      conePairing (primeFieldFiltrationSupport z) (constantLift _ (m • n)) := by
    rw [hc, const_filtration_smul, cone_pairing_smul_right, cone_pairing_smul_right, e₁, e₂]
  have h := map_box_of_pairing_eq (cellSpecializationOrderMap j s c) (val_cell_specialization_order_map j s c) (cell_specialization_order_map_top j s c) _ _ hip
  change gradedJetEvaluation _ j s c = gradedJetEvaluation _ j s c ⊞₂ gradedJetEvaluation _ j s c at h
  rw [prime_field_support_box_common_shift z hn hk t, h, hc]
  exact (hn.smul m).box_box_opposite_cancel (hn.is_split_along_scale_pair (hn.is_split_along_iff_flat_locus.2 embedTransportSlot) m)

end ProjectivePlaneEnergy
open ProjectiveDigitRealization
def integratedDegreeDefect (x x' z : M.F) : ℝ := -(conePairing z x + conePairing z x')
structure ApproximateProjectiveFiltration (X : ProjectiveDigitRealization a) (ε : ℝ) where
  H : DigitVector p → M.F
  covector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) j, j ≠ 0 → a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (H j) = H (g.1 j)
  covector_smul_invariant : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).truncateRange A) ≤ dist X.vectorLineSection (X.vectorLineSection.truncateRange A) + ε
  norm : |radialNorm (H (e p 0)) - radialNorm X.vectorLineSection| ≤ ε
  mean : |(H (e p 0)).slopeMoment| ≤ ε
  pairCompatibility : ∀ i ≤ 2, integratedDegreeDefect (X.f i) (X.h i) (H (e p 0)) ≤ ε
  basis_pairing_sum_error_le : |conePairing (H (e p 0)) (X.f 0) + conePairing (H (e p 0)) (X.f 1) - (p + 1) * radialNorm (X.f 0) ^ 2| ≤ ε
  proj_plane_conv_norm_sq_le : (p ^ 2 + p + 1) * (X.thetaSeries - p * radialNorm (X.f 0) ^ 2) ≤
    primeFieldSectionNorm (fun s ↦ H (projectiveDigitVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace ApproximateProjectiveFiltration
variable {X : ProjectiveDigitRealization a} {ε : ℝ} (Φ : ApproximateProjectiveFiltration X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := sequenceCenter fun n ↦ Φ.H (e p n)
/-- Convolves the average basis filtration with the indicated multiple of the first dual filtration. -/
def adjustedBasisAverage : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := conePairing Φ.H₀ (X.f 0) - (p + 1) * radialNorm (X.f 0) ^ 2 / 2
def IsParallelCompatible (G : ProjectiveDigitRealization a) (η : ℝ) : Prop := ∀ i ≤ 2, integratedDegreeDefect (G.f i) (G.h i) Φ.H₀ ≤ η
/-- On compatible tests, the distinguished filtration pairs at least as strongly as the sum over the projective line up to the stated norm error. -/
def HasApproximatePairingLowerBound (η : ℝ) (Z : M.F) : Prop :=
  X.IsParallelToDigitBasis 0 Z → ∑ s, conePairing (X.F (projectiveDigitVector s)) Z - η * radialNorm Z ≤ conePairing Φ.H₀ Z
def ConstraintTerm (η : ℝ) (Y : ProjectiveDigitRealization a) : Prop :=
  X.IsParallelToDigitBasis 0 (Y.f 0) → Y.thetaSeries ≤ X.thetaSeries + 2 * (p + 1) * conePairing Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * radialNorm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + radialNorm (Y.f 0 ⊞₂ X.h 0)) ^ 2
def IsEndomorphismStable (η : ℝ) : Prop :=
  ∀ (N : RankedSubspaceSystem.{0} K) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N) (φ.app ι A) = RankedSubspaceSystem.subspaceRank A) (n n' : N.F),
    ValuedFiltration.IsOppositeFiltration n n' →
    (∀ x, ValuedFiltration.IsSplitAlongFiltration n n' (RankedSubspaceSystem.mapFiltration φ (h Unit) x)) →
    ∑ s, conePairing (RankedSubspaceSystem.mapFiltration φ (h Unit) (X.F (projectiveDigitVector s))) n - η * radialNorm n ≤
      conePairing (RankedSubspaceSystem.mapFiltration φ (h Unit) Φ.H₀) n
theorem is_convergent_basis_average : IsSwapInvariantSequence fun n ↦ Φ.H (e p n) := fun i j ↦
  ⟨a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding (finitaryBasisSwap p i j)), isometry_rank_hom_filtration_map _ _, map_filtration_smul _ _, fun n ↦
    (Φ.covector_equivariant _ _ (digit_basis_vector_ne_zero n)).trans (congrArg Φ.H (finitary_permutation_apply_basis _ _ n))⟩
theorem shifted_action_fixes_basis_average (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.b = Φ.b := by
  refine Φ.is_convergent_basis_average.sequence_center_fixed_of_tail_fixed (isometry_rank_hom_filtration_map _ _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.covector_equivariant _ _ (digit_basis_vector_ne_zero n), hn]
theorem shifted_action_fixes_adjusted_average (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.adjustedBasisAverage = Φ.adjustedBasisAverage := by
  rw [adjustedBasisAverage, EquivariantFiltrationGeometry.group_act_box, EquivariantFiltrationGeometry.generated_subspace_action_smul_apply,
    Φ.shifted_action_fixes_basis_average, EquivariantFiltrationGeometry.shifted_action_fixes_first_dual_step]

variable [IsAlgClosed K] (hM : M.totalValuation = 1)
open EquivariantEmbeddingLemmas
include hM in
theorem ultralimit_order_comparison (i : EquivariantRankEmbedding a a₂) :
    ∃ Φ' : ApproximateProjectiveFiltration (X.mapAlongEmbedding i) ε, ∀ j, Φ'.H j = i.actOnFiltration2 (Φ.H j) := by
  refine ⟨⟨fun j ↦ i.actOnFiltration2 (Φ.H j), fun g j hj ↦ by rw [← i.filtration_map_commutes_with_action, Φ.covector_equivariant g j hj],
    fun c j hc ↦ congrArg i.actOnFiltration2 (Φ.covector_smul_invariant c j hc), ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ ↦ rfl⟩ <;>
  simp only [vector_line_section_embedding, dist_embedding_truncate_eq, radial_norm_act_on_filtration_eq, mean_embedding_eq, integratedDegreeDefect, f, h, map_embedding_vector_apply, map_embedding_covector_apply, inner_embedding_eq, vector_line_norm_sq_embedding, ← embedding_filtration_smul, ← embedding_filtration_box, prime_field_section_norm_map]
  exacts [Φ.tail, Φ.norm, Φ.mean, Φ.pairCompatibility, Φ.basis_pairing_sum_error_le, Φ.proj_plane_conv_norm_sq_le]
def map (i : EquivariantRankEmbedding a a₂) : ApproximateProjectiveFiltration (X.mapAlongEmbedding i) ε := (Φ.ultralimit_order_comparison hM i).choose
theorem approx_projective_map_apply (i : EquivariantRankEmbedding a a₂) (j) : (Φ.map hM i).H j = i.actOnFiltration2 (Φ.H j) :=
  (Φ.ultralimit_order_comparison hM i).choose_spec j
theorem approx_projective_barycenter_map (i : EquivariantRankEmbedding a a₂) : (Φ.map hM i).b = i.actOnFiltration2 Φ.b := by
  simp [b, approx_projective_map_apply]
  exact (Φ.is_convergent_basis_average.isometry_sequence_center (isometry_equivariant_embedding i)).symm
theorem adjusted_basis_average_map (i : EquivariantRankEmbedding a a₂) : (Φ.map hM i).adjustedBasisAverage = i.actOnFiltration2 Φ.adjustedBasisAverage := by
  rw [adjustedBasisAverage, adjustedBasisAverage, approx_projective_barycenter_map, embedding_filtration_box, embedding_filtration_smul]
  rfl
theorem approx_projective_signature_map (i : EquivariantRankEmbedding a a₂) : (Φ.map hM i).sig = i.actOnFiltration2 Φ.sig := by
  rw [sig, sig, H₀, H₀, approx_projective_map_apply, embedding_opposite_direction_eq, embedding_filtration_box, embedding_filtration_smul]
theorem approx_projective_pairing_bound_map (i : EquivariantRankEmbedding a a₂) {G η} (h : Φ.IsParallelCompatible G η) :
    (Φ.map hM i).IsParallelCompatible (G.mapAlongEmbedding i) η := fun k hk ↦ by
  simpa only [integratedDegreeDefect, H₀, approx_projective_map_apply, map_embedding_vector_apply, map_embedding_covector_apply, inner_embedding_eq] using h k hk

end ApproximateProjectiveFiltration
def ApproximateProjectiveFiltration.IsDiscriminantCoprimePrime {X : ProjectiveDigitRealization a₂} (Φ : ApproximateProjectiveFiltration X 0) (i : EquivariantRankEmbedding a a₂) : Prop :=
  (∀ Z, Φ.HasApproximatePairingLowerBound 0 (i.actOnFiltration2 Z)) ∧ ∀ Y : ProjectiveDigitRealization a, Φ.ConstraintTerm 0 (Y.mapAlongEmbedding i)
end
variable {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
/-- Combines the finite tests in a fixed direction with the designated filtration at infinity. -/
def directionLineTests (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  extendPrimeFieldTests p fun t ↦ t.elim z₀ (z j)
/-- Forms the test family indexed by a prime-field projective line using the affine incidence parameters. -/
def affineIncidenceTests (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  extendPrimeFieldTests p fun t ↦ t.elim (z OnePoint.infty b) fun s ↦ z s (a + s * b)

variable (p) in
structure ProjectivePlaneFiltrationData (M : RankedSubspaceSystem.{0} K) where
  c : IntegralOppositePair M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, IsBoundedIntegralFiltration (z j a) c.R
namespace ProjectivePlaneFiltrationData
variable (P : ProjectivePlaneFiltrationData p M)
def E (n : ℕ) : M.Sub (TernaryDegreeIndices n) := ternaryFilteredSubspace 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, ternaryFilteredSubspace (planeIncidenceMatrix p j a) (P.z j a) P.c.R n
variable [Infinite K]
/-- Evaluates the section of the filtration line in a fixed direction at infinity. -/
def directionSectionAtInfinity (j : OnePoint (ZMod p)) : M.F := roundedConv (primeFieldProjectivePoints p K) (directionLineTests P.c.z P.z j) P.c.R OnePoint.infty
/-- Evaluates the section of the affine incidence test family at infinity. -/
def affineIncidenceSection (a b : ZMod p) : M.F := roundedConv (primeFieldProjectivePoints p K) (affineIncidenceTests P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (nodeDivisorData (primeFieldProjectivePoints p K) (directionLineTests P.c.z P.z j) P.c.R).divisorFiltration.gradedJetEvaluation
  (projectiveChartMatrix OnePoint.infty) (by rw [projective_chart_det_eq_one]
                                             simp) P.c
/-- Combines the assembled filtration sections with the specified multiple of the opposite cell filtration. -/
def assembledFiltration : M.F := roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end ProjectivePlaneFiltrationData
end Shukta.DigitFiltrations
end
end
end
end

section
section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations CompletedFamilyFiltration

namespace IsQuadraticallyExposed
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : RankedSubspaceSystem.{0} K}

theorem eq_of_norm_sq_sum_le_pairing {X} [MetricSpace X] [MetricCone X] {x y : X}
    (h : radialNorm x ^ 2 + radialNorm y ^ 2 ≤ 2 * conePairing x y) : x = y :=
  ConeCalculus.eq_of_norm_sq_sum_le_pairing h

theorem lifted_point_is_finite (u : DigitFiltration M) : (constantLift (IsAdmissibleReindexing.frobeniusAction K p) u).HasFiniteFiltrationDegree := by
  simp [HasFiniteFiltrationDegree, extended_degree_const_filtration]

/-- Bounds the gain in three point degree after convolution with a lifted filtration by the sum of pairings with that filtration. -/
theorem three_point_degree_add_pairing_le {a b c} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : DigitFiltration M)
    {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) :
    asymptoticJetPairing a x ξ + asymptoticJetPairing b y ξ + asymptoticJetPairing c z ξ - ξ.degreeDefect + (conePairing x u + conePairing y u + conePairing z u) ≤
      asymptoticJetPairing a x (ξ ⊞₂ constantLift _ u) + asymptoticJetPairing b y (ξ ⊞₂ constantLift _ u) +
        asymptoticJetPairing c z (ξ ⊞₂ constantLift _ u) - degreeDefect (ξ ⊞₂ constantLift _ u) := by
  classical
  let l : OnePoint K → DigitFiltration M := fun v ↦ if v = a then x else if v = b then y else z
  have e := objective_add_le_box {a, b, c} l hξ (lifted_point_is_finite (p := p) u)
  rw [filtration_objective_const] at e
  simpa [divisorDegree, Finset.sum_insert, l, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, ← add_assoc] using e

theorem two_opposite_slopes_le_degree {a b} (hab : a ≠ b) {n n' : DigitFiltration M} (hn : ValuedFiltration.IsOppositeFiltration n n')
    {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) : asymptoticJetPairing a n ξ + asymptoticJetPairing b n' ξ ≤ ξ.degreeDefect := by
  have h := (two_pairings_sub_degree_le_inner p hab n n' hξ).trans (inner_le_eval_inner _ _ a)
  rw [eval_const_filtration, hn, cone_pairing_zero_right] at h
  linarith

theorem twice_slope_le_add_norm_sq s (z : DigitFiltration M) (ξ : FrobeniusFamilyFiltration p M) :
    2 * asymptoticJetPairing s z ξ ≤ radialNorm z ^ 2 + radialNorm ξ ^ 2 := by
  rw [← norm_completed_filtration_eval ξ s]
  nlinarith [dist_sq_eq_norm_sq_sub_pairing z (ξ.evaluationFiber s), slope_pairing_le_fiber_pairing ξ s z]

theorem fiber_eq_of_norm_sq_le_twice_slope {s : OnePoint K} {z : DigitFiltration M} {ξ : FrobeniusFamilyFiltration p M}
    (h : radialNorm z ^ 2 + radialNorm ξ ^ 2 ≤ 2 * asymptoticJetPairing s z ξ) : ξ.evaluationFiber s = z :=
  eq_of_norm_sq_sum_le_pairing (by
    rw [norm_completed_filtration_eval ξ s, cone_pairing_comm]
    linarith [slope_pairing_le_fiber_pairing ξ s z])

structure Frame (η : FrobeniusFamilyFiltration p M) (a b c : OnePoint K) (n n' y : DigitFiltration M) : Prop where
  first_second_ne : a ≠ b
  ac : a ≠ c
  baseChangeSubmodule : b ≠ c
  opposite_pairs : ValuedFiltration.IsOppositeFiltration n n'
  fin : η.HasFiniteFiltrationDegree
  dg : η.degreeDefect ≤ asymptoticJetPairing a n η + asymptoticJetPairing b n' η
  full : radialNorm y ^ 2 + radialNorm η ^ 2 ≤ 2 * asymptoticJetPairing c y η

namespace Frame
variable {η : FrobeniusFamilyFiltration p M} {a b c : OnePoint K} {n n' y z : DigitFiltration M}

theorem inner_const_filtration_eq (h : Frame η a b c n n' y) (hz : FlatLocus n n' z) : conePairing η (constantLift _ z) = conePairing y z := by
  have hfiber := fiber_eq_of_norm_sq_le_twice_slope h.full
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he ↦ ?_)
  · simpa [eval_const_filtration, hfiber] using inner_le_eval_inner η (constantLift _ z) c
  obtain ⟨ε, hε, he'⟩ := exists_pos_mul_lt he (radialNorm z ^ 2 / 2)
  let t : ℝ≥0 := ⟨ε, hε.le⟩
  classical
  have hu := hz.smul t
  let w (v : OnePoint K) := if v = c then t • z else 0
  let weight (s v : OnePoint K) : ℝ≥0 := if v = s then 1 else 0
  let l := fun v ↦ w v ⊞₂ weight a v • n ⊞₂ weight b v • n'
  have hw v : FlatLocus n n' (w v) := by
    by_cases hv : v = c
    · simpa only [w, hv, if_true] using hu
    · simp [w, hv, zero_mem_flat_locus]
  -- The two opposite translations cancel after convolution of the singleton test.
  have e : complexPlaceFourierKernel p {a, b, c} l = constantLift _ (t • z) := by
    refine completed_filtration_ext_eval _ _ fun s ↦ ?_
    rw [eval_projective_support_eq_section, eval_const_filtration,
      projective_conv_box_smul_common p _ _ s h.opposite_pairs.symm
        (fun v _ ↦ (h.opposite_pairs.symm.is_split_along_iff_pairing_sum_zero _).2
          ((hw v).box h.opposite_pairs ((mem_flat_locus_of_box_eq_zero h.opposite_pairs).smul _)).symm) (weight b),
      projective_conv_box_smul_common p _ _ s h.opposite_pairs (fun v _ ↦ (h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (hw v)) (weight a),
      projective_conv_eq_of_zero_extension p w s (N := {c}) (by simp) (by simp_all [w]),
      projective_conv_singleton]
    simpa [w, weight, h.first_second_ne, h.ac, h.baseChangeSubmodule] using hu.box_cancel_opposite_translation h.opposite_pairs
  have h₁ := (projective_limit_is_objective_support p {a, b, c} l).le η h.fin
  rw [e] at h₁
  simp [divisorDegree, Finset.sum_insert, l, w, weight, h.first_second_ne, h.ac,
    h.baseChangeSubmodule, h.first_second_ne.symm, h.ac.symm, h.baseChangeSubmodule.symm] at h₁
  have h₂ := slope_pairing_sub_le_dist_mul_norm η c y (t • z)
  have h₃ := dist_sq_eq_norm_sq_sub_pairing y (t • z)
  have hf := h.full
  have hy : radialNorm η = radialNorm y := by rw [← norm_completed_filtration_eval η c, hfiber]
  rw [const_filtration_smul, cone_pairing_smul_right] at h₁
  rw [cone_pairing_smul_right, radial_norm_smul] at h₃
  rw [hy] at h₂ hf
  change _ ≤ ε * _ + _ at h₁
  change _ = _ + (ε * _) ^ 2 - 2 * (ε * _) at h₃
  by_contra! hbad
  nlinarith [mul_lt_mul_of_pos_left hbad hε, mul_lt_mul_of_pos_left he' hε,
    sq_nonneg (radialNorm y - dist y (t • z)), h.dg]

theorem level_pairing_eq_scaled_value (h : Frame η a b c n n' y) (hz : FlatLocus n n' z) :
    asymptoticJetPairing a z η = asymptoticJetPairing a n η + conePairing y (z ⊞₂ n') := by
  have hip := h.inner_const_filtration_eq (hz.box h.opposite_pairs (mem_flat_locus_of_box_eq_zero h.opposite_pairs.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ two_pairings_sub_degree_le_inner p h.first_second_ne z n' h.fin, h.dg]
  · have h₁ := slope_pairing_add_le_box (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [cone_box_comm n, hz.symm.box_cancel_opposite_translation h.opposite_pairs.symm, cone_pairing_comm, hip] at h₁
    linarith

end Frame

end IsQuadraticallyExposed

namespace ProjectiveComparison
section
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → DigitFiltration M} {d m : ℝ} {φ w η : FrobeniusFamilyFiltration p M}

theorem inner_prod_le_slope_sub_of_dist_sq {s : OnePoint K} {z z' : DigitFiltration M} {ξ : FrobeniusFamilyFiltration p M}
    (h : dist z z' ^ 2 + radialNorm ξ ^ 2 ≤ 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) (η : FrobeniusFamilyFiltration p M) :
    conePairing ξ η ≤ asymptoticJetPairing s z' η - asymptoticJetPairing s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using pairing_sub_ge_inner_sub_error ξ η s z z'

/-- Records a witness for equal length perturbations of a zero convolution whose slopes all attain the same value. -/
structure HasCommonSlopeWitness (N : Finset (OnePoint K)) (z₀ x : OnePoint K → DigitFiltration M) (d : ℝ) (φ : FrobeniusFamilyFiltration p M) :
    Prop where
  eventually_preserved_condition : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.HasFiniteFiltrationDegree
  norm : radialNorm φ = d
  deg : divisorDegree N z₀ φ = 0
  slope : ∀ v ∈ N, asymptoticJetPairing v (x v) φ - asymptoticJetPairing v (z₀ v) φ = d ^ 2
  conv_interpolation_eq_smul_witness {θ : ℝ≥0} (hθ : θ ≤ 1) :
    complexPlaceFourierKernel p N (fun v ↦ geodesicInterpolate (z₀ v) (x v) θ) = (N.card * θ) • φ

open Finset in
/-- A configuration with zero initial convolution and maximal perturbed norm has a common slope witness. -/
theorem exists_common_slope_witness_of_norm (hN : 0 < N.card) (h₀ : radialNorm (complexPlaceFourierKernel p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : radialNorm (complexPlaceFourierKernel p N x) = N.card * d) :
    ∃ φ : FrobeniusFamilyFiltration p M, HasCommonSlopeWitness N z₀ x d φ := by
  have H := projective_limit_is_objective_support p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • complexPlaceFourierKernel p N x with hφ
  have hn : radialNorm φ = d := by
    rw [hφ, radial_norm_smul, hS]
    push_cast
    field_simp
  have hx : divisorDegree N x φ = N.card * d ^ 2 := by
    rw [hφ, filtration_objective_smul, H.eq, hS]
    push_cast
    field_simp
  have hle := fun v hv ↦ by
    have := slope_pairing_sub_le_dist_mul_norm φ v (x v) (z₀ v)
    rwa [dist_comm, hd v hv, hn, ← sq] at this
  have hfin := H.fin.smul ((N.card : ℝ≥0)⁻¹)
  have h0 := (projective_limit_is_objective_support p N z₀).le φ hfin
  rw [radial_norm_eq_zero_iff.1 h₀, cone_pairing_zero_right] at h0
  simp only [divisorDegree] at h0 hx
  have hs := sum_le_sum hle
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, hd, hfin, hn, by unfold divisorDegree; linarith, (sum_eq_sum_iff_of_le hle).1 ?_, ?_⟩
  · simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  -- Equality in the endpoint distance bound forces the supports onto the same geodesic.
  intro θ hθ
  let z := fun v ↦ geodesicInterpolate (z₀ v) (x v) θ
  have ht : (θ : ℝ) ∈ Set.Icc 0 1 := ⟨θ.coe_nonneg, hθ⟩
  have hfull : dist (complexPlaceFourierKernel p N z₀) (complexPlaceFourierKernel p N x) = N.card * d := by
    rw [radial_norm_eq_zero_iff.1 h₀, dist_comm, ← radialNorm, hS]
  let support := projective_limit_is_objective_support (M := M) p N
  have hsum (r : ℝ) : ∑ v ∈ N, r * dist (z₀ v) (x v) = r * (N.card * d) := by
    rw [← mul_sum, sum_congr rfl hd, sum_const, nsmul_eq_mul]
  have e := eq_geodesic_interpolate_of_dist_le ht
    ((support z₀).dist_le_of_near_minimizers (support z) |>.trans_eq (by
      simpa [z, dist_left_geodesic_interpolate _ _ ht, hfull] using hsum θ))
    ((support z).dist_le_of_near_minimizers H |>.trans_eq (by
      simpa [z, dist_geodesic_interpolate_right _ _ ht, hfull] using hsum (1 - θ)))
  rw [radial_norm_eq_zero_iff.1 h₀, ConeCalculus.geodesic_interpolate_zero_left _ hθ] at e
  have hc : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  change complexPlaceFourierKernel p N z = _
  rw [e, hφ, smul_smul, mul_right_comm (N.card : ℝ≥0), mul_inv_cancel₀ hc, one_mul]

section Order
variable {f t} {β : ℝ≥0} (h : HasCommonSlopeWitness N (fun v ↦ β • y v) x d φ) (hw : IsOppositeFamilyExtremizer N y m w)
  (hy : ∀ v ∈ N, radialNorm (y v) = m) (hx : ∀ v ∈ N, radialNorm (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, conePairing (y v) (x v) = t)
include h hw hy hx ht in
open Finset in
theorem HasCommonSlopeWitness.eventually_le_rank_bound {a b c} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) :
    ((N.card : ℝ) * β = 2 * N.card - 2 → 1 < β → m ^ 2 - t ≤ conePairing (y c) (x a ⊞₂ y b)) ∧
    ((N.card : ℝ) * β = 2 → β < 1 → f - t ≤ conePairing (x c) (y a ⊞₂ x b)) := by
  have pairBound u u' (ξ : FrobeniusFamilyFiltration p M) (hξ : ξ.HasFiniteFiltrationDegree) :=
    (two_pairings_sub_degree_le_inner p hab u u' hξ).trans (inner_le_eval_inner ξ _ c)
  have hdiff v (hv : v ∈ N) ξ := inner_prod_le_slope_sub_of_dist_sq (s := v) (ξ := φ) (z := β • y v) (z' := x v)
    (by rw [h.eventually_preserved_condition v hv, h.norm, h.slope v hv]; linarith) ξ
  have hdist v (hv : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
    have e := dist_smul_same_eq_abs_sub_mul 1 β (y v)
    rwa [one_smul, NNReal.coe_one, ← radialNorm, hy v hv] at e
  have hd : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
    have e := dist_sq_eq_norm_sq_sub_pairing (β • y a) (x a)
    rw [h.eventually_preserved_condition a ha, radial_norm_smul, cone_pairing_smul_left, hy a ha, hx a ha, ht a ha] at e
    linarith
  have hsl v (hv : v ∈ N) z := by
    have e := slope_pairing_sub_le_dist_mul_norm w v (y v) z
    rw [hw.con v hv, hw.norm] at e
    exact e
  have bound {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2) (e : |1 - (β : ℝ)| = s) :
      (1 - β) * (t - β * m ^ 2) ≤ s * conePairing w φ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨q, hq, hq'⟩ := exists_pos_mul_lt hε (d ^ 2)
    let θ : ℝ≥0 := ⟨min q 1, (lt_min hq zero_lt_one).le⟩
    have hθ : θ ≤ 1 := min_le_right _ _
    have hp : (0 : ℝ) < N.card * θ := mul_pos (by exact_mod_cast card_pos.2 ⟨a, ha⟩) (lt_min hq zero_lt_one)
    let z := fun v ↦ geodesicInterpolate (β • y v) (x v) θ
    have H := (projective_limit_is_objective_support p N z).le w hw.fin
    rw [show complexPlaceFourierKernel p N z = (N.card * θ) • φ from h.conv_interpolation_eq_smul_witness hθ,
      cone_pairing_smul_right, divisorDegree, hw.dg] at H
    push_cast at H
    let r := m ^ 2 + f - 2 * t
    have hdv v (hv : v ∈ N) : dist (y v) (x v) ^ 2 = r := by
      rw [dist_sq_eq_norm_sq_sub_pairing, hy v hv, hx v hv, ht v hv]
    have htest v (hv : v ∈ N) :
        θ * (s ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + s * m ^ 2 - s ^ 2 * m ^ 2 ≤
          s * asymptoticJetPairing v (z v) w := by
      have h1 := dist_sq_geodesic_interpolate_le (β • y v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
      rw [hdist v hv, e, hdv v hv, h.eventually_preserved_condition v hv] at h1
      change dist (y v) (z v) ^ 2 ≤ _ at h1
      nlinarith [hsl v hv (z v), sq_nonneg (s * m - dist (y v) (z v))]
    have hsum := sum_le_sum htest
    rw [← mul_sum, sum_const, nsmul_eq_mul] at hsum
    have hb : s ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * s * conePairing w φ + θ * d ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hp
      linarith [mul_le_mul_of_nonneg_left H hs.le, congrArg (· * (s * m ^ 2)) hk]
    dsimp only [r] at hb
    rw [← e, sq_abs, e] at hb
    have hq'' : (θ : ℝ) * d ^ 2 ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_left q 1) (sq_nonneg d)).trans (by simpa [mul_comm] using hq'.le)
    linarith
  constructor
  · intro hk hβ
    have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
    have e : |1 - (β : ℝ)| = β - 1 := by grind
    have hip := bound (sub_pos.2 hβ') (by linarith) e
    have hca := hsl a ha (β • y a)
    rw [hdist a ha, e] at hca
    have h3 := pairBound (x a) (y b) w hw.fin
    rw [eval_const_filtration, hw.evaluationFiber hc (hy c hc), hw.con b hb, hw.dg] at h3
    linarith [hdiff a ha w, cone_pairing_comm φ w,
      le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * conePairing w φ) (sub_pos.2 hβ')]
  · intro hk hβ
    have hip := bound (by linarith) (by linarith) (abs_of_pos (by linarith))
    have hslope {v} (hv : v ∈ N) {θ : ℝ≥0} (hθ : θ ≤ 1) ξ := by
      have h := inner_prod_le_slope_sub_of_dist_sq (ξ := w) (z := 0) (z' := y v) (s := v)
        (by rw [dist_comm, ← radialNorm, hy v hv, hw.norm, completed_filtration_pairing_zero, hw.con v hv]
            linarith) ξ
      have hi := slope_pairing_has_pairing_properties ξ v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
      simp [ConeCalculus.geodesic_interpolate_zero_left _ hθ, completed_filtration_pairing_zero] at hi h
      exact (mul_le_mul_of_nonneg_left h θ.coe_nonneg).trans hi
    have hww : conePairing w w = m ^ 2 := by rw [cone_pairing_self, hw.norm]
    have hs := hslope ha hβ.le w
    have hf := slope_pairing_le_fiber_pairing w a (x a)
    rw [hww] at hs
    rw [hw.evaluationFiber ha (hy a ha), cone_pairing_comm, ht a ha] at hf
    have hφw : conePairing φ w = t - β * m ^ 2 := le_antisymm (by linarith [hdiff a ha w])
      (by rw [cone_pairing_comm]
          simp_all)
    have hΦ : radialNorm (φ ⊞₂ β • w) ^ 2 = f := by
      rw [radial_norm_sq_box, radial_norm_smul, h.norm, hw.norm, cone_pairing_smul_right, hφw,
        hd]
      ring
    have hwBox := pairing_sum_le_pairing_box w φ (β • w)
    have hφBox := pairing_sum_le_pairing_box φ φ (β • w)
    rw [cone_pairing_smul_right, hww] at hwBox
    rw [cone_pairing_smul_right, cone_pairing_self, h.norm, hφw, hd] at hφBox
    set ξ := φ ⊞₂ β • w with hξ
    have hpair : t ≤ conePairing w ξ := by nlinarith
    have hcon v (hv : v ∈ N) : f ≤ asymptoticJetPairing v (x v) ξ := by
      linarith [hdiff v hv ξ, hslope hv hβ.le ξ, mul_le_mul_of_nonneg_left hpair β.coe_nonneg]
    have hfiber v (hv : v ∈ N) := IsQuadraticallyExposed.fiber_eq_of_norm_sq_le_twice_slope
      (s := v) (z := x v) (ξ := ξ) (by rw [hx v hv, hΦ]; linarith [hcon v hv])
    have s1 := sum_le_sum fun v hv ↦ hww ▸ hslope hv hβ.le w
    have hupper v (hv : v ∈ N) : asymptoticJetPairing v (β • y v) ξ ≤ β * t := by
      have e := slope_pairing_le_fiber_pairing ξ v (x v)
      rw [hfiber v hv, cone_pairing_self, hx v hv] at e
      linarith [hdiff v hv ξ]
    have s2 := sum_le_sum hupper
    rw [sum_const, nsmul_eq_mul] at s1 s2
    have hD := objective_add_le_box N (fun v ↦ β • y v) h.fin (hw.fin.smul β)
    rw [filtration_objective_smul, h.deg, ← hξ] at hD
    simp [divisorDegree, hw.dg] at hD
    have h3 := pairBound (y a) (x b) ξ (h.fin.box (hw.fin.smul β))
    have h4 := hslope ha le_rfl ξ
    rw [eval_const_filtration, hfiber c hc] at h3
    rw [one_smul, NNReal.coe_one, one_mul] at h4
    have hdegree : 0 ≤ ∑ v ∈ N, asymptoticJetPairing v (β • y v) w - 2 * m ^ 2 := by nlinarith
    linarith [hcon b hb, mul_nonneg β.coe_nonneg hdegree, congrArg (· * t) hk]

end Order

end

open ProjectiveDigitRealization ProjectivePlaneEnergy
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X P L : ProjectiveDigitRealization a}
private abbrev indexedStep (X : ProjectiveDigitRealization a) (v : OnePoint K) :=
  X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem embedded_direction_mem_prime_grid s : primePointEmbedding p s ∈ primeFieldProjectivePoints p K :=
  by simp [primeFieldProjectivePoints]
private theorem coe_card_mapped_prime_field_points : ((primeFieldProjectivePoints p K).card : ℝ) = p + 1 := by
  simp only [primeFieldProjectivePoints, map_univ_prime_field_points, Nat.cast_add, Nat.cast_one]
private theorem norm_extended_line_eq_infty (X : ProjectiveDigitRealization a) :
    ∀ v ∈ primeFieldProjectivePoints p K, radialNorm (indexedStep X v) = radialNorm (X.projectivePointFiltration OnePoint.infty) :=
  forall_prime_field_projective_points fun s ↦ by
    simpa [indexedStep, invFun_prime_field_point_apply] using X.norm_midpoint_eq_of_points s OnePoint.infty
private theorem inner_prod_extended_lines_eq_half (h : AreCompatibleRealizations L X) :
    ∀ v ∈ primeFieldProjectivePoints p K, conePairing (indexedStep L v) (indexedStep X v) = basisVectorPairing L X / 2 :=
  forall_prime_field_projective_points fun s ↦ by
    simpa [indexedStep, invFun_prime_field_point_apply] using h.inner_midpoint_eq_half_of_compatible s
end
private theorem energy_eq_norm_projective_convolution (X : ProjectiveDigitRealization a) : X.S = radialNorm (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (indexedStep X)) := by
  rw [star_norm_eq_projective_line_norm, projective_norm_eq_support_norm]
  rfl
private theorem exists_extremizer_of_support_bound (h : L.IsSharpStar) :
    ∃ w : FrobeniusFamilyFiltration p M, IsOppositeFamilyExtremizer (primeFieldProjectivePoints p K) (indexedStep L) (radialNorm (L.projectivePointFiltration OnePoint.infty)) w := by
  refine IsEqualNormOppositeFamily.exists_extremizer_of_support_bound ⟨forall_prime_field_projective_points fun s ↦
    forall_prime_field_projective_points fun t hst ↦ ?_, norm_extended_line_eq_infty L⟩
    (by simp only [primeFieldProjectivePoints, map_univ_prime_field_points]
        exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp [indexedStep, invFun_prime_field_point_apply]
    exact L.projective_point_filtrations_opposite (ne_of_apply_ne _ hst)
  · rw [coe_card_mapped_prime_field_points, ← energy_eq_norm_projective_convolution, (is_sharp_star_iff_star_norm_eq L).1 h]
    linarith

end ProjectiveComparison

open ProjectiveComparison ProjectivePlaneEnergy

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
namespace ProjectiveDigitRealization
/-- Takes the negative pairing of the unit direction of the third configuration with the convolution at zero and infinity of the first two. -/
def mixedLinePairing (A B Y : ProjectiveDigitRealization a) :=
  -conePairing (Y.projectivePointFiltration (1 : ZMod p)) (A.projectivePointFiltration (0 : ZMod p) ⊞₂ B.projectivePointFiltration OnePoint.infty)
variable {X Y Z A B : ProjectiveDigitRealization a}
theorem AreCompatibleRealizations.configuration_pairing_nonneg (h : AreCompatibleRealizations X Y) : 0 ≤ basisVectorPairing X Y := by
  linarith [inner_prod_projective_lines_of_ne h (zero_ne_one' (p := p)).symm, inner_prod_projective_lines_of_ne h onePoint_infty_ne_one.symm,
    pairing_sum_nonpos_of_box_eq_zero (Y.projective_point_filtrations_opposite onePoint_zero_ne_infty) (X.projectivePointFiltration ((1 : ZMod p) : OnePoint (ZMod p)))]

theorem Le.configuration_pairing_mono_left (h : Le X Y) (hX : AreCompatibleRealizations X Z) (hY : AreCompatibleRealizations Y Z) : basisVectorPairing X Z ≤ basisVectorPairing Y Z := by
  obtain ⟨W, hW⟩ := h
  have hWZ := hW.compatible_complement_of_box hX hY
  linarith [hW.basisVectorPairing hX hWZ, hWZ.configuration_pairing_nonneg]

theorem mixed_line_pairing_eq_of_distinct (A B Y : ProjectiveDigitRealization a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    mixedLinePairing A B Y = -conePairing (Y.projectivePointFiltration u) (A.projectivePointFiltration s ⊞₂ B.projectivePointFiltration t) := by
  obtain ⟨g, hg⟩ := exists_act_projective_triple (a := a) onePoint_zero_ne_infty
    zero_ne_one' onePoint_infty_ne_one h₁ h₂ h₃
  rw [mixedLinePairing, ← action_preserves_filtration_pairing g, filtration_action_convolution, (hg Y).2.2, (hg A).1, (hg B).2.1]

theorem mixed_line_pairing_swap (A B Y : ProjectiveDigitRealization a) : mixedLinePairing A B Y = mixedLinePairing B A Y := by
  rw [mixed_line_pairing_eq_of_distinct B A Y onePoint_zero_ne_infty.symm onePoint_infty_ne_one zero_ne_one', cone_box_comm]
  rfl

/-- Appending the same summand to both compatible configurations leaves their mixed line pairing with a third configuration unchanged. -/
theorem mixed_line_pairing_add_common {A' B' C : ProjectiveDigitRealization a} (hA : IsRealizationBox A C A') (hB : IsRealizationBox B C B')
    (hAB : AreCompatibleRealizations A B) (Y) : mixedLinePairing A' B' Y = mixedLinePairing A B Y := by
  simp [mixedLinePairing]
  rw [hA.projectivePointFiltration, hB.projectivePointFiltration, FlatLocus.box_translate_cancel_opposites (C.projective_point_filtrations_opposite onePoint_zero_ne_infty) (line_compatible_with_first_of_ne hA.1 onePoint_zero_ne_infty)
    (line_compatible_with_second_of_ne hB.1 onePoint_zero_ne_infty)]

theorem mixed_line_pairing_smul_smul (s t : ℝ≥0) (A B Y : ProjectiveDigitRealization a) : mixedLinePairing (s • A) (s • B) (t • Y) = s * t * mixedLinePairing A B Y := by
  simp only [mixedLinePairing, projective_point_filtration_smul, ← smul_box_distrib, cone_pairing_smul_smul]
  ring

theorem mixed_line_pairing_of_sum (h : IsRealizationBox B Z A) (integerNodeProjectiveConv : AreCompatibleRealizations Z Y) : mixedLinePairing A B Y = basisVectorPairing Z Y / 2 := by
  rw [mixedLinePairing, h.projectivePointFiltration, cone_box_comm (B.projectivePointFiltration _), FlatLocus.box_cancel_opposite_translation (B.projective_point_filtrations_opposite onePoint_zero_ne_infty)
    (line_compatible_with_first_of_ne h.1.symm onePoint_zero_ne_infty), cone_pairing_comm, inner_prod_projective_lines_of_ne integerNodeProjectiveConv zero_ne_one']
  ring

/-- Summing compatible configurations in the first two arguments gives a mixed line pairing bounded by the sum of the component pairings. -/
theorem mixed_line_pairing_sum_le {A₁ A₂ B₁ B₂} (hA : IsRealizationBox A₁ A₂ A) (hB : IsRealizationBox B₁ B₂ B)
    (h₁₁ : AreCompatibleRealizations A₁ B₁) (h₁₂ : AreCompatibleRealizations A₁ B₂) (h₂₁ : AreCompatibleRealizations A₂ B₁) (h₂₂ : AreCompatibleRealizations A₂ B₂) (Y) :
    mixedLinePairing A B Y ≤ mixedLinePairing A₁ B₁ Y + mixedLinePairing A₂ B₂ Y := by
  simp only [mixedLinePairing]
  rw [hA.projectivePointFiltration, hB.projectivePointFiltration, FlatLocus.box_translate_swap_middle (A₂.projective_point_filtrations_opposite onePoint_zero_ne_infty) (B₂.projective_point_filtrations_opposite onePoint_zero_ne_infty.symm)
    (line_compatible_with_first_of_ne hA.1 onePoint_zero_ne_infty) (line_compatible_with_second_of_ne h₂₁.symm onePoint_zero_ne_infty) (line_compatible_with_second_of_ne h₁₂ onePoint_zero_ne_infty.symm)
    (line_compatible_with_first_of_ne hB.1 onePoint_zero_ne_infty.symm) (line_compatible_with_second_of_ne h₂₂ onePoint_zero_ne_infty.symm)]
  simpa only [neg_add] using neg_le_neg (pairing_sum_le_pairing_box _ _ _)

theorem mixed_line_pairing_add_right_le {Y₁ Y₂} (h : IsRealizationBox Y₁ Y₂ Y) (A B) : mixedLinePairing A B Y ≤ mixedLinePairing A B Y₁ + mixedLinePairing A B Y₂ := by
  simp only [mixedLinePairing, h.projectivePointFiltration, cone_pairing_comm _ (A.projectivePointFiltration _ ⊞₂ _)]
  simpa only [neg_add] using neg_le_neg (pairing_sum_le_pairing_box _ _ _)

/-- A mixed line pairing bounded by half the pairing difference gives an order relation between the compatible configurations. -/
theorem le_of_mixed_line_pairing_le (h : AreCompatibleRealizations X Z) (hN : mixedLinePairing Z X X ≤ (basisVectorPairing Z X - basisVectorPairing X X) / 2) : Le X Z := by
  refine IsOffDiagonalConvConstant.le (fun s t u hst hThirdDirectionNe ↦ ?_) h.symm
  by_cases htu : t = u
  · simp_all
  exact off_diagonal_conv_eq_of_pairing_le h.symm hst hThirdDirectionNe (mixed_line_pairing_eq_of_distinct Z X X hst hThirdDirectionNe htu ▸ hN)

variable [IsAlgClosed K] (hM : M.totalValuation = 1)
include hM
theorem HasSharpStarComparison.le {P} (h : HasSharpStarComparison X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  let L := (p : ℝ≥0)⁻¹ • P
  have hP : (p : ℝ≥0) • L = P := by
    change (p : ℝ≥0) • ((p : ℝ≥0)⁻¹ • P) = P
    rw [digit_realization_smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), digit_realization_one_smul]
  have hc : AreCompatibleRealizations L X := by simpa [digit_realization_one_smul, L] using h.compat.symm.smul _ 1
  have hx v (hv : v ∈ primeFieldProjectivePoints p K) := norm_extended_line_eq_infty X v hv
  have h0 := embedded_direction_mem_prime_grid (K := K) (p := p) (0 : ZMod p)
  have hi := embedded_direction_mem_prime_grid (K := K) (p := p) OnePoint.infty
  have h1 := embedded_direction_mem_prime_grid (K := K) (p := p) (1 : ZMod p)
  have hne := (primePointEmbedding (K := K) p).injective.ne onePoint_zero_ne_infty
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hscale : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨φ, hφ⟩ := exists_common_slope_witness_of_norm (Finset.card_pos.2 ⟨_, hi⟩)
    (z₀ := fun v ↦ (2 / ((p : ℝ≥0) + 1)) • indexedStep P v) (x := indexedStep X)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.projectivePointFiltration OnePoint.infty) (X.projectivePointFiltration OnePoint.infty))
    (by simpa [← projective_point_filtration_smul, ← energy_eq_norm_projective_convolution] using
      h.conv_triple_eq_self.rescaled_sharp_star_norm_zero hM)
    (forall_prime_field_projective_points fun s ↦ by
      simp only [indexedStep, invFun_prime_field_point_apply, ← projective_point_filtration_smul]
      exact dist_midpoint_eq_of_points _ _ _ _)
    (by rw [← energy_eq_norm_projective_convolution, h.eq, scaledMidpointDistance, ← hscale, mul_smul, dist_scale_cone_points,
          coe_card_mapped_prime_field_points, dist_comm]; simp)
  refine ⟨le_of_mixed_line_pairing_le h.compat ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_extremizer_of_support_bound h.conv_triple_eq_self
    have key := (hφ.eventually_le_rank_bound hw (norm_extended_line_eq_infty P)
      (fun v hv ↦ by rw [hx v hv]) (inner_prod_extended_lines_eq_half h.compat.symm) h0 hi h1 hne).2
      (by rw [coe_card_mapped_prime_field_points]; push_cast; field_simp)
      (by rw [div_lt_one (by positivity)]; exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    simp only [indexedStep, invFun_prime_field_point_apply] at key
    unfold mixedLinePairing
    rw [midpoint_norm_sq] at key
    linarith [cone_pairing_self (X.f 0)]
  have hLP : L.IsSharpStar := (is_sharp_star_prime_smul_iff hM).1 (hP.symm ▸ h.conv_triple_eq_self)
  obtain ⟨w, hw⟩ := exists_extremizer_of_support_bound hLP
  rw [← hP] at hφ
  simp [projective_point_filtration_smul, ← mul_smul] at hφ
  have key := (hφ.eventually_le_rank_bound hw (norm_extended_line_eq_infty L)
    (fun v hv ↦ by rw [hx v hv]) (inner_prod_extended_lines_eq_half hc) h0 hi h1 hne).1
    (by rw [coe_card_mapped_prime_field_points]; push_cast; grind)
    (by rw [div_mul_eq_mul_div, one_lt_div (by positivity)]; linarith)
  have hLX : Le L X := le_of_mixed_line_pairing_le hc (by
    simp only [indexedStep, invFun_prime_field_point_apply] at key
    unfold mixedLinePairing
    rw [midpoint_norm_sq, show basisVectorPairing L X = basisVectorPairing X L from cone_pairing_comm _ _] at key
    linarith [cone_pairing_self (L.f 0)])
  simpa only [hP] using hLX.smul (p : ℝ≥0)

end ProjectiveDigitRealization

end Shukta.DigitFiltrations
end
end
end
end
