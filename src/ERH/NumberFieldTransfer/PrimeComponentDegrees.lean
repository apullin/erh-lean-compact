module

public import ERH.NumberFieldTransfer.ScalarStableBlockRanks
public import ERH.NumberFieldTransfer.IntegralNodeCoordinateMatrices

/-! Constructs prime-local components using approximate idempotents, bounds node pullback degrees by coefficient houses, and derives indicator scales from quadratic theta contraction. -/

section
@[expose] public section

noncomputable section

open scoped NumberField ENNReal NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space MeasureTheory
open Finset SubspaceSystem.Sub RankedSubspaceSystem ValuedFiltration ArithmeticShukta
open ClosedSubspaceSystem PolynomialFiltrations IntegralNodeDegreeEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Ext

variable (h : Ext L) {P} (hP : IsDiscriminantCoprimePrime L P)

def block (I : Ideal (𝓞 L)) (hi : I.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ I) :=
  have := hi.1
  (UnramifiedPrimeBlockData.nonempty_of_construction h hP I hi.2).some

def liftedFiltrationComponentData (p : LiftedFiltration L) :=
  h.block p.2 p.1.residueKernelIdeal ⟨RingHom.ker_isPrime _, prime_mem_residue_hom_ker _⟩

variable (p : LiftedFiltration L)

def liftedFiltrationLocalSystem :=
  let d := h.liftedFiltrationComponentData p
  h.buildLocalModel p d.primeBlockModel d.ε d.hε d.idempotent_sub_one_mem_prime_pow d.hε0 d.hu d.hu' d.hcard

/-- The Frobenius orbit sum gives the matrix rank formula. Taking the identity
matrix yields rank preservation, and the triangle inequality controls the defect. -/
def liftedFiltrationReductionData : SubspaceReduction (h.liftedFiltrationLocalSystem p) p.1.ι (h.A.res p.1.P).M := by
  classical
  let B := h.liftedFiltrationLocalSystem p
  let d := h.liftedFiltrationComponentData p
  let f := p.1.ι
  let Q := p.1.P
  have image {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
      subspaceRank (M := (h.A.res Q).M) ((h.reduceNumberFieldSubspace f S).map (t.map f)) =
        B.T.endomorphismRank (B.ofComparison t (B.localSubspaceOrderHom S)) := by
    have : p.1.residueKernelIdeal.IsPrime := RingHom.ker_isPrime _
    have hf := (residue_degree_pos_and_card_eq p.1.residueKernelIdeal (prime_mem_residue_hom_ker f)).1
    let : Fintype (𝓞 L →+* primeFieldAlgClosure Q) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero
      ((card_residue_homs_eq_finrank (L := L) (Q : ℕ) p.2).trans_ne Module.finrank_pos.ne'))
    have e := ResidueFrobeniusOrbits.sum_same_kernel_eq_residue_degree_mul univ mem_univ f d.hcard
      (fun i ↦ subspaceRank (M := (h.A.res Q).M) ((h.reduceNumberFieldSubspace i S).map (t.map i)))
      (fun i j hij ↦ h.residue_image_rank_frobenius_eq i j hij t S)
    rw [sum_filter] at e
    refine mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hf.ne') (e.symm.trans ?_)
    refine Eq.trans ?_ ((h.sum_residue_image_ranks_of_matrix_map p.2 univ mem_univ (d.ε 1 • t) S).trans
      ((residue_image_rank_eq_local_map_rank (A := h.A) Q _ _).trans
        (PrimeComponentRanks.weighted_map_rank_eq_residue_degree_mul h p d t S)))
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hk
    · have he : d.ε 1 - 1 ∈ RingHom.ker i := by
        rw [hk]
        simpa only [pow_one, Pair.residueKernelIdeal] using d.idempotent_sub_one_mem_prime_pow 1
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at he
      rw [show (d.ε 1 • t).map i = t.map i by ext; simp [he]]
    · have he := d.hε0 1 _ (RingHom.ker_isPrime i) (prime_mem_residue_hom_ker i) hk
      rw [pow_one, RingHom.mem_ker] at he
      rw [show (d.ε 1 • t).map i = 0 by ext; simp [he], subspace_map_zero, subspace_rank_bot]
  have rank {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
      subspaceRank (M := (h.A.res Q).M) (h.reduceNumberFieldSubspace f S) = subspaceRank S := by
    have e := image (1 : Matrix κ κ (𝓞 L)) S
    rw [Matrix.map_one _ (map_zero _) (map_one _), subspace_map_one, PrimeLocalScalarExtension.ofComparison,
      subspace_map_one, OrderIso.apply_symm_apply] at e
    exact e.trans (B.local_image_pure_and_rank_eq S).2
  have irr {κ : Type} [Fintype κ] {i j : DecidableEq κ} (S : h.W.M.Sub κ) :
      (letI := i; h.reduceNumberFieldSubspace f S) = (letI := j; h.reduceNumberFieldSubspace f S) := by
    rw [Subsingleton.elim i j]
  refine {
    ker := rfl
    residue_total_valuation_eq_one := (h.A.res Q).mass
    red := ⟨h.reduceNumberFieldSubspace f, fun _ _ hS ↦ h.ext_reduction_monotone f hS⟩
    reduction_preserves_rank := rank
    red_top_eq_top := (irr _).trans (h.ext_reduction_unit_top f)
    reduction_preserves_direct_sum := fun S S' ↦ (irr _).trans (h.ext_reduction_preserves_direct_sum f p.2 S S')
    reduction_map_le_and_defect_le := h.ext_unramified_reduction_map_le f p.2
    reduced_matrix_rank_eq_local_rank := image
    reduction_rel_le_local_matrix_defect := ?_ }
  intro κ κ' _ _ t S
  erw [← ENNReal.ofReal_toReal (relative_rank_ne_top _ _),
    rel_toReal_eq_rank_sub_of_le (h.ext_unramified_reduction_map_le f p.2 t S),
    rank, image, ← (B.local_image_pure_and_rank_eq _).2]
  unfold ClosedSubspaceSystem.endomorphismRank
  erw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
    (SaturatedSubspaceRealization.rel_le_base_shift_ne_top (B.local_image_pure_and_rank_eq _).1.1 1),
    ENNReal.ofReal_toReal (SaturatedSubspaceRealization.rel_le_base_shift_ne_top
      (B.iso_matrix_image_mem_closed t _ (B.local_image_pure_and_rank_eq S).1.1) 1), tsub_le_iff_right]
  exact RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _

/-- A residue fiber embeds into the Frobenius orbit of any of its members. -/
theorem fiber_card_le (P : Nat.Primes) (s : Finset (LiftedFiltration L)) (hs : ∀ p ∈ s, p.1.P = P)
    (I : Ideal (𝓞 L)) : (s.filter fun p ↦ p.1.residueKernelIdeal = I).card ≤ idealNormPrimeLog L P I := by
  classical
  rcases (s.filter fun p ↦ p.1.residueKernelIdeal = I).eq_empty_or_nonempty with e | ⟨⟨⟨Q, i⟩, _⟩, hi⟩
  · grind
  obtain ⟨hm, rfl⟩ := mem_filter.mp hi
  have hq := hs _ hm
  subst P
  obtain ⟨_, _⟩ := residue_kernel_maximal_lies_over (L := L) (Q : ℕ) i
  let g : Fin ((RingHom.ker i).inertiaDeg ℤ) → Pair (𝓞 L) := fun n ↦
    ⟨Q, (iterateFrobenius (primeFieldAlgClosure Q) (Q : ℕ) n).comp i⟩
  refine le_trans (b := (univ.image g).card) (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) ?_
  · rintro ⟨⟨R, j⟩, _⟩ hj
    obtain ⟨hm', hk⟩ := mem_filter.mp hj
    have hr : R = Q := hs _ hm'
    have orbit := (residue_homs_same_kernel_eq_frob_orbit (Q : ℕ) i).subset
    aesop
  · refine card_image_le.trans ?_
    change _ ≤ idealNormPrimeLog L Q (RingHom.ker i)
    rw [idealNormPrimeLog, ← Ideal.natAbs_pow_inertiaDeg ((Q : ℕ) : ℤ) (RingHom.ker i), Int.natAbs_natCast, Nat.log_pow Q.2.one_lt]
    simp

variable {κ : Type} [Fintype κ]

/-- Split off one prime at a time, restricting the remaining estimate to its complement. -/
theorem sum_block_le [DecidableEq κ] (s : Finset (Ideal (𝓞 L))) (hs : ∀ I ∈ s, I.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ I)
    (f : Ideal (𝓞 L) → ℝ≥0∞) :
    let T := (h.A.pl P).T
    let good := fun X : T.Sub (κ × h.D) ↦ X ∈ T.C _ ∧ IsIntegralScalarStable T h.ω X ∧ X ≤ T.o.pow _
    ∀ X Y, good X → good Y →
      (∀ I, ∀ hi : I ∈ s, let u := (h.block hP I (hs I hi)).primeBlockModel.B.u κ; f I ≤ T.rel (X ⊓ u) (Y ⊓ u)) →
      ∑ I ∈ s, f I ≤ T.rel X Y := by
  classical
  intro T good
  have ht : T.IsPadicScalingAt P := h.rational_place_has_padic_scaling P
  induction s using Finset.induction_on with
  | empty => simp
  | @insert I s hi ih =>
    intro X Y hx hy hf
    have hm := mem_insert_self I s
    let d := h.block hP I (hs I hm)
    have hu := local_idem_image_saturated_stable _ _ ht (padic_idempotent_sequence_complement d.hε) d.hu' (κ := κ)
    have restrict {Z} (hz : good Z) : good (Z ⊓ d.u' κ) :=
      ⟨(T.C _).inf_mem hz.1 hu.1.1, fun a ↦ (matrix_map_inf_le _ _ _).trans (inf_le_inf (hz.2.1 a) (hu.2 a)),
        inf_le_left.trans hz.2.2⟩
    rw [sum_insert hi, rel_eq_add_of_idempotent_blocks _ _ ht d.hε d.hu d.hu' X Y hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2]
    refine add_le_add (hf I hm) (ih (fun J hj ↦ hs J (mem_insert_of_mem hj)) _ _ (restrict hx) (restrict hy) ?_)
    intro J hj
    have hj' : J ∈ insert I s := mem_insert_of_mem hj
    let e := h.block hP J (hs J hj')
    have le : e.primeBlockModel.B.u κ ≤ d.u' κ := by
      have hb := (local_idem_image_saturated_stable _ _ ht e.hε e.hu (κ := κ)).1.2.1
      refine le_of_forall_le_nat_truncate (e.hu κ).1 (d.hu' κ).1 fun n ↦ ?_
      unfold truncateAtLevel
      rw [(d.hu' κ).2 n]
      refine (le_sup_scalar_images_of_add_eq_one _ h.ω (1 - d.ε n) (d.ε n) (sub_add_cancel _ _) _).trans
        (sup_le_sup (integral_scalar_image_mono _ _ _ hb) (scalar_idem_image_le_shift_of_mul_mem _ _ ht e.hu _ n ?_))
      refine mem_rational_prime_pow_of_mem_all hP n _ fun K hk hp ↦ ?_
      by_cases hki : K = I
      · exact Ideal.mul_mem_left _ _ (e.hε0 n K hk hp fun he ↦ hi (hki ▸ he.symm ▸ hj))
      · exact Ideal.mul_mem_right _ _ (d.hε0 n K hk hp hki)
    dsimp only
    rw [inf_assoc, inf_assoc Y, inf_eq_right.mpr le]
    exact hf J hj'

end Ext

/-- Constructs a Galois number-field Shukta package from an ArithmeticShukta, its degree-2000 ShuktaDegree, exactness, and Frobenius invariance. -/
theorem exists_field_shukta_package (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticShukta) (deg : ShuktaDegree A)
    (degree_bounds_at_two_thousand : deg.HasUniformShuktaDegreeBounds 2000) (exact : HasExactLocalStepJoins A) (frob : IsFrobeniusInvariant A) (input : HasCompatibleNumberFieldExtensions) :
    ∃ h : NumberFieldLocalShuktaData L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨h, hA, hd⟩ := Ext.exists_add_eq_of_group_completion L A deg degree_bounds_at_two_thousand exact frob input
  refine ⟨{ toExt := h
            unitPaddedProduct := h.liftedFiltrationLocalSystem
            res := h.liftedFiltrationReductionData
            local_red_eq_residue_evaluation := ?_
            localSubspaceAction := fun p ↦ (h.liftedFiltrationComponentData p).a
            exists_equivariant_local_action := ?_
            local_matrix_image_equivariant := ?_
            localization_preserves_step_joins := ?_
            sum_local_defects_le_rational_defect := ?_ }, hA, hd⟩
  · intro p κ _ i S
    cases Subsingleton.elim i (Classical.typeDecidableEq κ)
    rfl
  · intro p g κ _ S
    let d := h.liftedFiltrationComponentData p
    exact h.prime_block_localization_equivariant p d.primeBlockModel d.ε d.hε d.idempotent_sub_one_mem_prime_pow d.hε0 d.hu d.hu' d.hcard d.a d.ha g S
  · intro p g κ κ' _ _ t S hS
    let d := h.liftedFiltrationComponentData p
    apply (d.primeBlockModel.J κ').injective
    unfold PrimeLocalScalarExtension.ofComparison
    erw [d.ha g _ (ShiftedPrimeBlockConstruction.iso_matrix_image_mem_closed_block t S hS), ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image, ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image,
      d.ha g S hS, restrictedMatrixImage, restrictedMatrixImage,
      (h.A.localSubspaceAction p.1.P).map g _ _ hS.1]
  · intro p U hU U' hU'
    let d := h.liftedFiltrationComponentData p
    exact h.prime_block_localization_step_sup p d.primeBlockModel d.ε d.hε d.idempotent_sub_one_mem_prime_pow d.hε0 d.hu d.hu' d.hcard U U' hU hU'
  · intro P s hs κ κ' _ _ t S
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simp
    have hP := hs q hq ▸ q.2
    have hB := (h.A.local_image_pure_and_rank_eq P (h.e κ S)).1
    have hX := (h.A.local_image_pure_and_rank_eq P (h.e κ' (S.map (toF t)))).1
    let k := fun p : LiftedFiltration L ↦ p.1.residueKernelIdeal
    have hm : ∀ I ∈ s.image k, I.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ I := by
      intro I hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      rw [← hs p hp]
      exact ⟨RingHom.ker_isPrime p.1.ι, prime_mem_residue_hom_ker _⟩
    rw [← sum_fiberwise_of_maps_to (fun _ hp ↦ mem_image_of_mem k hp),
      localMatrixDefectENNReal, ← h.embed_integral_matrix_image]
    refine h.sum_block_le hP _ hm _ _ _ ⟨hX.1, h.localized_restriction_is_scalar_stable _ _, hX.2.1⟩
      ⟨(h.A.pl P).T.map_mem_closed _ _ hB.1, integral_scalar_stable_matrix_image t (h.localized_restriction_is_scalar_stable _ S),
        (subspace_map_mono _ hB.2.1).trans (int_matrix_map_local_base_le _)⟩ ?_
    intro I hi
    have := (hm I hi).1
    have hpos := (residue_degree_pos_and_card_eq I (hm I hi).2).1
    refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)).mp ?_
    rw [mul_sum, ← nsmul_eq_mul]
    refine le_trans ?_ (nsmul_le_nsmul_left zero_le (Ext.fiber_card_le P s hs I))
    rw [← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hq, rfl⟩ := mem_filter.mp hp
    obtain rfl := hs p hq
    let d := h.liftedFiltrationComponentData p
    have emb {ι : Type} [Fintype ι] (U : h.W.M.Sub ι) := h.embed_localized_subspace_eq_block_inf p d.primeBlockModel d.hε d.hu U
    unfold PrimeLocalScalarExtension.matrixDefectLogSum PrimeLocalScalarExtension.ofComparison
    erw [← d.primeBlockModel.embed_rel_eq_scale_mul, ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image, emb, emb,
      restricted_matrix_image_inf_block _ _ (h.rational_place_has_padic_scaling _) d.hε d.hu d.hu' t _ hB.1
        (h.localized_restriction_is_scalar_stable _ S) hB.2.1]
    exact le_rfl

def Ext.binaryFormBasisPolynomial {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L) (fieldConstant : ℝ) (m0 : ℕ)

/-- Discretizing and clipping the realization of a finitely supported partition yields a generated filtration with degree controlled by its radial norm. -/
def HasDiscretizedRealizationDegreeBound2 : Prop := ∀ (x : IndexedPartitionFiltration RichIndex) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.HasFiniteFiltrationSupport →
  h.IsFinitelyGeneratedFiltration (((h.W.F x).discretizeLevels δ θ hδ).truncateRange a) ∧
    h.numberFieldFiltrationDegree (((h.W.F x).discretizeLevels δ θ hδ).truncateRange a) ≤ fieldConstant * (radialNorm (h.W.F x) + δ)

/-- Bounds the total weighted rank gain under node reduction and controls the radial norm and distance changes at each place. -/
def HasNodeFamilyReductionBounds : Prop := ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k), ∃ squaredNormExcess : LiftedFiltration L → ℝ, (∀ p, 0 ≤ squaredNormExcess p) ∧
  (∀ s : Finset (LiftedFiltration L), ∑ p ∈ s, squaredNormExcess p * h.normalizedPrimeLogWeight p ≤
    2 * E.totalWindowRadius * (∑ v, h.numberFieldFiltrationDegree (E.z v) + fieldConstant * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius))) ∧
  ∀ (p : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res p.1.P).M k), E.IsNodeFamilyReduction p E' →
    (∀ (q : L × L) (q' : primeFieldAlgClosure p.1.P × primeFieldAlgClosure p.1.P), q ≠ 0 → q' ≠ 0 →
      radialNorm ((E'.h (h.A.res p.1.P).mass).evaluationFiber q') ^ 2 = radialNorm ((E.h h.W.mass).evaluationFiber q) ^ 2 + 2 * squaredNormExcess p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.IsOffDivisor (p.1.ι q.1, p.1.ι q.2) →
      dist (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))) (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.totalWindowRadius * squaredNormExcess p

/-- Each ideal coset has a representative with uniformly bounded coordinates in every Galois-conjugate integral basis. -/
def HasBoundedIdealCosetRepresentatives : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.binaryFormBasisPolynomial τ).repr y j| : ℝ) ≤ fieldConstant * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

/-- Coordinate size in each Galois-conjugate integral basis and the number field house bound one another uniformly. -/
def HasBasisHouseComparison : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.binaryFormBasisPolynomial τ).repr a j| : ℝ) ≤ fieldConstant * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ fieldConstant * ∑ j, (|(h.binaryFormBasisPolynomial τ).repr a j| : ℝ)

/-- Every nonzero ideal contains an element of comparable size at all embeddings whose principal ideal differs by a uniformly controlled integral factor. -/
def HasBalancedShortIdealElements : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ fieldConstant * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ fieldConstant * ‖φ π‖

/-- Measures a local convolution discrepancy using the squared norm and cone pairings of the reduced filtrations. -/
def gridBoxReductionDefect (p : LiftedFiltration L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (radialNorm (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).centerBySlopeMoment ^ 2 -
    conePairing (h.reduceFiltration p (y ⊞₂ z)).centerBySlopeMoment (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).centerBySlopeMoment) / (4 * R)

def HasGridBoxDefectLowerBound (fieldConstant : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.IsFinitelyGeneratedFiltration y → h.IsFinitelyGeneratedFiltration z → IsBoundedGridFiltration y δ R → IsBoundedGridFiltration z δ R →
    ∀ (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.localPointAdjustedFiltrationDegree ν (y ⊞₂ z) + ∑ p ∈ s, h.normalizedPrimeLogWeight p * h.gridBoxReductionDefect p y z R ≤
        h.localPointAdjustedFiltrationDegree ν y + h.localPointAdjustedFiltrationDegree ν z + fieldConstant * R * Real.log (2 * R / δ)

/-- Evaluation at an integral affine point or a primitive integer pair gives a finitely generated filtration with a height-dependent degree bound. -/
def HasIntegralEvaluationDegreeBound (fieldConstant : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k),
    (∀ s : 𝓞 L, E.IsOffDivisor ((s : L), 1) → h.IsFinitelyGeneratedFiltration (E.evaluationFiber ((s : L), 1)) ∧
      h.numberFieldFiltrationDegree (E.evaluationFiber ((s : L), 1)) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) +
        fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.totalWindowRadius + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.IsOffDivisor ((p.1 : L), (p.2 : L)) →
      h.IsFinitelyGeneratedFiltration (E.evaluationFiber ((p.1 : L), (p.2 : L))) ∧
      h.numberFieldFiltrationDegree (E.evaluationFiber ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) +
        fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * (Real.log (2 * E.H * (E.totalWindowRadius + 1)) + ht p)

/-- An antitone family of generated subspaces interleaves all node filtrations at their respective positive integer scales. -/
structure IsCommonLevelSubspaceFamily {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.IsGeneratedSubspace (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

/-- A compatible level family gives a bound on the degree at the evaluation point `(0, 1)`. -/
def HasLevelSubspaceDegreeBound (fieldConstant : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k), 1 ≤ k → E.IsOffDivisor (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.IsCommonLevelSubspaceFamily E s W → ∀ m : ℕ, (∀ v, IsBoundedIntegralFiltration (E.z v) (m * s v)) →
      h.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) + fieldConstant * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        fieldConstant * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

/-- The uniform shear-node family satisfies a degree bound at positive integer evaluation points with an explicit cone-pairing correction. -/
def HasShearEvaluationDegreeBound (fieldConstant : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.numberFieldFiltrationDegree (E.evaluationFiber ((Q : L), 1)) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) +
      Real.log Q * (∑ v, conePairing (E.z v) (E.divisorFiltration.evaluationFiber (-((v : ℕ) : L), 1)) - radialNorm (E.evaluationFiber ((Q : L), 1)) ^ 2) +
      fieldConstant * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

/-- Returns the height-dependent majorant for modified node evaluation degrees and their total weighted reduction error. -/
def nodeEvaluationDegreeMajorant (fieldConstant : ℝ) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ) : ℝ :=
  fieldConstant * ((E.totalWindowRadius : ℝ) + 1) ^ 2 * (∑ v, h.numberFieldFiltrationDegree (E.z v) +
    ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) + ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp)

/-- The degree and weighted reduction errors of the modified node evaluation filtration satisfy a uniform height-dependent bound. -/
def HasNodeEvaluationDegreeBound (fieldConstant : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.IsFinitelyGeneratedFiltration (E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))) ∧
    h.numberFieldFiltrationDegree (E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))) ≤ h.nodeEvaluationDegreeMajorant fieldConstant E Hp ∧
    ∃ err : LiftedFiltration L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, err q * h.normalizedPrimeLogWeight q ≤ h.nodeEvaluationDegreeMajorant fieldConstant E Hp) ∧
      ∀ (q : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.reduceFiltration q (E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L)))) (E'.divisorFiltration.evaluationFiber (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.totalWindowRadius * err q

/-- Sums the weighted distances of the supported local points from their origins. -/
def weightedLocalPointDistance (ν : h.PrimeLocalPointFamily) : ℝ := ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o

/-- A rational filtration admits a nearby rational approximation with small invariant part, controlled support, and bounds on adjusted degrees. -/
def HasSmallInvariantPartApproximation (fieldConstant : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset RichIndex), h.IsRat y R B → DigitFiltrations.IsFixedOffCoordinates I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset RichIndex), Disjoint J I₀ ∧ DigitFiltrations.IsFixedOffCoordinates (I ∪ J) y' ∧
      h.IsRat y' (fieldConstant * R) (B + fieldConstant * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ fieldConstant * radialNorm (DigitFiltrations.projGloballyFixed y) + δ ∧ radialNorm (DigitFiltrations.projGloballyFixed y') ≤ δ ∧
      ∀ ν : h.PrimeLocalPointFamily, h.localPointAdjustedFiltrationDegree ν y' ≤ h.localPointAdjustedFiltrationDegree ν y + fieldConstant * R * Real.log (2 * R / δ) + dist y' y * h.weightedLocalPointDistance ν

/-- A nearby bounded grid filtration retains a degree lower bound when convolved with a disjointly supported filtration of small invariant part. -/
def HasStableBoxDegreeApproximation (fieldConstant : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset RichIndex), h.IsFinitelyGeneratedFiltration S₀ → IsBoundedGridFiltration S₀ δ R → DigitFiltrations.IsFixedOffCoordinates J S₀ →
    h.numberFieldFiltrationDegree S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ BucketPayloadArray : h.W.M.F, h.IsFinitelyGeneratedFiltration BucketPayloadArray ∧ IsBoundedGridFiltration BucketPayloadArray δ (R + 1) ∧ (∃ J' : Finset RichIndex, DigitFiltrations.IsFixedOffCoordinates J' BucketPayloadArray ∧ Disjoint J' I') ∧
      dist BucketPayloadArray S₀ ≤ κ ∧ h.numberFieldFiltrationDegree BucketPayloadArray ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.IsFinitelyGeneratedFiltration x → IsBoundedGridFiltration x δ R → DigitFiltrations.IsFixedOffCoordinates I' x → radialNorm (DigitFiltrations.projGloballyFixed x) ≤ κ / (B + 3) →
        h.numberFieldFiltrationDegree BucketPayloadArray - fieldConstant - fieldConstant * R * Real.log (2 * R / δ) ^ 2 ≤ h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ x)

end NumberFieldLocalShuktaData

structure UniformDegreeEstimates {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L) (fieldConstant : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ fieldConstant
  generated_integral_le_generic_pairing : (Fintype.card h.D : ℝ) ≤ fieldConstant
  clearing_integer_pos : 0 < m0
  clearing_integer_le_constant : (m0 : ℝ) ≤ fieldConstant
  discretized_realization_degree_bound : h.HasDiscretizedRealizationDegreeBound2 fieldConstant
  box : h.HasGridBoxDefectLowerBound fieldConstant
  integral_evaluation_degree_bound : h.HasIntegralEvaluationDegreeBound fieldConstant
  levelSubspace : h.HasLevelSubspaceDegreeBound fieldConstant
  shear_evaluation_degree_bound : h.HasShearEvaluationDegreeBound fieldConstant
  node : h.HasNodeEvaluationDegreeBound fieldConstant
  small_invariant_part_approximation : h.HasSmallInvariantPartApproximation fieldConstant
  stable_box_degree_approximation : h.HasStableBoxDegreeApproximation fieldConstant
  goodReduction : h.HasNodeFamilyReductionBounds fieldConstant
  cover : h.HasBoundedIdealCosetRepresentatives fieldConstant
  house : h.HasBasisHouseComparison fieldConstant
  short : h.HasBalancedShortIdealElements fieldConstant m0

section

open BlockReindexing

theorem perm_eq_reindex (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : reindexingPermutationMatrix R e = reindexMatrix R e.symm :=
  by classical exact funext₂ fun _ _ ↦ if_congr e.eq_symm_apply.symm rfl rfl

namespace Ext

variable (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- Restriction of scalars commutes with direct sums after reindexing by the distributivity equivalence. -/
theorem restrict_subspace_direct_sum_eq (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.degree_direct_sum_of_generated S') =
      reindexShuktaSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (shuktaSubspaceDirectSum (h.e κ S) (h.e κ' S')) := by
  ext
  simp only [subspace_direct_sum_eq_inf_pullbacks, map_inf, mem_subspace_inf_iff, h.restriction_embedding_comap,
    restrict_scalars_reindex_matrix, mem_pullback_reindex_matrix,
    HasRoutingSizeBound.mem_reindexShuktaSubspace_iff, shuktaSubspaceDirectSum, mem_subspace_direct_sum]
  rfl

theorem field_degree_nonpos_of_generated (S : h.W.M.Sub κ) (hS : h.W.IsGeneratedSubspace S) : h.normalizedLevelObjective S ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.is_generated_restriction_image S hS)) (Nat.cast_nonneg _)

/-- The normalized number field degree is additive on direct sums of generated subspaces. -/
theorem field_degree_direct_sum (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    h.normalizedLevelObjective (S.degree_direct_sum_of_generated S') = h.normalizedLevelObjective S + h.normalizedLevelObjective S' := by
  have hW := h.is_generated_restriction_image S hS
  have hW' := h.is_generated_restriction_image S' hS'
  rw [normalizedLevelObjective, restrict_subspace_direct_sum_eq, h.deg.reindex _ _ (hW.degree_direct_sum_of_generated hW'), h.deg.degree_direct_sum_of_generated _ _ hW hW', add_div]
  rfl

theorem field_degree_reindex_eq (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.IsGeneratedSubspace S) :
    h.normalizedLevelObjective (S.map (reindexingPermutationMatrix L σ)) = h.normalizedLevelObjective S := by
  unfold normalizedLevelObjective
  rw [h.e_map, perm_eq_reindex, restrict_scalars_reindex_matrix]
  have e := h.deg.reindex (σ.prodCongr (Equiv.refl h.D)) _ (h.is_generated_restriction_image S hS)
  rw [reindexShuktaSubspace, perm_eq_reindex] at e
  simp_all

theorem field_degree_box_eq_sum (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.IsGeneratedSubspace (U j)) :
    h.normalizedLevelObjective (coordinateProduct U) = ∑ j, h.normalizedLevelObjective (U j) := by
  have hw := fun j ↦ h.is_generated_restriction_image _ (hU j)
  let e := ((Equiv.punitProd h.D).prodCongr (Equiv.refl κ)).trans (Equiv.prodComm _ _)
  unfold normalizedLevelObjective
  rw [HasRoutingSizeBound.degree_eq_of_reindex_mem_iff h.deg e
    (SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct hw) ?_, h.deg.degree_indexed_direct_sum hw, sum_div]
  intro x
  rw [PolynomialFiltrations.coordinateProduct, ← inf_univ_eq_iInf, map_finset_inf,
    mem_subspace_finset_inf_iff, mem_indexed_subspace_product]
  simp 
  apply forall_congr'
  intro j
  change x ∈ (h.e κ ((U j).pullbackTensorValuation (reindexMatrix L fun _ ↦ j))).1 ↔ _
  rw [h.restriction_embedding_comap, restrict_scalars_reindex_matrix, mem_pullback_reindex_matrix]
  rfl

theorem basis_card_cast_pos : (0 : ℝ) < Fintype.card h.D := by
  have := h.b.index_nonempty
  positivity

theorem mul_log_twice_nat_mul_basis_card (n : ℕ) :
    mulLogTwiceNat (n * Fintype.card h.D) = Fintype.card h.D * (mulLogTwiceNat n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.basis_card_cast_pos
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [mulLogTwiceNat]
  simp [mulLogTwiceNat, ← mul_assoc, Real.log_mul (by positivity : (2 * n : ℝ) ≠ 0) hd.ne']
  ring

theorem field_degree_scalar_extension_eq (U : h.A.M.Sub κ) (hU : h.A.IsGeneratedSubspace U) : h.normalizedLevelObjective (h.ext κ U) = h.deg.deg U := by
  have hd := h.basis_card_cast_pos
  simp [normalizedLevelObjective, h.embed_scalar_extension_eq_copies, h.deg.degree_indexed_direct_sum fun _ ↦ hU]
  field_simp

theorem field_degree_top_eq_zero : h.normalizedLevelObjective (⊤ : h.W.M.Sub κ) = 0 := by
  simp [normalizedLevelObjective, h.deg.shukta_degree_top]

theorem field_degree_bot_eq_zero : h.normalizedLevelObjective (⊥ : h.W.M.Sub κ) = 0 := by
  simp [normalizedLevelObjective, h.deg.shukta_degree_bot]

/-- Bounds the degree with normalized projection defect by the degrees of the right pullback and left projection plus a dimension term. -/
theorem field_degree_block_cut_bound (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.IsGeneratedSubspace S) :
    h.normalizedLevelObjective S + h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (toshiftedReference (leftBlockProjectionMatrix κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalizedLevelObjective (S.pullbackTensorValuation ((rightBlockInclusionMatrix κ κ').map (Int.castRingHom L))) +
        h.normalizedLevelObjective (S.map ((leftBlockProjectionMatrix κ κ').map (Int.castRingHom L))) := by
  have hd := h.basis_card_cast_pos
  have hw := h.is_generated_restriction_image S hS
  let σ := Equiv.sumProdDistrib κ κ' h.D
  let T := reindexShuktaSubspace σ (h.e (κ ⊕ κ') S)
  have key := h.deg.cut T (isGeneratedSubspace_map _ hw)
  rw [show h.deg.deg T = _ from h.deg.reindex σ _ hw] at key
  have inv : T = (h.e (κ ⊕ κ') S).pullbackTensorValuation (reindexingPermutationMatrix ℚ σ.symm) := by
    ext x
    rw [perm_eq_reindex, mem_pullback_reindex_matrix, HasRoutingSizeBound.mem_reindexShuktaSubspace_iff]
    rfl
  conv_rhs at key =>
    lhs
    rw [flat, inv, subspace_pullback_pullback_eq_mul]
  conv_rhs at key =>
    rhs
    unfold leftProjectionSubspace T reindexShuktaSubspace
    rw [subspace_map_map_eq_mul]
  unfold normalizedLevelObjective
  rw [h.e_map, h.restriction_embedding_comap, ← SubspaceDegreeConstruction.matrix_defect_log_sum_reindex σ (Equiv.refl _)]
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  push_cast at key ⊢
  field_simp
  convert key using 2
  rotate_left
  · ring
  all_goals
    congr 2
    first
    | ext ⟨i, a⟩ (⟨j, b⟩ | ⟨j, b⟩)
    | ext ⟨(j | j), a⟩ ⟨i, b⟩
    | ext ⟨i, a⟩ ⟨(j | j), b⟩
  all_goals
    simp [Matrix.mul_apply, reindexingPermutationMatrix, σ, leftBlockProjectionMatrix,
      rightBlockInclusionMatrix, restrictScalarsMatrix] <;> split_ifs <;> simp <;> grind

/-- Bounds the degree loss and normalized matrix defect by the image rank times the logarithmic entry bound plus dimension terms. -/
theorem field_degree_matrix_defect_le (S : h.W.M.Sub κ) (hS : h.W.IsGeneratedSubspace S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF t)) N) :
    h.normalizedLevelObjective S - h.normalizedLevelObjective (S ⊓ (⊥ : h.W.M.Sub κ').pullbackTensorValuation (toF t)) - h.normalizedLevelObjective (S.map (toF t)) +
        h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e κ S) / Fintype.card h.D ≤
      subspaceRank (S.map (toF t)) * Real.log N + 2 * mulLogTwiceNat (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hw := h.is_generated_restriction_image S hS
  have cast := restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq t
  have e := h.e_map (toF t) S
  rw [cast] at e
  have key := h.deg.rat_degree_defect_le_of_entry_bound hw hN ht
  rw [cast, h.deg.rat_degree_defect_int_cast hw] at key
  unfold ShuktaDegree.integerMatrixDegreeDefect at key
  rw [← e, h.restriction_embedding_rank, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.mul_log_twice_nat_mul_basis_card] at key
  unfold normalizedLevelObjective
  rw [map_inf, h.restriction_embedding_comap, map_bot, cast, div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ h.basis_card_cast_pos]
  grind

theorem pullback_estimate (S : h.W.M.Sub κ') (hS : h.W.IsGeneratedSubspace S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.localMatrixDefectReal ℓ (graphComparison (restrictScalarsMatrix h.ω t)) (degree_direct_sum_of_generated ⊤ (h.e κ' S))) /
        Fintype.card h.D ≤
      -h.normalizedLevelObjective S + (Fintype.card κ' * Real.log N + 3 * mulLogTwiceNat (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) + h.normalizedLevelObjective (S.pullbackTensorValuation (toF t)) := by
  have hd := h.basis_card_cast_pos
  have hw := h.is_generated_restriction_image S hS
  have cast := restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq t
  rw [cast] at ht
  have nonpos := h.deg.nonpos _ (isGeneratedSubspace_map
    (castIntMatrix ℚ (graphComparison (restrictScalarsMatrix h.ω t)))
    (isGeneratedSubspace_direct_sum isGeneratedSubspace_top hw))
  have key := adjusted_preimage_degree_lower_bound
    (t := restrictScalarsMatrix h.ω t) (d := h.deg) (ν := PrimeLocalPointFamily.triv h.A) hw hN ht s (disjoint_empty_right _)
  simp only [h.deg.adjusted_subspace_degree_trivial, graphDegreeError, Fintype.card_prod] at key nonpos
  rw [← mul_assoc 2, ← add_mul, h.mul_log_twice_nat_mul_basis_card] at key
  push_cast at key
  unfold normalizedLevelObjective
  rw [h.restriction_embedding_comap, cast]
  field_simp
  linarith

/-- Bounds the decrease in degree under matrix pullback by a logarithmic entry term and dimension terms. -/
theorem field_degree_pullback_lower_bound (pullbackTargetSubspace : h.W.M.Sub κ') (hSubspaceGenerated : h.W.IsGeneratedSubspace pullbackTargetSubspace) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF t)) N) :
    h.normalizedLevelObjective pullbackTargetSubspace - (Fintype.card κ' * Real.log N + 3 * mulLogTwiceNat (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.normalizedLevelObjective (pullbackTargetSubspace.pullbackTensorValuation (toF t)) := by
  have e := h.pullback_estimate pullbackTargetSubspace hSubspaceGenerated t hN ht ∅
  simp at e
  linarith

/-- Bounds the normalized finite sum of logarithmic defects of the matrix encoding a pullback in terms of the target degree and matrix size. -/
theorem sum_log_pullback_defects_le (pullbackTargetSubspace : h.W.M.Sub κ') (hSubspaceGenerated : h.W.IsGeneratedSubspace pullbackTargetSubspace) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.localMatrixDefectReal ℓ (graphComparison (restrictScalarsMatrix h.ω t)) (degree_direct_sum_of_generated ⊤ (h.e κ' pullbackTargetSubspace))) /
        Fintype.card h.D ≤
      -h.normalizedLevelObjective pullbackTargetSubspace + (Fintype.card κ' * Real.log N + 3 * mulLogTwiceNat (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) :=
  (h.pullback_estimate pullbackTargetSubspace hSubspaceGenerated t hN ht s).trans
    (add_le_of_nonpos_right (h.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.comap _ hSubspaceGenerated)))

end Ext

/-! ### Rational filtrations -/

open DigitFiltrations
variable (h : Ext L) {y z : h.W.M.F}

namespace RationalFiltrations

theorem total_valuation_eq_one : totalValuation (h.W.M.Sub Unit) = 1 := total_valuation_eq_total_mass.trans h.W.mass

theorem zero_filtration_finitely_generated : h.IsFinitelyGeneratedFiltration (0 : h.W.M.F) :=
  ⟨finite_range_zero_step, fun a ↦ by
    rw [zero_filtration_step]
    split
    · exact .gen h.W.top_mem_generating_filtration_steps
    · exact .bot Unit⟩

end RationalFiltrations

open RationalFiltrations

namespace Ext

/-- Finite generation passes to a filtration whose steps are top, bottom, or steps of a finitely generated filtration. -/
theorem finitely_generated_of_step_range (hy : h.IsFinitelyGeneratedFiltration y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.IsFinitelyGeneratedFiltration w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a ↦ ?_⟩
  · grind
  obtain e | e | ⟨b, e⟩ := hw a
  exacts [e ▸ .gen h.W.top_mem_generating_filtration_steps, e ▸ .bot Unit, e ▸ hy.2 b]

theorem integrable_field_degree_steps (hy : h.IsFinitelyGeneratedFiltration y) : Integrable fun a ↦ h.normalizedLevelObjective (y.step a) :=
  integrable_apply_step_of_finite_range hy.1 _ h.field_degree_bot_eq_zero h.field_degree_top_eq_zero

theorem number_field_filtration_degree_nonneg (hy : h.IsFinitelyGeneratedFiltration y) : 0 ≤ h.numberFieldFiltrationDegree y :=
  neg_nonneg.mpr (integral_nonpos fun a ↦ h.field_degree_nonpos_of_generated _ (hy.2 a))

theorem filtration_degree_zero_eq : h.numberFieldFiltrationDegree 0 = 0 := by
  simp [numberFieldFiltrationDegree, zero_filtration_step, apply_ite h.normalizedLevelObjective,
    h.field_degree_top_eq_zero, h.field_degree_bot_eq_zero]

theorem filtration_degree_renaming_eq (g : finiteRenamingGroup RichIndex) (hy : h.IsFinitelyGeneratedFiltration y) : h.numberFieldFiltrationDegree (h.W.actOnFiltration g y) = h.numberFieldFiltrationDegree y := by
  unfold numberFieldFiltrationDegree
  congr 2
  funext a
  rw [h.W.filtration_action_step, normalizedLevelObjective, h.restriction_embedding_equivariant,
    h.deg.act g _ (h.is_generated_restriction_image _ (hy.2 a))]
  rfl

theorem filtration_degree_shift_eq (c : ℝ) (y : h.W.M.F) : h.numberFieldFiltrationDegree (y.translateLevels c) = h.numberFieldFiltrationDegree y := by
  unfold numberFieldFiltrationDegree
  simp 
  rw [integral_sub_right_eq_self (fun b ↦ h.normalizedLevelObjective (y.step b))]

theorem filtration_degree_smul_shift (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.numberFieldFiltrationDegree ((ξ • y).translateLevels c) = ξ * h.numberFieldFiltrationDegree y := by
  rw [filtration_degree_shift_eq]
  rcases eq_or_ne ξ 0 with rfl | hx
  · simp [filtration_degree_zero_eq]
  simp [numberFieldFiltrationDegree, smul_filtration_step hx]
  rw [Measure.integral_comp_div (fun b ↦ h.normalizedLevelObjective (y.step b))]
  simp

theorem finitely_generated_act_on_filtration (g : finiteRenamingGroup RichIndex) (hy : h.IsFinitelyGeneratedFiltration y) : h.IsFinitelyGeneratedFiltration (h.W.actOnFiltration g y) :=
  ⟨by simpa only [← Set.range_comp] using! hy.1.image ((h.W.act.hom g).app Unit), fun a ↦ (hy.2 a).generated_subspace_action g⟩

theorem finitely_generated_smul_shift (ξ : ℝ≥0) (c : ℝ) (hy : h.IsFinitelyGeneratedFiltration y) : h.IsFinitelyGeneratedFiltration ((ξ • y).translateLevels c) := by
  refine finitely_generated_of_step_range h hy fun a ↦ ?_
  rw [step_translate_levels]
  rcases eq_or_ne ξ 0 with rfl | hx
  · rw [zero_smul', zero_filtration_step]
    aesop
  · rw [smul_filtration_step hx]
    simp

theorem finitely_generated_discretize {δ θ : ℝ} (hδ : 0 < δ) (hy : h.IsFinitelyGeneratedFiltration y) : h.IsFinitelyGeneratedFiltration (y.discretizeLevels δ θ hδ) :=
  finitely_generated_of_step_range h hy fun _ ↦ .inr (.inr ⟨_, rfl⟩)

theorem finitely_generated_clip (a : ℝ≥0) (hy : h.IsFinitelyGeneratedFiltration y) : h.IsFinitelyGeneratedFiltration (y.truncateRange a) := by
  refine finitely_generated_of_step_range h hy fun b ↦ ?_
  rw [step_truncate_range]
  aesop

theorem pairing_add_inner_le_pairing_box (hy : h.IsFinitelyGeneratedFiltration y) (hz : h.IsFinitelyGeneratedFiltration z) : h.IsFinitelyGeneratedFiltration (y ⊞₂ z) :=
  ⟨finite_range_box hy.1 hz.1, box_step_mem_of_finite_sup_inf_closed (𝒟 := {U | h.W.IsGeneratedSubspace U})
    (fun _ ↦ isGeneratedSubspace_sSup_finite)
    (fun _ ↦ isGeneratedSubspace_sInf_finite) hy.1 hz.1 hy.2 hz.2⟩

theorem filtration_degree_clip_le (hy : h.IsFinitelyGeneratedFiltration y) (a : ℝ≥0) : h.numberFieldFiltrationDegree (y.truncateRange a) ≤ h.numberFieldFiltrationDegree y := by
  refine neg_le_neg (integral_mono (h.integrable_field_degree_steps hy)
    (h.integrable_field_degree_steps (h.finitely_generated_clip a hy)) fun b ↦ ?_)
  rw [step_truncate_range]
  split_ifs <;> simp [h.field_degree_top_eq_zero, h.field_degree_bot_eq_zero, h.field_degree_nonpos_of_generated _ (hy.2 b)]

theorem filtration_comparison_bound (hy : h.IsFinitelyGeneratedFiltration y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.numberFieldFiltrationDegree (y.discretizeLevels δ θ hδ) ≤ h.numberFieldFiltrationDegree y := by
  simpa only [numberFieldFiltrationDegree, integral_neg] using
    exists_rounding_integral_le hy.1 hδ (fun S ↦ -h.normalizedLevelObjective S)
      (by simp [h.field_degree_bot_eq_zero]) (by simp [h.field_degree_top_eq_zero])
      (fun a ↦ neg_nonneg.2 (h.field_degree_nonpos_of_generated _ (hy.2 a)))

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem inducedConstruction : h.IsRat 0 0 0 :=
  ⟨zero_filtration_finitely_generated h, slope_moment_zero, ⟨by simp [zero_filtration_step], fun a ha ↦ by simp [zero_filtration_step, ha.not_ge]⟩, (filtration_degree_zero_eq h).le⟩

theorem actOnFiltration (hr : h.IsRat y R B) (g : finiteRenamingGroup RichIndex) : h.IsRat (h.W.actOnFiltration g y) R B := by
  refine ⟨finitely_generated_act_on_filtration h g hr.fin, by rw [h.W.filtration_action_preserves_mean, hr.mean], ⟨?_, fun a ha ↦ ?_⟩,
    (filtration_degree_renaming_eq h g hr.fin).trans_le hr.ht⟩ <;> simp [h.W.filtration_action_step, hr.range.1, hr.range.2, *]

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) :=
  ⟨by simpa using finitely_generated_smul_shift h c 0 hr.fin, by rw [slope_moment_smul, hr.mean, mul_zero], hr.range.smul c,
    by simpa using (h.filtration_degree_smul_shift c 0 y).le.trans (mul_le_mul_of_nonneg_left hr.ht c.2)⟩

theorem centerBySlopeMoment (hy : h.IsFinitelyGeneratedFiltration y) (hR : HasBoundedSlopeRange y R) : h.IsRat y.centerBySlopeMoment (R + |y.slopeMoment|) (h.numberFieldFiltrationDegree y) := by
  unfold ValuedFiltration.centerBySlopeMoment
  exact ⟨by simpa using h.finitely_generated_smul_shift 1 (-y.slopeMoment) hy,
    centered_mean_eq_zero (total_valuation_eq_one h) y, by simpa using hR.translateLevels (-y.slopeMoment),
    (filtration_degree_shift_eq h _ y).le⟩

theorem truncateRange (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.truncateRange a).centerBySlopeMoment (a + |(y.truncateRange a).slopeMoment|) B :=
  mono (centerBySlopeMoment (h.finitely_generated_clip a hr.fin) (truncate_has_bounded_slope_range a y))
    le_rfl ((h.filtration_degree_clip_le hr.fin a).trans hr.ht)

theorem discretizeLevels (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.IsFinitelyGeneratedFiltration w ∧ HasSlopeGrid w δ R' ∧ h.numberFieldFiltrationDegree w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.slopeMoment| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := filtration_comparison_bound h hr.fin hδ
  have hm := total_valuation_eq_one h
  have hg := grid_filtration_of_round_and_shift hδ ⟨fun _ ha ↦ top_unique (hr.range.1.ge.trans (y.anti ha)), hr.range.2⟩ hθ
  let r := y.discretizeLevels δ θ hδ
  have hd : dist (r.translateLevels (-θ)) y ≤ 2 * δ := by
    refine (dist_triangle _ r _).trans ?_
    rw [dist_translate_self_of_total_val_one hm, abs_neg, abs_of_nonneg hθ.1, dist_comm r, two_mul]
    exact add_le_add hθ.2.le (by simpa [hm] using dist_discretize_le_grid_mul_sqrt_val (θ := θ) hδ y)
  exact ⟨_, by simpa using h.finitely_generated_smul_shift 1 (-θ) (h.finitely_generated_discretize hδ hr.fin),
    ⟨hg.1, HasBoundedSlopeRange.mono ⟨hg.2.1, hg.2.2⟩ hR⟩,
    (h.filtration_degree_shift_eq _ r).le.trans (hle.trans hr.ht), hd,
    (centered_dist_le_dist hm _ hr.mean).2.trans hd⟩

end IsRat

end Ext

-- Preserve the public names used by callers of the rational filtration API.
namespace RationalFiltrations

theorem number_field_filtration_degree_nonneg (hy : h.IsFinitelyGeneratedFiltration y) : 0 ≤ h.numberFieldFiltrationDegree y := h.number_field_filtration_degree_nonneg hy

theorem filtration_degree_zero_eq : h.numberFieldFiltrationDegree 0 = 0 := h.filtration_degree_zero_eq

theorem pairing_add_inner_le_pairing_box (hy : h.IsFinitelyGeneratedFiltration y) (hz : h.IsFinitelyGeneratedFiltration z) : h.IsFinitelyGeneratedFiltration (y ⊞₂ z) := h.pairing_add_inner_le_pairing_box hy hz

variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := hr.mono hR hB

theorem inducedConstruction : h.IsRat 0 0 0 := Ext.IsRat.inducedConstruction


end RationalFiltrations

end

/-! ### Local pairings and reduction -/

section

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

namespace PrimeLocalScalarExtension

variable (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem local_matrix_image_int_cast (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.ofComparison (toshiftedReference t) S = S.map t := by
  rw [ofComparison, B.iso_map, OrderIso.apply_symm_apply]

/-- Relative rank of the local image joined with a target subspace equals relative rank against its pullback. -/
theorem rel_local_map_sup_eq_rel_pullback (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.ofComparison t A ⊔ C) C = B.T.rel A (B.localMatrixComap t C) := by
  have e := B.coefficientRankSystem.rel_map t ((B.iso ι).symm A) ((B.iso κ).symm C)
  rw [← B.iso_preserves_relative_rank, ← B.iso_preserves_relative_rank, OrderIso.map_sup,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at e
  simpa

end PrimeLocalScalarExtension

/-- The map adding the two summands. -/
def foldMatrix (R I : Type) [CommRing R] [DecidableEq I] : Matrix I (I ⊕ I) R := Matrix.fromCols 1 1

theorem map_int_fold_matrix {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (toshiftedReference (O := O) (foldMatrix ℤ κ)).map f =
      foldMatrix K κ := by
  ext i j
  rcases j with j | j <;> simp [foldMatrix, Matrix.one_apply]

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- The degrees of the join and meet bound the input degrees plus weighted local join defects up to an ambient dimension error. -/
theorem field_degree_sup_inf_with_local_defect (S S' : h.W.M.Sub κ) (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') (s : Finset (LiftedFiltration L)) :
    h.normalizedLevelObjective S + h.normalizedLevelObjective S' + ∑ p ∈ s, h.normalizedPrimeLogWeight p * ((h.unitPaddedProduct p).localJoinDefect S S').toReal - 4 * Fintype.card κ ≤
      h.normalizedLevelObjective (S ⊔ S') + h.normalizedLevelObjective (S ⊓ S') := by
  classical
  have hd := h.basis_card_cast_pos
  have hx := h.is_generated_restriction_image S hS
  have hy := h.is_generated_restriction_image S' hS'
  let t := foldMatrix ℤ (κ × h.D)
  let u := toshiftedReference (O := 𝓞 L) (foldMatrix ℤ κ)
  have e : restrictScalarsMatrix h.ω u = t.submatrix id (Equiv.sumProdDistrib κ κ h.D) := by
    ext ⟨k, a⟩ ⟨j, c⟩
    rcases j with j | j <;> by_cases hk : k = j <;> by_cases hc : a = c <;>
      simp [u, t, foldMatrix, restrictScalarsMatrix, hk, hc]
  have hf := h.deg.summable t _ (isGeneratedSubspace_direct_sum hx hy)
  have key := h.deg.relTendsto_sup_left hx hy
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  simp only [localJoinDefect_eq_fromCols_defect] at key
  push_cast at key
  unfold Ext.normalizedLevelObjective
  simp only [Ext.normalizedPrimeLogWeight, div_mul_eq_mul_div, ← sum_div]
  field_simp
  refine le_trans (sub_le_sub (add_le_add le_rfl (le_trans ?_ ((summable_log_mul_localMatrixDefect hf).sum_le_tsum
    (s.image fun p ↦ p.1.P) fun _ _ ↦ mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg))) (le_of_eq (by ring))) key
  rw [← sum_fiberwise_of_maps_to (fun _ hp ↦ mem_image_of_mem (fun p : LiftedFiltration L ↦ p.1.P) hp)]
  refine sum_le_sum fun P _ ↦ ?_
  have le := h.sum_local_defects_le_rational_defect P (s.filter fun p ↦ p.1.P = P)
    (fun _ hp ↦ (mem_filter.mp hp).2) u (S.degree_direct_sum_of_generated S')
  rw [Ext.restrict_subspace_direct_sum_eq, e] at le
  have bound := le.trans_eq (localMatrixDefect_submatrix_reindex P
    (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) t _)
  have fin := localMatrixDefect_ne_top_of_logSum P hf
  have real := ENNReal.toReal_mono fin bound
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top fin bound))] at real
  refine le_trans ?_ (mul_le_mul_of_nonneg_left real (Real.log_natCast_nonneg _))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun p hp ↦ ?_)
  rw [← (mem_filter.mp hp).2]
  simp only [u, PrimeLocalScalarExtension.localJoinDefect, PrimeLocalScalarExtension.matrixDefectLogSum, map_int_fold_matrix, PrimeLocalScalarExtension.localization_preserves_direct_sum, PrimeLocalScalarExtension.local_matrix_image_int_cast]
  simp [foldMatrix, matrix_map_direct_sum_fromCols]

end NumberFieldLocalShuktaData

variable {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}

open SaturatedLatticeEmbedding

namespace SubspaceReduction

variable (Z : SubspaceReduction B ι R)

@[simp] theorem reduceFiltration_step_eq (y : M.F) (a : ℝ) : (Z.reduceFiltration y).step a = Z.red (y.step a) :=
  rfl

theorem reduceFiltration_mean_eq (y : M.F) : (Z.reduceFiltration y).slopeMoment = y.slopeMoment ∧ radialNorm (Z.reduceFiltration y) = radialNorm y :=
  ⟨slope_moment_map_valuation_preserving Z.red Z.reduction_preserves_rank Z.red_top_eq_top y,
    (pairing_le_map_and_radial_norm_eq Z.red Z.reduction_preserves_rank Z.red_top_eq_top y y).2⟩

theorem reduceFiltration_norm_eq (x y : M.F) : conePairing x y ≤ conePairing (Z.reduceFiltration x) (Z.reduceFiltration y) :=
  (pairing_le_map_and_radial_norm_eq Z.red Z.reduction_preserves_rank Z.red_top_eq_top x y).1

theorem dist_reduce_filtration_le (y y' : M.F) : dist (Z.reduceFiltration y) (Z.reduceFiltration y') ≤ dist y y' := by
  have h := (lipschitzWith_map_valuation_preserving Z.red Z.reduction_preserves_rank Z.red_top_eq_top).dist_le_mul y y'
  aesop

theorem reduceFiltration_smul_eq (A : ℝ≥0) (y : M.F) : Z.reduceFiltration (y.truncateRange A) = (Z.reduceFiltration y).truncateRange A :=
  map_valuation_preserving_truncate _ _ _ A y

theorem reduceFiltration_box_eq (t : ℝ≥0) (y : M.F) : Z.reduceFiltration (t • y) = t • Z.reduceFiltration y :=
  map_valuation_preserving_smul _ _ _ t y

theorem reduce_filtration_center_eq (y : M.F) : Z.reduceFiltration y.centerBySlopeMoment = (Z.reduceFiltration y).centerBySlopeMoment := by
  unfold centerBySlopeMoment
  rw [(Z.reduceFiltration_mean_eq y).1]
  rfl

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem reduction_top_eq_top2 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply eq_of_le_of_rank_ge le_top
  rw [Z.reduction_preserves_rank, rank_top_eq_card_mul_system_rank, rank_top_eq_card_mul_system_rank, B.total_valuation_eq_one, Z.residue_total_valuation_eq_one]

theorem reduction_bot_eq_bot : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply eq_of_le_of_rank_ge bot_le
  rw [Z.reduction_preserves_rank, subspace_rank_bot, subspace_rank_bot]

theorem red_inf_comap_le (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.pullbackTensorValuation (toF t)) ≤ (Z.red S).pullbackTensorValuation (t.map ι) := by
  rw [← subspace_map_le_iff_le_pullback]
  exact (Z.reduction_map_le_and_defect_le t _).trans (Z.red.monotone (subspace_map_le_iff_le_pullback.2 le_rfl))

theorem red_box_subspace_eq {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (coordinateProduct U) = coordinateProduct fun j ↦ Z.red (U j) := by
  classical
  apply eq_of_le_of_rank_ge
  · refine le_iInf fun j ↦ ?_
    have e := Z.red_inf_comap_le (reindexMatrix O fun _ : Unit ↦ j) (U j)
    unfold toF at e
    rw [reindex_matrix_map, reindex_matrix_map] at e
    exact (Z.red.monotone (iInf_le (fun k ↦ (U k).pullbackTensorValuation (reindexMatrix 𝔽 fun _ ↦ k)) j)).trans e
  · simp [Z.reduction_preserves_rank, rank_coordinate_product_eq_sum]

theorem reduce_integral {x : M.F} {N : ℕ} (hx : IsBoundedIntegralFiltration x N) :
    IsBoundedIntegralFiltration (Z.reduceFiltration x) N := by
  refine ⟨fun a ↦ ?_, ?_, ?_⟩ <;> simp only [reduceFiltration_step_eq, hx.2.1, hx.2.2, Z.red_top_eq_top, Z.reduction_bot_eq_bot]
  rw [hx.1 a]

end SubspaceReduction

namespace PrimeLocalScalarExtension

/-- The endomorphism rank of the intersection of level-one local truncations equals the rank of the intersection of the reduced subspaces. -/
theorem truncated_inf_rank_eq_residue_inf_rank (Z : SubspaceReduction B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.endomorphismRank (B.T.truncateAtLevel 1 (B.localSubspaceOrderHom S) ⊓ B.T.truncateAtLevel 1 (B.localSubspaceOrderHom S')) = subspaceRank (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.local_image_pure_and_rank_eq S
  have hY := B.local_image_pure_and_rank_eq S'
  have e := Z.reduced_matrix_rank_eq_local_rank (toshiftedReference (foldMatrix ℤ κ)) (S.degree_direct_sum_of_generated S')
  simp only [Z.reduction_preserves_direct_sum, B.localization_preserves_direct_sum, B.local_matrix_image_int_cast,
    map_int_fold_matrix] at e
  simp [foldMatrix, matrix_map_direct_sum_fromCols] at e
  have hl := subspace_rank_modular (M := R) (Z.red S) (Z.red S')
  rw [e, Z.reduction_preserves_rank, Z.reduction_preserves_rank, ← hX.2, ← hY.2] at hl
  let D := B.T.approx_tensor_pow 1 (B.T.o.pow κ)
  have hm := B.T.rel_add_eq_sup_add_inf (a := D) (b := D)
    (le_sup_right (a := B.localSubspaceOrderHom S)) (le_sup_right (a := B.localSubspaceOrderHom S'))
  rw [sup_idem, inf_idem, sup_sup_sup_comm, sup_idem] at hm
  simp [RelativeRankSubspaceSystem.rel_sup_right_eq] at hm
  have hx := SaturationCalculus.rel_le_base_shift_ne_top hX.1.2.1 zero_le_one
  have hy := SaturationCalculus.rel_le_base_shift_ne_top hY.1.2.1 zero_le_one
  have hf := ENNReal.add_ne_top.mp (hm ▸ ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add hx hy, ENNReal.toReal_add hf.1 hf.2] at hr
  unfold ClosedSubspaceSystem.endomorphismRank at hl ⊢
  unfold truncateAtLevel
  linarith

open IntegralStepCalculus

/-- Each unit interval contributes at most the rank of the corresponding intersection modulo the prime. -/
theorem lattice_pairing_le_sum_truncated_ranks {K : Type} [NormalizedCompleteValuedLattice K]
    (v : FiltrationLift K) {S : v.T.Sub Unit} (hS : v.T.IsSaturatedSubspace S) {u : ValuedFiltration K}
    (hu : (Set.range u.step).Finite) (hi : IsIntegralStepFiltration u)
    {N : ℕ} (ht : ∀ a > (N : ℝ), u.step a = ⊥) :
    v.T.latticeDegree S (v.filtrationLift u).pt.1 ≤ ∑ m ∈ range N,
      v.T.endomorphismRank (v.T.truncateAtLevel 1 S ⊓ v.T.truncateAtLevel 1 (v.localSubspaceOrderHom (u.step (m + 1)))) := by
  let T := v.T
  let n := (v.filtrationLift u).pt.1
  have ho := origin_mem_closed_subspaces (T := T)
  have hn := (v.filtrationLift u).pt.2
  have hc := T.lattice_le_closed Unit hn
  have bound (b : ℝ) (X : K) (h : ∀ a > b, u.step a ≤ X) :
      n ≤ T.approx_tensor_pow (-b) T.o ⊔ T.approx_tensor_pow (-N) (v.localSubspaceOrderHom X) := by
    apply (v.finite_range_lift_spec u hu).2
    rintro _ ⟨a, rfl⟩
    have ha := v.pure (u.step a)
    rcases le_or_gt a b with e | e
    · refine le_sup_of_le_left ((shift_anti_closed (neg_le_neg e) ha.1).trans
        ((shift_le_shift_iff_closed _ ha.1 ho).2 ?_))
      simpa only [subspace_pow_unit_eq] using ha.2.1
    rcases le_or_gt a N with f | f
    · exact le_sup_of_le_right ((shift_anti_closed (neg_le_neg f) ha.1).trans
        ((shift_le_shift_iff_closed _ ha.1 (v.pure X).1).2 (v.localSubspaceOrderHom.monotone (h a e))))
    dsimp only
    rw [ht a f, v.local_subspace_map_bot, shift_bot_eq_bot]
    simp
  have hnN := bound N ⊥ fun a ha ↦ (ht a ha).le
  rw [v.local_subspace_map_bot, shift_bot_eq_bot, sup_bot_eq] at hnN
  rw [lattice_degree_eq_of_upper_shift_bound hS hn hnN, subspace_pow_unit_eq, signedRelRank]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal
    (sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ?_)
  unfold ClosedSubspaceSystem.endomorphismRank
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  generalize he : N = m
  have hm := he.ge
  clear he
  induction m with
  | zero =>
    rw [Nat.cast_zero, neg_zero, shift_zero_closed hS.1, T.rel_eq_zero_of_le inf_le_right]
    simp
  | succ m ih =>
    have hs := T.shift_mem_closed (-(m + 1 : ℝ)) _ hS.1
    have hv := v.pure (u.step (m + 1))
    have ec : (m : ℝ) + 1 + -m = 1 := by ring
    rw [sum_range_succ, Nat.cast_succ]
    conv_rhs => rw [add_comm]
    refine (RelativeRankSubspaceSystem.rel_triangle_bound _ _
      ((n ⊓ T.approx_tensor_pow (-(m + 1 : ℝ)) S) ⊓ T.approx_tensor_pow (-m : ℝ) T.o) _).trans
      (add_le_add ?_ (by rw [inf_assoc, shift_saturated_inf_shift_base hS (by linarith)]
                         grind))
    rw [T.rel_eq_rel_inf_right, ← rel_shift_closed_eq (m + 1) ((T.C Unit).inf_mem hc hs) (T.shift_mem_closed _ _ ho),
      ← shift_add_closed _ _ ho, ec, ENNReal.ofReal_toReal (SaturationCalculus.rel_le_base_shift_ne_top
        (inf_le_left.trans (ShiftedIntervalQuotient.truncate_one_le_base_pow hS.2.1)) zero_le_one), subspace_pow_unit_eq]
    apply RelativeRankSubspaceSystem.rel_le_rel_of_left_le
    rw [shift_inf_closed _ hc hs, ← shift_add_closed _ _ hS.1, add_neg_cancel, shift_zero_closed hS.1]
    refine le_inf (inf_le_right.trans le_sup_left) ?_
    have e := (shift_le_shift_iff_closed (m + 1) hc
      ((T.C Unit).sup_mem (T.shift_mem_closed _ _ ho) (T.shift_mem_closed _ _ hv.1))).2 (bound m _ (by
        intro a ha
        rw [hi a]
        apply u.anti
        exact_mod_cast (by rw [Int.le_ceil_iff]
                           simp_all)))
    rw [shift_sup_closed _ (T.shift_mem_closed _ _ ho) (T.shift_mem_closed _ _ hv.1),
      ← shift_add_closed _ _ ho, ← shift_add_closed _ _ hv.1, ec] at e
    refine (inf_le_inf e hS.2.1).trans ?_
    have a := ShiftedRankCalculus.shift_saturated_inf_shift_base hv
      (show (m : ℝ) + 1 + -N ≤ 0 by rw [← sub_eq_add_neg, sub_nonpos]
                                    exact_mod_cast hm)
    rw [shift_zero_closed base_pow_mem_closed, shift_zero_closed hv.1, subspace_pow_unit_eq] at a
    rw [subspace_pow_unit_eq, sup_inf_assoc_of_le _ (T.shift_le_self_of_nonneg 1 zero_le_one _ ho),
      a, sup_comm, truncateAtLevel, subspace_pow_unit_eq]

/-- The local pairing with an integral-step filtration is bounded by the cone pairing of both centered reductions. -/
theorem local_pairing_le_centered_red_pairing (Z : SubspaceReduction B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.toPlaceEmbedding.b y (B.toPlaceEmbedding.centeredFiltrationLift z) ≤ conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z).centerBySlopeMoment := by
  let v := B.toPlaceEmbedding
  let n := v.centeredFiltrationLift z
  have ht : totalValuation (R.Sub Unit) = 1 := Z.residue_total_valuation_eq_one
  have hn := (v.centered_lift_metric_and_slope z z).2.1
  conv_rhs => lhs; unfold centerBySlopeMoment
  rw [pairing_translate_left, centered_mean_eq_zero ht, mul_zero, add_zero]
  refine finite_range_valued_filtrations_dense.induction ?_ (isClosed_le ?_ ?_) y
  · intro x hx
    rw [v.busemann_eq_integral_on_degree_zero x hx _ hn, FiltrationPairingTheory.pairing_eq_integral_centered_step]
    refine integral_mono (integrable_apply_step_of_finite_range hx
      (fun S ↦ v.T.latticeDegree (v.localSubspaceOrderHom S) n.pt.1) ?_ ?_)
      (FiltrationPairingTheory.integrable_centered_weighted_tail _ _) ?_
    · rw [v.local_subspace_map_bot, lattice_degree_bot n.pt.2]
    · rw [v.local_subspace_map_top, lattice_degree_origin_eq_degree_defect n.pt.2]
      simpa
    · intro a
      simp [centered_mean_eq_zero ht, ite_self, sub_zero]
      -- Translate the support to [0, 2N] and compare the unit intervals in reverse order.
      let S := x.step a
      obtain ⟨r, hr⟩ := exists_bounded_support_of_finite_range hz
      let N := ⌈(r : ℝ)⌉₊
      have hR := hr.mono (Nat.le_ceil (r : ℝ))
      have hp := B.local_image_pure_and_rank_eq S
      have key := lattice_pairing_le_sum_truncated_ranks v hp.1 (finite_range_step_translate hz N)
        (by simp_all [IsIntegralStepFiltration]) (N := 2*N) (by
          intro a ha
          apply hR.high
          grind)
      have shift := lattice_degree_shift_lattice_add hp.1 (v.filtrationLift z).pt.2
      have em := shift (-z.slopeMoment)
      rw [neg_neg] at em
      erw [v.filtration_lift_translate, shift, hp.2] at key
      have hi := Z.reduce_integral (x := z) (N := N) ⟨hzi, hR.low _ le_rfl, hR.high _ (lt_add_one _)⟩
      have eq := IsIntegralStepFiltration.pairing_step_eq_sum_inf_rank hi.1 hi.has_bounded_filtration_support (Z.red S)
      rw [lattice_val_eq_subspace_rank, Z.reduction_preserves_rank] at eq
      erw [B.toPlaceEmbedding.centered_lift_eq_shift_by_mean, em, hp.2, centerBySlopeMoment,
        pairing_translate_right, slope_moment_unit_step, lattice_val_eq_subspace_rank,
        Z.reduction_preserves_rank, (Z.reduceFiltration_mean_eq z).1]
      apply add_le_add_left
      apply (add_le_add_iff_right ((N : ℝ) * subspaceRank S)).mp
      rw [eq]
      refine key.trans_eq ?_
      rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      erw [truncated_inf_rank_eq_residue_inf_rank Z, lattice_val_eq_subspace_rank, Z.reduceFiltration_step_eq, step_translate_levels,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      grind
  · refine (LipschitzWith.of_dist_le_mul (K := (dist n ShiftedLatticeFiltration.o).toNNReal) fun x x' ↦ ?_).continuous
    have h := (v.centered_lift_metric_and_slope x x').2.2.2.2 _ _ hn v.defect_base_pow_eq_zero
    simp [v.filtration_busemann_slope_at_origin, sub_zero] at h
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (centered_dist_le_dist v.total_valuation_eq_one _ _) dist_nonneg)
  · exact continuous_cone_pairing.comp
      ((lipschitzWith_map_valuation_preserving Z.red Z.reduction_preserves_rank Z.red_top_eq_top).continuous.prodMk continuous_const)

end PrimeLocalScalarExtension

end

section

open DigitFiltrations

variable (h : NumberFieldLocalShuktaData L) (p : LiftedFiltration L) {y z : h.W.M.F}

namespace NumberFieldLocalShuktaData

theorem reduceFiltration_dist_eq (g : finiteRenamingGroup RichIndex) (y : h.W.M.F) : h.reduceFiltration p (h.W.actOnFiltration g y) = (h.A.res p.1.P).actOnFiltration g (h.reduceFiltration p y) := by
  apply ValuedFiltration.ext
  funext a
  simp [reduceFiltration, FilteredSubspaceSystem.filtration_action_step, h.local_red_eq_residue_evaluation]
  apply h.reduction_equivariant _ p.2

theorem reduceFiltration_mean_eq (y : h.W.M.F) : (h.reduceFiltration p y).slopeMoment = y.slopeMoment ∧ radialNorm (h.reduceFiltration p y) = radialNorm y :=
  (h.res p).reduceFiltration_mean_eq y

theorem reduceFiltration_inner_eq (y z : h.W.M.F) : dist (h.reduceFiltration p y) (h.reduceFiltration p z) ≤ dist y z := (h.res p).dist_reduce_filtration_le y z

theorem rational_filtration_norm_bound {δ R : ℝ} :
    (HasBoundedSlopeRange y R → HasBoundedSlopeRange (h.reduceFiltration p y) R) ∧ (HasSlopeGrid y δ R → HasSlopeGrid (h.reduceFiltration p y) δ R) :=
  map_preserves_slope_range_grid _ (h.res p).reduction_preserves_rank (h.res p).red_top_eq_top

theorem reduce_realized_filtration (x : IndexedPartitionFiltration RichIndex) (hx : x.HasFiniteFiltrationSupport) : h.reduceFiltration p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply ValuedFiltration.ext
  funext a
  simp [reduceFiltration]
  rw [h.extended_realization_step x a hx, h.local_red_eq_residue_evaluation, h.reduction_scalar_extension_eq _ p.2, ← h.A.reduce_realized_filtration _ hx, reduceFiltration_step_eq]

end NumberFieldLocalShuktaData

namespace PlaceEmbeddingEquivariance

/-- Renaming commutes with the place embedding and preserves the local pairing when both arguments are renamed. -/
theorem place_embedding_and_pairing_equivariant (g : finiteRenamingGroup RichIndex) (y : h.W.M.F) (n : (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X) :
    (h.toPlaceEmbedding p).centeredFiltrationLift (h.W.actOnFiltration g y) = (h.localSubspaceAction p).actSpacePt g ((h.toPlaceEmbedding p).centeredFiltrationLift y) ∧
      (h.toPlaceEmbedding p).b (h.W.actOnFiltration g y) ((h.localSubspaceAction p).actSpacePt g n) = (h.toPlaceEmbedding p).b y n := by
  let v := h.toPlaceEmbedding p
  let a := h.localSubspaceAction p
  refine v.centered_lift_and_slope_equivariant (a.actSpacePt g) (a.actSpacePt_isometry g)
    (h.W.actOnFiltration g) (h.W.filtration_action_isometry g).continuous
    (h.W.filtration_action_nnreal_smul g) (fun x ↦ ?_) (fun x hx ↦ ?_) y n
  · unfold centerBySlopeMoment
    rw [h.W.filtration_action_shift, h.W.filtration_action_preserves_mean]
  have hu := v.finite_range_lift_spec x hx
  have hw := v.finite_range_lift_spec (h.W.actOnFiltration g x) (by simpa only [← Set.range_comp] using! hx.image ((h.W.act.hom g).app Unit))
  have hc (t : h.W.M.F) := v.T.lattice_le_closed Unit (v.filtrationLift t).pt.2
  have step (b : ℝ) := v.T.shift_mem_closed (-b) _ (v.pure (x.step b)).1
  have act (b : ℝ) := a.approx_tensor_pow g (-b) _ (v.pure (x.step b)).1
  have ht := hc (h.W.actOnFiltration g x)
  have iw := a.action_app_inv_app g ht
  have ic := a.mem g⁻¹ _ ht
  apply ShiftedLatticeFiltration.ext
  apply Subtype.ext
  refine le_antisymm (hw.2 ?_) (le_trans ?_ iw.le)
  · rintro _ ⟨b, rfl⟩
    refine le_trans ?_ ((a.app_le_app_iff_of_order_reflecting g (step b) (hc x)).2 (hu.1 ⟨b, rfl⟩))
    dsimp only
    erw [act, h.W.filtration_action_step, h.exists_equivariant_local_action]
    aesop
  · apply (a.app_le_app_iff_of_order_reflecting g (hc x) ic).2
    apply hu.2
    rintro _ ⟨b, rfl⟩
    apply (a.app_le_app_iff_of_order_reflecting g (step b) ic).1
    erw [iw, act, h.exists_equivariant_local_action, ← h.W.filtration_action_step]
    exact hw.1 ⟨b, rfl⟩

theorem ultralimit_projection_equivariant (g : finiteRenamingGroup RichIndex) (y : h.W.M.F) :
    (h.toPlaceEmbedding p).centeredFiltrationLift (h.W.actOnFiltration g y) = (h.localSubspaceAction p).actSpacePt g ((h.toPlaceEmbedding p).centeredFiltrationLift y) :=
  (place_embedding_and_pairing_equivariant h p g y ShiftedLatticeFiltration.o).1

theorem ultralimit_pairing_equivariant (g : finiteRenamingGroup RichIndex) (z : h.W.M.F) (n : (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X) :
    (h.toPlaceEmbedding p).b (h.W.actOnFiltration g z) ((h.localSubspaceAction p).actSpacePt g n) = (h.toPlaceEmbedding p).b z n :=
  (place_embedding_and_pairing_equivariant h p g z n).2

/-- The cone pairing of centered filtrations is bounded above by the pairing induced by the local embedding. -/
theorem centered_pairing_le_place_pairing (y z : h.W.M.F) : conePairing y.centerBySlopeMoment z.centerBySlopeMoment ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift z) :=
  ((h.toPlaceEmbedding p).centered_lift_pairing_and_dist_bounds y z).1

end PlaceEmbeddingEquivariance

namespace NumberFieldLocalShuktaData

theorem ultralimit_projection_equivariant (g : finiteRenamingGroup RichIndex) (y : h.W.M.F) :
    (h.toPlaceEmbedding p).centeredFiltrationLift (h.W.actOnFiltration g y) = (h.localSubspaceAction p).actSpacePt g ((h.toPlaceEmbedding p).centeredFiltrationLift y) :=
  PlaceEmbeddingEquivariance.ultralimit_projection_equivariant h p g y

theorem ultralimit_pairing_equivariant (g : finiteRenamingGroup RichIndex) (z : h.W.M.F) (n : (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X) :
    (h.toPlaceEmbedding p).b (h.W.actOnFiltration g z) ((h.localSubspaceAction p).actSpacePt g n) = (h.toPlaceEmbedding p).b z n :=
  PlaceEmbeddingEquivariance.ultralimit_pairing_equivariant h p g z n

/-- For finitely supported partitions, the local distance of their realizations equals the distance of the centered realizations. -/
theorem dist_place_realizations_eq_centered {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift (h.W.F x)) ((h.toPlaceEmbedding p).centeredFiltrationLift (h.W.F x')) = dist (h.W.F x).centerBySlopeMoment (h.W.F x').centerBySlopeMoment := by
  let v := h.toPlaceEmbedding p
  let S := {y : h.W.M.F | (Set.range y.step).Finite ∧ ∀ c, y.step c ∈ h.W.generatingFiltrationSteps}
  have near {u : IndexedPartitionFiltration RichIndex} (hu : u.HasFiniteFiltrationSupport) :
      (h.W.F u).centerBySlopeMoment ∈ closure S := by
    refine Metric.mem_closure_iff.mpr fun r hr ↦ ?_
    obtain ⟨a, fa, sa, ha⟩ := exists_finite_range_filtration_near (h.W.F u).centerBySlopeMoment hr
    refine ⟨a, ⟨fa, fun c ↦ ?_⟩, ha⟩
    rcases sa c with e | e | ⟨b, e⟩ <;> rw [e]
    · exact h.W.top_mem_generating_filtration_steps
    · exact h.W.bot_mem_generating_filtration_steps
    · exact ⟨u, _, hu, rfl⟩
  have eq : Set.EqOn (fun t ↦ dist (v.filtrationLift t.1) (v.filtrationLift t.2))
      (fun t ↦ dist t.1 t.2) (S ×ˢ S) :=
    fun _ ht ↦ ExactJoinEmbeddings.dist_place_points_eq_of_step_joins v ht.1.1 ht.2.1
      fun c d ↦ h.localization_preserves_step_joins p _ (ht.1.2 c) _ (ht.2.2 d)
  have hc := v.continuous_filtration_lift
  exact eq.closure ((hc.comp continuous_fst).dist (hc.comp continuous_snd)) (continuous_fst.dist continuous_snd)
    (x := ((h.W.F x).centerBySlopeMoment, (h.W.F x').centerBySlopeMoment)) (by rw [closure_prod_eq]
                                                                               simp_all)

/-- Reduction increases the cone pairing between centered filtrations. -/
theorem centered_pairing_le_residue_pairing (y z : h.W.M.F) : conePairing y.centerBySlopeMoment z.centerBySlopeMoment ≤ conePairing (h.reduceFiltration p y).centerBySlopeMoment (h.reduceFiltration p z).centerBySlopeMoment := by
  simpa only [SubspaceReduction.reduce_filtration_center_eq] using!
    (h.res p).reduceFiltration_norm_eq y.centerBySlopeMoment z.centerBySlopeMoment

theorem residue_unit_total_valuation_eq_one : totalValuation ((h.A.res p.1.P).M.Sub Unit) = 1 :=
  (h.A.res p.1.P).mass

/-- Expresses the grid box defect in terms of cone pairings, equivalently as scaled convolution distance and pairing discrepancies. -/
theorem grid_box_defect_pairing_formula (hy : h.IsFinitelyGeneratedFiltration y) (hz : h.IsFinitelyGeneratedFiltration z) {R : ℝ} (hR : 0 < R) :
    dist (h.reduceFiltration p (y ⊞₂ z)) (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z) ^ 2 +
        2 * (conePairing (h.reduceFiltration p y).centerBySlopeMoment (h.reduceFiltration p z).centerBySlopeMoment - conePairing y.centerBySlopeMoment z.centerBySlopeMoment) = 8 * R * h.gridBoxReductionDefect p y z R := by
  have ht := h.residue_unit_total_valuation_eq_one p
  simp [gridBoxReductionDefect, centered_innerProd_eq_sub_means ht,
  centered_innerProd_eq_sub_means (RationalFiltrations.total_valuation_eq_one h.toExt),
  centered_norm_sq_eq_sub_mean_sq ht, ConeCalculus.dist_sq_eq_norm_sq_sub_pairing,
  reduceFiltration_mean_eq, slope_moment_box_add, ConeCalculus.radial_norm_sq_box]
  grind

theorem rational_filtration_degree_bound {fieldConstant : ℝ} (hB : h.HasGridBoxDefectLowerBound fieldConstant) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : LiftedFiltration L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.IsFinitelyGeneratedFiltration (y' ⊞₂ z') ∧ HasBoundedSlopeRange (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.numberFieldFiltrationDegree (y' ⊞₂ z') ≤ B + B' + fieldConstant * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (LiftedFiltration L), ∑ q ∈ T, f q * h.normalizedPrimeLogWeight q ≤ B + B' + fieldConstant * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.reduceFiltration q (y' ⊞₂ z')) (h.reduceFiltration q y' ⊞₂ h.reduceFiltration q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.reduceFiltration q y') (h.reduceFiltration q z') ^ 2 + 8 * S * f q := by
  have hm := RationalFiltrations.total_valuation_eq_one h.toExt
  have hr := hy.range.radius_nonneg_of_mass_one hm
  have hS : 0 < S := by linarith
  obtain ⟨a, fa, ga, da, ha, -⟩ := hy.discretizeLevels hδ le_rfl
  obtain ⟨b, fb, gb, db, hb, -⟩ := hz.discretizeLevels hδ le_rfl
  have fab := h.pairing_add_inner_le_pairing_box fa fb
  let ν : h.PrimeLocalPointFamily := ⟨∅, fun _ ↦ ShiftedLatticeFiltration.o, fun q ↦ (h.toPlaceEmbedding q).defect_base_pow_eq_zero⟩
  have key (s : Finset (LiftedFiltration L)) := hB a b δ S hδ (by linarith) fa fb
    ⟨ga.1, ga.2.mono hR⟩ ⟨gb.1, gb.2.mono hR'⟩ ν s (by aesop)
  simp [localPointAdjustedFiltrationDegree, ν] at key
  have pair q := h.grid_box_defect_pairing_formula q fa fb hS
  have pos q := mul_nonneg zero_le_two (sub_nonneg.mpr (h.centered_pairing_le_residue_pairing q a b))
  refine ⟨a, b, fun q ↦ h.gridBoxReductionDefect q a b S, ha, hb, fab, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) by ring]
    exact ga.2.box gb.2
  · linarith [key ∅]
  · intro q
    exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 8*S)).mp
      ((add_nonneg (sq_nonneg _) (pos q)).trans_eq (pair q))
  · intro T
    simp_rw [mul_comm _ (h.normalizedPrimeLogWeight _)]
    linarith [key T, h.number_field_filtration_degree_nonneg fab]
  · intro q
    rw [← pair]
    refine ⟨le_add_of_nonneg_right (pos q), le_trans ?_ (add_le_add le_rfl (le_add_of_nonneg_left (sq_nonneg _)))⟩
    simp [centered_innerProd_eq_sub_means (h.residue_unit_total_valuation_eq_one q),
   centered_innerProd_eq_sub_means hm]
    simp [conePairing, reduceFiltration_mean_eq]
    linarith

end NumberFieldLocalShuktaData

end

namespace ModifiedNodeEvaluation

variable (h : NumberFieldLocalShuktaData L)

open ContinuousValuedLattice

theorem modified_evaluation_finitely_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) :
    h.IsFinitelyGeneratedFiltration (E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))) := by
  let D := E.toDivisorFiltrationData
  refine ⟨(D.divisor_step_range_finite.image (fun b ↦ b.evaluationFiber ((p.1 : L), (p.2 : L)))).subset ?_, fun a ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩
    aesop
  · rw [D.generated_fiber_step_eq, D.divisor_generated_eval_eq_diagonal _ (by aesop)]
    exact .map _ (D.divisor_families_are_generated (fun v ↦ (E.fin v).2) _ _).1

/-- Sample a unit-step integral in descending order from the upper endpoint. -/
theorem integral_window (r : ℕ) (f : ℝ → ℝ) (hc : ∀ a, f a = f ⌈a⌉)
    (lo : ∀ a ≤ -(r : ℝ), f a = 0) (hi : ∀ a > (r : ℝ), f a = 0) :
    ∫ a, f a = ∑ j ∈ range (2 * r), f (r - j) := by
  have e := integral_grid_step_eq_finset_sum (f := f) one_pos (r := r)
  simp at e
  rw [e hc lo hi]
  symm
  refine sum_bij' (fun j _ ↦ (r : ℤ) - j) (fun i _ ↦ (r - i).toNat) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha
            simp at ha ⊢ <;> omega

/-- The degree of the modified evaluation filtration is the sum of the negatives of its degrees at the integral steps in its support window. -/
theorem modified_eval_degree_eq_step_sum {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {p : L × L} (hp : p ≠ 0) :
    h.numberFieldFiltrationDegree (E.divisorFiltration.evaluationFiber p) = ∑ j ∈ range (2 * E.totalWindowRadius), -h.normalizedLevelObjective ((E.divisorFiltration.evaluationFiber p).step (E.totalWindowRadius - j)) := by
  have hi := E.toDivisorFiltrationData.convolution_fiber_has_integral_cutoff hp
  have hw := hi.has_bounded_filtration_support
  rw [Ext.numberFieldFiltrationDegree, ← integral_neg]
  apply integral_window
  · intro a
    rw [hi.1 a]
  · intro a ha
    simp [hw.low a ha, h.field_degree_top_eq_zero]
  · intro a ha
    simp [hw.high a ha, h.field_degree_bot_eq_zero]

/-- The modified evaluation reduction error in squared distance is bounded by four times the total radius times the sum of stepwise valuation distances. -/
theorem modified_eval_red_dist_sq_le_step_sum {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (q : LiftedFiltration L)
    (E' : DivisorFiltrationData (h.A.res q.1.P).M k) (hE : E.IsNodeFamilyReduction q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.reduceFiltration q (E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L)))) (E'.divisorFiltration.evaluationFiber (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.totalWindowRadius * ∑ j ∈ range (2 * E.totalWindowRadius),
        valuationDistance ((h.res q).red ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j)))
          ((E'.divisorFiltration.evaluationFiber (q.1.ι p.1, q.1.ι p.2)).step (E.totalWindowRadius - j)) := by
  have hp : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    aesop
  have hz := E'.convolution_fiber_has_integral_cutoff hq
  rw [← show E.totalWindowRadius = E'.totalWindowRadius by simp [DivisorFiltrationData.totalWindowRadius, hE.2.2]] at hz
  have hx := (h.res q).reduce_integral (E.toDivisorFiltrationData.convolution_fiber_has_integral_cutoff hp)
  have hw := hx.has_bounded_filtration_support
  have hv := hz.has_bounded_filtration_support
  have hd := (dist_sq_and_norm_sq_sub_le_of_bounded hw hv).1
  rw [← FiltrationMeasureTheory.integral_step_dist_eq_abs_slope_sub,
    integral_window _ _ (fun a ↦ by rw [hx.1 a, hz.1 a])
      (fun a ha ↦ by rw [hw.low a ha, hv.low a ha, valuation_distance_self])
      (fun a ha ↦ by rw [hw.high a ha, hv.high a ha, valuation_distance_self])] at hd
  refine hd.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ valuation_distance_nonneg _ _))
  linarith

namespace NodeEvaluationEstimates

/-- The sum of node degrees and logarithmic height terms used in the modified evaluation estimates. -/
def nodeHeightDegreeBase {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ) : ℝ :=
  ∑ v, h.numberFieldFiltrationDegree (E.z v) + ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) +
    ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp

/-- Scales the sum of node degrees and logarithmic height terms by the constant and one plus the total radius. -/
def nodeStepDegreeBound (c : ℝ) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ) : ℝ :=
  c * ((E.totalWindowRadius : ℝ) + 1) * (∑ v, h.numberFieldFiltrationDegree (E.z v) +
    ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) + ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp)

/-- Combines the sum of node degrees with a multiple of the quadratic radius and logarithmic height term. -/
def nodePullbackDegreeBound (c : ℝ) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) : ℝ :=
  ∑ v, h.numberFieldFiltrationDegree (E.z v) + c * ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1))

theorem sum_node_degrees_nonneg {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) : 0 ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) :=
  sum_nonneg fun v _ ↦ h.number_field_filtration_degree_nonneg (E.fin v)

theorem node_height_radius_log_nonneg {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) : 0 ≤ Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) := by
  apply Real.log_nonneg
  norm_cast
  nlinarith [E.one_le]

theorem node_height_degree_base_nonneg {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ nodeHeightDegreeBase h E Hp := by
  have h0 := sum_node_degrees_nonneg h E
  have h1 := node_height_radius_log_nonneg h E
  unfold nodeHeightDegreeBase
  positivity

theorem node_step_bound_eq_mul_base (c : ℝ) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ) :
    nodeStepDegreeBound h c E Hp = c * ((E.totalWindowRadius : ℝ) + 1) * nodeHeightDegreeBase h E Hp := rfl

theorem node_step_bound_mono_constant {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {Hp} (hHp : 1 ≤ Hp) :
    nodeStepDegreeBound h c E Hp ≤ nodeStepDegreeBound h c' E Hp :=
  mul_le_mul_of_nonneg_right (by gcongr) (node_height_degree_base_nonneg h E hHp)

theorem node_step_bound_one_le {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {Hp} (hHp : 1 ≤ Hp) :
    nodeStepDegreeBound h c E 1 ≤ nodeStepDegreeBound h c E Hp := by
  unfold nodeStepDegreeBound
  gcongr

theorem node_step_bound_add (c c' : ℝ) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ) :
    nodeStepDegreeBound h c E Hp + nodeStepDegreeBound h c' E Hp = nodeStepDegreeBound h (c + c') E Hp := by
  grind [nodeStepDegreeBound]

/-- Bounds the pullback degree majorant multiplied by the number of levels by a height-dependent step majorant. -/
theorem pullback_bound_mul_le_node_step_bound {c : ℝ} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.totalWindowRadius : ℝ) + 1) * nodePullbackDegreeBound h c E ≤ nodeStepDegreeBound h (2 * max 1 c) E Hp := by
  rw [node_step_bound_eq_mul_base]
  have h1 := node_height_radius_log_nonneg h E
  have hb := node_height_degree_base_nonneg h E hHp
  rw [mul_right_comm 2, mul_assoc, mul_comm (_ + 1), mul_comm (2 * (_ + 1))]
  refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
  unfold nodePullbackDegreeBound nodeHeightDegreeBase
  rw [mul_add (max 1 c), mul_add (max 1 c), mul_assoc c]
  refine le_add_of_le_of_nonneg (add_le_add (le_mul_of_one_le_left (sum_node_degrees_nonneg h E) (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)) ?_ <;> positivity

/-- A step of the modified evaluation filtration is the image of the corresponding saturated coefficient subspace under evaluation. -/
theorem modified_eval_step_eq_saturated_image {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : DivisorFiltrationData M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.divisorFiltration.evaluationFiber q).step ((D.totalWindowRadius : ℝ) - j) = (D.divisorGeneratedFamily (j + 1) (j + 1)).map (homogeneousEvaluationMatrix q (j + 1)) := by
  rw [D.generated_fiber_step_eq, PolynomialBundleEstimates.cutoff_index_sub_nat, D.divisor_generated_eval_eq_diagonal _ hq]

end NodeEvaluationEstimates

end ModifiedNodeEvaluation

end ShuktaAnalysis.Field
end
end
section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace AffineEvaluationDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem output_filtration_is_generated {k} (E : h.IntegralNumberFieldNodeFamily k) {p} (hp : E.IsOffDivisor p) : h.IsFinitelyGeneratedFiltration (E.evaluationFiber p) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.totalWindowRadius)).image
      (fun e ↦ (E.divisorConstrainedLevel e).map (PolynomialFiltrations.homogeneousEvaluationMatrix p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [E.divisor_evaluation_filtration_step hp]
    by_cases he : E.signedRelRank a ≤ 2 * E.totalWindowRadius
    · aesop
    · exact Or.inr (E.divisor_level_eval_eq_top hp (by omega))
  · rw [E.divisor_evaluation_filtration_step hp]
    exact SubspaceSystem.IsGeneratedSubspace.map _ (E.divisor_families_are_generated (fun v b ↦ (E.fin v).2 b) 0 (E.signedRelRank a)).2

end AffineEvaluationDegrees
namespace LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- Applies the node's symmetric power matrix to the box of filtration steps at the specified shifted levels. -/
def nodeFrameSubspace (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : ℤ) e : h.W.M.Sub (Fin e) :=
  SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) e) (PolynomialFiltrations.coordinateProduct fun i : Fin e ↦ (E.z v).step ((a : ℝ) - (i : ℝ)))

/-- Intersects the node frame subspaces with the level scaled by each node's integer weight. -/
def commonLevelSubspace (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (n : ℤ) e : h.W.M.Sub (Fin e) :=
  ⨅ v, nodeFrameSubspace E v (n * s v) e

open Polynomial in
/-- Pulls back a coefficient subspace through multiplication by a power of the indeterminate. -/
def monomialTailSubspace (h : NumberFieldLocalShuktaData L) q {r} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  SubspaceSystem.Sub.pullbackTensorValuation (toF (PolynomialFiltrations.polynomialMulMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def localAssociatedGradedSubspace (h : NumberFieldLocalShuktaData L) (i : ℕ) {r} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  SubspaceSystem.Sub.map (toF (PolynomialFiltrations.tensorFunctional (𝓞 L) (r - i) 0)) (monomialTailSubspace h i G)


theorem to_field_tensor_functional_zero e :
    (toF (PolynomialFiltrations.tensorFunctional (𝓞 L) e 0) : Matrix Unit (Fin e) L) = PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0 <;> simp [PolynomialFiltrations.tensorFunctional, PolynomialFiltrations.homogeneousEvaluationMatrix, hj]


theorem is_generated_common_level_subspace (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) n e : h.W.IsGeneratedSubspace (commonLevelSubspace E s n e) := PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v ↦
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ (E.fin v).2 _)

theorem common_level_subspace_neg_radius_top (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (m * s v)) e : commonLevelSubspace E s (-(m : ℤ)) e = ⊤ := by
  simp only [commonLevelSubspace, nodeFrameSubspace]
  refine iInf_eq_top.mpr fun v ↦ ?_
  have : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := fun i ↦
    (hm v).has_bounded_filtration_support.low _ (by simp)
  simp only [this, PolynomialFiltrations.coordinate_product_top]
  apply SubspaceSystem.Sub.matrix_map_top_of_mul_vec_surj
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (PolynomialFiltrations.homogeneous_substitution_det_ne_zero (E.det v) e)

/-- Rebuilds a node family with alternative radii certified to bound the same node filtrations. -/
def nodeFamilyWithRadii (E : h.IntegralNumberFieldNodeFamily k) (R : Fin k → ℕ) (hR : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (R v)) : PolynomialFiltrations.DivisorFiltrationData h.W.M k where
  g := E.g
  det := E.det
  pairwise_distinct_directions := E.pairwise_distinct_directions
  z := E.z
  R := R
  int := hR

theorem zero_evaluation_change_radii_eq (E : h.IntegralNumberFieldNodeFamily k) (R : Fin k → ℕ) hR
    (h₀ : E.IsOffDivisor (0, 1)) : (nodeFamilyWithRadii E R hR).evaluationFiber (0, 1) = E.evaluationFiber (0, 1) := by
  rw [← (nodeFamilyWithRadii E R hR).generated_fiber_eq_of_avoids_nodes h₀, ← E.generated_fiber_eq_of_avoids_nodes h₀]
  have key := PolynomialFiltrations.generated_fiber_shift_of_embedding E.toDivisorFiltrationData (nodeFamilyWithRadii E R hR) (Function.Embedding.refl _) (fun _ ↦ 0)
    (fun v ↦ ⟨1, by aesop⟩) (fun v ↦ by aesop)
    (fun w hw ↦ (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simp_all

theorem zero_evaluation_finitely_generated (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) : h.IsFinitelyGeneratedFiltration (E.evaluationFiber (0, 1)) := AffineEvaluationDegrees.output_filtration_is_generated h E h₀

/-- The support radius at `(0, 1)` is bounded by the common scale times the sum of the node weights. -/
theorem zero_evaluation_support_of_node_scales (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {m}
    (hm : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (m * s v)) : PolynomialFiltrations.IsBoundedIntegralFiltration (E.evaluationFiber (0, 1)) (m * ∑ v, s v) := by
  have key := (nodeFamilyWithRadii E (fun v ↦ m * s v) hm).convolution_fiber_has_integral_cutoff (p := ((0 : L), (1 : L)))
    (by simp)
  rw [(nodeFamilyWithRadii E (fun v ↦ m * s v) hm).generated_fiber_eq_of_avoids_nodes h₀, zero_evaluation_change_radii_eq E _ hm h₀] at key
  simpa [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, nodeFamilyWithRadii, Finset.mul_sum] using key
theorem field_step_degree_eq_zero_outside {y : h.W.M.F} {R : ℕ} (hy : PolynomialFiltrations.IsBoundedIntegralFiltration y R) x
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.normalizedLevelObjective (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · rw [hy.has_bounded_filtration_support.low _ (by exact_mod_cast (by omega : x ≤ -(R : ℤ))), h.field_degree_top_eq_zero]
  · rw [hy.has_bounded_filtration_support.high _ (by exact_mod_cast (by omega : (R : ℤ) < x)), h.field_degree_bot_eq_zero]

/-- The degree of an integral bounded filtration is the negative sum of its step degrees over the support window. -/
theorem integral_filtration_degree_eq_neg_sum {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) {R} (hR : PolynomialFiltrations.IsBoundedIntegralFiltration y R) :
    h.numberFieldFiltrationDegree y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.normalizedLevelObjective (y.step i) :=
  congrArg Neg.neg (hR.intervalIntegral_ite_neg_eq (fun S ↦ h.normalizedLevelObjective S) h.field_degree_bot_eq_zero h.field_degree_top_eq_zero)

theorem unit_subspace_rank_le_one (S : h.W.M.Sub Unit) : RankedSubspaceSystem.subspaceRank S ≤ 1 := by
  exact (RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top).trans (by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]; simp)

end LevelSubspaceEstimates
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.NodeFactorProductHeights
variable {L : Type} [Field L] [NumberField L]

theorem field_house_zero_eq : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

/-- Multiplies the first-row node polynomials with multiplicities given by twice the node radii. -/
def integralNodeFactorProduct {k} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) :=
  ∏ v, PolynomialFiltrations.rowLinearPolynomial (integralNodeMatrices v) 0 ^ (2 * R v)

end ModifiedNodeEvaluation.NodeEvaluationEstimates.NodeFactorProductHeights

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace NodeStepBoxDegree

/-- The node step box is generated and its negative degree is bounded by the sum of the node filtration degrees. -/
theorem node_step_box_generated_and_degree_le {k} (E : h.IntegralNumberFieldNodeFamily k) :
    h.W.IsGeneratedSubspace (IntegralNodeDegreeEstimates.lam E.z E.R) ∧ -h.normalizedLevelObjective (IntegralNodeDegreeEstimates.lam E.z E.R) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) := by
  have hw := fun i : IntegralNodeDegreeEstimates.NodeStepIndices E.R ↦ (E.fin i.1).2 ((E.R i.1 : ℝ) - i.2)
  refine ⟨PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product hw, le_of_eq ?_⟩
  unfold IntegralNodeDegreeEstimates.lam
  rw [h.field_degree_box_eq_sum _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [LevelSubspaceEstimates.integral_filtration_degree_eq_neg_sum (E.fin v) (E.int v), IntegralNodeDegreeEstimates.sum_ioc_eq_reverse_range (E.R v)
    (fun a ↦ h.normalizedLevelObjective ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j ↦ h.normalizedLevelObjective ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end NodeStepBoxDegree

namespace TraceCoordinateBounds

open NumberField in
/-- For a fixed basis, a uniform bound on the houses of matrix entries controls the rational entries after restriction of scalars. -/
theorem exists_restrict_scalars_house_bound : ∃ fieldConstant : ℝ, 1 ≤ fieldConstant ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (N : ℝ),
    (∀ i j, NumberField.house ((t i j : 𝓞 L) : L) ≤ N) → HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF t)) (fieldConstant * N) := by
  obtain ⟨c, hc, hω⟩ := exists_integral_basis_coord_bound h.ω
  obtain ⟨S, hS⟩ := Finite.exists_le fun q ↦ house ((h.ω q : 𝓞 L) : L)
  refine ⟨max 1 (c * S), le_max_left _ _, fun t N hN p q ↦ ?_⟩
  have h0 := (house_nonneg _).trans (hN p.1 q.1)
  rw [restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]
  simp only [Matrix.map_apply, Rat.cast_intCast, restrictScalarsMatrix]
  have h1 : house ((t p.1 q.1 * h.ω q.2 : 𝓞 L) : L) ≤ N * S := by
    push_cast
    exact (house_mul_le _ _).trans (mul_le_mul (hN _ _) (hS q.2) (house_nonneg _) h0)
  nlinarith [hω (t p.1 q.1 * h.ω q.2) p.2, le_max_right 1 (c * S), mul_le_mul_of_nonneg_left h1 hc]

end TraceCoordinateBounds

namespace ModifiedNodeEvaluation.NodeEvaluationEstimates

namespace NodePullbackLogBounds

/-- Bounds the logarithmic matrix entry and dimension contributions by a quadratic radius times the logarithmic node height. -/
theorem node_entry_log_term_le {R H : ℕ} (hH : 1 ≤ H) {a : ℝ} (ha : 0 ≤ a) {e p j m : ℕ} (he : 1 ≤ e) (he' : e ≤ 2 * R)
    (hp : p ≤ 4 * R) (hj : j ≤ 2 * R) (hm : m ≤ 10 * R) :
    p * (a + j * Real.log (2 * H)) + 3 * mulLogTwiceNat m + 3 * m * Real.log (Fintype.card h.D) ≤
      (4 * a + 608 + 30 * Real.log (Fintype.card h.D)) * (((R : ℝ) + 1) ^ 2 * Real.log (2 * H * ((R : ℝ) + 1))) := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hp' : (p : ℝ) ≤ 4 * R := by exact_mod_cast hp
  have hj' : (j : ℝ) ≤ 2 * R := by exact_mod_cast hj
  have hm' : (m : ℝ) ≤ 10 * R := by exact_mod_cast hm
  have hg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hgℓ : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
  have hℓ : 1 ≤ Real.log (2 * H * ((R : ℝ) + 1)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    nlinarith [Real.exp_one_lt_d9]
  have hq : mulLogTwiceNat m ≤ m * (2 * m) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (Nat.cast_nonneg _)
  have hd : 0 ≤ Real.log (Fintype.card h.D) := by positivity
  have h1 := (by nlinarith : (R : ℝ) ≤ ((R : ℝ) + 1) ^ 2).trans (le_mul_of_one_le_right (by positivity) hℓ)
  nlinarith [mul_le_mul hp' (mul_le_mul hj' hgℓ hg (by linarith)) (by positivity) (by linarith), mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h1 hd, mul_le_mul hm' hm' (Nat.cast_nonneg m) (by linarith)]

end NodePullbackLogBounds

/-- A uniform constant bounds the negative degree of each node constraint subspace in the specified range of levels. -/
theorem exists_node_pullback_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.divisorConstrainedLevel e) ≤ nodePullbackDegreeBound h c E := by
  obtain ⟨fieldConstant, data_const_le_T, hnorm⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have ha := Real.log_nonneg data_const_le_T
  refine ⟨4 * Real.log fieldConstant + 608 + 30 * Real.log (Fintype.card h.D), by positivity, fun E e he1 hSecondLevelBound ↦ ?_⟩
  obtain ⟨hw, hConstructionWitness⟩ := NodeStepBoxDegree.node_step_box_generated_and_degree_le h E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hc : Fintype.card (IntegralNodeDegreeEstimates.NodeStepIndices E.R) = 2 * E.totalWindowRadius := IntegralNodeDegreeEstimates.card_node_step_indices E.R
  have key := h.toExt.field_degree_pullback_lower_bound _ hw _ (one_le_mul_of_one_le_of_one_le data_const_le_T (one_le_pow₀ (by linarith)))
    (hnorm _ _ (house_integral_node_matrix_entry_le E.integralNodeMatrices E.bound E.R e))
  rw [← node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e, hc, Fintype.card_fin,
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at key
  have := NodePullbackLogBounds.node_entry_log_term_le h E.one_le ha (p := 2 * E.totalWindowRadius) (j := e - 1) (m := e + 2 * (2 * E.totalWindowRadius)) he1 hSecondLevelBound (by omega) (by omega) (by omega)
  push_cast at key this
  unfold nodePullbackDegreeBound
  linarith

namespace ShiftedNodeSubspaceDegrees

theorem node_subspace_is_generated {k} (E : h.IntegralNumberFieldNodeFamily k) e : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v ↦
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ (E.fin v).2 _)

omit [NumberField L] in
theorem to_field_monomial_mul_matrix (i e e' : ℕ) :
    (toF (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, PolynomialFiltrations.polynomial_mul_matrix_map]
  simp

theorem sum_le_sum_add_of_ordered_entries {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' i : ℕ) :
      -h.normalizedLevelObjective ((E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.normalizedLevelObjective (E.divisorConstrainedLevel e) + (2 * mulLogTwiceNat (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := node_subspace_is_generated h E e
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le _ hG (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos (by
    rw [to_field_monomial_mul_matrix]
    intro p q
    simp only [restrictScalarsMatrix, PolynomialFiltrations.polynomialMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
    split_ifs
    · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
      aesop
    simp)
  rw [to_field_monomial_mul_matrix] at statusFlagWeight
  have hk := h.toExt.field_degree_nonpos_of_generated _
    (SubspaceSystem.IsGeneratedSubspace.inf hG (SubspaceSystem.IsGeneratedSubspace.comap (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e') (SubspaceSystem.IsGeneratedSubspace.bot (Fin e'))))
  have ht : 0 ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.divisorConstrainedLevel e)) / Fintype.card h.D := by
    unfold ArithmeticShukta.matrixDefectLogSum ArithmeticShukta.localMatrixDefectReal; positivity
  simp at statusFlagWeight
  linarith

theorem relTendsto_sup_left {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.IsGeneratedSubspace (T i)) {B} (hB : ∀ i, -h.normalizedLevelObjective (T i) ≤ B) :
    -h.normalizedLevelObjective (⨆ i, T i) ≤ Fintype.card ι * (B + 4 * Fintype.card κ) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ (α := ι)]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [h.toExt.field_degree_bot_eq_zero]
  | insert a s ha ih =>
    have hw := SubspaceSystem.IsGeneratedSubspace.generated_finset_sup s fun j _ ↦ hT j
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    have h1 := h.field_degree_sup_inf_with_local_defect (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.inf (hT a) hw)
    grind

end ShiftedNodeSubspaceDegrees

open ShiftedNodeSubspaceDegrees in
/-- The negative degree of the span of shifted node subspaces is controlled by the original negative degree and a uniform step error. -/
theorem exists_shifted_node_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) ≤ (2 * (E.totalWindowRadius : ℝ) + 1) * -h.normalizedLevelObjective (E.divisorConstrainedLevel e) + nodeStepDegreeBound h c E 1 := by
  have hc : 0 ≤ 624 + 30 * Real.log (Fintype.card h.D) := by positivity
  refine ⟨2 * (624 + 30 * Real.log (Fintype.card h.D)), by positivity, fun E e he1 hSecondLevelBound ↦ ?_⟩
  have key := relTendsto_sup_left h (fun i : Fin (e + 2 * E.totalWindowRadius - e + 1) ↦
      (E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.totalWindowRadius)))
    (fun _ ↦ SubspaceSystem.IsGeneratedSubspace.map _ (node_subspace_is_generated h E e)) (fun i ↦ sum_le_sum_add_of_ordered_entries h E e _ i)
  have hB := NodePullbackLogBounds.node_entry_log_term_le h E.one_le (a := 4) (by norm_num) (p := e + 2 * E.totalWindowRadius) (j := 0)
    (m := e + (e + 2 * E.totalWindowRadius)) he1 hSecondLevelBound (by omega) (by omega) (by omega)
  push_cast [Fintype.card_fin, Nat.add_sub_cancel_left] at key hB
  have hS := sum_node_degrees_nonneg h E
  have hℓ := node_height_radius_log_nonneg h E
  have h2 : (0 : ℝ) ≤ 2 * E.totalWindowRadius + 1 := by positivity
  unfold nodeStepDegreeBound PolynomialFiltrations.DivisorFiltrationData.monomialGeneratedLevel
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  nlinarith [mul_log_twice_nat_nonneg (e + (e + 2 * E.totalWindowRadius)), (by positivity : (0 : ℝ) ≤ (e + (e + 2 * E.totalWindowRadius)) * Real.log (Fintype.card h.D)),
    mul_nonneg hc (mul_nonneg (sq_nonneg ((E.totalWindowRadius : ℝ) + 1)) hℓ), mul_nonneg hc hS]

namespace NodeFactorProductHeights


theorem node_constraint_subspace_generated {k} (E : h.IntegralNumberFieldNodeFamily k) e : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := ShiftedNodeSubspaceDegrees.node_subspace_is_generated h E e


theorem node_factor_matrix_eq_integral_cast {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' : ℕ) :
    PolynomialFiltrations.polynomialMulMatrix E.divisorVanishingPolynomial e e' = toF (PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e e') := by
  rw [toF, PolynomialFiltrations.polynomial_mul_matrix_map]
  simp [integralNodeFactorProduct, Polynomial.map_prod, E.cast, PolynomialFiltrations.rowLinearPolynomial, PolynomialFiltrations.DivisorFiltrationData.divisorVanishingPolynomial]

/-- Bounds the house of every multiplication matrix entry of the integral node factor product by an exponential in the total radius. -/
theorem house_node_factor_mul_entry_le {k} (E : h.IntegralNumberFieldNodeFamily k) e e' r j :
    NumberField.house ((PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e e' r j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  have hσ v a b : ‖(τ.comp (algebraMap (𝓞 L) L)) (E.integralNodeMatrices v a b)‖ ≤ E.H := (NumberField.norm_embedding_le_house _ τ).trans (E.bound v a b)
  have key (s : Finset (Fin k)) n : ‖((∏ v ∈ s, PolynomialFiltrations.rowLinearPolynomial (E.integralNodeMatrices v) 0 ^ (2 * E.R v)).map (τ.comp (algebraMap (𝓞 L) L))).coeff n‖ ≤
      (2 * (E.H : ℝ)) ^ (∑ v ∈ s, 2 * E.R v) := by
    induction s using Finset.induction_on generalizing n with
    | empty => by_cases hn : n = 0 <;> simp [Polynomial.coeff_one, hn]
    | insert w s hw ih =>
      rw [Finset.prod_insert hw, Finset.sum_insert hw, pow_add, mul_comm (_ ^ _) (Finset.prod s _), mul_comm ((2 * (E.H : ℝ)) ^ _)]
      simpa [PolynomialFiltrations.rowLinearPolynomial] using norm_coeff_mul_linear_pow_le ih (hσ w 0 0) (hσ w 0 1) (2 * E.R w) n
  have := key Finset.univ (r - j)
  rw [← Finset.mul_sum, Polynomial.coeff_map] at this
  simp only [PolynomialFiltrations.polynomialMulMatrix, Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact this
  · simp

end NodeFactorProductHeights


open NodeFactorProductHeights in
/-- The negative degree of a saturated node subspace is bounded by that of its shifted span plus a uniform step error. -/
theorem exists_saturated_node_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.divisorGeneratedFamily e e) ≤ -h.normalizedLevelObjective (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) + nodeStepDegreeBound h c E 1 := by
  obtain ⟨fieldConstant, data_const_le_T, hreg⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have ha := Real.log_nonneg data_const_le_T
  have hc : 0 ≤ 4 * Real.log fieldConstant + 608 + 30 * Real.log (Fintype.card h.D) := by positivity
  refine ⟨_, hc, fun E e he1 hSecondLevelBound ↦ ?_⟩
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have key := h.toExt.field_degree_pullback_lower_bound (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius))
    (PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iSup fun _ ↦ SubspaceSystem.IsGeneratedSubspace.map _ (node_constraint_subspace_generated h E e)) _
    (one_le_mul_of_one_le_of_one_le data_const_le_T (one_le_pow₀ (by linarith))) (hreg _ _ (house_node_factor_mul_entry_le h E e _))
  rw [← node_factor_matrix_eq_integral_cast h E, Real.log_mul (by positivity) (by positivity), Real.log_pow] at key
  have := NodePullbackLogBounds.node_entry_log_term_le h E.one_le ha (p := e + 2 * E.totalWindowRadius) (j := 2 * E.totalWindowRadius)
    (m := e + 2 * (e + 2 * E.totalWindowRadius)) he1 hSecondLevelBound (by omega) le_rfl (by omega)
  push_cast [Fintype.card_fin] at key this
  have hS := sum_node_degrees_nonneg h E
  have hℓ := node_height_radius_log_nonneg h E
  simp only [nodeStepDegreeBound, Nat.cast_one, Real.log_one, mul_zero, add_zero, PolynomialFiltrations.DivisorFiltrationData.divisorGeneratedFamily,
    min_eq_left (by omega : e ≤ 2 * E.totalWindowRadius + 1)]
  nlinarith [mul_nonneg hc hS, mul_nonneg hc (mul_nonneg (sq_nonneg ((E.totalWindowRadius : ℝ) + 1)) hℓ), (Nat.cast_nonneg E.totalWindowRadius : (0 : ℝ) ≤ _)]

end ModifiedNodeEvaluation.NodeEvaluationEstimates
end ShuktaAnalysis.Field
end
end
end
end
