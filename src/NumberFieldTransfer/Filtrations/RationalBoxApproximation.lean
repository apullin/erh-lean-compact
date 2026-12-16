module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Shukta.AnalyticPrerequisites
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Sampling.TranslatedBoxes
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Theta.ProfileInterlacing
import Filtration.Partition.GaussianPairLaws
public import Amplification.Windows.InterpolationScales
import Filtration.Valued.StepComparisons

/-! Constructs rational approximations to box sums and partition projections with controlled degree, reduction error, and exceptional prime weight. -/

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas ShuktaAnalysis.Field

namespace CoordinateSliceCounting

/-- A filtered coordinate-vector count equals the common slice cardinality times the number of assignments to the other coordinates. -/
private theorem card_filter_eq_mul_of_const_slice {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) [∀ t y, Decidable (F t y)] (K : ℕ)
    (hK : ∀ y, (Finset.univ.filter fun t => F t y).card = K) :
    (Finset.univ.filter fun x : D → ZMod q => F (x j) (fun i => x i)).card =
      K * Fintype.card ({i // i ≠ j} → ZMod q) := by
  have he : (∑ x : D → ZMod q, if F (x j) (fun i => x i) then 1 else 0) =
      ∑ p : ZMod q × ({i // i ≠ j} → ZMod q), if F p.1 p.2 then 1 else 0 :=
    Fintype.sum_equiv (Equiv.piSplitAt j fun _ => ZMod q) _ _ (fun x => rfl)
  rw [Finset.card_filter, he, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.card_filter, hK, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private theorem card_modular_vectors_eq_mul_compl {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D) :
    Fintype.card (D → ZMod q) = q * Fintype.card ({i // i ≠ j} → ZMod q) := by
  rw [Fintype.card_congr (Equiv.piSplitAt j fun _ => ZMod q), Fintype.card_prod, ZMod.card]

/-- An event on modular coordinate vectors has the same probability as its slices when all slices have the same probability. -/
private theorem uniform_prob_eq_of_const_slice_prob {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) (K : ℕ)
    (hK : ∀ y, SharedLabelAssignment.uniformEventProb (fun t => F t y) = (K : ℝ) / q) :
    SharedLabelAssignment.uniformEventProb (fun x : D → ZMod q => F (x j) (fun i => x i)) = (K : ℝ) / q := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hK' : ∀ y, (Finset.univ.filter fun t => F t y).card = K := by
    intro y
    have h := hK y
    simp only [SharedLabelAssignment.uniformEventProb, ZMod.card] at h
    rw [div_left_inj' hq] at h
    exact_mod_cast h
  have h1 := card_filter_eq_mul_of_const_slice j F K hK'
  have hC : (0 : ℝ) < Fintype.card ({i // i ≠ j} → ZMod q) := by exact_mod_cast Fintype.card_pos
  simp only [SharedLabelAssignment.uniformEventProb]
  rw [card_modular_vectors_eq_mul_compl j]
  rw [h1]
  push_cast
  field_simp

private theorem exists_basis_residue_is_unit {O : Type} [CommRing O] [Nontrivial O] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ O) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (ρ : O →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (ρ (b j)) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · let π : ZMod (p ^ n) →+* ZMod p := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
    have hex : ∃ j, π (ρ (b j)) ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : π (ρ 1) = 0 := by
        rw [← b.sum_repr 1, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_zsmul, map_zsmul, h j, smul_zero]
      rw [map_one, map_one] at h1
      exact one_ne_zero h1
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hx : (((ρ (b j)).val : ℕ) : ZMod (p ^ n)) = ρ (b j) := ZMod.natCast_zmod_val _
    have hnd : ¬ p ∣ (ρ (b j)).val := by
      intro hd
      apply hj
      rw [← hx, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [← hx, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm

end CoordinateSliceCounting

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsApproximateUniformReduction.mono {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformReduction P n τ E V) (hτ : τ ≤ τ') :
    w.IsApproximateUniformReduction P n τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem IsApproximateUniformReduction.unitIntervalMeasure {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformReduction P n τ E V) : IsLocallyUniform E :=
  h.1

/-- Two uniform approximations to the same residue target differ with probability at most the sum of their mismatch bounds. -/
theorem IsApproximateUniformReduction.event_prob_ne_le_of_approx_reductions {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformReduction P n τ E V) (h' : w.IsApproximateUniformReduction P n τ' E' V) :
    uniformEventProb (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.readIndexedCoordinate P n (V o)} ∪ {o | E' o ≠ w.readIndexedCoordinate P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc uniformEventProb (fun o => E o ≠ E' o) = digitProductMeasure.real {o | E o ≠ E' o} := rfl
    _ ≤ digitProductMeasure.real ({o | E o ≠ w.readIndexedCoordinate P n (V o)} ∪ {o | E' o ≠ w.readIndexedCoordinate P n (V o)}) := measureReal_mono hsub
    _ ≤ digitProductMeasure.real {o | E o ≠ w.readIndexedCoordinate P n (V o)} + digitProductMeasure.real {o | E' o ≠ w.readIndexedCoordinate P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

/-- A modular lift admits an approximately matching uniform residue variable with a quantitative error bound. -/
theorem exists_approx_uniform_reduction (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) :
    ∃ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateUniformReduction P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun o => liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)) := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  set m := (P : ℕ) ^ n with hScaleDef
  set b := w.binaryFormBasisPolynomial β
  set ρ := w.primePowerResidueHom P hP n
  have hrd : ∀ a, w.readIndexedCoordinate P n a = ρ a := fun a => by rw [ShuktaAnalyticData.readIndexedCoordinate, dif_pos hP]; rfl
  obtain ⟨j, hu⟩ := CoordinateSliceCounting.exists_basis_residue_is_unit b (P : ℕ) n ρ
  set u := ρ (b j)
  let g : ({i // i ≠ j} → ZMod q) → ZMod m := fun y => ∑ i, ((y i).val : ZMod m) * ρ (b i)
  have hResidueSplitAtUnitCoordinate : ∀ x : modularBasisCoordinates w.D q, ρ (ShuktaAnalysis.Field.liftModularBasisVector b x) = ((x j).val : ZMod m) * u + g (fun i => x i) := by
    intro x
    simp only [ShuktaAnalysis.Field.liftModularBasisVector, map_sum, g]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun c => ρ (((x c).val : ℤ) • b c)) j]
    simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast, u]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, integerNodeProjectiveConv, hImageLeIntermediate⟩ := exists_uniform_indep_of_local (ZMod m) hX.1
  have hXZ : Indep X Z := hImageLeIntermediate.symm
  set k := q / m with hk
  have hIndexEq : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : DigitSampleSpace → ZMod m := fun o => if B (X o j) then Z o else ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o))
  have hIncompleteBlockCard : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have hConfigurationEstimate : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 hIndexEq
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have hReductionMismatchProbability : uniformEventProb (fun o => B (X o j)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [event_prob_of_locally_uniform hX (fun x => B (x j))]
    refine CoordinateSliceCounting.uniform_prob_eq_of_const_slice_prob j (fun t _ => B t) (q - k * m) (fun _ => ?_)
    rw [SharedLabelAssignment.uniformEventProb, ZMod.card]
    congr 2
    convert hIncompleteBlockCard
  have hGoodOutputFiberProbability : ∀ c : ZMod m, uniformEventProb (fun o => ¬ B (X o j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o)) = c) = (k : ℝ) / q := by
    intro c
    have hFunctionEquality : (fun o => ¬ B (X o j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o)) = c) =
        fun o => (fun x : modularBasisCoordinates w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c) (X o) := by
      funext o
      simp only [hResidueSplitAtUnitCoordinate]
    rw [hFunctionEquality]
    refine (event_prob_of_locally_uniform hX
      (fun x : modularBasisCoordinates w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c)).trans ?_
    refine CoordinateSliceCounting.uniform_prob_eq_of_const_slice_prob j (fun t y => ¬ B t ∧ (t.val : ZMod m) * u + g y = c) k (fun y => ?_)
    have hiff : ∀ t : ZMod q, (¬ B t ∧ (t.val : ZMod m) * u + g y = c) ↔
        (¬ B t ∧ (t.val : ZMod m) = (c - g y) * ↑hu.unit⁻¹) := by
      intro t
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        rw [← h, add_sub_cancel_right, mul_assoc, IsUnit.mul_val_inv, mul_one]
      · intro h
        rw [h, mul_assoc, IsUnit.val_inv_mul, mul_one, sub_add_cancel]
    have hc := hConfigurationEstimate ((c - g y) * ↑hu.unit⁻¹)
    rw [SharedLabelAssignment.uniformEventProb, ZMod.card]
    congr 2
    rw [← hc]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff t
  have hloc : Loc E := (hX.1.commonRefinement integerNodeProjectiveConv.1).local_of_determined_by fun o o' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {o | E o = c} =
        {o | B (X o j) ∧ Z o = c} ∪ {o | ¬ B (X o j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o)) = c} := by
      ext o
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X o j) <;> simp [hb]
    have hdisj : Disjoint {o | B (X o j) ∧ Z o = c} {o | ¬ B (X o j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o)) = c} := by
      rw [Set.disjoint_left]
      intro o h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {o | ¬ B (X o j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o)) = c} :=
      measurable_set_of_local_event (hX.1.local_of_determined_by (determined_by_of_comp X fun x => ¬ B (x j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b x) = c))
    have hind := event_prob_mul_of_indep hXZ (fun x => B (x j)) (fun z => z = c)
    have hZc := integerNodeProjectiveConv.2 c
    calc uniformEventProb (fun o => E o = c) = digitProductMeasure.real {o | E o = c} := rfl
      _ = digitProductMeasure.real {o | B (X o j) ∧ Z o = c} + digitProductMeasure.real {o | ¬ B (X o j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o)) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = uniformEventProb (fun o => B (X o j)) * uniformEventProb (fun o => Z o = c) +
          uniformEventProb (fun o => ¬ B (X o j) ∧ ρ (ShuktaAnalysis.Field.liftModularBasisVector b (X o)) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [hReductionMismatchProbability, hZc, hGoodOutputFiberProbability c, ZMod.card, Nat.cast_sub hIndexEq, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {o | E o ≠ w.readIndexedCoordinate P n (ShuktaAnalysis.Field.liftModularBasisVector b (X o))} ⊆ {o | B (X o j)} := by
      intro o ho
      by_contra hb
      apply ho
      have hb' : ¬ B (X o j) := hb
      simp only [E, if_neg hb', hrd]
    calc uniformEventProb (fun o => E o ≠ w.readIndexedCoordinate P n (ShuktaAnalysis.Field.liftModularBasisVector b (X o))) = digitProductMeasure.real {o | E o ≠ w.readIndexedCoordinate P n (ShuktaAnalysis.Field.liftModularBasisVector b (X o))} := rfl
      _ ≤ digitProductMeasure.real {o | B (X o j)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := hReductionMismatchProbability
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModularKernelCoordinates
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

/-- Uses a section of a surjective additive homomorphism to identify its domain with the product of the codomain and kernel. -/
def surjectiveKernelEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem apply_surjective_kernel_equiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (surjectiveKernelEquiv f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Maps modular basis coordinates additively to a prime-power residue via the reduced basis elements. -/
def modularBasisReduction (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n c₁ : ℕ) :
    modularBasisCoordinates w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.primePowerResidueHom P hP (n + 1) (w.binaryFormBasisPolynomial β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

/-- The modular basis reduction agrees with arithmetic reduction after lifting the modular coordinate vector. -/
theorem modular_basis_reduction_eq_lift (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n c₁ : ℕ) [NeZero c₁]
    (x : modularBasisCoordinates w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    modularBasisReduction w β hP n c₁ x = w.readIndexedCoordinate P (n + 1) (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.prime_power_residue_eq_tower_hom hP]
  simp only [modularBasisReduction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, liftModularBasisVector, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem surjective_modular_basis_reduction (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (modularBasisReduction w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := reduceBasisCoords (w.binaryFormBasisPolynomial β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : reduceBasisCoords (w.binaryFormBasisPolynomial β) (c₁ * (P : ℕ) ^ (n + 1)) (t - liftModularBasisVector (w.binaryFormBasisPolynomial β) x) = 0 := by
    have := map_sub (reduceBasisCoordsHom (w.binaryFormBasisPolynomial β) (c₁ * (P : ℕ) ^ (n + 1))) t (liftModularBasisVector (w.binaryFormBasisPolynomial β) x)
    rw [reduce_basis_coords_hom_apply, reduce_basis_coords_hom_apply, reduce_basis_coords_hom_apply, reduce_basis_coords_lift] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((reduce_basis_coords_eq_zero_iff _ _ _).1 h0)
  have hQ : w.readIndexedCoordinate P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.prime_power_residue_natCast hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.readIndexedCoordinate P (n + 1) t = a := by
    rw [w.prime_power_residue_natCast hP, ZMod.natCast_zmod_val]
  have hd : w.readIndexedCoordinate P (n + 1) (t - liftModularBasisVector (w.binaryFormBasisPolynomial β) x) = 0 := by
    rw [← hs, w.prime_power_residue_mul hP, hQ, mul_zero]
  rw [modular_basis_reduction_eq_lift, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem exists_matrix_splitting_of_exactness (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (triple_shift_estimate : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ modularBasisCoordinates w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.readIndexedCoordinate P (n + 1) (liftModularBasisVector (w.binaryFormBasisPolynomial β) (triple_shift_estimate (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(modularBasisReduction w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    surjectiveKernelEquiv _ (surjective_modular_basis_reduction w β hP n c₁), fun a r => ?_⟩
  rw [← modular_basis_reduction_eq_lift w β hP n c₁]
  exact apply_surjective_kernel_equiv _ _ a r

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModularKernelCoordinates
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field

theorem UniformDegreeEstimates.binary_form_basis_height_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {fieldConstant : ℝ} {m0 : ℕ}
    (hL : UniformDegreeEstimates h fieldConstant m0) (τ : L ≃ₐ[ℚ] L) : HasIntegralBasisBounds (h.binaryFormBasisPolynomial τ) fieldConstant := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.generated_integral_le_generic_pairing
      cover := hL.cover τ
      basis_coeff_le_house_bound := fun a j => (hL.house τ a).1 j
      pi_house_le_bound := fun a => (hL.house τ a).2 }

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.WindowShiftHeights
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}

theorem window_shift_scale_pos [NeZero Y] : 0 < w.idealNormRoot Y := by
  unfold ShuktaAnalyticData.idealNormRoot
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

/-- The inverse of the nonzero window shift has house bounded by the field constant divided by the window scale. -/
theorem house_inv_window_shift_le (T : w.TripleDivisorWitness ω Y ζ) [NeZero Y] (hc : 0 < w.fieldConstant) :
    house ((T.H : L)⁻¹) ≤ w.fieldConstant / w.idealNormRoot Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.idealNormRoot Y := window_shift_scale_pos
  have hH : ∀ φ : L →+* ℂ, w.idealNormRoot Y / w.fieldConstant ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [ShuktaAnalysis.house_le_iff_all_embedding_norms (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem house_paired_input_diff_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : DigitSampleSpace) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.fieldConstant ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound β
  have hj : ∀ j, (|(w.binaryFormBasisPolynomial β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.binaryFormBasisPolynomial β).repr (T.U' β N' o) j = ((T.secondTripleCoordinates β N' o j).val : ℤ) := basis_repr_lift_modular_vector _ _ _
    have e2 : (w.binaryFormBasisPolynomial β).repr (T.U β N' o) j = ((T.firstTripleCoordinates β N' o j).val : ℤ) := basis_repr_lift_modular_vector _ _ _
    have h1 : ((T.secondTripleCoordinates β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.secondTripleCoordinates β N' o j)
    have h2 : ((T.firstTripleCoordinates β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.firstTripleCoordinates β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.secondTripleCoordinates β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.firstTripleCoordinates β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.pi_house_le_bound _).trans ?_
  calc w.fieldConstant * ∑ j, (|(w.binaryFormBasisPolynomial β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.fieldConstant * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.fieldConstant * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.fieldConstant * (w.fieldConstant * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.fieldConstant ^ 2 * ((Y : ℝ) * N') := by ring

theorem house_integral_shift_quotient_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : DigitSampleSpace) :
    house ((T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) ≤ w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y := by
  classical
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound β
  have hc : 0 < w.fieldConstant := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.idealNormRoot Y := window_shift_scale_pos
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨hInverseWindowShiftHouseLe, hOriginOrSign⟩ := house_inv_window_shift_le T hc
  unfold ShuktaAnalyticData.TripleDivisorWitness.tripleDifferenceQuotient
  split_ifs with hUnitDiagVal
  · have hspec := hUnitDiagVal.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((hUnitDiagVal.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((hUnitDiagVal.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ hOriginOrSign ((hUnitDiagVal.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have hTorsionOrPointwiseSum : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.fieldConstant * (w.fieldConstant ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.divisor_multiplier_le_field_constant (house_paired_input_diff_le T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.fieldConstant / w.idealNormRoot Y) * (w.fieldConstant * (w.fieldConstant ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul hInverseWindowShiftHouseLe hTorsionOrPointwiseSum (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

/-- The basis coefficients of both shift products satisfy a bound with the inverse scale to the two hundredth power. -/
theorem basis_repr_shift_products_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S) (o : DigitSampleSpace) (j : w.D) :
    (|(w.binaryFormBasisPolynomial β).repr (u * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ 4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.binaryFormBasisPolynomial β).repr ((u + T.u P) * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ 4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound β
  have hc1 : 1 ≤ w.fieldConstant := hb.one_le
  have hc : 0 < w.fieldConstant := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.idealNormRoot Y := window_shift_scale_pos
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hParameterLowerBound : (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.idealNormRoot Y * S⁻¹ ^ 200 := by
    unfold ShuktaAnalyticData.fieldSamplingBoxWidth
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have hDifferenceQuotientIdentity := house_integral_shift_quotient_le T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.idealNormRoot Y →
      (|(w.binaryFormBasisPolynomial β).repr (x * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ w.fieldConstant ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.basis_coeff_le_house_bound _ j).trans ?_
    have hm : ((x * T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) = (x : L) * ((T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) ≤ (K * w.idealNormRoot Y) * (w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx hDifferenceQuotientIdentity (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.idealNormRoot Y) * (w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y) = w.fieldConstant ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.fieldConstant * house ((x * T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) ≤ w.fieldConstant * (w.fieldConstant ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.fieldConstant ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) * w.idealNormRoot Y := by
    calc house (u : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S := hu
      _ ≤ 3 * w.fieldConstant ^ 2 * (w.idealNormRoot Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) * w.idealNormRoot Y := by ring
  have hFieldConstantPowFiveLeSeven : w.fieldConstant ^ 5 ≤ w.fieldConstant ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have hErrorScaleNonneg : 0 ≤ w.fieldConstant ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.fieldConstant ^ 5 * (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) = 3 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.fieldConstant ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.idealNormRoot Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have hUniformUpperOrConvexity : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.idealNormRoot Y :=
        (T.local_perturbation_house_le P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) * w.idealNormRoot Y + S⁻¹ ^ 300 * w.idealNormRoot Y := add_le_add hu' hUniformUpperOrConvexity
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have hCombinedDecayBound : w.fieldConstant ^ 5 * S⁻¹ ^ 300 ≤ w.fieldConstant ^ 7 * S⁻¹ ^ 200 := mul_le_mul hFieldConstantPowFiveLeSeven hs' (by positivity) (by positivity)
    have : w.fieldConstant ^ 5 * (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 + w.fieldConstant ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.WindowShiftHeights
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

def intervalMixingProfile (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ → 2 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → Real.log G ≤ fixedEntryIndex →
    Real.log Y ≤ fixedEntryIndex → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.ShiftData ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.HasValuationTableEntry ω S n (fun (_ : Nat.Primes) (_ : Unit) => ShuktaAnalysis.geometricIteration (ShuktaAnalysis.triangularSlopeExpression k lam) (1 / (2 * B)) N) β
      (fun _ => q) (N * lam * z * fixedEntryIndex ^ c) (10 * N / S)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationReduction
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_const_of_bounded_slope_range {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange x R) : x ≤ ValuedFiltration.const R := by
  intro a
  rw [ValuedFiltration.step_const_cut]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem const_neg_le_of_bounded_slope_range {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange x R) : ValuedFiltration.const (-R) ≤ x := by
  intro a
  rw [ValuedFiltration.step_const_cut]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

/-- The enlarged discretization radius obeys bounds by the original radii and scale, and its grid logarithm is at most three log scales. -/
theorem enlarged_radius_and_grid_log_bounds {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (hZeroCondition : 0 ≤ R) (hSecondRadiusNonneg : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have hMaxRadiusLeScale : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans hZeroCondition (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num

theorem generic_unit_total_valuation_eq_one (w : ShuktaAnalyticData L) : Shukta.totalValuation (w.W.M.Sub Unit) = 1 := RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass

theorem residue_unit_total_valuation_eq_one (w : ShuktaAnalyticData L) (q : LiftedFiltration L) : Shukta.totalValuation ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  RankedSubspaceSystem.total_valuation_eq_total_mass.trans (w.A.res q.1.P).mass

theorem reduced_output_dist_sq_le_rank_gain (w : ShuktaAnalyticData L) (q : LiftedFiltration L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.reduceFiltration q y) (w.reduceFiltration q z) ^ 2 +
      2 * (conePairing (w.reduceFiltration q y).centerBySlopeMoment (w.reduceFiltration q z).centerBySlopeMoment - conePairing y.centerBySlopeMoment z.centerBySlopeMoment) := by
  obtain ⟨m1, n1⟩ := NumberFieldLocalShuktaData.reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) q y
  obtain ⟨hAuxiliaryIdentity, hIntermediateEstimate⟩ := NumberFieldLocalShuktaData.reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) q z
  rw [ValuedFiltration.centered_innerProd_eq_sub_means (residue_unit_total_valuation_eq_one w q), ValuedFiltration.centered_innerProd_eq_sub_means (generic_unit_total_valuation_eq_one w), m1, hAuxiliaryIdentity]
  unfold conePairing
  rw [n1, hIntermediateEstimate]
  ring

theorem grid_box_defect_bounds_dist_sq (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {y z : w.W.M.F} (hy : w.IsFinitelyGeneratedFiltration y) (hz : w.IsFinitelyGeneratedFiltration z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.gridBoxReductionDefect p y z R ∧
      dist (w.reduceFiltration p (y ⊞₂ z)) (w.reduceFiltration p y ⊞₂ w.reduceFiltration p z) ^ 2 ≤ 8 * R * w.gridBoxReductionDefect p y z R ∧
        dist y z ^ 2 ≤ dist (w.reduceFiltration p y) (w.reduceFiltration p z) ^ 2 + 8 * R * w.gridBoxReductionDefect p y z R := by
  have e := NumberFieldLocalShuktaData.grid_box_defect_pairing_formula (h := w.toNumberFieldLocalShuktaData) (p := p) hy hz hR
  have i := NumberFieldLocalShuktaData.centered_pairing_le_residue_pairing (h := w.toNumberFieldLocalShuktaData) p y z
  have d := reduced_output_dist_sq_le_rank_gain w p y z
  have s := sq_nonneg (dist (w.reduceFiltration p (y ⊞₂ z)) (w.reduceFiltration p y ⊞₂ w.reduceFiltration p z))
  have hPositiveMargin : 0 ≤ 8 * R * w.gridBoxReductionDefect p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 hPositiveMargin, by linarith, by linarith⟩

def baseLocalPointFamily (w : ShuktaAnalyticData L) : w.PrimeLocalPointFamily := ⟨∅, fun _ => ShiftedLatticeFiltration.o, fun q => (w.toPlaceEmbedding q).defect_base_pow_eq_zero⟩

theorem base_point_adjusted_degree_eq (w : ShuktaAnalyticData L) (x : w.W.M.F) : w.localPointAdjustedFiltrationDegree (baseLocalPointFamily w) x = w.numberFieldFiltrationDegree x := by
  simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, baseLocalPointFamily]

theorem finitely_generated_of_shift (w : ShuktaAnalyticData L) {y : w.W.M.F} (hy : w.IsFinitelyGeneratedFiltration y) (c : ℝ) : w.IsFinitelyGeneratedFiltration (y.translateLevels c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [ValuedFiltration.step_translate_levels]⟩
  · simp only [ValuedFiltration.step_translate_levels]
    exact hy.2 (a - c)

theorem reduced_subspace_hom_eq_reduce (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (y : w.W.M.F) :
    w.reducedSubspaceHom P y = w.reduceFiltration (w.selectedPair P hP) y := by
  unfold ShuktaAnalyticData.reducedSubspaceHom ShuktaAnalyticData.selectedPair
  rw [dif_pos hP]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationReduction
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RationalBoxApproximation

theorem rational_filtration_comparison (w : ShuktaAnalyticData L) (y : w.W.M.F) (c : ℝ) : w.numberFieldFiltrationDegree (y.translateLevels c) = w.numberFieldFiltrationDegree y := by
  simp only [Ext.numberFieldFiltrationDegree, ValuedFiltration.step_translate_levels]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.normalizedLevelObjective (y.step a)) c]

/-- A rational filtration admits a bounded grid approximation lying below it and above its downward shift, with degree and mean control. -/
theorem exists_grid_approx_below_rational (w : ShuktaAnalyticData L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.IsFinitelyGeneratedFiltration y' ∧ IsBoundedGridFiltration y' δ (R + 2 * δ) ∧ w.numberFieldFiltrationDegree y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.slopeMoment| ≤ 2 * δ ∧
      y.translateLevels (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : totalValuation (w.W.M.Sub Unit) = 1 := generic_unit_total_valuation_eq_one w
  obtain ⟨θ, hθ, hD⟩ := Ext.filtration_comparison_bound (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) y ≤ 2 * δ := by
    have h1 := ValuedFiltration.dist_translate_self_of_total_val_one hm (y.discretizeLevels δ θ hδ) (-θ)
    have h2 := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) (y.discretizeLevels δ θ hδ) y
    rw [dist_comm (y.discretizeLevels δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.discretizeLevels δ θ hδ).translateLevels (-θ), finitely_generated_of_shift w (Ext.finitely_generated_discretize (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [ValuedFiltration.step_translate_levels, ValuedFiltration.step_discretize_levels, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [ValuedFiltration.step_translate_levels, ValuedFiltration.step_discretize_levels, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [ValuedFiltration.step_translate_levels, ValuedFiltration.step_discretize_levels, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [rational_filtration_comparison]; exact hD.trans hy.ht
  · exact ((DigitFiltrations.centered_dist_le_dist hm _ hy.mean).2).trans hdist
  · intro a
    simp only [ValuedFiltration.step_translate_levels, ValuedFiltration.step_discretize_levels, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [ValuedFiltration.step_translate_levels, ValuedFiltration.step_discretize_levels, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

/-- The normalized degree budget bounds exceptional prime weight by the tolerance when the prime-weight scale is sufficiently large. -/
theorem exception_weight_ratio_le_tolerance {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hRhoNonneg : 0 < ρ)
    (hChosenRadiusSmall : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (hSecondDegreeBoundNonneg : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (hZeroTermFiniteOrScalePos : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hPenaltyNonneg : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hLogarithmicScaleBound : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hExtraWeightGapBound : c * ρ ≤ S * (2 * S) := mul_le_mul hc hChosenRadiusSmall hRhoNonneg.le hS0.le
  have hGridLogProductBound : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul hExtraWeightGapBound (hL.trans (by linarith)) hZeroTermFiniteOrScalePos (by positivity)
  have hExtendedConstraint : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hBasisOrProductIdentity : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have hScalarNeZero : 0 ≤ B + B' + c * ρ * L := by positivity
  have hDivisorStep : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN hScalarNeZero hS0.le
  have hScaledDegreeBudgetNonneg : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg hDenominatorCondition hScalarNeZero
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) hDivisorStep hScaledDegreeBudgetNonneg (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have hPairingSelfFormula : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have hBoxComparisonBound : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have hPairingOrOrderBound : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end RationalBoxApproximation

open RationalBoxApproximation in
set_option maxHeartbeats 400000 in
/-- Two rational filtrations admit a rational box approximation with slope control and simultaneous reduction estimates outside a small exceptional set. -/
theorem exists_rational_box_with_slope_shift (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.fieldConstant * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      IsWithinSlopeShift (R' + δ) v y ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P => dist (w.reducedSubspaceHom P v) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) ≤ δ ∧
        dist y z ≤ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : totalValuation (w.W.M.Sub Unit) = 1 := generic_unit_total_valuation_eq_one w
  have hZeroCondition : 0 ≤ R := hy.range.radius_nonneg_of_mass_one hm
  have hSecondRadiusNonneg : 0 ≤ R' := hz.range.radius_nonneg_of_mass_one hm
  have hB0 : 0 ≤ B := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hy.fin).trans hy.ht
  have hSecondDegreeBoundNonneg : 0 ≤ B' := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.fieldConstant := le_trans (by norm_num) w.uniform_field_degree_estimates.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.fieldConstant := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  obtain ⟨hEnlargedRadiusBound, hChosenRadiusSmall, log_node_abs_le_sq⟩ := enlarged_radius_and_grid_log_bounds hS hδ hδ₁ hZeroCondition hSecondRadiusNonneg hR hR'
  have hDenominatorCondition : 0 < δ / 40 := by positivity
  obtain ⟨y', hLeftFiltrationGenerated, my, hFirstGridDistanceLe, second_degree_le, hSecondCoordinateFormula, ly, uy⟩ := exists_grid_approx_below_rational w hy hDenominatorCondition
  obtain ⟨z', hRightFiltrationGenerated, hGridBound, hGridDegreeLe, hTestDistTendstoZero, hForwardImageEq, hSecondApproxShiftLower, hSecondApproxLeOriginal⟩ := exists_grid_approx_below_rational w hz hDenominatorCondition
  have hTruncationLength := le_max_left R R'
  have hSecondRadiusLeMax := le_max_right R R'
  generalize chosenRhoDef : max R R' + 2 * (δ / 40) = ρ at hEnlargedRadiusBound hChosenRadiusSmall log_node_abs_le_sq
  have hFirstApproxOnCommonGrid : IsBoundedGridFiltration y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have hSecondApproxOnCommonGrid : IsBoundedGridFiltration z' (δ / 40) ρ := ⟨hGridBound.1, top_le_iff.1 (hGridBound.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => hGridBound.2.2 a (by linarith)⟩
  have hyr : HasBoundedSlopeRange y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : HasBoundedSlopeRange z' (R' + 2 * (δ / 40)) := ⟨hGridBound.2.1, hGridBound.2.2⟩
  have hGridMeshLeRadius : δ / 40 ≤ ρ := by linarith
  have hDiscretizationRadiusPos : 0 < ρ := lt_of_lt_of_le hDenominatorCondition hGridMeshLeRadius
  have fb : w.IsFinitelyGeneratedFiltration (y' ⊞₂ z') := Ext.pairing_add_inner_le_pairing_box (h := w.toExt) hLeftFiltrationGenerated hRightFiltrationGenerated
  have key : ∀ s : Finset (LiftedFiltration L), w.numberFieldFiltrationDegree (y' ⊞₂ z') + ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ ≤
      B + B' + w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.uniform_field_degree_estimates.box y' z' (δ / 40) ρ hDenominatorCondition hGridMeshLeRadius hLeftFiltrationGenerated hRightFiltrationGenerated hFirstApproxOnCommonGrid hSecondApproxOnCommonGrid (baseLocalPointFamily w) s
      (by intro _ _ _ hq; simp [baseLocalPointFamily] at hq)
    simp only [base_point_adjusted_degree_eq] at k
    linarith
  have hD0 := Ext.number_field_filtration_degree_nonneg (h := w.toExt) fb
  have hLogScaleComparison : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ hDenominatorCondition]; linarith)
  have hRadiusMulGridLogLe : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left log_node_abs_le_sq hDiscretizationRadiusPos.le).trans (mul_le_mul_of_nonneg_right hEnlargedRadiusBound (by positivity))
  have hFieldScaledGridLogLe : w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.fieldConstant * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRadiusMulGridLogLe hc0
  have hIntegratedFormula : (y ⊞₂ z).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_box_add, hy.mean, hz.mean]; ring
  have hFiberInj : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := MetricCone.dist_box_le_sum_dist y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').centerBySlopeMoment (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((DigitFiltrations.centered_dist_le_dist hm (y' ⊞₂ z') hIntegratedFormula).1).trans hFiberInj
  have hGridBoxMeanAbsLe : |(y' ⊞₂ z').slopeMoment| ≤ 4 * (δ / 40) := by
    rw [ValuedFiltration.slope_moment_box_add]; have := abs_add_le y'.slopeMoment z'.slopeMoment; linarith
  have hSecondApproxLeConst : z' ≤ ValuedFiltration.const (R' + 2 * (δ / 40)) := le_const_of_bounded_slope_range hzr
  have hSecondApproxGeConst : ValuedFiltration.const (-(R' + 2 * (δ / 40))) ≤ z' := const_neg_le_of_bounded_slope_range hzr
  have hCenteredNormEstimate : (y' ⊞₂ z').centerBySlopeMoment = (y' ⊞₂ z').translateLevels (-(y' ⊞₂ z').slopeMoment) := rfl
  have hLeftScaleBound := abs_le.1 hGridBoxMeanAbsLe
  have hlo : y.translateLevels (-(R' + δ)) ≤ (y' ⊞₂ z').centerBySlopeMoment := by
    rw [hCenteredNormEstimate]; intro a
    have h1 : y'.translateLevels (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← ValuedFiltration.box_const_eq_translate_levels]; exact ValuedFiltration.filtration_box_mono le_rfl hSecondApproxGeConst
    have e1 := h1 (a + (y' ⊞₂ z').slopeMoment)
    have e2 := ly (a + (y' ⊞₂ z').slopeMoment + (R' + 2 * (δ / 40)))
    simp only [ValuedFiltration.step_translate_levels, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').slopeMoment + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').slopeMoment + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').slopeMoment) := e1
  have hhi : (y' ⊞₂ z').centerBySlopeMoment ≤ y.translateLevels (R' + δ) := by
    rw [hCenteredNormEstimate]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.translateLevels (R' + 2 * (δ / 40)) := by
      rw [← ValuedFiltration.box_const_eq_translate_levels]; exact ValuedFiltration.filtration_box_mono le_rfl hSecondApproxLeConst
    have e1 := h1 (a + (y' ⊞₂ z').slopeMoment)
    have e2 := uy (a + (y' ⊞₂ z').slopeMoment - (R' + 2 * (δ / 40)))
    simp only [ValuedFiltration.step_translate_levels, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').slopeMoment)
        ≤ y'.step (a + (y' ⊞₂ z').slopeMoment - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').slopeMoment - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').centerBySlopeMoment, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.centerBySlopeMoment (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have hProductEstimate : 0 ≤ w.fieldConstant * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [ValuedFiltration.step_translate_levels, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [ValuedFiltration.step_translate_levels] at h
    exact h
  have hDefectThresholdPos : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.CoordinateSubspace then w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ else 0 with hf
  have hNonnegOrNonzero : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (grid_box_defect_bounds_dist_sq w _ hLeftFiltrationGenerated hRightFiltrationGenerated hDiscretizationRadiusPos).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.CoordinateSubspace := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.CoordinateSubspace), f P = w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (LiftedFiltration L) := ω.S.attach.image fun P => w.selectedPair P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.selectedPair a.1 (hSp a.1 a.2) = w.selectedPair b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : LiftedFiltration L => q.1.P) hab)
  have hLogWeightedDefectSumEq : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.normalizedPrimeLogWeight (w.selectedPair P.1 (hSp P.1 P.2)) * w.gridBoxReductionDefect (w.selectedPair P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.normalizedPrimeLogWeight (w.selectedPair P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have hLogWeightedDefectSumLe : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [hLogWeightedDefectSumEq]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have hClassOrNormalizationEq := ω.exceptional_weight_le_of_log_sum f hNonnegOrNonzero hDefectThresholdPos hLogWeightedDefectSumLe
  have hε := exception_weight_ratio_le_tolerance hS hδ hDiscretizationRadiusPos hChosenRadiusSmall hB0 hSecondDegreeBoundNonneg hB hB' hZeroTermFiniteOrScalePos log_node_abs_le_sq hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hClassOrNormalizationEq hε fun P hSelectedWitnessCondition hP => ?_
  have hPrimeInCoordinateLocus := hSp P hSelectedWitnessCondition
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P hPrimeInCoordinateLocus] at hP'
  obtain ⟨-, hb1, hb2⟩ := grid_box_defect_bounds_dist_sq w (w.selectedPair P hPrimeInCoordinateLocus) hLeftFiltrationGenerated hRightFiltrationGenerated hDiscretizationRadiusPos
  simp only [reduced_subspace_hom_eq_reduce w hPrimeInCoordinateLocus]
  have hfK : 8 * ρ * w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinateLocus) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have hReducedFirstGridDistLe : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) ≤ 2 * (δ / 40) :=
    (NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) (p := w.selectedPair P hPrimeInCoordinateLocus) y' y).trans second_degree_le
  have hTranslationSlotBudget : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) ≤ 2 * (δ / 40) :=
    (NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) (p := w.selectedPair P hPrimeInCoordinateLocus) z' z).trans hTestDistTendstoZero
  constructor
  · have h1 : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z').centerBySlopeMoment) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) (p := w.selectedPair P hPrimeInCoordinateLocus) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').centerBySlopeMoment (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z'))
        (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') < δ / 2 := by
      have hsq : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z'))
          (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := MetricCone.dist_box_le_sum_dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z)
    have := dist_triangle4 (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z').centerBySlopeMoment) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z'))
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z)
    have hPullbackComparison : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
        (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) ≤
        dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) +
          dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) := h3
    show dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z').centerBySlopeMoment)
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (y := w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
    have hsq : dist y' z' ^ 2 < (dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y)
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have hTransportedIdentity := dist_comm (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
    show dist y z ≤ dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) + δ
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Two rational filtrations admit a rational box approximation with controlled degree and reduction errors outside a small exceptional set. -/
theorem exists_rational_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.fieldConstant * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P => dist (w.reducedSubspaceHom P v) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) ≤ δ ∧
        dist y z ≤ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := exists_rational_box_with_slope_shift w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The scale, combined radius, and accumulated degree budgets all fit within the seventh-power scale bound. -/
theorem iterated_box_budget_le_scale_seven {c S T n IndicatorTermIndex : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hTargetNonzero : 0 ≤ T) (hT : T ≤ S ^ 2)
    (hCardNatPos : 0 ≤ n) (hn : n ≤ S) (hBs : IndicatorTermIndex ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ IndicatorTermIndex + n * (70 * c * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hLogArgumentGeOne : 0 ≤ Real.log S := Real.log_nonneg hS1
  have log_node_abs_le_sq : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h1 : S ≤ S ^ 2 := by nlinarith
  have hScaleSqLeFifth : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have hScaleCubeLeFifth : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 0 ≤ S ^ 5 := by positivity
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    rw [show S ^ 7 = S ^ 2 * S ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right h2 h5
  have hK0 : 0 ≤ 70 * c * (T + 2) * Real.log S :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) hLogArgumentGeOne
  have hPrimaryStepRepresentation : n * (70 * c * (T + 2) * Real.log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ hK0 hS0.le
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)) log_node_abs_le_sq hLogArgumentGeOne
      (by positivity)
  have hInitialDegreeBudgetLe : IndicatorTermIndex ≤ S ^ 2 := by
    calc IndicatorTermIndex ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have hPointwiseFormula : S * (70 * S * (S ^ 2 + 2) * S) = 70 * S ^ 5 + 140 * S ^ 3 := by ring
  rw [hPointwiseFormula] at hPrimaryStepRepresentation
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem field_degree_constant_nonneg (w : ShuktaAnalyticData L) : 0 ≤ w.fieldConstant :=
  le_trans (Nat.cast_nonneg _) w.uniform_field_degree_estimates.generated_integral_le_generic_pairing

private theorem reduced_subspace_hom_smul_eq (w : ShuktaAnalyticData L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.reducedSubspaceHom P (c • y) = c • w.reducedSubspaceHom P y := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  split_ifs with hP
  · exact SubspaceReduction.reduceFiltration_box_eq _ c y
  · first
    | exact (MetricCone.smul_cone_origin c).symm
    | exact (_root_.smul_cone_origin c).symm

theorem dist_reduced_zero_le_zero (w : ShuktaAnalyticData L) (P : Nat.Primes) : dist (w.reducedSubspaceHom P 0) 0 ≤ 0 := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  split_ifs with hP
  · show radialNorm (w.reduceFiltration _ 0) ≤ 0
    rw [(NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData _ 0).2, radial_norm_zero]
  · simp

/-- Every prefix box sum has a rational approximation with radius, degree, distance, and exceptional weight controlled by the prefix length. -/
theorem exists_rational_prefix_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ T : ℝ} (hS : 100 ≤ S)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (hCountMulPerTermError : N * δ ≤ 1)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (hTermwiseComparison : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ y, w.IsRat y (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (70 * w.fieldConstant * (T + 2) * Real.log S)) ∧
      dist y (DigitFiltrations.iteratedBoxSum u j) ≤ j * δ ∧
      ω.HasSmallExceptionalPrimeWeight (j * δ) fun P => dist (w.reducedSubspaceHom P y) (DigitFiltrations.iteratedBoxSum (fun i => w.reducedSubspaceHom P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  have hZeroCondition : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg_of_mass_one w.W.mass
  have hTargetNonzero : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => hZeroCondition i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.inducedConstruction (h := w.toExt)
    · simp [DigitFiltrations.iteratedBoxSum]
    · simpa [DigitFiltrations.iteratedBoxSum] using
        PrimeWeightDistribution.exceptional_weight_zero_of_support ω (Q := fun P => dist (w.reducedSubspaceHom P 0) 0 ≤ 0) fun P _ => dist_reduced_zero_le_zero w P
  | succ j ih =>
    intro hj
    obtain ⟨v, statusFlagWeight, hd, hm⟩ := ih (by omega)
    have hPrefixIndexLtLength : j < N := by omega
    have hPrefixCountLeScale : (j : ℝ) ≤ S := le_trans (by exact_mod_cast hPrefixIndexLtLength.le) hN
    have hPrefixErrorLeOne : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) total_error_nonneg) hCountMulPerTermError
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => hZeroCondition i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have hPrefixTermCondition := hZeroCondition j hPrefixIndexLtLength
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans hPrefixIndexLtLength)
      simpa using this
    obtain ⟨hExtendedConstraint, hSummationOrLowerBound, hBudgetSlack⟩ := iterated_box_budget_le_scale_seven hS hc0 hc hTargetNonzero hTermwiseComparison (Nat.cast_nonneg j) hPrefixCountLeScale hBs
    have hZeroOrNonnegativeSum : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => hZeroCondition i ((Finset.mem_range.1 hi).trans hPrefixIndexLtLength)
    obtain ⟨v', hv', hd', hm'⟩ := exists_rational_box_approx w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (70 * w.fieldConstant * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j hPrefixIndexLtLength]) hBudgetSlack (by linarith [hB j hPrefixIndexLtLength]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      statusFlagWeight (hu j hPrefixIndexLtLength)
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have hLogArgumentGeOne : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 * w.fieldConstant * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          70 * w.fieldConstant * (T + 2) * Real.log S := by
        calc 10 * w.fieldConstant * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S)
            = (70 * w.fieldConstant * Real.log S) * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) := by ring
          _ ≤ (70 * w.fieldConstant * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) hLogArgumentGeOne)
          _ = 70 * w.fieldConstant * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (DigitFiltrations.iteratedBoxSum u (j + 1)) ≤ dist v' (v ⊞₂ u j) + dist (v ⊞₂ u j) (DigitFiltrations.iteratedBoxSum u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist v (DigitFiltrations.iteratedBoxSum u j) + dist (u j) (u j)) := add_le_add hd' (dist_box_le_sum_dist _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (w.reducedSubspaceHom P v') (DigitFiltrations.iteratedBoxSum (fun i => w.reducedSubspaceHom P (u i)) (j + 1))
          ≤ dist (w.reducedSubspaceHom P v') (w.reducedSubspaceHom P v ⊞₂ w.reducedSubspaceHom P (u j)) +
            dist (w.reducedSubspaceHom P v ⊞₂ w.reducedSubspaceHom P (u j)) (DigitFiltrations.iteratedBoxSum (fun i => w.reducedSubspaceHom P (u i)) j ⊞₂ w.reducedSubspaceHom P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (w.reducedSubspaceHom P v) (DigitFiltrations.iteratedBoxSum (fun i => w.reducedSubspaceHom P (u i)) j) +
            dist (w.reducedSubspaceHom P (u j)) (w.reducedSubspaceHom P (u j))) := add_le_add hP.2.1 (dist_box_le_sum_dist _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

/-- A list box fold admits a rational approximation with error and exceptional weight proportional to the list length. -/
theorem exists_rational_list_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ T : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (hTermwiseComparison : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ y, w.IsRat y ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (70 * w.fieldConstant * (T + 2) * Real.log S)) ∧
        dist y ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.HasSmallExceptionalPrimeWeight (l.length * δ) fun P =>
          dist (w.reducedSubspaceHom P y) ((l.map fun i => w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.inducedConstruction (h := w.toExt)
    · simp
    · simpa using
        PrimeWeightDistribution.exceptional_weight_zero_of_support ω (Q := fun P => dist (w.reducedSubspaceHom P 0) 0 ≤ 0) fun P _ => dist_reduced_zero_le_zero w P
  | cons a l ih =>
    intro hlen hListLengthMulErrorLeOne hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen hListLengthMulErrorLeOne hsum ⊢
    push_cast at hlen hListLengthMulErrorLeOne ⊢
    obtain ⟨hua, hListHeadRadiusLeScale, hCellCircuitBounds⟩ := hl a (List.mem_cons_self ..)
    have hListHeadRadiusNonneg : 0 ≤ R a := hua.range.radius_nonneg_of_mass_one w.W.mass
    have hl' : ∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hListLengthLeScale : (l.length : ℝ) ≤ S := by linarith
    have hTailLengthMulErrorLeOne : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨v, statusFlagWeight, hd, hm⟩ := ih hListLengthLeScale hTailLengthMulErrorLeOne hl' (by linarith)
    have hSummedQuantityNonneg : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.radius_nonneg_of_mass_one w.W.mass
    have hTargetNonzero : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨hExtendedConstraint, hSummationOrLowerBound, hBudgetSlack⟩ := iterated_box_budget_le_scale_seven hS hc0 hc hTargetNonzero hTermwiseComparison (Nat.cast_nonneg _) hListLengthLeScale hBs
    have hListApproxRadiusNonneg : 0 ≤ (l.map R).sum + l.length * δ := statusFlagWeight.range.radius_nonneg_of_mass_one w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := exists_rational_box_approx w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (70 * w.fieldConstant * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) hBudgetSlack
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua statusFlagWeight
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have hLogArgumentGeOne : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 * w.fieldConstant * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          70 * w.fieldConstant * (T + 2) * Real.log S := by
        calc 10 * w.fieldConstant * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S)
            = (70 * w.fieldConstant * Real.log S) * (R a + ((l.map R).sum + l.length * δ) + 1) := by ring
          _ ≤ (70 * w.fieldConstant * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) hLogArgumentGeOne)
          _ = 70 * w.fieldConstant * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist v' (u a ⊞₂ v) + dist (u a ⊞₂ v) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist v ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (dist_box_le_sum_dist _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (w.reducedSubspaceHom P v') (w.reducedSubspaceHom P (u a) ⊞₂ (l.map fun i => w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (w.reducedSubspaceHom P v') (w.reducedSubspaceHom P (u a) ⊞₂ w.reducedSubspaceHom P v) +
            dist (w.reducedSubspaceHom P (u a) ⊞₂ w.reducedSubspaceHom P v)
              (w.reducedSubspaceHom P (u a) ⊞₂ (l.map fun i => w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.reducedSubspaceHom P (u a)) (w.reducedSubspaceHom P (u a)) +
            dist (w.reducedSubspaceHom P v) ((l.map fun i => w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (dist_box_le_sum_dist _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

/-- An iterated box sum admits a rational approximation at any permitted tolerance, with controlled degree and exceptional prime weight. -/
theorem exists_rational_iterated_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 200 * w.fieldConstant * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist y (DigitFiltrations.iteratedBoxSum u N) ≤ δ ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P => dist (w.reducedSubspaceHom P y) (DigitFiltrations.iteratedBoxSum (fun i => w.reducedSubspaceHom P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  have hZeroCondition : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg_of_mass_one w.W.mass
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have hLogArgumentGeOne : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hPowerBudgetComparison : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with hScalarNeZero | hScalarNeZero
  · subst hScalarNeZero
    refine ⟨0, (Ext.IsRat.inducedConstruction (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [DigitFiltrations.iteratedBoxSum]; linarith, ?_⟩
    exact PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω
      (PrimeWeightDistribution.exceptional_weight_zero_of_support ω (Q := fun P => dist (w.reducedSubspaceHom P 0) 0 ≤ 0) fun P _ => dist_reduced_zero_le_zero w P) total_error_nonneg.le
      fun P _ h => show dist (w.reducedSubspaceHom P 0) 0 ≤ δ by linarith
  · have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast hScalarNeZero
    have hPerTermErrorLowerBound : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   hPowerBudgetComparison
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ total_error_nonneg.le hδ hPositiveNormOrScale hN
    have hPerTermErrorLeOne : δ / N ≤ 1 := le_trans (div_le_self total_error_nonneg.le (Nat.one_le_cast.2 hScalarNeZero)) hδ₁
    have hCountMulPerTermError : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨v, statusFlagWeight, hd, hm⟩ := exists_rational_prefix_box_approx w ω hω hS hc hPerTermErrorLowerBound hPerTermErrorLeOne hN (by rw [hCountMulPerTermError]; exact hδ₁) hu hR
      hB le_rfl hTS hΛ N le_rfl
    rw [hCountMulPerTermError] at hd hm
    refine ⟨v, statusFlagWeight.mono (by rw [hCountMulPerTermError]) ?_, hd, hm⟩
    have hZeroOrNonnegativeSum : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => hZeroCondition i (Finset.mem_range.1 hi)
    have h1 : 70 * w.fieldConstant * (∑ i ∈ Finset.range N, R i + 2) ≤ 200 * w.fieldConstant * (∑ i ∈ Finset.range N, R i + 1) := by
      nlinarith [mul_nonneg hc0 hZeroOrNonnegativeSum]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hPositiveNormOrScale.le hLogArgumentGeOne)
    nlinarith

/-- A finite box sum admits a rational approximation with explicit degree cost and the same distance tolerance globally and at most weighted primes. -/
theorem exists_rational_finset_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.fieldConstant * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (finsetBoxFold s u) ≤ δ ∧ ω.HasSmallExceptionalPrimeWeight δ fun P => dist (w.reducedSubspaceHom P y) (finsetBoxFold s fun i => w.reducedSubspaceHom P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  have hZeroCondition : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.radius_nonneg_of_mass_one w.W.mass
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have hLogArgumentGeOne : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hPowerBudgetComparison : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have hLiftedNormSq : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs0
  · have hFirstSecondDirectionNe : s = ∅ := Finset.card_eq_zero.1 hs0
    subst hFirstSecondDirectionNe
    refine ⟨0, (Ext.IsRat.inducedConstruction (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [DigitFiltrations.finsetBoxFold]; linarith, ?_⟩
    exact PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω
      (PrimeWeightDistribution.exceptional_weight_zero_of_support ω (Q := fun P => dist (w.reducedSubspaceHom P 0) 0 ≤ 0) fun P _ => dist_reduced_zero_le_zero w P) total_error_nonneg.le
      fun P _ h => by simpa [DigitFiltrations.finsetBoxFold] using h.trans total_error_nonneg.le
  · have hPositiveNormOrScale : (0 : ℝ) < s.card := by exact_mod_cast hs0
    have hPerTermErrorLowerBound : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := hPowerBudgetComparison
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ total_error_nonneg.le hδ hPositiveNormOrScale hs
    have hPerTermErrorLeOne : δ / s.card ≤ 1 := le_trans (div_le_self total_error_nonneg.le (Nat.one_le_cast.2 hs0)) hδ₁
    have hCountMulPerTermError : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨v, statusFlagWeight, hd, hm⟩ := exists_rational_list_box_approx w ω hω (u := u) (R := R) (B := B) hS hc hPerTermErrorLowerBound hPerTermErrorLeOne hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, hCountMulPerTermError]; exact hδ₁) hl (by rw [hLiftedNormSq])
    rw [hlen, hCountMulPerTermError, hLiftedNormSq, hsB] at statusFlagWeight
    rw [hlen, hCountMulPerTermError] at hd hm
    refine ⟨v, statusFlagWeight.mono le_rfl ?_, hd, hm⟩
    have hZeroOrNonnegativeSum : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg hZeroCondition
    have h1 : 70 * w.fieldConstant * (∑ i ∈ s, R i + 2) ≤ 200 * w.fieldConstant * (∑ i ∈ s, R i + 1) := by
      nlinarith [mul_nonneg hc0 hZeroOrNonnegativeSum]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hPositiveNormOrScale.le hLogArgumentGeOne)
    nlinarith

/-- A finite box average admits a rational approximation with a common slope bound and simultaneous control at almost all weighted primes. -/
theorem exists_rational_iterated_box_average (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.fieldConstant * N * (R + 1) * Real.log S) ∧ dist y (DigitFiltrations.averageBoxPrefix u N) ≤ δ ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P => dist (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (fun i => w.reducedSubspaceHom P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hLogArgumentGeOne : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hc0 := field_degree_constant_nonneg w
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have hZeroCondition : 0 ≤ R := (hu 0 hN₀).range.radius_nonneg_of_mass_one w.W.mass
  obtain ⟨v, statusFlagWeight, hd, hm⟩ := exists_rational_iterated_box_approx w ω hω (R := fun _ => R) (B := fun _ => B) hS hc hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at statusFlagWeight
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hCoefficientNonneg : (0 : ℝ) ≤ c := c.2
  refine ⟨c • v, (statusFlagWeight.smul c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self total_error_nonneg.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 200 * w.fieldConstant * N * (N * R + 1) * Real.log S) =
        B + 200 * w.fieldConstant * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * w.fieldConstant * Real.log S)
    nlinarith
  · show dist (c • v) (c • DigitFiltrations.iteratedBoxSum u N) ≤ δ
    rw [MetricCone.dist_scale_cone_points]
    nlinarith [dist_nonneg (x := v) (y := DigitFiltrations.iteratedBoxSum u N)]
  · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.reducedSubspaceHom P (c • v)) (c • DigitFiltrations.iteratedBoxSum (fun i => w.reducedSubspaceHom P (u i)) N) ≤ δ
    rw [reduced_subspace_hom_smul_eq, MetricCone.dist_scale_cone_points]
    nlinarith [dist_nonneg (x := w.reducedSubspaceHom P v) (y := DigitFiltrations.iteratedBoxSum (fun i => w.reducedSubspaceHom P (u i)) N)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem exceptional_weight_le_of_weighted_sum (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.HasSmallExceptionalPrimeWeight (M / t) fun P => f P ≤ t := by
  unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem reduced_subspace_hom_eq_lift_reduction (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (y : w.W.M.F) :
    w.reducedSubspaceHom P y = w.reduceFiltration (w.selectedPair P hP) y := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  rw [dif_pos hP]
  rfl

private theorem reduce_partial_orbit_average (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {S : Subgroup DigitRenamingGroup} {N : ℕ}
    (θ : Fin N → S) (v : w.W.M.F) (i : ℕ) :
    w.reducedSubspaceHom P (Lift.extendSampledOrbit θ v i) = Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v) i := by
  rw [reduced_subspace_hom_eq_lift_reduction w hP, reduced_subspace_hom_eq_lift_reduction w hP]
  unfold Lift.extendSampledOrbit
  by_cases hi : i < N
  · simp only [hi, ↓reduceDIte, FilteredSubspaceSystem.smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq]
    rfl
  · simp only [hi, ↓reduceDIte]
    rfl

/-- A rational partition projection approximation has global and local errors controlled by the sample size and exceptional prime weight. -/
theorem exists_rational_partition_projection (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {v : w.W.M.F} (statusFlagWeight : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (hSigmaPreservesFirst : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.fieldConstant * N * (R + 1) * Real.log S) ∧
      dist u (projFixedOverVariable Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.HasSmallExceptionalPrimeWeight (σ + δ) fun P => dist (w.reducedSubspaceHom P u) (projFixedOverVariable Z (w.reducedSubspaceHom P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have total_error_nonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hDigitRoundTripOrBound : radialNorm v ≤ R := (statusFlagWeight.range.radial_norm_le_support_radius w.W.mass).1
  have hZeroCondition : 0 ≤ R := statusFlagWeight.range.radius_nonneg_of_mass_one w.W.mass
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv (w.reducedSubspaceHom P v) hε)).exists
  haveI : Finite (Lift.projectionAuxiliary Z I) := Lift.projection_comparison_bound Z I
  letI : Fintype (Lift.projectionAuxiliary Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.projectionAuxiliary Z I) → ℝ := fun θ =>
    dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.projectionAuxiliary Z I) → ℝ := fun P θ =>
    dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.expected_sq_dist_orbit_mean_le _ hDigitRoundTripOrBound hN₀
  have hFirstGatedBranchEval : ∀ P ∈ ω.S, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P hP =>
    Lift.expected_sq_dist_orbit_mean_le _ (by
      rw [reduced_subspace_hom_eq_lift_reduction w (hω hP)]; exact (NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData _ v).2.trans_le hDigitRoundTripOrBound) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (hFirstGatedBranchEval P hP) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.prime_weights_sum_one, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have hSecondaryRatePos : w.fieldConstant ≤ S ^ 2 := by nlinarith
  have hOneLeToleranceMulScale : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, w.IsRat (Lift.extendSampledOrbit θ v i) R B := fun i hi => by
    unfold Lift.extendSampledOrbit
    rw [dif_pos hi, FilteredSubspaceSystem.smul_eq_act_on_filtration]
    exact statusFlagWeight.actOnFiltration _
  obtain ⟨y, hy, hApproximationIdentity, hApproximationLocalOrCentered⟩ := exists_rational_iterated_box_average w ω hω hS2 hSecondaryRatePos hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have log_node_abs_le_sq : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hPositiveNormOrScale.le]; ring
  have hVarianceOrAssemblyBound : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by rw [log_node_abs_le_sq]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 y (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) (projFixedOverVariable Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with hScaleDependentThresholdDef
    have hScaledVarianceThresholdNonneg : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos hScaledVarianceThresholdNonneg (by positivity)
    have hMk := exceptional_weight_le_of_weighted_sum ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have hApproachLimitCondition : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, hScaleDependentThresholdDef, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hApproximationLocalOrCentered hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => w.reducedSubspaceHom P (Lift.extendSampledOrbit θ v i)) = Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v) :=
      funext fun i => reduce_partial_orbit_average w (hω hP) θ v i
    rw [e] at h₂
    have hSampleCountMulWeightNonneg : 0 ≤ (N : ℝ) * σ := mul_nonneg hPositiveNormOrScale.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt hSampleCountMulWeightNonneg]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N)
      (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) (projFixedOverVariable Z (w.reducedSubspaceHom P v))]

/-- A rational approximation to a partition projection satisfies a uniform comparison with projected prime-fiber filtrations outside a small exceptional set. -/
theorem ShuktaAnalyticData.exists_rational_projection_comparison (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {v : w.W.M.F} (statusFlagWeight : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (hSigmaPreservesFirst : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.fieldConstant * N * (R + 1) * Real.log S) ∧
      dist u (projFixedOverVariable Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.HasSmallExceptionalPrimeWeight (σ + δ) fun P => ∀ x : (w.core P).W'.M.F,
        dist (w.reducedSubspaceHom P u) ((w.core P).levelSliceRel (projFixedOverVariable Z x)) ≤
          dist (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, hProjectionExceptionalWeight⟩ := exists_rational_partition_projection w ω hω hS hc hδ hδ₁ hR hB integerNodeProjectiveConv statusFlagWeight hN₀ hN hσ hSigmaPreservesFirst hΛ
  refine ⟨u, hu, hud, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hProjectionExceptionalWeight le_rfl fun P _ hP x => ?_⟩
  rw [level_slice_partition_projection (w.core P) integerNodeProjectiveConv x]
  have hl : dist (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x)) ≤ dist (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x) := by
    have := (CompleteCAT0Space.lipschitzWith_proj_closed_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2)).dist_le_mul (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x)
    simpa [projFixedOverVariable] using this
  linarith [dist_triangle (w.reducedSubspaceHom P u) (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x))]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
