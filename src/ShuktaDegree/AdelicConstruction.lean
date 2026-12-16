module

public import ShuktaDegree.Elimination.RepeatedMatrixSplits
public import ShuktaDegree.AdditiveSeparation
public import Filtration.Partition.EntropyInputs
public import Filtration.Partition.QuantileGeometry
public import PolynomialFiltration.GeneratedPairings
public import Mathlib
public import ShuktaDegree.Elimination.LocalMatrixDefects
import Valuation.Local.Saturation
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import ShuktaDegree.LatticeDegrees
import PolynomialFiltration.GradedSaturation
public import Filtration.Valued.OppositePairings
public import ShuktaDegree.Elimination.PivotDerivations
public import RankedSubspace.IndependentSublattices

/-! Constructs a Shukta degree from invariant additive relations and develops adelic subspaces and dyadic grid convolution bounds. -/

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

variable {A : ArithmeticShukta}

abbrev toActionUnit (a : ShiftedSystemIso A) : ShiftedSystemIso A →₀ ℤ := Finsupp.single a 1

/-- Lists the weighted constraints from nonnegativity, generating steps, additivity, injective matrix images, and cuts. -/
inductive IsElementaryDegreeRelation (A : ArithmeticShukta) : (ShiftedSystemIso A →₀ ℤ) → ℝ → Prop
  | neg (t : ShiftedSystemIso A) : IsElementaryDegreeRelation A (-toActionUnit t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.generatingFiltrationSteps) :
      IsElementaryDegreeRelation A (toActionUnit (inducedValuation U (isGeneratedSubspace_of_mem_gen hU))) (-Real.binEntropy (RankedSubspaceSystem.subspaceRank U))
  | add (a b : ShiftedSystemIso A) : IsElementaryDegreeRelation A (toActionUnit (a + b) - (toActionUnit a + toActionUnit b)) 0
  | sub (a b : ShiftedSystemIso A) : IsElementaryDegreeRelation A (toActionUnit a + toActionUnit b - toActionUnit (a + b)) 0
  | integerMatrixSubspaceImage {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) :
      IsElementaryDegreeRelation A (toActionUnit (inducedValuation (integerMatrixSubspaceImage g S) (isGeneratedSubspace_map _ h)) - toActionUnit (inducedValuation S h))
        (A.matrixDefectLogSum g S - RankedSubspaceSystem.subspaceRank S * Real.log (intMatrixMaxAbs g) - matrixLogRowSupport g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.IsGeneratedSubspace S) :
      IsElementaryDegreeRelation A
        (toActionUnit (inducedValuation (flat S) (isGeneratedSubspace_comap _ h)) + toActionUnit (inducedValuation (leftProjectionSubspace S) (isGeneratedSubspace_map _ h))
          - toActionUnit (inducedValuation S h))
        (A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem action_mem_generating_steps (g : finiteRenamingGroup RichIndex) {U : A.M.Sub Unit} (hU : U ∈ A.generatingFiltrationSteps) :
    (A.act.hom g).app Unit U ∈ A.generatingFiltrationSteps := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, A.realization_step_equivariant g x a hx⟩

def move (g : finiteRenamingGroup RichIndex) : (ShiftedSystemIso A →₀ ℤ) →+ (ShiftedSystemIso A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_single_subspace_class (g : finiteRenamingGroup RichIndex) (a : ShiftedSystemIso A) : move g (toActionUnit a) = toActionUnit (g • a) :=
  Finsupp.mapDomain_single

theorem IsElementaryDegreeRelation.move (g : finiteRenamingGroup RichIndex) {c : ShiftedSystemIso A →₀ ℤ} {γ : ℝ} (h : IsElementaryDegreeRelation A c γ) :
    IsElementaryDegreeRelation A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_single_subspace_class] using IsElementaryDegreeRelation.neg (g • t)
  | step hU =>
    simpa only [move_single_subspace_class, smul_subspace_class, FilteredSubspaceSystem.subspace_action_preserves_rank] using IsElementaryDegreeRelation.step (action_mem_generating_steps g hU)
  | add a b => simpa only [map_sub, map_add, move_single_subspace_class, ShiftedSystemIso.subspace_class_smul_add] using IsElementaryDegreeRelation.add (g • a) _
  | sub a b => simpa only [map_sub, map_add, move_single_subspace_class, ShiftedSystemIso.subspace_class_smul_add] using IsElementaryDegreeRelation.sub (g • a) _
  | integerMatrixSubspaceImage hg h =>
    simpa only [map_sub, move_single_subspace_class, smul_subspace_class, SubspaceSystem.Hom.app_map_eq, matrix_defect_log_sum_action, FilteredSubspaceSystem.subspace_action_preserves_rank]
      using IsElementaryDegreeRelation.integerMatrixSubspaceImage hg (isGeneratedSubspace_act g h)
  | cut h =>
    simpa only [map_sub, map_add, move_single_subspace_class, smul_subspace_class, SubspaceSystem.Hom.app_map_eq, SubspaceSystem.Hom.app_pullback_eq, matrix_defect_log_sum_action]
      using IsElementaryDegreeRelation.cut (isGeneratedSubspace_act g h)

/-- A weighted relation pairs a finitely supported coefficient vector with a real value satisfying the elementary degree constraints. -/
def WeightedRelation (A : ArithmeticShukta) : Type 1 := {r : (ShiftedSystemIso A →₀ ℤ) × ℝ // IsElementaryDegreeRelation A r.1 r.2}

instance : SMul (finiteRenamingGroup RichIndex) (WeightedRelation A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_one_eq_self (c : ShiftedSystemIso A →₀ ℤ) : move 1 c = c := by
  simp [move]

theorem move_mul (g h : finiteRenamingGroup RichIndex) (c : ShiftedSystemIso A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, mul_smul]
  rfl

instance : MulAction (finiteRenamingGroup RichIndex) (WeightedRelation A) where
  one_smul _ := Subtype.ext (Prod.ext (move_one_eq_self _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toArithmeticShuktaCompletion : (ShiftedSystemIso A →₀ ℤ) →+ ArithmeticShuktaCompletion A := (Finsupp.linearCombination ℤ gradedTarget).toAddMonoidHom

theorem to_completion_single_class (a : ShiftedSystemIso A) : toArithmeticShuktaCompletion (toActionUnit a) = gradedTarget a :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem IsElementaryDegreeRelation.group_gain_of_elementary_relation {c : ShiftedSystemIso A →₀ ℤ} {γ : ℝ} (h : IsElementaryDegreeRelation A c γ) : HasGroupCompletionGain (toArithmeticShuktaCompletion c) γ := by
  cases h with
  | neg t => simpa only [map_neg, to_completion_single_class] using HasGroupCompletionGain.negateInput t
  | step hU => simpa only [to_completion_single_class] using HasGroupCompletionGain.of_filtration_steps (HasGeneratingStepEntropy.add_degree_step hU)
  | add a b => simpa only [map_sub, map_add, to_completion_single_class, sub_self] using HasGroupCompletionGain.inducedConstruction (A := A)
  | sub a b => simpa only [map_sub, map_add, to_completion_single_class, sub_self] using HasGroupCompletionGain.inducedConstruction (A := A)
  | integerMatrixSubspaceImage hg h => simpa only [map_sub, to_completion_single_class] using HasGroupCompletionGain.ofComparison (HasMatrixSplitGain.integerMatrixSubspaceImage hg h)
  | cut h => simpa only [map_sub, map_add, to_completion_single_class] using HasGroupCompletionGain.ofComparison (HasMatrixSplitGain.restrictToDigitInterval h)

/-- Returns the finitely supported integer coefficients of a degree relation. -/
def relationCoefficients (r : WeightedRelation A) : ShiftedSystemIso A →₀ ℤ := r.1.1

theorem multiset_combination_add (n n' : WeightedRelation A →₀ ℕ) :
    AdditiveSeparation.multisetCombination relationCoefficients (n + n') = AdditiveSeparation.multisetCombination relationCoefficients n + AdditiveSeparation.multisetCombination relationCoefficients n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem multiset_combination_single (r : WeightedRelation A) (k : ℕ) :
    AdditiveSeparation.multisetCombination relationCoefficients (Finsupp.single r k) = k • relationCoefficients r :=
  Finsupp.sum_single_index (zero_smul _ _)

/-- Every finite nonnegative combination of elementary relations gives a group completion gain at least its total weight. -/
theorem group_gain_of_relation_combination (n : WeightedRelation A →₀ ℕ) :
    HasGroupCompletionGain (toArithmeticShuktaCompletion (AdditiveSeparation.multisetCombination relationCoefficients n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [AdditiveSeparation.multisetCombination] using HasGroupCompletionGain.inducedConstruction (A := A)
  | add n n' hn hn' =>
    rw [multiset_combination_add, map_add, Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring]
    exact hn.add hn'
  | single r k =>
    rw [multiset_combination_single, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.group_gain_of_elementary_relation.closed_under_nsmul k

/-- A coefficient vector is a finite nonnegative integer combination of elementary degree relations. -/
def IsRelationCombination (c : ShiftedSystemIso A →₀ ℤ) : Prop := ∃ n, AdditiveSeparation.multisetCombination relationCoefficients n = c

theorem IsElementaryDegreeRelation.representable_of_elementary_relation {c : ShiftedSystemIso A →₀ ℤ} {γ : ℝ} (h : IsElementaryDegreeRelation A c γ) : IsRelationCombination c :=
  ⟨Finsupp.single (⟨(c, γ), h⟩ : WeightedRelation A) 1, (multiset_combination_single _ 1).trans (one_smul _ _)⟩

theorem IsRelationCombination.add {c c' : ShiftedSystemIso A →₀ ℤ} (h : IsRelationCombination c) (h' : IsRelationCombination c') : IsRelationCombination (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', multiset_combination_add n n'⟩

theorem basis_vector_is_representable (a : ShiftedSystemIso A) : IsRelationCombination (toActionUnit a) := by
  refine ShiftedSystemIso.unitStep (fun ι _ S h => ?_) a
  refine isGeneratedSubspace_induction (P := fun ι _ S => ∀ h : A.IsGeneratedSubspace S, IsRelationCombination (toActionUnit (inducedValuation S h)))
    (fun U hU _ => (IsElementaryDegreeRelation.step hU).representable_of_elementary_relation) ?_ ?_ ?_ ?_ h h
  · intro ι κ _ _ S S' hS hS' ih ih' _
    have e := (IsElementaryDegreeRelation.add (inducedValuation S hS) (inducedValuation S' hS')).representable_of_elementary_relation.add ((ih hS).add (ih' hS'))
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ e S hS ih h'
    rw [subspace_class_reindex e hS h']
    exact ih hS
  · intro ι κ _ _ g S hS hg ih _
    simpa only [sub_add_cancel] using (IsElementaryDegreeRelation.integerMatrixSubspaceImage hg hS).representable_of_elementary_relation.add (ih hS)
  · intro ι κ _ _ S hS ih
    have e := (IsElementaryDegreeRelation.cut hS).representable_of_elementary_relation.add (ih hS)
    rw [sub_add_cancel] at e
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa only [add_neg_cancel_right] using
        e.add (IsElementaryDegreeRelation.neg (inducedValuation (leftProjectionSubspace S) (isGeneratedSubspace_map _ hS))).representable_of_elementary_relation
    · simpa only [add_neg_cancel_comm] using
        e.add (IsElementaryDegreeRelation.neg (inducedValuation (flat S) (isGeneratedSubspace_comap _ hS))).representable_of_elementary_relation

/-- There is an invariant real function on subspace classes whose additive extension majorizes every elementary degree relation. -/
theorem exists_invariant_degree_on_classes (A : ArithmeticShukta) : ∃ f : ShiftedSystemIso A → ℝ, (∀ (g : finiteRenamingGroup RichIndex) a, f (g • a) = f a) ∧
    ∃ φ : (ShiftedSystemIso A →₀ ℤ) →+ ℝ, (∀ a, φ (toActionUnit a) = f a) ∧ ∀ c γ, IsElementaryDegreeRelation A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hinv⟩ := AdditiveSeparation.exists_invariant_generator_majorant (G := finiteRenamingGroup RichIndex) finiteRenamingGroup.finite_closure_finset_renamings
    (relationCoefficients (A := A)) (fun r => r.1.2)
    (fun g _ _ => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => HasGroupCompletionGain.base_frame_pairing_bound (by simpa [hn] using group_gain_of_relation_combination n))
    basis_vector_is_representable fun b => (IsElementaryDegreeRelation.neg b).representable_of_elementary_relation
  refine ⟨f, hinv, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, ?_⟩
  intro c γ h
  simpa [Finsupp.linearCombination_apply, zsmul_eq_mul, relationCoefficients] using hf (⟨(c, γ), h⟩ : WeightedRelation A)

end Shukta.SubspaceDegreeConstruction

namespace Shukta
open ArithmeticShukta SubspaceDegreeConstruction

/-- Constructs a ShuktaDegree on any ArithmeticShukta. -/
theorem nonempty_shuktaDegree (A : ArithmeticShukta) : Nonempty (ShuktaDegree A) := by
  classical
  obtain ⟨f, hf, φ, hφ, hr⟩ := exists_invariant_degree_on_classes A
  refine ⟨{
    deg := fun S => if h : A.IsGeneratedSubspace S then f (inducedValuation S h) else 0
    summable := fun t _ => matrix_defect_lt_top_of_generated t
    nonpos := fun S h => by simpa [h, hφ] using hr _ _ (.neg (inducedValuation S h))
    degree_direct_sum_of_generated := fun S S' h h' => by
      have := hr _ _ (.add (inducedValuation S h) (inducedValuation S' h'))
      have := hr _ _ (.sub (inducedValuation S h) (inducedValuation S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (isGeneratedSubspace_direct_sum h h'), subspace_class_direct_sum h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (isGeneratedSubspace_map _ h), subspace_class_reindex e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (isGeneratedSubspace_act g h), ← smul_subspace_class g h, hf]
    step := fun U hU => by simpa [isGeneratedSubspace_of_mem_gen hU, hφ] using hr _ _ (.step hU)
    integerMatrixSubspaceImage := fun g S h hg => by
      have := hr _ _ (.integerMatrixSubspaceImage hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (isGeneratedSubspace_map _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (isGeneratedSubspace_comap _ h), dif_pos (isGeneratedSubspace_map _ h)]; linarith }⟩

end Shukta

namespace Shukta.DiscreteLatticeConvolution
open Finset

variable {L : Type*} [Lattice L] [OrderBot L]

def tailExceptionalSet (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

private def pre (S S' : ℕ → L) (i k : ℕ) : L := (range k).sup fun a => S a ⊓ S' (i - a)

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem inf_le_convolution_of_add_eq {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ tailExceptionalSet S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem nat_convolution_le_of_inf_le (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : tailExceptionalSet S S' i ≤ t :=
  Finset.sup_le fun j hj => h _ _ (by simp at hj; omega)


theorem nat_convolution_le_sup_of_index_sum (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    tailExceptionalSet S S' i ≤ S j ⊔ S' j' :=
  nat_convolution_le_of_inf_le fun k k' hk => by
    rcases le_or_gt j k with hjk | hjk
    · exact inf_le_left.trans ((hS hjk).trans le_sup_left)
    · exact inf_le_right.trans ((hS' (by omega)).trans le_sup_right)

/-- Bounds an element by the convolution using the initial terms and joins of complementary steps in a modular lattice. -/
theorem le_nat_convolution_of_le_sup [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S')
    (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ tailExceptionalSet S S' i := by
  have hpre : ∀ k, pre S S' i k ≤ S' (i + 1 - k) := fun k =>
    Finset.sup_le fun a ha => inf_le_right.trans (hS' (by simp at ha; omega))
  have key : ∀ k ≤ i, t ≤ pre S S' i k ⊔ S k := by
    intro k hk
    induction k with
    | zero => simpa [pre] using h₀
    | succ k ih =>
      have h1 := le_inf (ih (by omega)) (h k (i - k - 1) (by omega))
      rw [show i - k - 1 + 1 = i - k by omega, sup_comm (S (k + 1)),
        sup_inf_assoc_of_le _ ((hpre k).trans ((hS' (show i - k ≤ i + 1 - k by omega)).trans
          le_sup_left)), ← inf_sup_assoc_of_le _ (hS k.le_succ)] at h1
      simpa only [pre, range_add_one, sup_insert, sup_comm, sup_left_comm, sup_assoc] using h1
  have h2 := le_inf (key i le_rfl) h₀'
  rw [sup_inf_assoc_of_le _ ((hpre i).trans (hS' (Nat.zero_le _)))] at h2
  simpa only [tailExceptionalSet, pre, range_add_one, sup_insert, Nat.sub_self, sup_comm] using h2

theorem nat_convolution_eq_bot_of_large_index {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) :
    tailExceptionalSet S S' i = ⊥ :=
  eq_bot_iff.2 <| nat_convolution_le_of_inf_le fun j j' h => by
    rcases lt_or_ge m j with hj | hj
    · simp [(hb j hj).1]
    · simp [(hb j' (by omega)).2]

end Out

/-- Samples the sequence at the natural index twice the input minus one. -/
def oddIndexedSteps (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
/-- Samples the sequence at twice the input index. -/
def evenIndexedSteps (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section EvenOddDecomposition
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

theorem antitone_odd_subsequence : Antitone (oddIndexedSteps S) := fun a b h => hS (by omega)
theorem antitone_even_subsequence : Antitone (evenIndexedSteps S) := fun a b h => hS (by omega)

include hS'

private theorem inf_le_odd_convolution_of_index_sum {p q i : ℕ} (h : (p + 1) / 2 + (q + 1) / 2 = i) :
    S p ⊓ S' q ≤ tailExceptionalSet (oddIndexedSteps S) (oddIndexedSteps S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans (inf_le_convolution_of_add_eq (S := oddIndexedSteps S) (S' := oddIndexedSteps S') h)

private theorem inf_le_even_convolution_of_index_sum {p q i : ℕ} (h : p / 2 + q / 2 = i) :
    S p ⊓ S' q ≤ tailExceptionalSet (evenIndexedSteps S) (evenIndexedSteps S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans
    (inf_le_convolution_of_add_eq (S := evenIndexedSteps S) (S' := evenIndexedSteps S') h)

theorem odd_even_convolution_sup (i : ℕ) :
    tailExceptionalSet (oddIndexedSteps S) (oddIndexedSteps S') (i + 1) ⊔ tailExceptionalSet (evenIndexedSteps S) (evenIndexedSteps S') i = tailExceptionalSet S S' (2 * i) := by
  apply le_antisymm
  · refine sup_le (nat_convolution_le_of_inf_le fun a b h => ?_) (nat_convolution_le_of_inf_le fun a b h => inf_le_convolution_of_add_eq (S := S) (S' := S')
      (by omega))
    exact (inf_le_inf (hS (min_le_left _ (2 * i)))
      (hS' (show 2 * i - min (2 * a - 1) (2 * i) ≤ 2 * b - 1 by omega))).trans (inf_le_convolution_of_add_eq (by omega))
  · refine nat_convolution_le_of_inf_le fun p q h => ?_
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · exact le_sup_of_le_right (inf_le_even_convolution_of_index_sum hS hS' (by omega))
    · exact le_sup_of_le_left (inf_le_odd_convolution_of_index_sum hS hS' (by omega))

theorem odd_even_convolution_inf [IsModularLattice L] (i : ℕ) :
    tailExceptionalSet (oddIndexedSteps S) (oddIndexedSteps S') (i + 1) ⊓ tailExceptionalSet (evenIndexedSteps S) (evenIndexedSteps S') i = tailExceptionalSet S S' (2 * i + 1) := by
  apply le_antisymm
  · refine le_nat_convolution_of_le_sup hS hS' (inf_le_right.trans (nat_convolution_le_of_inf_le fun j _ _ => inf_le_left.trans (hS (by omega))))
      (inf_le_right.trans (nat_convolution_le_of_inf_le fun _ j _ => inf_le_right.trans (hS' (by omega)))) fun j j' h => ?_
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · exact inf_le_left.trans ((nat_convolution_le_sup_of_index_sum (antitone_odd_subsequence hS) (antitone_odd_subsequence hS')
        (by omega : j / 2 + 1 + (j' / 2 + 1) = i + 1 + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · exact inf_le_right.trans ((nat_convolution_le_sup_of_index_sum (antitone_even_subsequence hS) (antitone_even_subsequence hS')
        (by omega : (j + 1) / 2 + (j' + 1) / 2 = i + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · exact le_inf (nat_convolution_le_of_inf_le fun p q h => inf_le_odd_convolution_of_index_sum hS hS' (by omega))
      (nat_convolution_le_of_inf_le fun p q h => inf_le_even_convolution_of_index_sum hS hS' (by omega))
end EvenOddDecomposition

theorem sum_range_even_add_odd (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f (j + 1) = ∑ j ∈ range m, f (2 * j + 1) + ∑ j ∈ range m, f (2 * (j + 1)) := by
  induction m <;> simp [Nat.mul_succ, sum_range_succ, *] <;> ring

/-- An approximate modular inequality gives a lower bound for the dyadic convolution sum with a length-dependent accumulated error. -/
theorem dyadic_convolution_sum_lower_bound [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S)
    (hS' : Antitone S') (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (tailExceptionalSet S S' (i + 1)) := by
  induction q generalizing S S' with
  | zero =>
    simp [tailExceptionalSet, range_add_one, sum_range_succ, hb 2, inf_eq_left.2 ((hS zero_le_one).trans h0.le),
        inf_eq_right.2 ((hS' zero_le_one).trans h0.ge)]
    linarith [hχ _ _ (hP 1).1 (hP 1).2]
  | succ q ih =>
    have C (A B : ℕ → L) (h : ∀ j, P (A j) ∧ P (B j)) (i) : P (tailExceptionalSet A B i) :=
      sup_induction ((hb _ (lt_add_one _)).1 ▸ (hP _).1) (fun _ h _ => hsup _ _ h) fun j _ => hinf _ _ (h _).1 (h _).2
    have hO := ih _ _ (antitone_odd_subsequence hS) (antitone_odd_subsequence hS') h0
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have hE := ih _ _ (antitone_even_subsequence hS) (antitone_even_subsequence hS') h0
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have key := sum_le_sum fun j (_ : j ∈ range (2 ^ (q + 1))) => hχ _ _
      (C (oddIndexedSteps S) (oddIndexedSteps S') (fun j => hP _) (j + 1 + 1)) (C (evenIndexedSteps S) (evenIndexedSteps S') (fun j => hP _) (j + 1))
    have hA : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (oddIndexedSteps S (j + 1)) + χ (oddIndexedSteps S' (j + 1))) +
        ∑ j ∈ range (2 ^ q), (χ (evenIndexedSteps S (j + 1)) + χ (evenIndexedSteps S' (j + 1))) := by
      rw [pow_succ', sum_range_even_add_odd fun k => χ (S k) + χ (S' k)]
      rfl
    simp only [odd_even_convolution_sup hS hS', odd_even_convolution_inf hS hS', sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at key
    rw [hA, pow_succ' _ (q + 1)]
    push_cast at key ⊢
    rw [pow_succ (2 : ℝ)] at key ⊢
    linarith [congrArg χ (nat_convolution_eq_bot_of_large_index (S := oddIndexedSteps S) (S' := oddIndexedSteps S') (fun j hj => hb _ (by omega)) (by omega : 2 * 2 ^ q < 2 ^ (q + 1) + 1)),
      congrArg χ (nat_convolution_eq_bot_of_large_index hb (lt_add_one _)),
      sum_range_even_add_odd (fun k => χ (tailExceptionalSet S S' k)) (2 ^ (q + 1)),
      congrArg χ (by simp [tailExceptionalSet, oddIndexedSteps, range_add_one] : tailExceptionalSet (oddIndexedSteps S) (oddIndexedSteps S') (0 + 1) = tailExceptionalSet S S' (2 * 0 + 1)),
      sum_range_succ' (fun j => χ (tailExceptionalSet S S' (2 * j + 1))) (2 ^ (q + 1)),
      sum_range_succ (fun j => χ (tailExceptionalSet S S' (2 * j + 1))) (2 ^ (q + 1)),
      sum_range_succ' (fun i => χ (tailExceptionalSet (oddIndexedSteps S) (oddIndexedSteps S') (i + 1))) (2 ^ (q + 1)),
      sum_range_succ (fun i => χ (tailExceptionalSet (oddIndexedSteps S) (oddIndexedSteps S') (i + 1))) (2 ^ (q + 1))]

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

/-- An antitone integer step sequence is bounded above by its step at negative radius and is bottom above the positive radius. -/
structure IsBoundedStepSequence (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : IsBoundedStepSequence r Y) (integerNodeProjectiveConv : IsBoundedStepSequence r Z)

include hY in
theorem inf_le_bounded_int_convolution (integerNodeProjectiveConv : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · simp [hY.bot j h]
  rcases lt_or_ge j (-(r : ℤ)) with h' | h'
  · exact (inf_le_inf (hY.top j) (integerNodeProjectiveConv (by omega))).trans
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)

include integerNodeProjectiveConv in
theorem int_convolution_eq_bot_of_large_index {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  eq_bot_iff.2 <| Finset.sup_le fun j hj => by
    simp at hj
    simp [integerNodeProjectiveConv.bot (i - j) (by omega)]

include hY integerNodeProjectiveConv in
theorem nat_convolution_eq_shifted_int (i : ℕ) :
    tailExceptionalSet (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  apply le_antisymm
  · refine nat_convolution_le_of_inf_le fun j j' h => ?_
    convert inf_le_bounded_int_convolution hY integerNodeProjectiveConv.anti _ (j - r) using 3
    omega
  · refine Finset.sup_le fun k hk => ?_
    simp at hk
    rcases le_or_gt (k + r) i with hki | hki
    · convert inf_le_convolution_of_add_eq (S := fun j => Y (j - r)) (S' := fun j => Z (j - r)) (i := i)
        (j := (k + r).toNat) (j' := i - (k + r).toNat) (by omega) using 3 <;> omega
    · refine (inf_le_inf (hY.anti (by omega)) ((integerNodeProjectiveConv.top _).trans ?_)).trans
        (inf_le_convolution_of_add_eq (S := fun j => Y (j - r)) (S' := fun j => Z (j - r)) (j := i)
          (j' := 0) (by omega))
      simp

theorem sum_shifted_range_eq_sum_ioc (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n)
    (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  have hz : ∑ j ∈ Ico (2 * r) n, f (((j + 1 : ℕ) : ℤ) - r) = 0 :=
    sum_eq_zero fun j hj => hf _ (by simp at hj; omega)
  rw [← sum_range_add_sum_Ico _ hn, hz, add_zero]
  refine sum_nbij' (fun j => ((j + 1 : ℕ) : ℤ) - r) (fun i => (i + r - 1).toNat) ?_ ?_ ?_ ?_
    fun _ _ => rfl <;> intro a ha <;> simp at ha ⊢ <;> omega

include hY integerNodeProjectiveConv in
/-- The bounded integer convolution controls the two step sums with an error proportional to the dyadic length times its logarithm. -/
theorem int_convolution_sum_lower_bound [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ)
    (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have hNormEstimate := dyadic_convolution_sum_lower_bound q (fun j => Y (j - r)) (fun j => Z (j - r))
    (fun a b hab => hY.anti (by omega))
    (fun a b hab => integerNodeProjectiveConv.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), integerNodeProjectiveConv.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ h₀ e hχ
  have hL := sum_shifted_range_eq_sum_ioc (fun i => χ (Y i) + χ (Z i)) hq
    fun j hj => by simp [hY.bot j hj, integerNodeProjectiveConv.bot j hj, h₀]
  have hR := sum_shifted_range_eq_sum_ioc (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by omega) fun j hj => by rw [int_convolution_eq_bot_of_large_index integerNodeProjectiveConv (by push_cast at hj; omega), h₀]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← nat_convolution_eq_shifted_int hY integerNodeProjectiveConv] at hR
  linarith
end Int

end Shukta.DiscreteLatticeConvolution

namespace Shukta
open MeasureTheory MetricCone

/-- Integrating a finitely supported integer function at rounded-up grid indices gives the mesh width times its sum. -/
theorem integral_ceil_eq_mesh_mul_sum {δ : ℝ} (hδ : 0 < δ) (f : ℤ → ℝ) (s : Finset ℤ)
    (hf : ∀ i ∉ s, f i = 0) :
    ∫ a : ℝ, f ⌈a / δ⌉ = δ * ∑ i ∈ s, f i := by
  have key : ∀ a : ℝ, f ⌈a / δ⌉ =
      ∑ i ∈ s, (Set.Ioc ((i - 1 : ℝ) * δ) (i * δ)).indicator (fun _ => f i) a := fun a => by
    simp only [Set.indicator_apply, Set.mem_Ioc, ← lt_div_iff₀ hδ, ← div_le_iff₀ hδ,
      ← Int.ceil_eq_iff, Finset.sum_ite_eq]
    split_ifs with h
    exacts [rfl, hf _ h]
  rw [funext key, integral_finset_sum _ fun i _ =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (by rw [sub_mul, one_mul]; linarith), smul_eq_mul]
  ring


namespace IsBoundedGridFiltration
variable {L : Type} [NormalizedCompleteValuedLattice L] {y z : ValuedFiltration L} {δ R R' : ℝ}

theorem step_eq_at_grid_ceil (hy : IsBoundedGridFiltration y δ R) (a : ℝ) : y.step a = y.step ((⌈a / δ⌉ : ℤ) * δ) := by
  rw [hy.1 a, mul_comm]

theorem bounded_int_steps_and_left_eq_top (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R) {r : ℕ} (hr : ⌊R / δ⌋₊ ≤ r) :
    DiscreteLatticeConvolution.IsBoundedStepSequence r (fun j : ℤ => y.step (j * δ)) ∧ y.step ((-r : ℤ) * δ) = ⊤ := by
  have h1 : R / δ < r + 1 := (Nat.lt_floor_add_one _).trans_le (by gcongr)
  have htop : y.step ((-r : ℤ) * δ) = ⊤ := by
    have h2 : (-r : ℤ) ≤ ⌈-R / δ⌉ := by
      rw [Int.le_ceil_iff, neg_div]
      push_cast
      linarith
    refine top_unique ?_
    rw [← hy.2.1, hy.step_eq_at_grid_ceil (-R)]
    exact y.anti (mul_le_mul_of_nonneg_right (Int.cast_le.2 h2) hδ.le)
  refine ⟨⟨fun i j hij => y.anti (mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le),
    fun _ => htop ▸ le_top, fun j hj => hy.2.2 _ ?_⟩, htop⟩
  have h3 : (r : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.2 hj
  rw [gt_iff_lt, ← div_lt_iff₀ hδ]
  linarith

theorem step_inf_le_round_left (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R) (c a : ℝ) : y.step a ⊓ z.step (c - a) ≤
    y.step ((⌈a / δ⌉ : ℤ) * δ) ⊓ z.step (c - (⌈a / δ⌉ : ℤ) * δ) :=
  inf_le_inf (hy.step_eq_at_grid_ceil a).le (z.anti (by linarith [(div_le_iff₀ hδ).1 (Int.le_ceil (a / δ))]))

theorem step_sub_grid_eq_ceil_sub (hδ : 0 < δ) (hz : IsBoundedGridFiltration z δ R') (c : ℝ) (j : ℤ) :
    z.step (c - j * δ) = z.step ((⌈c / δ⌉ - j : ℤ) * δ) := by
  rw [hz.step_eq_at_grid_ceil, sub_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_sub_intCast]

/-- The step of a grid-filtration convolution is the bounded integer convolution at the rounded-up grid index. -/
theorem box_step_eq_int_convolution (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R) (hz : IsBoundedGridFiltration z δ R') (c : ℝ) :
    (y ⊞₂ z).step c =
      DiscreteLatticeConvolution.conv ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉ := by
  have integerNodeProjectiveConv := (hz.bounded_int_steps_and_left_eq_top hδ le_rfl).1.anti
  rw [ValuedFiltration.filtration_box_step]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => Finset.sup_le fun j _ => le_iSup_of_le (j * δ) ?_)
  · obtain ⟨c', h1, h2⟩ := exists_between (show ((⌈c / δ⌉ : ℤ) - 1 : ℝ) * δ < c by
      rw [← lt_div_iff₀ hδ]; linarith [Int.ceil_lt_add_one (c / δ)])
    have hk : ⌈c' / δ⌉ = ⌈c / δ⌉ := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
      exact ⟨h1, h2.le.trans ((div_le_iff₀ hδ).1 (Int.le_ceil _))⟩
    refine (iInf₂_le c' h2).trans (iSup_le fun a => (step_inf_le_round_left hδ hy c' a).trans ?_)
    rw [step_sub_grid_eq_ceil_sub hδ hz, hk]
    exact DiscreteLatticeConvolution.inf_le_bounded_int_convolution (bounded_int_steps_and_left_eq_top hδ hy le_rfl).1 integerNodeProjectiveConv _ _
  · beta_reduce
    rw [step_sub_grid_eq_ceil_sub hδ hz]
    have := Int.ceil_mono (div_le_div_of_nonneg_right (Set.mem_Iio.1 hc').le hδ.le)
    exact inf_le_inf_left _ (integerNodeProjectiveConv (by omega))

end IsBoundedGridFiltration

/-- There is a power of two covering twice the integer part, with its length times one plus its exponent bounded logarithmically. -/
theorem exists_dyadic_length_log_bound {x : ℝ} (hx : 1 ≤ x) :
    ∃ q : ℕ, 2 * ⌊x⌋₊ ≤ 2 ^ q ∧ (2 : ℝ) ^ q * (q + 1) ≤ 24 * x * Real.log (2 * x) := by
  set p := Nat.log 2 ⌊x⌋₊
  have hp : (2 : ℝ) ^ p ≤ x := (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.2 hx).ne' :
    (2 : ℝ) ^ p ≤ ⌊x⌋₊).trans (Nat.floor_le (by linarith))
  have log_node_abs_le_sq : ((p : ℝ) + 1) * Real.log 2 ≤ Real.log (2 * x) := by
    have := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (p + 1) ≤ 2 * x by rw [pow_succ]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  refine ⟨p + 2, ?_, ?_⟩
  · rw [pow_succ]
    have : ⌊x⌋₊ < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    omega
  · have hL : (p : ℝ) + 3 ≤ 6 * Real.log (2 * x) := by
      nlinarith [Real.log_two_gt_d9, p.cast_nonneg (α := ℝ)]
    push_cast
    rw [pow_add]
    nlinarith [mul_le_mul hp hL (by positivity) (by linarith)]


/-- The extended nonnegative sum of prime-indexed values weighted by logarithms of the primes is finite. -/
def IsPrimeLogSummable (f : Nat.Primes → ℝ≥0∞) : Prop :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace IsPrimeLogSummable
variable {f g : Nat.Primes → ℝ≥0∞}

theorem mono (hg : IsPrimeLogSummable g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : IsPrimeLogSummable f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : IsPrimeLogSummable f) (hg : IsPrimeLogSummable g) : IsPrimeLogSummable fun ℓ => f ℓ + g ℓ := by
  simp_all [IsPrimeLogSummable, mul_add, ENNReal.tsum_add]
theorem term_ne_top_of_prime_log_summable (hf : IsPrimeLogSummable f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h =>
  ENNReal.ne_top_of_tsum_ne_top hf ℓ (by
    rw [h, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'])
theorem summable_of_prime_log_weight_bound (hf : IsPrimeLogSummable f) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  ((ENNReal.summable_toReal hf).mul_left c).of_norm_bounded fun ℓ => by
    simpa [abs_mul, mul_assoc, Real.log_natCast_nonneg] using mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end IsPrimeLogSummable

namespace ArithmeticShukta
variable {A : ArithmeticShukta}

variable (A) in
/-- Pairs a global unit-coordinate subspace with a choice of local unit-coordinate subspace at each prime. -/
abbrev AdelicSubspace := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toSubspaceSystem.Sub Unit

instance : IsModularLattice A.AdelicSubspace where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1,
      fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

/-- Pairs a global subspace with its canonical image at every prime. -/
def diagonalLift (S : A.M.Sub Unit) : A.AdelicSubspace := (S, fun ℓ => A.localSubspaceOrderHom ℓ S)

namespace AdelicSubspace
def unitStep (a : A.AdelicSubspace) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ a.1) (a.2 ℓ)

structure IsDiscriminantCoprimePrime (a : A.AdelicSubspace) : Prop where
  word : A.IsGeneratedSubspace a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.localSubspaceOrderHom ℓ a.1
  fin : IsPrimeLogSummable a.unitStep

variable {a b : A.AdelicSubspace}

theorem diagonal_adelic_local_defect_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (diagonalLift S).unitStep ℓ = 0 :=
  (A.pl ℓ).T.rel_eq_zero_of_le le_rfl

theorem diagonal_adelic_subspace_admissible {S : A.M.Sub Unit} (h : A.IsGeneratedSubspace S) : (diagonalLift S).IsDiscriminantCoprimePrime :=
  ⟨h, fun _ => le_rfl, by simp [IsPrimeLogSummable, diagonal_adelic_local_defect_zero]⟩


/-- At each prime, the defects of a join and meet sum to the original defects plus the localization defect of the join. -/
theorem adelic_local_defect_sup_inf (ha : a.IsDiscriminantCoprimePrime) (hb : b.IsDiscriminantCoprimePrime) (ℓ : Nat.Primes) :
    (a ⊔ b).unitStep ℓ + (a ⊓ b).unitStep ℓ =
      a.unitStep ℓ + b.unitStep ℓ + (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (a.1 ⊔ b.1)) (A.localSubspaceOrderHom ℓ a.1 ⊔ A.localSubspaceOrderHom ℓ b.1) := by
  simp only [unitStep, Prod.fst_sup, Prod.snd_sup, Pi.sup_apply, Prod.fst_inf, Prod.snd_inf, Pi.inf_apply]
  rw [(A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) ((A.localSubspaceOrderHom ℓ).mono.le_map_sup _ _), local_subspace_map_inf, add_assoc,
    ← (A.pl ℓ).T.rel_add_eq_sup_add_inf (ha.le ℓ) (hb.le ℓ)]
  exact add_comm _ _

variable (d : ShuktaDegree A)
include d

theorem prime_log_summable_local_join_defect (ha : a.IsDiscriminantCoprimePrime) (hb : b.IsDiscriminantCoprimePrime) :
    IsPrimeLogSummable fun ℓ => (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (a.1 ⊔ b.1)) (A.localSubspaceOrderHom ℓ a.1 ⊔ A.localSubspaceOrderHom ℓ b.1) := by
  simpa [IsPrimeLogSummable, matrixDefectLogSumENNReal, localMatrixDefectENNReal, castIntMatrix, Matrix.fromCols_map, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, A.localization_preserves_direct_sum] using
    d.summable (Matrix.fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) ℤ) _ (isGeneratedSubspace_direct_sum ha.word hb.word)

theorem IsDiscriminantCoprimePrime.join_closed (ha : a.IsDiscriminantCoprimePrime) (hb : b.IsDiscriminantCoprimePrime) :
    (a ⊔ b).IsDiscriminantCoprimePrime ∧ (a ⊓ b).IsDiscriminantCoprimePrime :=
  have h := (ha.fin.add hb.fin).add (prime_log_summable_local_join_defect d ha hb)
  ⟨⟨isGeneratedSubspace_sup ha.word hb.word, fun ℓ => (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.localSubspaceOrderHom ℓ).mono.le_map_sup _ _),
    h.mono fun ℓ => le_self_add.trans_eq (adelic_local_defect_sup_inf ha hb ℓ)⟩,
   ⟨isGeneratedSubspace_inf ha.word hb.word,
    fun ℓ => (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans_eq (local_subspace_map_inf ℓ _ _).symm,
    h.mono fun ℓ => le_add_self.trans_eq (adelic_local_defect_sup_inf ha hb ℓ)⟩⟩

/-- For logarithmically bounded prime weights, the defect sum for the join and meet equals the original defect sums plus the weighted local join losses. -/
theorem weighted_adelic_defect_sup_inf (ha : a.IsDiscriminantCoprimePrime) (hb : b.IsDiscriminantCoprimePrime) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).unitStep ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).unitStep ℓ).toReal =
      ∑' ℓ, w ℓ * (a.unitStep ℓ).toReal + ∑' ℓ, w ℓ * (b.unitStep ℓ).toReal +
        ∑' ℓ, w ℓ * A.localJoinDefect ℓ a.1 b.1 := by
  obtain ⟨⟨-, -, hs⟩, -, -, hi⟩ := ha.join_closed d hb
  have hd := prime_log_summable_local_join_defect d ha hb
  have hd' : Summable fun ℓ => w ℓ * A.localJoinDefect ℓ a.1 b.1 := hd.summable_of_prime_log_weight_bound hw
  refine ((hs.summable_of_prime_log_weight_bound hw).hasSum.add (hi.summable_of_prime_log_weight_bound hw).hasSum).unique ?_
  convert ((ha.fin.summable_of_prime_log_weight_bound hw).hasSum.add (hb.fin.summable_of_prime_log_weight_bound hw).hasSum).add hd'.hasSum
    using 1
  funext ℓ
  have := congrArg ENNReal.toReal (adelic_local_defect_sup_inf ha hb ℓ)
  simp [ENNReal.toReal_add, hs.term_ne_top_of_prime_log_summable, hi.term_ne_top_of_prime_log_summable, ha.fin.term_ne_top_of_prime_log_summable,
    hb.fin.term_ne_top_of_prime_log_summable, hd.term_ne_top_of_prime_log_summable] at this
  rw [localJoinDefect]
  linear_combination w ℓ * this
end AdelicSubspace

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
open DiscreteLatticeConvolution

theorem diagonal_adelic_subspace_bot : diagonalLift (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext local_subspace_map_bot)

theorem monotone_diagonal_adelic_subspace : Monotone (diagonalLift : A.M.Sub Unit → A.AdelicSubspace) := fun _ _ h =>
  ⟨h, fun ℓ => (A.localSubspaceOrderHom ℓ).mono h⟩

theorem bounded_steps_diagonal_adelic (hY : IsBoundedStepSequence r Y) : IsBoundedStepSequence r fun j => diagonalLift (Y j) :=
  ⟨monotone_diagonal_adelic_subspace.comp_antitone hY.anti, fun j => monotone_diagonal_adelic_subspace (hY.top j),
    fun j hj => by rw [hY.bot j hj, diagonal_adelic_subspace_bot]⟩

/-- Convolves the diagonal lifts of two integer-indexed subspace filtrations in the product of the global and prime-local lattices. -/
abbrev adelicStepConvolution (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.AdelicSubspace :=
  conv r (fun j => diagonalLift (Y j)) (fun j => diagonalLift (Z j)) i

theorem adelic_convolution_global_component (i : ℤ) : (adelicStepConvolution r Y Z i).1 = conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp Prod.fst (fun _ _ => rfl) rfl

theorem adelic_convolution_local_component (i : ℤ) (ℓ : Nat.Primes) :
    (adelicStepConvolution r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.localSubspaceOrderHom ℓ (Y j ⊓ Z (i - j)) := by
  rw [adelicStepConvolution, conv,
    Finset.apply_sup_eq_sup_comp (fun a : A.AdelicSubspace => a.2 ℓ) (fun _ _ => rfl) rfl]
  simp only [Function.comp_def, local_subspace_map_inf]
  rfl

theorem adelic_convolution_admissible (d : ShuktaDegree A) (h : ∀ j, A.IsGeneratedSubspace (Y j) ∧ A.IsGeneratedSubspace (Z j)) (i : ℤ) :
    (adelicStepConvolution r Y Z i).IsDiscriminantCoprimePrime := by
  unfold adelicStepConvolution conv
  exact Finset.sup_induction (diagonal_adelic_subspace_bot ▸ AdelicSubspace.diagonal_adelic_subspace_admissible isGeneratedSubspace_bot)
    (fun _ h₁ _ h₂ => (h₁.join_closed d h₂).1)
    fun j _ => ((AdelicSubspace.diagonal_adelic_subspace_admissible (h j).1).join_closed d (AdelicSubspace.diagonal_adelic_subspace_admissible (h (i - j)).2)).2

end ArithmeticShukta

theorem grid_filtration_one_iff_integer_steps {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {y : M.F} {R : ℕ} :
    IsBoundedGridFiltration y 1 R ↔ PolynomialFiltrations.IsBoundedIntegralFiltration y R := by
  simp only [IsBoundedGridFiltration, PolynomialFiltrations.IsBoundedIntegralFiltration, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem IsBoundedGridFiltration.box {L : Type} [NormalizedCompleteValuedLattice L] {y z : ValuedFiltration L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R)
    (hz : IsBoundedGridFiltration z δ R') : IsBoundedGridFiltration (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [box_step_eq_int_convolution hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, ValuedFiltration.filtration_box_step]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [ValuedFiltration.filtration_box_step, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem IsBoundedGridFiltration.intervalIntegral_ite_neg_eq {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R : ℝ} (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.step_eq_at_grid_ceil a))).trans
    (integral_ceil_eq_mesh_mul_sum hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace ArithmeticShukta
variable {A : ArithmeticShukta} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem local_box_defect_nonneg (y z : A.M.F) : 0 ≤ A.localFiltrationBoxDefect ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg




end ArithmeticShukta

namespace ShuktaDegree
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {y z : A.M.F} {δ R : ℝ}
include d
open ArithmeticShukta ArithmeticShukta.AdelicSubspace Finset


/-- Identifies the sum of weighted local box defects with the mesh-scaled sum of weighted step defects. -/
private theorem has_sum_weighted_local_box_defects (hδ : 0 < δ) (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hRightFiltrationGenerated : A.IsFinitelyGeneratedFiltration z) (hy : IsBoundedGridFiltration y δ R) (hz :
    IsBoundedGridFiltration z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.localFiltrationBoxDefect ℓ y z) (δ * ∑ i ∈ Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((adelicStepConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).unitStep
          ℓ).toReal) := by
  convert (hasSum_sum (s := Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((adelic_convolution_admissible (r := ⌊R / δ⌋₊) d (fun j => ⟨hLeftFiltrationGenerated.2 (j * δ), hRightFiltrationGenerated.2 (j * δ)⟩) i).fin.summable_of_prime_log_weight_bound hw).hasSum).mul_left δ using 1
  funext ℓ
  rw [← mul_sum, mul_left_comm]
  congr 1
  have hY := hy.bounded_int_steps_and_left_eq_top hδ le_rfl
  have hZ := hz.bounded_int_steps_and_left_eq_top hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (integral_ceil_eq_mesh_mul_sum hδ (fun i => ((adelicStepConvolution _ _ _ i).unitStep ℓ).toReal) _ fun i hi => ?_)
  · rw [hy.box_step_eq_int_convolution hδ hz, unitStep, adelic_convolution_global_component]
    refine le_antisymm (iInf_le_of_le ((Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.rel_le_rel_of_right_ge _ (Finset.sup_le fun a _ => ?_))
    · rw [sup_image, adelic_convolution_local_component]; simp only [Function.comp_def, hz.step_sub_grid_eq_ceil_sub hδ c]
    · refine ((A.localSubspaceOrderHom ℓ).mono (hy.step_inf_le_round_left hδ c a)).trans ?_
      rw [hz.step_sub_grid_eq_ceil_sub hδ c, local_subspace_map_inf]
      exact (DiscreteLatticeConvolution.inf_le_bounded_int_convolution (bounded_steps_diagonal_adelic hY.1) (bounded_steps_diagonal_adelic hZ.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [mem_Ioc, not_and_or] at hi
  rw [unitStep, adelic_convolution_global_component, (A.pl ℓ).T.rel_eq_zero_of_le, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (hZ.2.symm.trans_le (hZ.1.anti (by omega)))
    rw [adelic_convolution_local_component]
    refine ((A.localSubspaceOrderHom ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [DiscreteLatticeConvolution.int_convolution_eq_bot_of_large_index hZ.1 (by omega), local_subspace_map_bot]
    exact bot_le


theorem summable_prime_log_box_defect (hδ : 0 < δ) (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hRightFiltrationGenerated : A.IsFinitelyGeneratedFiltration z) (hy : IsBoundedGridFiltration y δ R) 
    (hz : IsBoundedGridFiltration z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localFiltrationBoxDefect ℓ y z :=
  (has_sum_weighted_local_box_defects d hδ hLeftFiltrationGenerated hRightFiltrationGenerated hy hz (c := 1) fun _ => by
    simp [abs_of_nonneg, Real.log_natCast_nonneg]).summable

end ShuktaDegree

theorem rat_matrix_denominator_product_pos {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < ratMatrixDenominatorProduct t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos
theorem cast_clear_rat_matrix_denominators {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    castIntMatrix ℚ (clearRatMatrixDenominators t) = (ratMatrixDenominatorProduct t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ ratMatrixDenominatorProduct t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (ratMatrixDenominatorProduct t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [clearRatMatrixDenominators, castIntMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

end Shukta

namespace Shukta.HasRoutingSizeBound
open ArithmeticShukta SubspaceSystem.Sub Matrix
section
variable {ι ι' κ κ' μ : Type}

theorem int_matrix_cast_one [DecidableEq ι] : castIntMatrix ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem int_matrix_cast_zero_rat : castIntMatrix ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem int_matrix_cast_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : castIntMatrix ℚ (s * t) = castIntMatrix ℚ s * castIntMatrix ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem int_matrix_cast_sub_rat (s t : Matrix κ ι ℤ) : castIntMatrix ℚ (s - t) = castIntMatrix ℚ s - castIntMatrix ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem cast_int_smul_matrix_to_rat (q : ℤ) (t : Matrix κ ι ℤ) : castIntMatrix ℚ (q • t) = (q : ℚ) • castIntMatrix ℚ t := by
  ext
  simp [castIntMatrix]

theorem int_matrix_cast_fromCols (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    castIntMatrix ℚ (fromCols t t') = fromCols (castIntMatrix ℚ t) (castIntMatrix ℚ t') := by ext i (j | j) <;> rfl


theorem int_matrix_cast_fromBlocks_diag (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    castIntMatrix ℚ (fromBlocks t 0 0 t') = fromBlocks (castIntMatrix ℚ t) 0 0 (castIntMatrix ℚ t') := by
  ext (i | i) (j | j) <;> simp [castIntMatrix]

theorem int_matrix_cast_rat_injective : Function.Injective (castIntMatrix ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem exists_int_matrix_cast_eq_smul (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ castIntMatrix ℚ u = (q : ℚ) • t :=
    ⟨ratMatrixDenominatorProduct t, clearRatMatrixDenominators t, by exact_mod_cast (rat_matrix_denominator_product_pos t).ne', by rw [cast_clear_rat_matrix_denominators, Int.cast_natCast]⟩

/-- Two rational matrices admit integer representatives after scaling by a common nonzero integer. -/
theorem exists_common_denominator_two_matrices (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ castIntMatrix ℚ u = (q : ℚ) • t ∧ castIntMatrix ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := exists_int_matrix_cast_eq_smul t
  obtain ⟨q', u', hq', hu'⟩ := exists_int_matrix_cast_eq_smul t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [cast_int_smul_matrix_to_rat, hu, hu', smul_smul, mul_comm]

private theorem mem_bot_subspace_iff_eq_zero {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem sum_elim_eq_zero_iff {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem subspace_map_eq_of_action_eq {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {t t' : Matrix κ ι R}
    (h : generated_subspace_action M.W t = generated_subspace_action M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [coe_subspace_map, coe_subspace_map, h])

section Ring
variable {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem action_eq_of_le_difference_kernel (h : X ≤ pullbackTensorValuation (t - t') ⊥) {x} (hx : x ∈ X.1) : generated_subspace_action M.W t x = generated_subspace_action M.W t' x := by
  exact sub_eq_zero.1 <| (generated_subspace_action_sub_apply t t' x).symm.trans <| mem_bot_subspace_iff_eq_zero.1 ((show X.1 ≤ _ from h) hx)

theorem map_eq_of_le_difference_kernel (h : X ≤ pullbackTensorValuation (t - t') ⊥) : X.map t = X.map t' := ext fun y => by
  simp only [mem_subspace_map]
  exact exists_congr fun x => and_congr_right fun hx => by rw [action_eq_of_le_difference_kernel h hx]

theorem inf_kernel_eq_of_le_difference_kernel (h : X ≤ pullbackTensorValuation (t - t') ⊥) : X ⊓ pullbackTensorValuation t ⊥ = X ⊓ pullbackTensorValuation t' ⊥ := ext fun x => by
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspace_pullback, mem_bot_subspace_iff_eq_zero]
  exact and_congr_right fun hx => by rw [action_eq_of_le_difference_kernel h hx]

/-- Projecting the kernel of a concatenated matrix to the right block gives the right subspace restricted to the preimage of the left image. -/
theorem right_projection_from_cols_kernel [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.degree_direct_sum_of_generated X' ⊓ pullbackTensorValuation (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ pullbackTensorValuation t' (X.map t) := ext fun y => by
  simp only [mem_subspace_map, coe_subspace_inf, Submodule.mem_inf, mem_subspace_pullback, mem_subspace_direct_sum, mem_bot_subspace_iff_eq_zero, generated_action_fromCols_apply,
    generated_subspace_action_zero_apply, generated_subspace_action_one_apply, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show generated_subspace_action M.W t (-x) + generated_subspace_action M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

/-- Intersecting the concatenated matrix kernel with the right projection kernel leaves only the kernel of the left block. -/
theorem from_cols_kernel_inf_right_kernel [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.degree_direct_sum_of_generated X' ⊓ pullbackTensorValuation (fromCols t t') ⊥ ⊓ pullbackTensorValuation (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ pullbackTensorValuation t ⊥).degree_direct_sum_of_generated ⊥ := ext fun z => by
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspace_pullback, mem_subspace_direct_sum, mem_bot_subspace_iff_eq_zero, generated_action_fromCols_apply, generated_subspace_action_zero_apply,
    generated_subspace_action_one_apply, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem block_diagonal_kernel_inf_direct_sum (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.degree_direct_sum_of_generated X' ⊓ pullbackTensorValuation (fromBlocks t 0 0 t') ⊥ = (X ⊓ pullbackTensorValuation t ⊥).degree_direct_sum_of_generated (X' ⊓ pullbackTensorValuation t' ⊥) := ext fun z => by
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspace_pullback, mem_subspace_direct_sum, mem_bot_subspace_iff_eq_zero, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply,
    add_zero, zero_add, sum_elim_eq_zero_iff]
  exact and_and_and_comm
end Ring

variable {A : ArithmeticShukta} {S : A.M.Sub ι}

theorem int_image_eq_map_of_cast_smul {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : castIntMatrix ℚ u = q • t)
    (S : A.M.Sub ι) : integerMatrixSubspaceImage u S = S.map t := by
  show S.map (castIntMatrix ℚ u) = _
  rw [h]
  refine le_antisymm (matrix_map_smul_le q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using matrix_map_smul_le q⁻¹ (q • t) S

theorem int_kernel_eq_of_cast_smul {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : castIntMatrix ℚ u = q • t)
    (S : A.M.Sub ι) : integerMatrixKernelPart u S = S ⊓ pullbackTensorValuation t ⊥ := by
  show S ⊓ pullbackTensorValuation (castIntMatrix ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact ext fun x => by simp only [mem_subspace_pullback, mem_bot_subspace_iff_eq_zero, generated_subspace_action_smul_apply, smul_eq_zero, hq, false_or]

theorem int_image_mul_eq_comp (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : integerMatrixSubspaceImage (s * t) S = integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) := by
  show S.map (castIntMatrix ℚ (s * t)) = (S.map (castIntMatrix ℚ t)).map (castIntMatrix ℚ s)
  rw [subspace_map_map_eq_mul, int_matrix_cast_mul]

theorem image_kernel_part_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    integerMatrixSubspaceImage t (integerMatrixKernelPart (s * t) S) = integerMatrixKernelPart s (integerMatrixSubspaceImage t S) := by
  show (S ⊓ pullbackTensorValuation (castIntMatrix ℚ (s * t)) ⊥).map (castIntMatrix ℚ t) = S.map (castIntMatrix ℚ t) ⊓ pullbackTensorValuation (castIntMatrix ℚ s) ⊥
  rw [int_matrix_cast_mul, ← subspace_pullback_pullback_eq_mul, subspace_inf_pullback_map]

theorem kernel_part_kernel_part_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : integerMatrixKernelPart t (integerMatrixKernelPart (s * t) S) = integerMatrixKernelPart t S := by
  have h : pullbackTensorValuation (castIntMatrix ℚ t) (⊥ : A.M.Sub κ) ≤ pullbackTensorValuation (castIntMatrix ℚ (s * t)) ⊥ := by
    rw [int_matrix_cast_mul, ← subspace_pullback_pullback_eq_mul]
    exact subspace_pullback_mono _ bot_le
  show S ⊓ pullbackTensorValuation (castIntMatrix ℚ (s * t)) ⊥ ⊓ pullbackTensorValuation (castIntMatrix ℚ t) ⊥ = S ⊓ pullbackTensorValuation (castIntMatrix ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem action_reindexingPermutationMatrix (e : ι ≃ κ) (x : ι → A.M.W) : generated_subspace_action A.M.W (reindexingPermutationMatrix ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show reindexingPermutationMatrix ℚ e = reindexMatrix ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, reindex_matrix_action_apply]
  rfl

theorem mem_reindexShuktaSubspace_iff {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (reindexShuktaSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (reindexingPermutationMatrix ℚ e)).1 ↔ _
  simp only [mem_subspace_map, action_reindexingPermutationMatrix]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem action_leftBlockProjectionMatrix (x : ι ⊕ κ → A.M.W) : generated_subspace_action A.M.W (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [generated_subspace_action_apply, castIntMatrix, leftBlockProjectionMatrix]

omit [Fintype ι] in
theorem action_rightBlockInclusionMatrix (x : κ → A.M.W) : generated_subspace_action A.M.W (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [generated_subspace_action_apply, castIntMatrix, rightBlockInclusionMatrix]
  | inr j =>
    rw [generated_subspace_action_apply, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [castIntMatrix, rightBlockInclusionMatrix, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [castIntMatrix, rightBlockInclusionMatrix]

omit [Fintype ι] [Fintype κ] in
theorem sum_elim_restrict_blocks {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem left_projection_kernel_eq_embedded_flat (X : A.M.Sub (ι ⊕ κ)) : integerMatrixKernelPart (leftBlockProjectionMatrix ι κ) X = shuktaSubspaceDirectSum ⊥ (flat X) := ext fun x => by
  show x ∈ (X ⊓ pullbackTensorValuation (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).degree_direct_sum_of_generated (pullbackTensorValuation (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ)) X)).1
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspace_pullback, mem_subspace_direct_sum, mem_bot_subspace_iff_eq_zero, action_leftBlockProjectionMatrix, action_rightBlockInclusionMatrix]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, sum_elim_restrict_blocks]

theorem right_inclusion_image_eq_bot_sum (X : A.M.Sub κ) : integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) X = shuktaSubspaceDirectSum ⊥ X := ext fun y => by
  show y ∈ (X.map (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).degree_direct_sum_of_generated X).1
  simp only [mem_subspace_map, action_rightBlockInclusionMatrix, mem_subspace_direct_sum, mem_bot_subspace_iff_eq_zero]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, sum_elim_restrict_blocks]⟩⟩

theorem map_reindex_submatrix (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (reindexShuktaSubspace e S).map (t.submatrix f.symm e.symm) = reindexShuktaSubspace f (S.map t) := by
  show (S.map (reindexingPermutationMatrix ℚ e)).map _ = (S.map t).map (reindexingPermutationMatrix ℚ f)
  rw [subspace_map_map_eq_mul, subspace_map_map_eq_mul]
  refine subspace_map_eq_of_action_eq (LinearMap.ext fun x => ?_) S
  rw [generated_subspace_action_mul, generated_subspace_action_mul, action_reindexingPermutationMatrix, action_reindexingPermutationMatrix, generated_action_submatrix_apply]
  funext k
  simp [Function.comp_def]

theorem reindex_inf_matrix_kernel (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    reindexShuktaSubspace e S ⊓ pullbackTensorValuation (t.submatrix f.symm e.symm) ⊥ = reindexShuktaSubspace e (S ⊓ pullbackTensorValuation t ⊥) := ext fun z => by
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_reindexShuktaSubspace_iff, mem_subspace_pullback, mem_bot_subspace_iff_eq_zero, generated_action_submatrix_apply, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem rank_reindexShuktaSubspace (e : ι ≃ κ) (S : A.M.Sub ι) : RankedSubspaceSystem.subspaceRank (reindexShuktaSubspace e S) = RankedSubspaceSystem.subspaceRank S := by
  have hk : S ⊓ pullbackTensorValuation (reindexingPermutationMatrix ℚ e) ⊥ = ⊥ := ext fun x => by
    simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspace_pullback, mem_bot_subspace_iff_eq_zero, action_reindexingPermutationMatrix]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (reindexingPermutationMatrix ℚ e) S, hk, RankedSubspaceSystem.subspace_rank_bot, add_zero]

variable (d : ShuktaDegree A)

private theorem degree_zero_of_step_entropy_zero {U : A.M.Sub Unit} (h : U ∈ A.generatingFiltrationSteps)
    (h' : Real.binEntropy (RankedSubspaceSystem.subspaceRank U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (isGeneratedSubspace_of_mem_gen h)) (by simpa [h'] using d.step U h)

theorem degree_eq_of_reindex_mem_iff (e : ι ≃ κ) (hS : A.IsGeneratedSubspace S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = reindexShuktaSubspace e S from ext fun x => by rw [h, mem_reindexShuktaSubspace_iff]]
  exact d.reindex e S hS

theorem shukta_degree_of_is_empty [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := ext fun x => iff_of_true (all _ _) (all _ _)
  have h := degree_eq_of_reindex_mem_iff d (Equiv.sumEmpty ι ι) (isGeneratedSubspace_direct_sum isGeneratedSubspace_bot isGeneratedSubspace_bot) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.degree_direct_sum_of_generated _ _ isGeneratedSubspace_bot isGeneratedSubspace_bot, ← hS] at h
  linarith

theorem degree_indexed_direct_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.IsGeneratedSubspace (S j)) →
    d.deg (indexedSubspaceProduct S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.IsGeneratedSubspace (S j)) →
      d.deg (indexedSubspaceProduct S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [degree_eq_of_reindex_mem_iff d ((Equiv.refl ι).prodCongr e) (isGeneratedSubspace_pi_subspace fun a => hS (e a)) fun x => by
        simp only [mem_indexed_subspace_product]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [shukta_degree_of_is_empty]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [degree_eq_of_reindex_mem_iff d e (isGeneratedSubspace_direct_sum (isGeneratedSubspace_pi_subspace fun a => hS (some a)) (hS none)) fun x => by
        simp only [mem_indexed_subspace_product, mem_subspace_direct_sum, Option.forall]
        exact and_comm,
      d.degree_direct_sum_of_generated _ _ (isGeneratedSubspace_pi_subspace fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem degree_unit_direct_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsGeneratedSubspace (U j)) : d.deg (PolynomialFiltrations.coordinateProduct U) = ∑ j, d.deg (U j) := by
  rw [degree_eq_of_reindex_mem_iff d (Equiv.punitProd ι) (isGeneratedSubspace_pi_subspace h) fun x => by rw [PolynomialFiltrations.mem_coordinate_product_iff, mem_indexed_subspace_product]; rfl,
    degree_indexed_direct_sum d ι U h]

theorem shukta_degree_bot : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← PolynomialFiltrations.coordinate_product_bot (J := ι), degree_unit_direct_sum d fun _ => isGeneratedSubspace_bot]
  exact Finset.sum_eq_zero fun _ _ =>
    degree_zero_of_step_entropy_zero d (bot_mem_generating_filtration_steps A) (by simp [RankedSubspaceSystem.subspace_rank_bot])

end
section
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : ArithmeticShukta} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem local_matrix_defect_eq_of_kernel_le (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ pullbackTensorValuation (castIntMatrix ℚ t - castIntMatrix ℚ t') ⊥) :
    A.localMatrixDefectENNReal ℓ t S = A.localMatrixDefectENNReal ℓ t' S := by
  have e := A.loc_int_kernel_part_eq ℓ (t - t') S
  rw [show integerMatrixKernelPart (t - t') S = S from inf_eq_left.2 (by rwa [int_matrix_cast_sub_rat])] at e
  simp only [localMatrixDefectENNReal]
  rw [map_eq_of_le_difference_kernel h, map_eq_of_le_difference_kernel (inf_eq_left.1 e.symm)]

private theorem from_cols_image_eq_left_of_image_le {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : integerMatrixSubspaceImage t' S' ≤ integerMatrixSubspaceImage t S) :
    integerMatrixSubspaceImage (fromCols t t') (shuktaSubspaceDirectSum S S') = integerMatrixSubspaceImage t S := by
  simp only [integerMatrixSubspaceImage, int_matrix_cast_fromCols, matrix_map_direct_sum_fromCols]
  exact sup_eq_left.2 h

private theorem right_projection_kernel_eq_of_image_le [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : integerMatrixSubspaceImage t' S' ≤ integerMatrixSubspaceImage t S) :
    integerMatrixSubspaceImage (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (integerMatrixKernelPart (fromCols t t') (shuktaSubspaceDirectSum S S')) = S' := by
  simp only [integerMatrixSubspaceImage, integerMatrixKernelPart, int_matrix_cast_fromCols, int_matrix_cast_zero_rat, int_matrix_cast_one, right_projection_from_cols_kernel]
  exact inf_eq_left.2 (matrix_map_le_iff_le_comap.1 h)

/-- The local defect of the left block splits into the concatenated matrix defect and a right projection defect on its kernel. -/
theorem local_defect_from_cols_of_image_le [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : integerMatrixSubspaceImage t' S' ≤ integerMatrixSubspaceImage t S) :
    A.localMatrixDefectENNReal ℓ t S = A.localMatrixDefectENNReal ℓ (fromCols t t') (shuktaSubspaceDirectSum S S') +
      A.localMatrixDefectENNReal ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (integerMatrixKernelPart (fromCols t t') (shuktaSubspaceDirectSum S S')) := by
  simp only [localMatrixDefectENNReal, from_cols_image_eq_left_of_image_le h, right_projection_kernel_eq_of_image_le h]
  rw [A.loc_int_kernel_part_eq, A.localization_preserves_direct_sum, right_projection_from_cols_kernel, matrix_map_direct_sum_fromCols, (A.pl ℓ).T.rel_eq_rel_inf_right]
  have hle : map t (A.localSubspaceOrderHom ℓ S) ⊔ map t' (A.localSubspaceOrderHom ℓ S') ≤ A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage t S) :=
    sup_le (A.local_matrix_image_le ℓ t S) ((A.local_matrix_image_le ℓ t' S').trans ((A.localSubspaceOrderHom ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem matrix_log_defect_congr_local {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.localMatrixDefectENNReal ℓ t S = A.localMatrixDefectENNReal ℓ t' S') :
    A.matrixDefectLogSum t S = A.matrixDefectLogSum t' S' := by simp only [matrixDefectLogSum, localMatrixDefectReal_eq_toReal, h]

theorem matrix_log_defect_zero_of_local_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.localMatrixDefectENNReal ℓ t S = 0) : A.matrixDefectLogSum t S = 0 := by
  simp [matrixDefectLogSum, localMatrixDefectReal_eq_toReal, h]

theorem matrix_log_defect_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.matrixDefectLogSum t S = 0 :=
  matrix_log_defect_zero_of_local_zero fun ℓ => localMatrixDefect_eq_zero_of_left_inv ℓ h S

/-- Sums extended nonnegative prime-indexed values weighted by the logarithms of their primes. -/
def primeWeightedLogSum (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ





variable (d : ShuktaDegree A)
include d

theorem matrix_log_defect_add_eq_local_sum (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.matrixDefectLogSum t S + A.matrixDefectLogSum t' S' = (primeWeightedLogSum fun ℓ => A.localMatrixDefectENNReal ℓ t S + A.localMatrixDefectENNReal ℓ t' S').toReal := by
  have e : (primeWeightedLogSum fun ℓ => A.localMatrixDefectENNReal ℓ t S + A.localMatrixDefectENNReal ℓ t' S') = A.matrixDefectLogSumENNReal t S + A.matrixDefectLogSumENNReal t' S' :=
    by simp only [primeWeightedLogSum, matrixDefectLogSumENNReal, mul_add, ENNReal.tsum_add]
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), eq_of_dual_action_on_basis (d.summable t S hS),
    eq_of_dual_action_on_basis (d.summable t' S' hS')]

theorem matrix_log_defect_eq_add_of_local_eq {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.IsGeneratedSubspace X) (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.localMatrixDefectENNReal ℓ u X = A.localMatrixDefectENNReal ℓ t S + A.localMatrixDefectENNReal ℓ t' S') : A.matrixDefectLogSum u X = A.matrixDefectLogSum t S + A.matrixDefectLogSum t' S' := by
  rw [matrix_log_defect_add_eq_local_sum d hS hS', eq_of_dual_action_on_basis (d.summable u X hX)]
  simp only [matrixDefectLogSumENNReal, primeWeightedLogSum, h]

theorem matrix_defect_log_sum_smul (hS : A.IsGeneratedSubspace S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.matrixDefectLogSum (q • t) S = A.matrixDefectLogSum t S + RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q)
  rw [eq_of_dual_action_on_basis (d.summable (q • t) S hS), matrixDefectLogSum_smul_eq_add hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, eq_of_dual_action_on_basis (d.summable t S hS)]


/-- Relates the defect of a composite to the component defects by including the defect on the composite kernel. -/
theorem matrix_log_defect_comp_with_kernel (hS : A.IsGeneratedSubspace S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.matrixDefectLogSum (s * t) S + A.matrixDefectLogSum t (integerMatrixKernelPart (s * t) S) = A.matrixDefectLogSum s (integerMatrixSubspaceImage t S) + A.matrixDefectLogSum t S := by
  have loc : ∀ ℓ, A.localMatrixDefectENNReal ℓ (s * t) S + A.localMatrixDefectENNReal ℓ t (integerMatrixKernelPart (s * t) S) =
      A.localMatrixDefectENNReal ℓ s (integerMatrixSubspaceImage t S) + A.localMatrixDefectENNReal ℓ t S := fun ℓ => by
    rw [← localMatrixDefect_mul_add_ker_eq ℓ s t S, ← image_kernel_part_mul]
    rfl
  rw [matrix_log_defect_add_eq_local_sum d hS (isGeneratedSubspace_int_kernel_part _ hS), matrix_log_defect_add_eq_local_sum d (isGeneratedSubspace_map _ hS) hS]
  simp only [loc]

theorem local_action_preserves_height_origin (hS : A.IsGeneratedSubspace S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.integerMatrixDegreeDefect S (q • t) = d.integerMatrixDegreeDefect S t + RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [int_image_eq_map_of_cast_smul hq' (cast_int_smul_matrix_to_rat q t) S, int_kernel_eq_of_cast_smul hq' (cast_int_smul_matrix_to_rat q t) S, matrix_defect_log_sum_smul d hS hq t]
  ring

theorem positiveTerm_defect_and_rel_scale {t t' : Matrix κ ι ℤ} (h : S ≤ pullbackTensorValuation (castIntMatrix ℚ t - castIntMatrix ℚ t') ⊥) : d.integerMatrixDegreeDefect S t = d.integerMatrixDegreeDefect S t' := by
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [show integerMatrixKernelPart t S = integerMatrixKernelPart t' S from inf_kernel_eq_of_le_difference_kernel h, show integerMatrixSubspaceImage t S = integerMatrixSubspaceImage t' S from map_eq_of_le_difference_kernel h,
    matrix_log_defect_congr_local fun ℓ => local_matrix_defect_eq_of_kernel_le ℓ h]

theorem int_degree_defect_zero_of_image_bot {t : Matrix κ ι ℤ} (h : integerMatrixSubspaceImage t S = ⊥) : d.integerMatrixDegreeDefect S t = 0 := by
  have hk : integerMatrixKernelPart t S = S := inf_eq_left.2 (matrix_map_le_iff_le_comap.1 h.le)
  have ht : A.matrixDefectLogSum t S = 0 := matrix_log_defect_zero_of_local_zero fun ℓ =>
    (A.pl ℓ).T.rel_eq_zero_of_le (((congrArg (A.localSubspaceOrderHom ℓ) h).trans (local_subspace_map_bot ℓ)).le.trans bot_le)
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [hk, h, ht, shukta_degree_bot d]
  ring

theorem defect_eq_comap_add_map_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.integerMatrixDegreeDefect S t = d.deg S - d.deg (integerMatrixSubspaceImage t S) := by
  have hk : integerMatrixKernelPart t S = ⊥ := by
    simp only [integerMatrixKernelPart, matrix_comap_bot_of_left_inverse (s := castIntMatrix ℚ s) (by rw [← int_matrix_cast_mul, h, int_matrix_cast_one]), inf_bot_eq]
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [hk, shukta_degree_bot d, matrix_log_defect_zero_of_left_inverse h]
  ring

theorem int_degree_defect_block_diagonal (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.integerMatrixDegreeDefect (shuktaSubspaceDirectSum S S') (fromBlocks t 0 0 t') = d.integerMatrixDegreeDefect S t + d.integerMatrixDegreeDefect S' t' := by
  unfold ShuktaDegree.integerMatrixDegreeDefect
  simp only [integerMatrixKernelPart, integerMatrixSubspaceImage, int_matrix_cast_fromBlocks_diag, block_diagonal_kernel_inf_direct_sum, matrix_map_direct_sum_fromBlocks]
  rw [d.degree_direct_sum_of_generated _ _ hS hS', d.degree_direct_sum_of_generated _ _ (isGeneratedSubspace_int_kernel_part _ hS) (isGeneratedSubspace_int_kernel_part _ hS'),
    d.degree_direct_sum_of_generated _ _ (isGeneratedSubspace_map _ hS) (isGeneratedSubspace_map _ hS'),
    matrix_log_defect_eq_add_of_local_eq d (isGeneratedSubspace_direct_sum hS hS') hS hS' fun ℓ => localMatrixDefect_fromBlocks_diag ℓ t t' S S']
  ring

theorem int_degree_defect_reindex (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.IsGeneratedSubspace S) (t : Matrix κ ι ℤ) :
    d.integerMatrixDegreeDefect (reindexShuktaSubspace e S) (t.submatrix f.symm e.symm) = d.integerMatrixDegreeDefect S t := by
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [show integerMatrixKernelPart (t.submatrix f.symm e.symm) (reindexShuktaSubspace e S) = reindexShuktaSubspace e (integerMatrixKernelPart t S) from reindex_inf_matrix_kernel e f (castIntMatrix ℚ t) S,
    show integerMatrixSubspaceImage (t.submatrix f.symm e.symm) (reindexShuktaSubspace e S) = reindexShuktaSubspace f (integerMatrixSubspaceImage t S) from map_reindex_submatrix e f (castIntMatrix ℚ t) S,
    d.reindex e S hS, d.reindex e _ (isGeneratedSubspace_int_kernel_part t hS), d.reindex f _ (isGeneratedSubspace_map _ hS),
    matrix_log_defect_congr_local fun ℓ => localMatrixDefect_submatrix_reindex ℓ e f t S]



/-- The integer degree defect of a composite satisfies the composition identity with a correction on the composite kernel. -/
theorem int_degree_defect_comp_with_kernel (hS : A.IsGeneratedSubspace S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.integerMatrixDegreeDefect S (s * t) + d.integerMatrixDegreeDefect (integerMatrixKernelPart (s * t) S) t = d.integerMatrixDegreeDefect S t + d.integerMatrixDegreeDefect (integerMatrixSubspaceImage t S) s := by
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [kernel_part_kernel_part_mul, image_kernel_part_mul, int_image_mul_eq_comp]
  linarith [matrix_log_defect_comp_with_kernel d hS s t]

/-- When the right image lies in the left image, the concatenated matrix defect is the left defect minus the kernel projection defect. -/
theorem int_degree_defect_from_cols_of_image_le [DecidableEq ι'] (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : integerMatrixSubspaceImage t' S' ≤ integerMatrixSubspaceImage t S) :
    d.integerMatrixDegreeDefect (shuktaSubspaceDirectSum S S') (fromCols t t') = d.integerMatrixDegreeDefect S t -
      d.integerMatrixDegreeDefect (integerMatrixKernelPart (fromCols t t') (shuktaSubspaceDirectSum S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hSecondaryComparison : integerMatrixKernelPart (fromCols (0 : Matrix ι' ι ℤ) 1) (integerMatrixKernelPart (fromCols t t') (shuktaSubspaceDirectSum S S')) = shuktaSubspaceDirectSum (integerMatrixKernelPart t S) ⊥ := by
    simp only [integerMatrixKernelPart, int_matrix_cast_fromCols, int_matrix_cast_zero_rat, int_matrix_cast_one, from_cols_kernel_inf_right_kernel]
  have e := matrix_log_defect_eq_add_of_local_eq d hS (isGeneratedSubspace_direct_sum hS hS') (isGeneratedSubspace_int_kernel_part _ (isGeneratedSubspace_direct_sum hS hS')) fun ℓ => local_defect_from_cols_of_image_le ℓ h
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [hSecondaryComparison, from_cols_image_eq_left_of_image_le h, right_projection_kernel_eq_of_image_le h, d.degree_direct_sum_of_generated _ _ hS hS', d.degree_direct_sum_of_generated _ _ (isGeneratedSubspace_int_kernel_part t hS) (isGeneratedSubspace_bot), shukta_degree_bot d]
  linarith

end
section
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']


theorem matrix_log_row_support_le {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    matrixLogRowSupport g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold matrixLogRowSupport
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem mul_log_le_mul_log_twice_nat {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ mulLogTwiceNat m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mulLogTwiceNat]
  · unfold mulLogTwiceNat
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem mul_log_two_le_mul_log_twice_nat (m : ℕ) : m * Real.log 2 ≤ mulLogTwiceNat m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mulLogTwiceNat]
  · exact mul_log_le_mul_log_twice_nat two_pos (by norm_cast; omega)

theorem log_int_matrix_max_abs_le {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (intMatrixMaxAbs g) ≤ Real.log q := by
  rcases (intMatrixMaxAbs g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : ArithmeticShukta} (d : ShuktaDegree A) {S S' : A.M.Sub ι}

/-- A scaled integer left inverse gives a defect bound by rank times log entry size plus logarithmic row support. -/
theorem int_degree_defect_le_of_scaled_inverse [DecidableEq ι] (hS : A.IsGeneratedSubspace S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.integerMatrixDegreeDefect S g ≤ RankedSubspaceSystem.subspaceRank S * Real.log q + matrixLogRowSupport g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have hKernelCondition : integerMatrixKernelPart g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := mod_cast hc
    rw [← kernel_part_kernel_part_mul s g S, hs, int_kernel_eq_of_cast_smul hc' (t := 1) (by rw [cast_int_smul_matrix_to_rat, int_matrix_cast_one]) S,
      subspace_pullback_one, inf_bot_eq]
    exact bot_inf_eq _
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [hKernelCondition, shukta_degree_bot]
  linarith [d.integerMatrixSubspaceImage g S hS hinj, mul_le_mul_of_nonneg_left (log_int_matrix_max_abs_le hq) (RankedSubspaceSystem.subspace_rank_nonneg S)]

theorem int_degree_defect_left_projection_le {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsGeneratedSubspace X) :
    d.integerMatrixDegreeDefect X (leftBlockProjectionMatrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold ShuktaDegree.integerMatrixDegreeDefect
  rw [left_projection_kernel_eq_embedded_flat, d.degree_direct_sum_of_generated _ _ (SubspaceSystem.IsGeneratedSubspace.bot ι) (isGeneratedSubspace_comap _ hX), shukta_degree_bot, zero_add]
  linarith [d.cut X hX]

theorem int_degree_defect_smul_right_inclusion (hS : A.IsGeneratedSubspace S) {q : ℤ} (hq : q ≠ 0) :
    d.integerMatrixDegreeDefect S (q • rightBlockInclusionMatrix κ ι) = RankedSubspaceSystem.subspaceRank S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (rightBlockInclusionMatrix κ ι)ᵀ * rightBlockInclusionMatrix κ ι = 1 := by
    ext i j
    simp [rightBlockInclusionMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [local_action_preserves_height_origin d hS hq, defect_eq_comap_add_map_split d hsplit, right_inclusion_image_eq_bot_sum, d.degree_direct_sum_of_generated _ _ (SubspaceSystem.IsGeneratedSubspace.bot κ) hS, shukta_degree_bot]
  simp [shuktaSubspaceDirectSum, RankedSubspaceSystem.subspace_rank_direct_sum, RankedSubspaceSystem.subspace_rank_bot]

/-- Bounds the integer matrix degree defect by image rank times the logarithmic entry bound plus a dimension-dependent error. -/
theorem degree_defect_le_of_entry_bound (hS : A.IsGeneratedSubspace S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.integerMatrixDegreeDefect S t ≤ RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log q + 2 * mulLogTwiceNat (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := mod_cast hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := int_degree_defect_comp_with_kernel d hS (leftBlockProjectionMatrix κ ι) g
  rw [show leftBlockProjectionMatrix κ ι * g = t by ext k i; simp [g, leftBlockProjectionMatrix, Matrix.mul_apply]] at hmul
  have hKernelCondition : d.integerMatrixDegreeDefect (integerMatrixKernelPart t S) g = RankedSubspaceSystem.subspaceRank (integerMatrixKernelPart t S) * Real.log q := by
    rw [positiveTerm_defect_and_rel_scale d (t' := (q : ℤ) • rightBlockInclusionMatrix κ ι), int_degree_defect_smul_right_inclusion d (isGeneratedSubspace_int_kernel_part t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (mem_subspace_bot_iff.1 (mem_subspace_inf_iff.1 hx).2)
      refine mem_subspace_pullback.2 (mem_subspace_bot_iff.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, generated_subspace_action_apply, rightBlockInclusionMatrix, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S)
  have hrows := matrix_log_row_support_le (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have hAuxiliaryUpperBound := int_degree_defect_left_projection_le d (isGeneratedSubspace_map (castIntMatrix ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows hAuxiliaryUpperBound
  linarith [int_degree_defect_le_of_scaled_inverse d hS hq' hs hg, mul_log_two_le_mul_log_twice_nat (Fintype.card ι + Fintype.card κ),
    mul_log_le_mul_log_twice_nat (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

end
end Shukta.HasRoutingSizeBound

namespace Shukta
open MeasureTheory Set ProbabilityTheory MetricCone

theorem mul_log_twice_nat_nonneg (m : ℕ) : 0 ≤ mulLogTwiceNat m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem monotone_log_size_bound : Monotone mulLogTwiceNat := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [mulLogTwiceNat] using mul_log_twice_nat_nonneg b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)

namespace ShuktaDegree
open ArithmeticShukta HasRoutingSizeBound SubspaceSystem.Sub
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem shukta_degree_bot : d.deg (⊥ : A.M.Sub ι) = 0 := HasRoutingSizeBound.shukta_degree_bot d
theorem shukta_degree_top : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← PolynomialFiltrations.coordinate_product_top (J := ι), degree_unit_direct_sum d fun _ => isGeneratedSubspace_top]
  refine Finset.sum_eq_zero fun _ _ => degree_zero_of_step_entropy_zero d (top_mem_generating_filtration_steps A) ?_
  simp [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, A.mass]
theorem degree_indexed_direct_sum {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsGeneratedSubspace (S j)) :
    d.deg (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := HasRoutingSizeBound.degree_indexed_direct_sum d J S h

private theorem rat_matrix_denominator_ne_zero_rat (t : Matrix κ ι ℚ) : (ratMatrixDenominatorProduct t : ℚ) ≠ 0 :=
  mod_cast (rat_matrix_denominator_product_pos t).ne'
private theorem rat_matrix_denominator_ne_zero_int (t : Matrix κ ι ℚ) : (ratMatrixDenominatorProduct t : ℤ) ≠ 0 :=
  mod_cast (rat_matrix_denominator_product_pos t).ne'

private theorem cast_mul_clear_matrix_denominators (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : castIntMatrix ℚ (clearRatMatrixDenominators s * clearRatMatrixDenominators t) = ((ratMatrixDenominatorProduct s * ratMatrixDenominatorProduct t : ℤ) : ℚ) • (s * t) := by
  rw [int_matrix_cast_mul, cast_clear_rat_matrix_denominators, cast_clear_rat_matrix_denominators, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

/-- Computes a rational matrix defect from that of a nonzero integer multiple by subtracting the rank-scaled logarithmic correction. -/
theorem rat_degree_defect_of_int_clearance (hS : A.IsGeneratedSubspace S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : castIntMatrix ℚ t' = (q : ℚ) • t) :
    d.rationalMatrixDegreeDefect S t = d.integerMatrixDegreeDefect S t' - RankedSubspaceSystem.subspaceRank (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • clearRatMatrixDenominators t = (ratMatrixDenominatorProduct t : ℤ) • t' := int_matrix_cast_rat_injective <| by
    rw [cast_int_smul_matrix_to_rat, cast_int_smul_matrix_to_rat, cast_clear_rat_matrix_denominators, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.integerMatrixDegreeDefect S) key
  rw [local_action_preserves_height_origin d hS hq, local_action_preserves_height_origin d hS (rat_matrix_denominator_ne_zero_int t), int_image_eq_map_of_cast_smul (rat_matrix_denominator_ne_zero_rat t) (cast_clear_rat_matrix_denominators t),
    int_image_eq_map_of_cast_smul (by exact_mod_cast hq) h] at v
  simp only [Int.cast_natCast, Nat.abs_cast] at v
  unfold rationalMatrixDegreeDefect
  linarith
theorem rat_degree_defect_int_cast (hS : A.IsGeneratedSubspace S) (t : Matrix κ ι ℤ) : d.rationalMatrixDegreeDefect S (castIntMatrix ℚ t) = d.integerMatrixDegreeDefect S t := by
  rw [d.rat_degree_defect_of_int_clearance hS one_ne_zero (t' := t) (by simp)]
  simp
theorem rat_degree_defect_smul (hS : A.IsGeneratedSubspace S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.rationalMatrixDegreeDefect S (q • t) = d.rationalMatrixDegreeDefect S t + RankedSubspaceSystem.subspaceRank (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := exists_int_matrix_cast_eq_smul t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : castIntMatrix ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [cast_int_smul_matrix_to_rat, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.rat_degree_defect_of_int_clearance hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.rat_degree_defect_of_int_clearance hS hr hu, local_action_preserves_height_origin d hS hn,
    int_image_eq_map_of_cast_smul (by exact_mod_cast hr) hu, matrix_map_unit_smul (Ne.isUnit hq)]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def, abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem rat_degree_defect_one [DecidableEq ι] (hS : A.IsGeneratedSubspace S) : d.rationalMatrixDegreeDefect S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← int_matrix_cast_one, d.rat_degree_defect_int_cast hS, HasRoutingSizeBound.defect_eq_comap_add_map_split d (s := 1) (Matrix.one_mul _)]
  simp only [ArithmeticShukta.integerMatrixSubspaceImage, int_matrix_cast_one, subspace_map_one, sub_self]
theorem rat_degree_defect_zero_of_image_bot (hS : A.IsGeneratedSubspace S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.rationalMatrixDegreeDefect S t = 0 := by
  unfold rationalMatrixDegreeDefect
  rw [h, RankedSubspaceSystem.subspace_rank_bot, int_degree_defect_zero_of_image_bot d (by rw [int_image_eq_map_of_cast_smul (rat_matrix_denominator_ne_zero_rat t) (cast_clear_rat_matrix_denominators t)]; exact h)]; simp
theorem rat_degree_defect_eq_of_kernel_le (hS : A.IsGeneratedSubspace S) {t t' : Matrix κ ι ℚ} (h : S ≤ SubspaceSystem.Sub.pullbackTensorValuation (t - t') ⊥) :
    d.rationalMatrixDegreeDefect S t = d.rationalMatrixDegreeDefect S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_denominator_two_matrices t t'
  rw [d.rat_degree_defect_of_int_clearance hS hq hu, d.rat_degree_defect_of_int_clearance hS hq hu', map_eq_of_le_difference_kernel h, positiveTerm_defect_and_rel_scale d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, matrix_comap_unit_smul (Ne.isUnit (by exact_mod_cast hq))]
theorem rat_degree_defect_block_diagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S') (Matrix.fromBlocks t 0 0 t') = d.rationalMatrixDegreeDefect S t + d.rationalMatrixDegreeDefect S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_denominator_two_matrices t t'
  have hb : castIntMatrix ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [int_matrix_cast_fromBlocks_diag, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.rat_degree_defect_of_int_clearance (isGeneratedSubspace_direct_sum hS hS') hq hb, d.rat_degree_defect_of_int_clearance hS hq hu, d.rat_degree_defect_of_int_clearance hS' hq hu',
    int_degree_defect_block_diagonal d hS hS', shuktaSubspaceDirectSum, matrix_map_direct_sum_fromBlocks, RankedSubspaceSystem.subspace_rank_direct_sum]
  ring
theorem rat_degree_defect_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.IsGeneratedSubspace S)
    (t : Matrix κ ι ℚ) : d.rationalMatrixDegreeDefect (reindexShuktaSubspace e S) (t.submatrix f.symm e.symm) = d.rationalMatrixDegreeDefect S t := by
  obtain ⟨q, u, hq, hu⟩ := exists_int_matrix_cast_eq_smul t
  have hp : castIntMatrix ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.rat_degree_defect_of_int_clearance (isGeneratedSubspace_map _ hS) hq hp, d.rat_degree_defect_of_int_clearance hS hq hu, int_degree_defect_reindex d e f hS, map_reindex_submatrix,
    rank_reindexShuktaSubspace]
/-- Rational degree defects obey a composition identity with a correction from the restriction to the composite kernel. -/
theorem rat_degree_defect_comp_with_kernel (hS : A.IsGeneratedSubspace S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.rationalMatrixDegreeDefect S (s * t) + d.rationalMatrixDegreeDefect (S ⊓ SubspaceSystem.Sub.pullbackTensorValuation (s * t) ⊥) t = d.rationalMatrixDegreeDefect S t + d.rationalMatrixDegreeDefect (S.map t : A.M.Sub κ) s := by
  have hc := cast_mul_clear_matrix_denominators s t
  have hProductCondition := mul_ne_zero (rat_matrix_denominator_ne_zero_int s) (rat_matrix_denominator_ne_zero_int t)
  have v := int_degree_defect_comp_with_kernel d hS (clearRatMatrixDenominators s) (clearRatMatrixDenominators t)
  rw [int_kernel_eq_of_cast_smul (by exact_mod_cast hProductCondition) hc S, int_image_eq_map_of_cast_smul (rat_matrix_denominator_ne_zero_rat t) (cast_clear_rat_matrix_denominators t)] at v
  rw [d.rat_degree_defect_of_int_clearance hS hProductCondition hc, d.rat_degree_defect_of_int_clearance (isGeneratedSubspace_inf hS (isGeneratedSubspace_comap _ isGeneratedSubspace_bot)) (rat_matrix_denominator_ne_zero_int t)
    (cast_clear_rat_matrix_denominators t), d.rat_degree_defect_of_int_clearance hS (rat_matrix_denominator_ne_zero_int t) (cast_clear_rat_matrix_denominators t),
    d.rat_degree_defect_of_int_clearance (isGeneratedSubspace_map _ hS) (rat_matrix_denominator_ne_zero_int s) (cast_clear_rat_matrix_denominators s)]
  have hl := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel s (S.map t : A.M.Sub κ)
  rw [subspace_map_map_eq_mul, ← subspace_inf_pullback_map, subspace_pullback_pullback_eq_mul] at hl
  rw [← subspace_map_map_eq_mul]
  rw [← subspace_map_map_eq_mul] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast rat_matrix_denominator_ne_zero_rat s) (by exact_mod_cast rat_matrix_denominator_ne_zero_rat t)]
  linear_combination v + Real.log (ratMatrixDenominatorProduct t) * hl
/-- Computes the concatenated rational defect using the left defect and the right projection on the kernel when the right image is contained. -/
theorem rat_degree_defect_from_cols_image_le [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S') (Matrix.fromCols t t') = d.rationalMatrixDegreeDefect S t -
      d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S' ⊓ SubspaceSystem.Sub.pullbackTensorValuation (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_denominator_two_matrices t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : castIntMatrix ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [int_matrix_cast_fromCols, hu, hu']
    ext i j
    cases j <;> simp
  have hDirectSumGenerated := isGeneratedSubspace_direct_sum hS hS'
  have v := int_degree_defect_from_cols_of_image_le d hS hS' (t := u) (t' := u')
    (by rw [int_image_eq_map_of_cast_smul hq' hu, int_image_eq_map_of_cast_smul hq' hu']; exact h)
  rw [int_kernel_eq_of_cast_smul hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = castIntMatrix ℚ (Matrix.fromCols 0 1) by
      rw [int_matrix_cast_fromCols, int_matrix_cast_zero_rat, int_matrix_cast_one],
    d.rat_degree_defect_int_cast (isGeneratedSubspace_inf hDirectSumGenerated (isGeneratedSubspace_comap _ isGeneratedSubspace_bot)), d.rat_degree_defect_of_int_clearance hDirectSumGenerated hq hc,
    d.rat_degree_defect_of_int_clearance hS hq hu, v, shuktaSubspaceDirectSum, matrix_map_direct_sum_fromCols, sup_eq_left.2 h]
  ring

/-- Bounds a rational matrix degree defect using its entry bound and the dimensions. -/
theorem rat_degree_defect_le_of_entry_bound (hS : A.IsGeneratedSubspace S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : HasBoundedRatMatrixEntries t N) :
    d.rationalMatrixDegreeDefect S t ≤ RankedSubspaceSystem.subspaceRank (M := A.M) (S.map t) * Real.log N + 2 * mulLogTwiceNat (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.rat_degree_defect_zero_of_image_bot hS h0, h0, RankedSubspaceSystem.subspace_rank_bot, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (mul_log_twice_nat_nonneg _)
  have hD : (0 : ℝ) < ratMatrixDenominatorProduct t := by exact_mod_cast rat_matrix_denominator_product_pos t
  have hSupportEntropySum : ∀ k i, ((clearRatMatrixDenominators t k i).natAbs : ℝ) ≤ ratMatrixDenominatorProduct t * N := fun k i => by
    have e : ((clearRatMatrixDenominators t k i : ℚ) : ℝ) = (ratMatrixDenominatorProduct t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (cast_clear_rat_matrix_denominators t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(ratMatrixDenominatorProduct t : ℝ) * N⌋₊ ≠ 0 := fun hScalarSignOrAnnihilation => h0 <| by
    have hz : clearRatMatrixDenominators t = 0 := by ext k i; simpa [hScalarSignOrAnnihilation] using Nat.le_floor (hSupportEntropySum k i)
    have := cast_clear_rat_matrix_denominators t
    rw [hz, int_matrix_cast_zero_rat] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (rat_matrix_denominator_ne_zero_rat t)]
    exact subspace_map_zero S
  have hle := degree_defect_le_of_entry_bound d hS hq (t := clearRatMatrixDenominators t) fun k i => Nat.le_floor (hSupportEntropySum k i)
  rw [int_image_eq_map_of_cast_smul (rat_matrix_denominator_ne_zero_rat t) (cast_clear_rat_matrix_denominators t)] at hle
  have log_node_abs_le_sq : Real.log ⌊(ratMatrixDenominatorProduct t : ℝ) * N⌋₊ ≤ Real.log (ratMatrixDenominatorProduct t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold rationalMatrixDegreeDefect
  nlinarith [mul_le_mul_of_nonneg_left log_node_abs_le_sq (RankedSubspaceSystem.subspace_rank_nonneg (M := A.M) (S.map t : A.M.Sub κ))]
theorem relTendsto_sup_left (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := Matrix.fromBlocks 1 1 0 1
  have hX := isGeneratedSubspace_direct_sum hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := Matrix.fromBlocks 1 (-1) 0 1
  have hsu : s * u = 1 := by simp [s, u, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hpu : leftBlockProjectionMatrix ι ι * u = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [u, leftBlockProjectionMatrix, Matrix.mul_apply]
  have hI := d.integerMatrixSubspaceImage u _ hX fun v w h => by simpa [Matrix.mulVec_mulVec, hsu] using congrArg s.mulVec h
  have hsup := mul_le_mul_of_nonneg_left (log_int_matrix_max_abs_le (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;> simp [u, h]) (RankedSubspaceSystem.subspace_rank_nonneg (shuktaSubspaceDirectSum S S'))
  have hrows := matrix_log_row_support_le (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have hC := d.cut _ (isGeneratedSubspace_map (castIntMatrix ℚ u) hX)
  have hD := matrix_log_defect_comp_with_kernel d hX (leftBlockProjectionMatrix ι ι) u
  simp only [hpu, matrix_log_defect_zero_of_left_inverse hsu, add_zero] at hD
  rw [matrix_log_defect_zero_of_left_inverse hsu, d.degree_direct_sum_of_generated _ _ hS hS'] at hI
  have hL : leftProjectionSubspace (ArithmeticShukta.integerMatrixSubspaceImage u (shuktaSubspaceDirectSum S S')) = S ⊔ S' := by
    unfold leftProjectionSubspace ArithmeticShukta.integerMatrixSubspaceImage shuktaSubspaceDirectSum
    rw [subspace_map_map_eq_mul, ← int_matrix_cast_mul, hpu, int_matrix_cast_fromCols, int_matrix_cast_one, matrix_map_direct_sum_fromCols, subspace_map_one, subspace_map_one]
  have hact : ∀ x, generated_subspace_action A.M.W (castIntMatrix ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i)) fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, generated_subspace_action_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hF : flat (ArithmeticShukta.integerMatrixSubspaceImage u (shuktaSubspaceDirectSum S S')) = S ⊓ S' := by
    refine subspace_eq_of_mem_iff fun y => ?_
    simp only [flat, ArithmeticShukta.integerMatrixSubspaceImage, shuktaSubspaceDirectSum, mem_subspace_pullback, mem_subspace_map, mem_subspace_inf_iff, mem_subspace_direct_sum, action_rightBlockInclusionMatrix, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, hL, hF] at hrows hC hsup
  have h23 : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num), ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have e : A.matrixDefectLogSum (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (shuktaSubspaceDirectSum S S') = ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' := by
    simp only [matrixDefectLogSum, localJoinDefect_eq_fromCols_defect]
  linarith [mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

/-- A bounded scaled left inverse yields a lower bound for the rational degree defect in terms of rank and logarithmic scale. -/
private theorem rat_degree_defect_ge_of_scaled_inverse {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsGeneratedSubspace S) {l : Matrix (Fin (e + 1)) (Fin e) ℚ} {t : Matrix (Fin e) (Fin (e + 1)) ℚ} {c : ℚ}
    (hc : c ≠ 0) (h : t * l = c ^ (e + 1) • 1) (ht : HasBoundedRatMatrixEntries t (|(c : ℝ)| ^ e)) {x : ℝ} (hx : x = Real.log |(c : ℝ)|) :
    RankedSubspaceSystem.subspaceRank S * x - 2 * mulLogTwiceNat (2 * e + 1) ≤ d.rationalMatrixDegreeDefect S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.rat_degree_defect_comp_with_kernel hS t l
  rw [h, d.rat_degree_defect_smul hS _ hce, d.rat_degree_defect_one hS, subspace_map_one, matrix_comap_unit_smul (Ne.isUnit hce),
    subspace_pullback_one, inf_bot_eq, d.rat_degree_defect_zero_of_image_bot isGeneratedSubspace_bot (subspace_map_bot _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.rat_degree_defect_le_of_entry_bound (isGeneratedSubspace_map l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [subspace_map_map_eq_mul, h, matrix_map_unit_smul (Ne.isUnit hce), subspace_map_one, Real.log_pow, Fintype.card_fin, Fintype.card_fin,
    show e + 1 + e = 2 * e + 1 by ring] at hle
  subst hx
  push_cast at hm hle
  nlinarith

private theorem abs_mixed_pow_le_of_abs_le {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b + 1 = e) :
    |((α * ((-β) ^ a * α ^ b) : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := mod_cast h
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, ← he]
  calc _ ≤ |(α : ℝ)| * (|(α : ℝ)| ^ a * |(α : ℝ)| ^ b) := by gcongr
    _ = _ := by ring

private theorem height_eq_log_larger_coordinate {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

/-- Bounds the degree defect of the matrix attached to a coprime pair below by rank times height minus a dimension error. -/
theorem degree_defect_ge_projective_height {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsGeneratedSubspace S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    RankedSubspaceSystem.subspaceRank S * ht p - 2 * mulLogTwiceNat (2 * e + 1) ≤ d.rationalMatrixDegreeDefect S (PolynomialFiltrations.linearPolynomialMulMatrix (p.2 : ℚ) (-p.1) e) := by
  rcases le_total |p.1| |p.2| with h | h
  · exact d.rat_degree_defect_ge_of_scaled_inverse hS (t := (p.2 : ℚ) • PolynomialFiltrations.alphaScaledLeftInverse (p.2 : ℚ) (-p.1) e) (c := p.2) (by rintro h0; simp_all [not_isCoprime_zero_zero])
      (by rw [Matrix.smul_mul, PolynomialFiltrations.linear_mul_alpha_left_inverse_mul, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, PolynomialFiltrations.alphaScaledLeftInverse, smul_eq_mul]
        split_ifs
        exacts [abs_mixed_pow_le_of_abs_le (by rw [abs_neg]; exact_mod_cast h) (by omega), by simp])
      (by simpa using height_eq_log_larger_coordinate h (Or.inl ⟨rfl, rfl⟩))
  · exact d.rat_degree_defect_ge_of_scaled_inverse hS (t := (-(p.1 : ℚ)) • PolynomialFiltrations.betaScaledLeftInverse (p.2 : ℚ) (-p.1) e) (c := -p.1) (by rintro h0; simp_all [not_isCoprime_zero_zero])
      (by rw [Matrix.smul_mul, PolynomialFiltrations.linear_mul_beta_left_inverse_mul, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, PolynomialFiltrations.betaScaledLeftInverse, smul_eq_mul]
        split_ifs
        exacts [abs_mixed_pow_le_of_abs_le (by rw [abs_neg]; exact_mod_cast h) (by omega), by simp])
      (by simpa using height_eq_log_larger_coordinate h (Or.inr ⟨rfl, rfl⟩))

end ShuktaDegree

namespace IsBoundedGridFiltration
variable {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R R' : ℝ}

theorem has_bounded_filtration_support (hy : IsBoundedGridFiltration y δ R) : y.HasPrimeSupportInClosedInterval R :=
  ⟨fun _ ha ↦ top_unique (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem grid_filtration_radius_mono (hy : IsBoundedGridFiltration y δ R) (h : R ≤ R') : IsBoundedGridFiltration y δ R' :=
  ⟨hy.1, hy.has_bounded_filtration_support.low _ (by linarith), fun a _ ↦ hy.2.2 a (by linarith)⟩

theorem grid_filtration_floor_radius (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R) : IsBoundedGridFiltration y δ (⌊R / δ⌋₊ * δ) := by
  have h := hy.bounded_int_steps_and_left_eq_top hδ le_rfl
  exact ⟨hy.1, by simpa using h.2, fun a ha ↦ (hy.step_eq_at_grid_ceil a).trans (h.1.bot _ (Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])))⟩

theorem finite_range_of_finite_dependence (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ ↦ y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h | h
  · exact .inl (hy.has_bounded_filtration_support.low a h)
  rcases le_or_gt a R with h' | h'
  · exact .inr (.inr ⟨_, ⟨Int.ceil_mono (div_le_div_of_nonneg_right h.le hδ.le), Int.ceil_mono (div_le_div_of_nonneg_right h' hδ.le)⟩, (hy.1 a).symm⟩)
  · exact .inr (.inl (hy.2.2 a h'))

end IsBoundedGridFiltration

namespace ValuedFiltration
variable {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R : ℝ}

theorem grid_filtration_of_round_and_shift (hδ : 0 < δ) (hR : y.HasPrimeSupportInClosedInterval R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    IsBoundedGridFiltration ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) δ (R + 2 * δ) := by
  refine ⟨fun a ↦ by simp [hδ.ne'], hR.low _ ?_, fun a ha ↦ hR.high _ ?_⟩ <;> simp only [step_translate_levels, step_discretize_levels, sub_neg_eq_add, add_sub_cancel_right]
  · nlinarith [Int.ceil_lt_add_one (-(R + 2 * δ) / δ), mul_div_cancel₀ (-(R + 2 * δ)) hδ.ne', hθ.2]
  · nlinarith [Int.le_ceil (a / δ), mul_div_cancel₀ a hδ.ne', hθ.1]

/-- Some grid offset gives a rounded filtration whose integral of a nonnegative step functional is bounded by the original integral. -/
theorem exists_rounding_integral_le (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.discretizeLevels δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range hy
  have gi := integrable_apply_step_of_finite_range hy χ h₀ h₁
  obtain ⟨K, hK⟩ := Archimedean.arch (R + 2 * δ) hδ
  have T : ∀ m ≥ (-K : ℤ), ∑ i ∈ Finset.Ioc (-K : ℤ) m, ∫ θ in 0..δ, χ (y.step (θ + δ * i)) = ∫ x in δ * (-K + 1 : ℤ)..δ * (m + 1 : ℤ), χ (y.step x) :=
    Int.leInduction (by simp) fun n hn ih ↦ by
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hn, Finset.sum_insert (by simp), ih, add_comm, intervalIntegral.integral_comp_add_right (fun x ↦ χ (y.step x)), zero_add, intervalIntegral.integral_add_adjacent_intervals gi.intervalIntegrable gi.intervalIntegrable]
      push_cast; ring_nf
  obtain ⟨θ, hθ, h⟩ := exists_le_setAverage (s := Ico 0 δ) (by simp [hδ]) (by simp) (integrable_finsetSum (Finset.Ioc (-K : ℤ) K) fun i _ ↦ gi.comp_add_right (δ * i)).integrableOn
  rw [setAverage_eq, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_finsetSum fun i _ ↦ (gi.comp_add_right _).intervalIntegrable, T K (by omega), Real.volume_real_Ico_of_le hδ.le, sub_zero, smul_eq_mul, le_inv_mul_iff₀ hδ] at h
  have e := (grid_filtration_of_round_and_shift hδ hR hθ).intervalIntegral_ite_neg_eq hδ χ h₀ h₁ (by simpa using hK)
  use θ, hθ
  rw [← integral_add_right_eq_self _ θ]
  simp [hδ.ne'] at e ⊢
  exact e ▸ h.trans ((intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (by simp) hδ.le)).trans_le (setIntegral_le_integral gi (ae_of_all _ hχ)))
end ValuedFiltration

namespace ShuktaDegree
open ArithmeticShukta ArithmeticShukta.AdelicSubspace Finset
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {y z : A.M.F} {δ R : ℝ}
include d

/-- A grid convolution integral bounds the input integrals and weighted local defect sum up to a logarithmic modularity error. -/
theorem grid_box_integral_lower_bound (hδ : 0 < δ) (hR : δ ≤ R) (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hRightFiltrationGenerated : A.IsFinitelyGeneratedFiltration z) (hy : IsBoundedGridFiltration y δ R)
    (hz : IsBoundedGridFiltration z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.IsGeneratedSubspace S → A.IsGeneratedSubspace S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.localFiltrationBoxDefect ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hy' := hy.grid_filtration_floor_radius hδ
  have hz' := hz.grid_filtration_floor_radius hδ
  rw [hy'.intervalIntegral_ite_neg_eq hδ χ h₀ h₁ le_rfl, hz'.intervalIntegral_ite_neg_eq hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').intervalIntegral_ite_neg_eq hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  push_cast
  obtain ⟨q, hq, hq'⟩ := exists_dyadic_length_log_bound ((one_le_div hδ).2 hR)
  have hY := hy.bounded_int_steps_and_left_eq_top hδ le_rfl
  have hZ := hz.bounded_int_steps_and_left_eq_top hδ le_rfl
  have hD : ∀ S, χ (diagonalLift S).1 - ∑' ℓ, w ℓ * ((diagonalLift S).unitStep ℓ).toReal = χ S := fun S => by
    simp [diagonal_adelic_local_defect_zero]; rfl
  have key := DiscreteLatticeConvolution.int_convolution_sum_lower_bound (bounded_steps_diagonal_adelic hY.1)
    (bounded_steps_diagonal_adelic hZ.1) hq (congrArg diagonalLift (hY.2.trans hZ.2.symm))
    IsDiscriminantCoprimePrime (fun j => ⟨diagonal_adelic_subspace_admissible (hLeftFiltrationGenerated.2 _), diagonal_adelic_subspace_admissible (hRightFiltrationGenerated.2 _)⟩)
    (fun _ _ ha hb => (ha.join_closed d hb).1) (fun _ _ ha hb => (ha.join_closed d hb).2)
    (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.unitStep ℓ).toReal) (by rw [← diagonal_adelic_subspace_bot, hD, h₀]) e
    fun a b ha hb => by
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith [weighted_adelic_defect_sup_inf d ha hb hw, hχ a.1 b.1 ha.word hb.word]
  simp only [hD, sum_sub_distrib, adelic_convolution_global_component] at key
  simp only [hy.box_step_eq_int_convolution hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast,
    (has_sum_weighted_local_box_defects d hδ hLeftFiltrationGenerated hRightFiltrationGenerated hy hz hw).tsum_eq]
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e := by
    rw [← mul_div_assoc]; field_simp
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le he)]

end ShuktaDegree

theorem cast_int_left_inverse {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : castIntMatrix R s * castIntMatrix R t = 1 :=
  Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem cast_int_reindexing_permutation {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : castIntMatrix R (reindexingPermutationMatrix ℤ e) = reindexingPermutationMatrix R e := by
  ext k i; by_cases h : e i = k <;> simp [castIntMatrix, reindexingPermutationMatrix, h]

theorem int_permutation_symm_mul {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : reindexingPermutationMatrix ℤ e.symm * reindexingPermutationMatrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [reindexingPermutationMatrix, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [reindexingPermutationMatrix, Matrix.one_apply, hij, eq_comm]


namespace ArithmeticShukta
variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem int_kernel_part_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    integerMatrixKernelPart t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← generated_subspace_action_mul, cast_int_left_inverse ℚ h, generated_subspace_action_one_apply] using
    congrArg (generated_subspace_action A.M.W (castIntMatrix ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem local_subspace_point_value_bot (n : A.X ℓ) : A.localSubspacePointValue ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [localSubspacePointValue, local_subspace_map_bot]; exact (A.pl ℓ).T.lattice_degree_bot n.pt.2

theorem local_point_value_top_of_zero_defect {n : A.X ℓ} (hn : (A.pl ℓ).integerMatrixDegreeDefect n = 0) : A.localSubspacePointValue ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [localSubspacePointValue, local_subspace_map_top, (A.pl ℓ).T.lattice_degree_base_pow n.pt.2, show (A.pl ℓ).T.toShiftedLatticeSystem.integerMatrixDegreeDefect n.pt.1 = 0 from hn, mul_zero]

theorem local_point_value_direct_sum (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.localSubspacePointValue ℓ (shuktaSubspaceDirectSum S S') n = A.localSubspacePointValue ℓ S n + A.localSubspacePointValue ℓ S' n := by
  rw [localSubspacePointValue, localSubspacePointValue, localSubspacePointValue, shuktaSubspaceDirectSum, A.localization_preserves_direct_sum]; exact ClosedSubspaceSystem.lattice_degree_direct_sum_add (A.local_image_pure_and_rank_eq ℓ S).1 (A.local_image_pure_and_rank_eq ℓ S').1 n.pt.2

theorem local_point_value_image_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.localSubspacePointValue ℓ (integerMatrixSubspaceImage t S) n = A.localSubspacePointValue ℓ S n := by
  rw [localSubspacePointValue, localSubspacePointValue, loc_int_image_of_left_inv ℓ h]; exact ClosedSubspaceSystem.lattice_degree_map_of_left_inverse h (A.local_image_pure_and_rank_eq ℓ S).1 n.pt.2

theorem local_point_value_reindex (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.localSubspacePointValue ℓ (reindexShuktaSubspace e S) n = A.localSubspacePointValue ℓ S n := by
  classical
  rw [reindexShuktaSubspace, ← cast_int_reindexing_permutation]; exact local_point_value_image_of_left_inverse ℓ (int_permutation_symm_mul e) S n

theorem local_point_value_unit_direct_sum (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.localSubspacePointValue ℓ (PolynomialFiltrations.coordinateProduct U) n = ∑ j, A.localSubspacePointValue ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.localSubspacePointValue ℓ (PolynomialFiltrations.coordinateProduct U) n = ∑ j, A.localSubspacePointValue ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show PolynomialFiltrations.coordinateProduct U = reindexShuktaSubspace e (PolynomialFiltrations.coordinateProduct (U ∘ e)) by rw [SubspaceAlgebra.reindex_box_subspace_eq]; congr 1; funext b; simp, local_point_value_reindex, ih]
    exact e.sum_comp (fun b => A.localSubspacePointValue ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), SubspaceAlgebra.coordinate_product_bot, local_subspace_point_value_bot]; simp
  · intro α _ ih U
    rw [show PolynomialFiltrations.coordinateProduct U = reindexShuktaSubspace (Equiv.optionEquivSumPUnit α).symm (PolynomialFiltrations.coordinateProduct (Sum.elim (U ∘ some) fun _ => U none))
      by rw [SubspaceAlgebra.reindex_box_subspace_eq]; congr 1; funext o; cases o <;> rfl, local_point_value_reindex, SubspaceAlgebra.box_subspace_sum_elim, local_point_value_direct_sum, ih,
      SubspaceAlgebra.coordinate_product_unit_const, Fintype.sum_option, add_comm]
    rfl

theorem local_filtration_value_eq_integral {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).integerMatrixDegreeDefect n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.localSubspacePointValue ℓ (y.step a) n := by
  rw [(A.pl ℓ).busemann_eq_integral_on_degree_zero y hy n hn]; simp only [localSubspacePointValue, A.local_order_hom_eq_realization]

theorem local_defect_eq_join_defect [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (shuktaSubspaceDirectSum S S') =
      (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (S ⊔ S')) (A.localSubspaceOrderHom ℓ S ⊔ A.localSubspaceOrderHom ℓ S') := by
  simp [localMatrixDefectENNReal, castIntMatrix, Matrix.fromCols_map, Matrix.map_one, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, A.localization_preserves_direct_sum]

/-- The sum of local point values for a join and meet bounds the original sum after subtracting the local join defect. -/
theorem local_point_value_sup_inf_ge (d : ShuktaDegree A) {S S' : A.M.Sub ι} (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') (n : A.X ℓ) :
    A.localSubspacePointValue ℓ S n + A.localSubspacePointValue ℓ S' n - A.localJoinDefect ℓ S S' ≤ A.localSubspacePointValue ℓ (S ⊔ S') n + A.localSubspacePointValue ℓ (S ⊓ S') n := by
  classical
  simpa only [localSubspacePointValue, localJoinDefect, local_subspace_map_inf] using (A.pl ℓ).T.lattice_degree_add_le_of_sup_le (A.local_image_pure_and_rank_eq ℓ S).1 (A.local_image_pure_and_rank_eq ℓ S').1
    (A.local_image_pure_and_rank_eq ℓ (S ⊔ S')).1 (sup_le ((A.localSubspaceOrderHom ℓ).monotone le_sup_left) ((A.localSubspaceOrderHom ℓ).monotone le_sup_right))
    (by rw [← local_defect_eq_join_defect]; exact localMatrixDefect_ne_top_of_logSum ℓ (d.summable _ _ (isGeneratedSubspace_direct_sum hS hS'))) n.pt.2


theorem reduce_bounded_grid_filtration (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : IsBoundedGridFiltration y δ R) : IsBoundedGridFiltration (A.reduceFiltration P y) δ R :=
  ⟨fun a => by simp only [reduceFiltration_step_eq, hy.1 a], by rw [reduceFiltration_step_eq, hy.2.1, red_top_eq_top],
    fun a ha => by rw [reduceFiltration_step_eq, hy.2.2 a ha, red_bot_eq_bot]⟩

end ArithmeticShukta

private lemma neg_mul_log_le_one_sub {x : ℝ} (hx : 0 ≤ x) : -x * Real.log x ≤ 1 - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
    have e : x * (1 - x⁻¹) = x - 1 := by field_simp
    linarith

theorem bin_entropy_le_two_mul_sqrt {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    Real.binEntropy q ≤ 2 * √q := by
  have hs := Real.sqrt_nonneg q
  have hsq : √q * √q = q := Real.mul_self_sqrt h₀
  have e1 := neg_mul_log_le_one_sub hs
  rw [Real.log_sqrt h₀] at e1
  have e2 := neg_mul_log_le_one_sub (sub_nonneg.2 h₁)
  have h := mul_le_mul_of_nonneg_left e1 hs
  have hFirstDerivedBound : -q * Real.log q = 2 * (√q * (-√q * (Real.log q / 2))) := by
    linear_combination (Real.log q) * hsq
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  nlinarith

/-- The fourth moment of the standard real Gaussian measure. -/
def standardGaussianFourthMoment : ℝ := ∫ z, z ^ 4 ∂gaussianReal 0 1

theorem gaussian_tail_mul_fourth_pow_le (σ b : ℝ) {s : Set ℝ} (hs : ∀ z ∈ s, |b| ≤ |σ * z|) :
    b ^ 4 * (gaussianReal 0 1).real s ≤ σ ^ 4 * standardGaussianFourthMoment := by
  have h4 : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 4
  have hint : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) :=
    (h4.integrable_norm_pow (by norm_num)).congr
      (ae_of_all _ fun z => by simp [Real.norm_eq_abs, (by decide : Even 4).pow_abs])
  have hsub : s ⊆ {z | b ^ 4 ≤ σ ^ 4 * z ^ 4} := fun z hz => by
    simpa [abs_mul, mul_pow, (by decide : Even 4).pow_abs] using
      pow_le_pow_left₀ (abs_nonneg b) (hs z hz) 4
  calc b ^ 4 * (gaussianReal 0 1).real s
      ≤ b ^ 4 * (gaussianReal 0 1).real {z | b ^ 4 ≤ σ ^ 4 * z ^ 4} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
    _ ≤ ∫ z, σ ^ 4 * z ^ 4 ∂gaussianReal 0 1 := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun z => by positivity) (hint.const_mul (σ ^ 4)) (b ^ 4)
    _ = σ ^ 4 * standardGaussianFourthMoment := by rw [integral_const_mul]; rfl

private lemma gaussian_event_entropy_mul_sq_le {σ b : ℝ} {s : Set ℝ} (hs : ∀ z ∈ s, |b| ≤ |σ * z|) :
    Real.binEntropy ((gaussianReal 0 1).real s) * b ^ 2 ≤ 2 * √standardGaussianFourthMoment * σ ^ 2 := by
  have h := Real.sqrt_le_sqrt (gaussian_tail_mul_fourth_pow_le σ b hs)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show b ^ 4 = (b ^ 2) ^ 2 by ring, show σ ^ 4 = (σ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
  have hH := bin_entropy_le_two_mul_sqrt (q := (gaussianReal 0 1).real s)
    measureReal_nonneg measureReal_le_one
  nlinarith [mul_le_mul_of_nonneg_right hH (sq_nonneg b)]

theorem gaussian_tail_entropy_mul_sq_le (σ b : ℝ) :
    Real.binEntropy (gaussianTailProb σ b) * b ^ 2 ≤ 2 * √standardGaussianFourthMoment * σ ^ 2 := by
  rcases le_or_gt 0 b with hb | hb
  · exact gaussian_event_entropy_mul_sq_le fun z (hz : b ≤ σ * z) => by
      rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hz)]
  · have hm : MeasurableSet {z : ℝ | b ≤ σ * z} :=
      measurableSet_le measurable_const (measurable_id.const_mul σ)
    rw [show gaussianTailProb σ b = 1 - (gaussianReal 0 1).real {z : ℝ | b ≤ σ * z}ᶜ by
      rw [measureReal_compl hm, probReal_univ, gaussianTailProb]; ring, Real.binEntropy_one_sub]
    refine gaussian_event_entropy_mul_sq_le fun z hz => ?_
    have hz : σ * z < b := not_le.1 hz
    rw [abs_of_neg hb, abs_of_neg (hz.trans hb)]; linarith

/-- A shifted Gaussian tail entropy is bounded by a scaled Cauchy envelope when the thresholds differ by at most the mesh width. -/
theorem gaussian_entropy_le_cauchy_envelope {σ δ a b : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ) (h : |b - a| ≤ δ) :
    Real.binEntropy (gaussianTailProb σ b) ≤ (3 + 4 * √standardGaussianFourthMoment) * (1 + (a / (σ + δ)) ^ 2)⁻¹ := by
  have hEntropyEstimate := gaussian_tail_entropy_mul_sq_le σ b
  set H := Real.binEntropy (gaussianTailProb σ b)
  have hOriginOrSign : 0 ≤ H := Real.binEntropy_nonneg measureReal_nonneg measureReal_le_one
  have hSizeComparedToOne : H ≤ 1 := Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])
  have hSecondComparisonInequality : (b - a) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have ha : a ^ 2 ≤ 2 * b ^ 2 + 2 * δ ^ 2 := by nlinarith [sq_nonneg (2 * b - a)]
  have h3 : σ ^ 2 ≤ (σ + δ) ^ 2 := by nlinarith
  have key : H * a ^ 2 ≤ (2 + 4 * √standardGaussianFourthMoment) * (σ + δ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ha hOriginOrSign, mul_le_mul_of_nonneg_right hSizeComparedToOne (sq_nonneg δ),
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg standardGaussianFourthMoment)]
  have hq : H * (a / (σ + δ)) ^ 2 ≤ 2 + 4 * √standardGaussianFourthMoment := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]; exact key
  rw [le_mul_inv_iff₀ (by positivity)]; linarith

theorem integrable_scaled_cauchy_kernel {s : ℝ} (hs : 0 < s) :
    Integrable fun a : ℝ => (1 + (a / s) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_div hs.ne'

theorem integral_scaled_cauchy_kernel {s : ℝ} (hs : 0 < s) :
    ∫ a : ℝ, (1 + (a / s) ^ 2)⁻¹ = s * Real.pi := by
  rw [Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) s, integral_univ_inv_one_add_sq,
    abs_of_pos hs, smul_eq_mul]

namespace ShuktaDegree
open ArithmeticShukta
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem tsum_neg_single_prime (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' localPrime, (if localPrime = ℓ then (-1 : ℝ) else 0) * X localPrime = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp

theorem integrable_degree_of_generated_filtration (h : A.IsFinitelyGeneratedFiltration y) : Integrable fun a => d.deg (y.step a) :=
  ValuedFiltration.integrable_apply_step_of_finite_range h.1 (fun S => d.deg S) d.shukta_degree_bot d.shukta_degree_top
theorem filtration_degree_nonneg (h : A.IsFinitelyGeneratedFiltration y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem filtration_degree_action_eq (g : finiteRenamingGroup RichIndex) (h : A.IsFinitelyGeneratedFiltration y) : d.D (A.toFilteredSubspaceSystem.actOnFiltration g y) = d.D y := by
  simp only [D, FilteredSubspaceSystem.filtration_action_step, d.act g _ (h.2 _)]

include d in
/-- The local value of a grid convolution bounds the sum of the input values minus the local box defect. -/
theorem local_box_value_ge_add_sub_defect (hδ : 0 < δ) (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hRightFiltrationGenerated : A.IsFinitelyGeneratedFiltration z) (hy : IsBoundedGridFiltration y δ R) (hz : IsBoundedGridFiltration z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).integerMatrixDegreeDefect n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.localFiltrationBoxDefect ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.grid_box_integral_lower_bound hδ (le_max_right R δ) hLeftFiltrationGenerated hRightFiltrationGenerated (hy.grid_filtration_radius_mono (le_max_left R δ))
    (hz.grid_filtration_radius_mono (le_max_left R δ)) (fun S => A.localSubspacePointValue ℓ S n) (ArithmeticShukta.local_subspace_point_value_bot ℓ n) (ArithmeticShukta.local_point_value_top_of_zero_defect ℓ hn)
    (fun localPrime => if localPrime = ℓ then -1 else 0) (1 / Real.log 2) (fun localPrime => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [tsum_neg_single_prime, mul_zero, sub_zero] at key
    rw [ArithmeticShukta.local_filtration_value_eq_integral ℓ hLeftFiltrationGenerated.1 hn, ArithmeticShukta.local_filtration_value_eq_integral ℓ hRightFiltrationGenerated.1 hn,
      ArithmeticShukta.local_filtration_value_eq_integral ℓ (hLeftFiltrationGenerated.box hRightFiltrationGenerated).1 hn]
    linarith
  · split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact Real.log_le_log two_pos (mod_cast localPrime.2.two_le)
    · rw [abs_zero]
      positivity
  · simp only [tsum_neg_single_prime]
    linarith [ArithmeticShukta.local_point_value_sup_inf_ge ℓ d hS hS' n]

variable (ν : PrimeLocalPointFamily A) {S : A.M.Sub ι}
include d in
theorem local_matrix_defect_at_point_nonneg (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.IsGeneratedSubspace S) (n : A.X ℓ) :
    0 ≤ A.localMatrixDefectAtPoint ℓ t S n := by
  have hK : (A.pl ℓ).T.IsSaturatedSubspace (A.localSubspaceOrderHom ℓ S ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) := by
    rw [← ArithmeticShukta.loc_int_kernel_part_eq]
    exact (A.local_image_pure_and_rank_eq ℓ _).1
  have := (A.pl ℓ).T.lattice_degree_le_kernel_add_target (n := n.pt.1) t (A.local_image_pure_and_rank_eq ℓ S).1 hK (A.local_image_pure_and_rank_eq ℓ (ArithmeticShukta.integerMatrixSubspaceImage t S)).1
    (A.local_matrix_image_le ℓ t S) (ArithmeticShukta.localMatrixDefect_ne_top_of_logSum ℓ (d.summable t S hS)) n.pt.2
  rw [← ArithmeticShukta.loc_int_kernel_part_eq] at this
  simp only [ArithmeticShukta.localMatrixDefectAtPoint, ArithmeticShukta.localSubspacePointValue, ArithmeticShukta.localMatrixDefectReal]
  linarith
/-- The integer matrix degree defect controls the adjusted degree change across kernel and image plus losses at primes outside the point support. -/
theorem adjusted_degree_split_with_local_defect (t : Matrix κ ι ℤ) (hS : A.IsGeneratedSubspace S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.localPointAdjustedDegree ν S - d.localPointAdjustedDegree ν (integerMatrixKernelPart t S) - d.localPointAdjustedDegree ν (ArithmeticShukta.integerMatrixSubspaceImage t S) + ∑ ℓ ∈ s, Real.log ℓ * A.localMatrixDefectReal ℓ t S ≤
      d.integerMatrixDegreeDefect S t := by
  have hsum := summable_log_mul_localMatrixDefect (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (log_prime_nonneg ℓ) (by rw [localMatrixDefectReal_eq_toReal]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.local_matrix_defect_at_point_nonneg ℓ t hS (ν.n ℓ)) (log_prime_nonneg ℓ)
  simp only [localMatrixDefectAtPoint, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [localPointAdjustedDegree, integerMatrixDegreeDefect, matrixDefectLogSum] at h1 ⊢
  linarith
theorem adjusted_subspace_degree_trivial (S : A.M.Sub ι) : d.localPointAdjustedDegree (PrimeLocalPointFamily.triv A) S = d.deg S := by
  simp [localPointAdjustedDegree, PrimeLocalPointFamily.triv]
theorem adjusted_filtration_degree_trivial (y : A.M.F) : d.localPointAdjustedFiltrationDegree (PrimeLocalPointFamily.triv A) y = d.D y := by
  simp [localPointAdjustedFiltrationDegree, PrimeLocalPointFamily.triv]
theorem adjusted_subspace_degree_bot : d.localPointAdjustedDegree ν (⊥ : A.M.Sub ι) = 0 := by
  simp [localPointAdjustedDegree, shukta_degree_bot, local_subspace_point_value_bot]
theorem adjusted_subspace_degree_top : d.localPointAdjustedDegree ν (⊤ : A.M.Sub ι) = 0 := by
  simp [localPointAdjustedDegree, shukta_degree_top, local_point_value_top_of_zero_defect _ (ν.integerMatrixDegreeDefect _)]
theorem defect_eq_comap_add_map_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.IsGeneratedSubspace S) :
    d.integerMatrixDegreeDefect S t = d.localPointAdjustedDegree ν S - d.localPointAdjustedDegree ν (ArithmeticShukta.integerMatrixSubspaceImage t S) := by
  simp [integerMatrixDegreeDefect, localPointAdjustedDegree, int_kernel_part_bot_of_left_inverse h, shukta_degree_bot, local_point_value_image_of_left_inverse _ h, matrixDefectLogSum, localMatrixDefectReal_eq_toReal,
    localMatrixDefect_eq_zero_of_left_inv _ h]
theorem adjusted_degree_direct_sum {S' : A.M.Sub κ} (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') :
    d.localPointAdjustedDegree ν (shuktaSubspaceDirectSum S S') = d.localPointAdjustedDegree ν S + d.localPointAdjustedDegree ν S' := by
  simp only [localPointAdjustedDegree, d.degree_direct_sum_of_generated S S' hS hS', local_point_value_direct_sum, mul_add, Finset.sum_add_distrib]
  ring
theorem adjusted_degree_unit_direct_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsGeneratedSubspace (U j)) :
    d.localPointAdjustedDegree ν (PolynomialFiltrations.coordinateProduct U) = ∑ j, d.localPointAdjustedDegree ν (U j) := by
  simp only [localPointAdjustedDegree, HasRoutingSizeBound.degree_unit_direct_sum d h, local_point_value_unit_direct_sum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem adjusted_filtration_degree_eq_integral (h : A.IsFinitelyGeneratedFiltration y) : d.localPointAdjustedFiltrationDegree ν y = -∫ a, d.localPointAdjustedDegree ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.localSubspacePointValue ℓ (y.step a) (ν.n ℓ) :=
    ValuedFiltration.integrable_apply_step_of_finite_range h.1 (A.localSubspacePointValue ℓ · (ν.n ℓ)) (local_subspace_point_value_bot ℓ _) (local_point_value_top_of_zero_defect ℓ (ν.integerMatrixDegreeDefect ℓ))
  simp only [localPointAdjustedFiltrationDegree, D, localPointAdjustedDegree, local_filtration_value_eq_integral _ h.1 (ν.integerMatrixDegreeDefect _)]
  rw [integral_add (d.integrable_degree_of_generated_filtration h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem adjusted_filtration_degree_eq_neg_sum (h : A.IsFinitelyGeneratedFiltration y) {R : ℕ} (hy : PolynomialFiltrations.IsBoundedIntegralFiltration y R) :
    d.localPointAdjustedFiltrationDegree ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.localPointAdjustedDegree ν (y.step i) := by
  rw [d.adjusted_filtration_degree_eq_integral ν h, (grid_filtration_one_iff_integer_steps.2 hy).intervalIntegral_ite_neg_eq one_pos _ (d.adjusted_subspace_degree_bot ν) (d.adjusted_subspace_degree_top ν)
    (r := R) (by simp)]
  simp
theorem _root_.Shukta.ArithmeticShukta.local_filtration_value_eq_integer_sum (ℓ : Nat.Primes) {R : ℕ} (hy : PolynomialFiltrations.IsBoundedIntegralFiltration y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).integerMatrixDegreeDefect n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.localSubspacePointValue ℓ (y.step i) n := by
  have hm := grid_filtration_one_iff_integer_steps.2 hy
  rw [local_filtration_value_eq_integral ℓ (hm.finite_range_of_finite_dependence one_pos) hn,
    hm.intervalIntegral_ite_neg_eq one_pos (fun S => A.localSubspacePointValue ℓ S n) (local_subspace_point_value_bot ℓ n) (local_point_value_top_of_zero_defect ℓ hn) (r := R) (by simp)]
  simp
/-- The adjusted degree of the convolution is bounded by the sum of the input degrees plus the grid error. -/
theorem adjusted_filtration_degree_box_le {C : ℝ} (hC : d.HasGridBoxDefectLowerBound C) (hδ : 0 < δ) (hR : δ ≤ R) (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hRightFiltrationGenerated : A.IsFinitelyGeneratedFiltration z)
    (hy : IsBoundedGridFiltration y δ R) (hz : IsBoundedGridFiltration z δ R) :
    d.localPointAdjustedFiltrationDegree ν (y ⊞₂ z) ≤ d.localPointAdjustedFiltrationDegree ν y + d.localPointAdjustedFiltrationDegree ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR hLeftFiltrationGenerated hRightFiltrationGenerated hy hz
  have hc := (d.summable_prime_log_box_defect hδ hLeftFiltrationGenerated hRightFiltrationGenerated hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (log_prime_nonneg ℓ) (local_box_defect_nonneg ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.local_box_value_ge_add_sub_defect hδ hLeftFiltrationGenerated hRightFiltrationGenerated hy hz ℓ _ (ν.integerMatrixDegreeDefect ℓ)) (log_prime_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [localPointAdjustedFiltrationDegree, boxDegreeDefect] at hb ⊢
  linarith
theorem _root_.Shukta.ArithmeticShukta.valuation_pairing_eq_sum_of_prime_cover {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.valuationFiltrationPairingSum u y z = ∑ ℓ ∈ s, A.primeValuationFiltrationPairing ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [primeValuationFiltrationPairing, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).centered_lift_metric_and_slope z z).2.2.2.1, FiltrationLift.filtration_busemann_slope_at_origin, mul_zero]
/-- The absolute valuation pairing is bounded by the logarithmic size of the integer times the product of the filtration norms. -/
theorem _root_.Shukta.ArithmeticShukta.abs_valuation_pairing_le_log_mul_norm {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.valuationFiltrationPairingSum u y z| ≤ Real.log |(u : ℝ)| * (radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (hasSum_log_mul_padicValInt u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.primeValuationFiltrationPairing ℓ u y z| ≤ f ℓ * (radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment) := fun ℓ => by
    have hPairingEstimate := ((A.pl ℓ).centered_lift_metric_and_slope z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).centered_lift_metric_and_slope z z).2.2.2.1] at hPairingEstimate
    have hb := (A.pl ℓ).abs_busemann_le_norm_mul_dist y ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z))
    rw [hPairingEstimate, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [primeValuationFiltrationPairing, abs_mul, abs_of_nonneg (log_prime_nonneg ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (log_prime_nonneg ℓ)).trans_eq (by ring)
  rw [valuation_pairing_eq_sum_of_prime_cover hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end ShuktaDegree
end Shukta
end
end
end
