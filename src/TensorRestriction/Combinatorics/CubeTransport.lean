module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TensorRestriction.Binary.DigitEncoding
public import TensorRestriction.Combinatorics.InteractionEncoding
public import TensorRestriction.Spectral.GeodesicDistanceSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TensorRestriction.Combinatorics.SortingNetworks

/-! Constructs bounded-congestion cube transport from translation averages that contract squared deviations from the global mean. -/

section
@[expose] public section
set_option linter.unusedSectionVars false
namespace FiniteFieldValuations
class Val where
  K : Type
  [finite_alphabet_instance : Field K]
  [alphabet_auxiliary_instance : Fintype K]
attribute [instance] Val.finite_alphabet_instance Val.alphabet_auxiliary_instance
open Finset TensorRestrictionTheory Classical
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat binary_digits_to_nat_eq_sum binary_digits_to_nat_lt_two_pow)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end FiniteFieldValuations
end
@[expose] public section

namespace FiniteFieldValuations
open Finset TensorRestrictionTheory FiniteContractionCombinatorics Classical
open W (F)
open Comp (DependsOnSingleBit)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def endomorphismRank {J : Type} [Fintype J] (S : J → Prop) j :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma selected_rank_lt_card (h : S j) : endomorphismRank S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk ↦ by simp_all).2
    ⟨j, by simpa using h, by simp⟩
open Fintype in
lemma eq_of_selected_rank_eq (h : S i) (h' : S j) (e : endomorphismRank S i = endomorphismRank S j) : i = j := by
  have key : ∀ {a b}, S a → equivFin J a < equivFin J b → endomorphismRank S a < endomorphismRank S b :=
    fun ha hab ↦ card_lt_card <| (ssubset_iff_of_subset fun _ hk ↦ by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra hSideCondition
  rcases lt_or_gt_of_ne ((equivFin J).injective.ne hSideCondition) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
open Fintype (card)
noncomputable section
variable [Val]

/-- Requires cube translations that route arbitrary finite inputs with uniformly bounded squared edge congestion and terminal concentration. -/
def HasBoundedCongestionTransport := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → BinaryCube k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → BinaryCube k), ∃ (pos : ℕ → J → BinaryCube k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end FiniteFieldValuations
namespace FiniteFieldValuations
variable [Val]
open Finset TensorRestrictionTheory
section
variable {k : ℕ}
/-- A bounded family of cube translations contracts the squared deviation of its averaging operator from the global mean. -/
lemma exists_cube_translation_l2_contraction a (h : k ≤ a * a) : ∃ g : Fin (2 * 4 ^ a) → BinaryCube k, ∀ f : BinaryCube k → ℝ,
    ∑ v, ((∑ p, f (v + g p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2 := by
  obtain ⟨g, hg⟩ := small_bias_family a h
  obtain ⟨g', split⟩ : ∃ g' : Fin (2 * 4 ^ a) → BinaryCube k,
      ∀ F : BinaryCube k → ℝ, ∑ p, F (g' p) = 4 ^ a * F 0 + ∑ q, F (g q) :=
    ⟨fun p ↦ (finProdFinEquiv.symm p).1.val • g (finProdFinEquiv.symm p).2,
      fun F ↦ by
        rw [← finProdFinEquiv.sum_comp]; simp [Fintype.sum_prod_type, Fin.sum_univ_two]⟩
  refine ⟨g', fun f ↦ ?_⟩
  have weightOffset (ξ) : walshCharacterMatrix ℝ k ξ 0 = 1 := by rw [cube_character_comm, cube_character_zero_left]
  obtain ⟨c, hc0, hc⟩ := fourierExpansion f
  have hCharacterParseval (b : BinaryCube k → ℝ) : ∑ v, (∑ ξ, b ξ * walshCharacterMatrix ℝ k ξ v) ^ 2 = 2 ^ k * ∑ ξ, b ξ ^ 2 := by
    simpa [sq, weightOffset] using conv b 0
  let r ξ := (4 ^ a + ∑ q, walshCharacterMatrix ℝ k ξ (g q)) / (2 * 4 ^ a) - if ξ = 0 then 1 else 0
  have statusFlagWeight (v) : (∑ p, f (v + g' p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k =
      ∑ ξ, c ξ * r ξ * walshCharacterMatrix ℝ k ξ v := by
    rw [← hc0, mul_div_cancel_right₀ _ (by positivity)]
    simp only [hc, cube_character_add_right]
    rw [sum_comm]
    simp only [← mul_sum, split, weightOffset, r, mul_one, mul_sub, sub_mul, sum_sub_distrib, mul_ite,
      ite_mul, mul_zero, zero_mul, Fintype.sum_ite_eq', cube_character_zero_left, sum_div]
    congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  have hr (ξ) : r ξ ^ 2 ≤ 9 / 16 := by
    by_cases h0 : ξ = 0
    · subst h0; norm_num [r, cube_character_zero_left, ← two_mul]
    have := hg ξ h0
    have : -(4:ℝ) ^ a ≤ ∑ q, walshCharacterMatrix ℝ k ξ (g q) := by
      simpa using sum_le_sum fun q (_ : q ∈ univ) ↦
        show -1 ≤ walshCharacterMatrix ℝ k ξ (g q) by nlinarith [cube_character_mul_self (K := ℝ) ξ (g q)]
    simp only [r, h0, if_false, sub_zero, div_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos (zero_lt_four (α := ℝ)) a]
  simp only [statusFlagWeight]
  simp only [hc, hCharacterParseval]
  rw [mul_left_comm, mul_sum _ _ (9 / 16 : ℝ)]
  gcongr with ξ
  rw [mul_pow]; nlinarith [hr ξ, sq_nonneg (c ξ)]
end
open FiniteContractionCombinatorics Classical
open Fintype (card)

/-- A contracting translation average yields finite-step routes with controlled edge congestion and final concentration. -/
lemma exists_transport_of_l2_contraction {H : Type} [Fintype H] [AddCommGroup H] {D : ℕ} (hD : 0 < D) (g : Fin D → H)
    (hg : ∀ f : H → ℝ,
    ∑ v, ((∑ p, f (v - g p)) / D - (∑ u, f u) / card H) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : Type) [Fintype J] (loc : J → H) (S : J → Prop),
      ∃ (pos : ℕ → J → H) (mv : ℕ → J → Option (Fin D)),
      pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
      (∀ j, ¬ S j → pos m j = loc j) ∧
      D * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
        40 * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C ∧
      ∀ v, card H * (#{j | S j ∧ pos m j = v} : ℝ) ^ 2 ≤
        (40 + card H * (45 / 64) ^ m) * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C := by
  have H0 : (0:ℝ) < card H := by exact_mod_cast Fintype.card_pos
  have first_value_bound_pos : (0:ℝ) < D := by exact_mod_cast hD
  induction m with
  | zero =>
    refine ⟨0, fun J _ loc S ↦ ⟨fun _ ↦ loc, fun _ _ ↦ none, rfl, by simp, by simp,
      by simp; positivity, fun v ↦ ?_⟩⟩
    rw [add_zero]
    exact mul_le_mul (by simp) (single_le_sum (f := fun u ↦ (#{j | S j ∧ loc j = u} : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ v)) (sq_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨5 / 4 * C + 10 * card H * (D + 1) ^ 2, fun J _ loc S ↦ ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : H → ℕ, ∀ u, #{j | S j ∧ loc j = u} = n u := ⟨_, fun _ ↦ rfl⟩
    let dir : J → Option (Fin D) := fun j ↦
      if S j then some ⟨endomorphismRank (fun i ↦ S i ∧ loc i = loc j) j % D, Nat.mod_lt _ hD⟩ else none
    let nextPosition := fun j ↦ loc j + (dir j).elim 0 g
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ u, (n u : ℝ)) / card H := ⟨_, rfl⟩
    have hThresholdSign : 0 ≤ μ := by rw [hμ]; positivity
    obtain ⟨pos, mv, a1, a2, a3, hPairingSelfFormula, hBoxComparisonBound⟩ := ih J nextPosition fun j ↦
      S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j
    have out : ∀ u p, (#{j | loc j = u ∧ dir j = some p} : ℝ) ≤ n u / D + 1 := fun u p ↦ by
      have k : ∀ j, loc j = u ∧ dir j = some p →
          (S j ∧ loc j = u) ∧ endomorphismRank (fun i ↦ S i ∧ loc i = u) j % D = p := by
        rintro j ⟨rfl, h⟩; simpa [dir, Fin.ext_iff] using h
      have := card_le_card_of_injOn (s := {j | loc j = u ∧ dir j = some p})
        (t := range (n u / D + 1))
        (fun j ↦ endomorphismRank (fun i ↦ S i ∧ loc i = u) j / D) (fun j hj ↦ by
          have := selected_rank_lt_card (S := fun i ↦ S i ∧ loc i = u) (k j (by simpa using hj)).1
          simpa [Nat.lt_succ_iff] using Nat.div_le_div_right (this.le.trans_eq (by convert hn u)))
        fun i hi j hj e ↦ by
          have a := k i (by simpa using hi); have b := k j (by simpa using hj)
          exact eq_of_selected_rank_eq (S := fun i ↦ S i ∧ loc i = u) a.1 b.1
            (Nat.ext_div_mod e (a.2.trans b.2.symm))
      exact (Nat.cast_le.2 this).trans (by simpa using Nat.cast_div_le)
    have hNextFiberOccupancyBound : ∀ v, (#{j | S j ∧ nextPosition j = v} : ℝ) ≤ (∑ p, (n (v - g p) : ℝ)) / D + D := fun v ↦ by
      refine le_trans ?_ ((sum_le_sum fun p (_ : p ∈ univ) ↦ out (v - g p) p).trans_eq (by
        simp [sum_add_distrib, sum_div]))
      rw [← Nat.cast_sum, Nat.cast_le]
      refine le_trans (card_le_card fun j hj ↦ ?_) card_biUnion_le
      obtain ⟨h, rfl⟩ : S j ∧ nextPosition j = v := by simpa using hj
      simp [nextPosition, dir, h]
    have informationGap : ∑ v, (#{j | (S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧
        nextPosition j = v} : ℝ) ^ 2 ≤
        9 / 16 * ∑ v, (n v : ℝ) ^ 2 := by
      refine (sum_le_sum fun v _ ↦ ?_).trans (hg _)
      have := card_le_card_of_injOn
        (s := {j | (S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧
        nextPosition j = v}) (t := Ico (⌈μ⌉₊ + D) #{j | S j ∧ nextPosition j = v}) (endomorphismRank fun i ↦ S i ∧ nextPosition i = v)
        (fun j hj ↦ by
          obtain ⟨⟨a, b⟩, rfl⟩ := (mem_filter.1 hj).2
          exact mem_Ico.2
            ⟨b, (selected_rank_lt_card (S := fun i ↦ S i ∧ nextPosition i = nextPosition j) ⟨a, rfl⟩).trans_eq (by congr)⟩)
        fun i hi j hj ↦ eq_of_selected_rank_eq ⟨(mem_filter.1 hi).2.1.1, (mem_filter.1 hi).2.2⟩
          ⟨(mem_filter.1 hj).2.1.1, (mem_filter.1 hj).2.2⟩
      rw [Nat.card_Ico] at this
      generalize #{j | (S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧
        nextPosition j = v} = t at this
      rcases t.eq_zero_or_pos with rfl | h
      · simpa using sq_nonneg _
      have : ((t + (⌈μ⌉₊ + D) : ℕ) : ℝ) ≤ _ := (Nat.cast_le.2 (by omega)).trans (hNextFiberOccupancyBound v)
      have := Nat.le_ceil μ
      rw [← hμ]; push_cast at *
      exact pow_le_pow_left₀ t.cast_nonneg (by linarith) 2
    have hSquareBoundForSum : ∀ x y z w : ℝ, 0 ≤ x → x ≤ y + z + w →
        x ^ 2 ≤ 10 * y ^ 2 + 10 * z ^ 2 + 5 / 4 * w ^ 2 :=
      fun x y z w h h' ↦ (pow_le_pow_left₀ h h' 2).trans (by
        nlinarith [sq_nonneg (y - z), sq_nonneg (4 * (y + z) - w)])
    have hSumFiberLoadsSqNonneg : 0 ≤ ∑ v, (n v : ℝ) ^ 2 := by positivity
    simp only [hn]
    refine ⟨fun i ↦ i.casesOn loc pos, fun i ↦ i.casesOn dir mv, rfl, ?_, fun j hj ↦
      (a3 j fun h ↦ hj h.1).trans (by simp [nextPosition, dir, hj]), ?_, fun v ↦ ?_⟩
    · rintro (_ | i) j
      exacts [congrFun a1 j, a2 i j]
    · simp only [Fin.sum_univ_succ]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ sum_le_sum fun p _ ↦
        hSquareBoundForSum _ (n u / D) 1
        (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) (add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (add_le_add (out u p) le_rfl)) first_value_bound_pos.le).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow,
        ← sum_div]
      rw [mul_add, mul_add, show (D:ℝ) * (10 * (D * ((∑ v, (n v : ℝ) ^ 2) / D ^ 2))) =
        10 * ∑ v, (n v : ℝ) ^ 2 by field_simp]
      have := hPairingSelfFormula.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans informationGap)
        (by norm_num)) _)
      nlinarith [mul_pos H0 first_value_bound_pos]
    · have := card_le_card_of_injOn
        (s := {j | S j ∧ nextPosition j = v ∧ endomorphismRank (fun i ↦ S i ∧ nextPosition i = v) j < ⌈μ⌉₊ + D})
        (t := range (⌈μ⌉₊ + D)) (endomorphismRank fun i ↦ S i ∧ nextPosition i = v)
        (fun j hj ↦ mem_range.2 (mem_filter.1 hj).2.2.2)
        fun i hi j hj ↦ eq_of_selected_rank_eq ⟨(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2.1⟩
          ⟨(mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2.1⟩
      have k : #{j | S j ∧ pos m j = v} ≤ ⌈μ⌉₊ + D + #{j | (S j ∧ ⌈μ⌉₊ + D ≤
          endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧ pos m j = v} := by
        refine le_trans ((card_le_card fun j hj ↦ ?_).trans (card_union_le ..))
          (Nat.add_le_add_right (this.trans_eq (card_range _)) _)
        have := a3 j
        simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
        by_cases e : ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j
        · exact .inr ⟨⟨hj.1, e⟩, hj.2⟩
        · obtain rfl : nextPosition j = v := (this fun h ↦ e h.2).symm.trans hj.2
          exact .inl ⟨hj.1, rfl, not_le.1 e⟩
      have first_stage_work_le_setup_cost : card H * μ ^ 2 ≤ ∑ v, (n v : ℝ) ^ 2 := by
        rw [hμ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq H0.le).trans_eq
          (by rw [card_univ]; ring)
      have hComplementaryIdentity := mul_le_mul_of_nonneg_left (hSquareBoundForSum _ μ (D + 1) _ (Nat.cast_nonneg _)
        (((Nat.cast_le (α := ℝ)).2 k).trans (by
          rw [Nat.cast_add, Nat.cast_add]
          exact add_le_add_left (by linarith [Nat.ceil_lt_add_one hThresholdSign]) _))) H0.le
      have hDerivedCompatibility := (hBoxComparisonBound v).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans informationGap)
        (by positivity)) _)
      replace hDerivedCompatibility := (le_of_eq (by congr!) : card H * (#{j | (S j ∧ ⌈μ⌉₊ + D ≤
        endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧ pos m j = v} : ℝ) ^ 2 ≤ _).trans hDerivedCompatibility
      refine hComplementaryIdentity.trans ?_
      rw [pow_succ _ m]
      nlinarith

open Nat in
/-- Cubes admit bounded-congestion transport for every allowed dimension and generator budget. -/
theorem has_bounded_congestion_transport : HasBoundedCongestionTransport := by
  intro a k hk
  obtain ⟨g, hg⟩ := exists_cube_translation_l2_contraction a hk
  have hc : (card (BinaryCube k) : ℝ) = 2 ^ k := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / 2 ^ k by positivity)
    (show (45 / 64 : ℝ) < 1 by norm_num)
  obtain ⟨C, hC⟩ := exists_transport_of_l2_contraction (D := 2 * 4 ^ a) (by positivity) g (fun f ↦ by
    simp only [ZModModule.sub_eq_add, hc]; push_cast; convert hg f) m
  refine ⟨g, m, ⌈C⌉₊, fun J _ loc ↦ ?_⟩
  obtain ⟨pos, mv, h0, h1, -, h3, h4⟩ := hC J loc fun _ ↦ True
  simp only [true_and, hc] at h3 h4
  push_cast at h3
  have hC' := le_ceil C
  have hGrowthOrNonneg := (⌈C⌉₊).cast_nonneg (α := ℝ)
  rw [lt_div_iff₀ (by positivity)] at hm
  refine ⟨pos, mv, h0, h1, ?_, fun v ↦ ?_⟩
  · have key : ∀ X Y : ℝ, 0 ≤ Y → 2 * 4 ^ a * X ≤ 40 * Y + C → 4 ^ a * X ≤ 1000 * Y + ⌈C⌉₊ :=
      fun X Y hY h ↦ by linarith
    have := key _ _ (sum_nonneg fun _ _ ↦ sq_nonneg _) h3
    rw [← cast_le (α := ℝ)]; push_cast
    convert this
  · have key : ∀ Y : ℝ, 0 ≤ Y → (40 + 2 ^ k * (45 / 64) ^ m) * Y + C ≤ 1000 * Y + ⌈C⌉₊ :=
      fun Y hY ↦ by nlinarith [mul_le_mul_of_nonneg_right hm.le hY]
    have := (h4 v).trans (key _ (sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [← cast_le (α := ℝ)]; push_cast
    convert this
end FiniteFieldValuations
end
end
