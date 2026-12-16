module

public import Valuation.Circuits.FourCycleFactors
public import Valuation.Circuits.UniversalPresentations
import Valuation.Dyadic.ContractionRankBounds

/-! Uses bounded hash families and partial matchings to compress sparse active cube supports and transfer their payloads. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [Val]
variable {J : Type}

lemma bounded_circuit_inner_product_check (S : Finset J) : ∀ {ι : Type} {a b : (ι → F) → J → F} {o : (ι → F) → F},
    (∀ j, DependsOnSingleBit (a · j)) → (∀ j, DependsOnSingleBit (b · j)) → DependsOnSingleBit o →
    HasValuationPresentation (129 * #S + 1) fun x ↦ unitStep (o x = ∑ j ∈ S, a x j * b x j) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ _ ho ↦ by simpa using presentation_ternary_predicate ho ho ho fun u _ _ ↦ u = 0
  | insert t S ht ih =>
    intro ι a b o ha hb ho
    let u := DependsOnSingleBit.quadraticEnergyBound (Sum.inr () : ι ⊕ Unit)
    refine valuation_presentation_mono_size (presentation_elim_unique_witness
      (presentation_and_indicator (ih (fun j ↦ (ha j).reindexSubspace Sum.inl) (fun j ↦ (hb j).reindexSubspace Sum.inl) u)
        (presentation_quaternary_bit_predicate (ho.reindexSubspace Sum.inl) ((ha t).reindexSubspace Sum.inl)
          ((hb t).reindexSubspace Sum.inl) u fun o a b u ↦ o = a * b + u))
      (fun x _ ↦ ∑ k ∈ S, a x k * b x k) fun x u ↦ ?_)
      (by simp [ht]; omega)
    simp [ht, funext_iff]
    eta_reduce
    grind only
lemma bounded_circuit_first_two_thresholds (S : Finset J) : ∀ {ι : Type} {a : (ι → F) → J → F} {o o' : (ι → F) → F},
    (∀ j, DependsOnSingleBit (a · j)) → DependsOnSingleBit o → DependsOnSingleBit o' → HasValuationPresentation (258 * #S + 1) fun x ↦
      unitStep (o x = unitStep (1 ≤ #{j ∈ S | a x j = 1}) ∧ o' x = unitStep (2 ≤ #{j ∈ S | a x j = 1})) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ ho ho' ↦ by simpa using presentation_ternary_predicate ho ho' ho fun u v _ ↦ u = 0 ∧ v = 0
  | insert t S ht ih =>
    intro ι a o o' ha ho ho'
    let u b := DependsOnSingleBit.quadraticEnergyBound (Sum.inr b : ι ⊕ Bool)
    let a' j := (ha j).reindexSubspace (Sum.inl : ι → ι ⊕ Bool)
    refine valuation_presentation_mono_size (presentation_elim_unique_witness
      (presentation_and_indicator (ih a' (u true) (u false))
        (presentation_and_indicator
          (presentation_ternary_predicate (ho.reindexSubspace Sum.inl) (u true) (a' t) fun o p a ↦ o = unitStep (p = 1 ∨ a = 1))
          (presentation_quaternary_bit_predicate (ho'.reindexSubspace Sum.inl) (u false) (u true) (a' t)
            fun o q p a ↦ o = unitStep (q = 1 ∨ p = 1 ∧ a = 1))))
      (fun x b ↦ unitStep ((if b then 1 else 2) ≤ #{j ∈ S | a x j = 1})) fun x u ↦ ?_)
      (by simp [ht]; omega)
    by_cases h : a x t = 1 <;>
      simp (disch := simp [ht]) only [show (fun i ↦ Sum.elim x u (.inl i)) = x from rfl, Sum.elim_inr, funext_iff,
        Bool.forall_bool, Bool.false_eq_true, ↓reduceIte, filter_insert, h, card_insert_of_notMem] <;>
      grind only [binary_indicator_eq_one_iff]

variable [Fintype J] {P : Type} [Fintype P] [DecidableEq P]
def localFiltrationBoxDefect (g : J → P) (A : Finset J) : Finset J := {j ∈ A | 2 ≤ #{i ∈ A | g i = g j}}
lemma subspace_vector_image_mono (g : J → P) {A B} (h : A ⊆ B) : localFiltrationBoxDefect g A ⊆ localFiltrationBoxDefect g B := by
  unfold localFiltrationBoxDefect
  grw [h, h]
/-- A bound on repeated hash values controls the number of hash functions with many colliding active indices. -/
lemma card_hashes_with_many_collisions_le (A : Finset J) (u : ℕ) :
    #{g : J → P | 2 * u ≤ #(localFiltrationBoxDefect g A) + 1} ≤ 2 ^ #A * (#A ^ u * card P ^ (card J - u)) := by
  let U (B : Finset J) : Finset (J → P) := {g : J → P | ∀ j ∈ B, ∃ r ∈ A, r ∉ B ∧ g j = g r}
  have key B (hB : B ∈ powersetCard u A) : #(U B) ≤ #A ^ u * card P ^ (card J - u) := by
    choose r hr hn he using fun (g : U B) (j : B) ↦ (mem_filter.1 g.2).2 j j.2
    let f g : (B → A) × (↥Bᶜ → P) :=
      (fun j ↦ ⟨r g j, hr g j⟩, fun j ↦ g.1 j)
    simpa [Fintype.card_fun, card_compl, (mem_powersetCard.1 hB).2] using Fintype.card_le_of_injective f (by
      intro g g' e
      simp only [f, Prod.mk.injEq, funext_iff, Subtype.mk.injEq] at e
      ext j
      by_cases hj : j ∈ B
      · lift j to B using hj
        rw [he g j, he g' j, ← e.1 j]
        exact e.2 ⟨_, mem_compl.2 (hn g j)⟩
      · exact e.2 ⟨j, mem_compl.2 hj⟩)
  refine (card_le_card ?_).trans (card_biUnion_le.trans ((sum_le_sum key).trans ?_))
  · intro g hg
    let D := localFiltrationBoxDefect g A
    have hu : 2 * u ≤ #D + 1 := (mem_filter.1 hg).2
    have hD : D ⊆ A := filter_subset _ _
    obtain ⟨R, hR, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn
      D (D.image g) (by simpa using Set.surjOn_image g D)
    have hc : 2 * #R ≤ #D := by
      rw [← card_image_of_injOn hi, he]
      refine mul_card_image_le_card _ _ fun p hp ↦ ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
      refine (mem_filter.1 hj).2.trans (card_le_card ?_)
      simp only [subset_iff, D, localFiltrationBoxDefect, mem_filter] at hj ⊢
      simp +contextual [hj.2]
    obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (s := D \ R) (n := u) (by
      rw [card_sdiff_of_subset hR]; omega)
    have H j (hj : j ∈ B) := mem_sdiff.1 (hB hj)
    refine mem_biUnion.2 ⟨B, mem_powersetCard.2 ⟨fun j hj ↦ hD (H j hj).1, hb⟩,
      mem_filter.2 ⟨mem_univ _, fun j hj ↦ ?_⟩⟩
    obtain ⟨r, hr, e⟩ := mem_image.1 (he ▸ mem_image_of_mem g (H j hj).1)
    exact ⟨r, hD (hR hr), fun h ↦ (H r h).2 hr, e.symm⟩
  · grw [sum_const, card_powersetCard, smul_eq_mul, Nat.choose_le_two_pow]

/-- A bounded family of hashes contains a hash that removes at least half the collision defects of every sufficiently small active set. -/
lemma exists_hash_family_halving_collisions {i a : ℕ} (a0 : 0 < a) (shift_scale_tendsto_atTop : card J ≤ 2 ^ i * a) :
    ∃ g : Fin (i + 4) → J → Fin (256 * a), ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(localFiltrationBoxDefect (g r) A) ≤ #A := by
  by_contra! hno
  let p := 256 * a
  let d := i + 4
  let m := card J
  let M := p ^ (m*d)
  let n r := r / 4 + 1
  let C r := (2 ^ r * (r ^ n r * p ^ (m - n r))) ^ d
  have cover : (univ : Finset (Fin d → J → Fin p)) ⊆
      (range (a+1)).biUnion fun r ↦ (powersetCard r univ).biUnion fun A ↦
        Fintype.piFinset fun _ ↦ {h | 2 * n r ≤ #(localFiltrationBoxDefect h A) + 1} := by
    intro g _
    obtain ⟨A, hA, hr⟩ := hno g
    simp [mem_biUnion, Fintype.mem_piFinset, mem_powersetCard, n]
    exact ⟨A, hA, fun r ↦ by specialize hr r; omega⟩
  have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun s _ ↦
    card_biUnion_le.trans (sum_le_sum fun A hA ↦ show _ ≤ C s by
      simpa [C, Fintype.card_piFinset, (mem_powersetCard.1 hA).2] using
        Nat.pow_le_pow_left (card_hashes_with_many_collisions_le (P := Fin p) A (n s)) d)))
  simp [card_powersetCard, ← pow_mul] at h
  have hsum : (M : ℝ) ≤ (∑ r ∈ range (a+1), (1 / 2 : ℝ) ^ r) * ((M : ℝ) / 2^2) := by
    refine (Nat.cast_le.2 h).trans ?_
    rw [Nat.cast_sum, sum_mul]
    refine sum_le_sum fun r hr ↦ ?_
    rw [one_div_pow, div_mul_div_comm, one_mul, ← pow_add, le_div_iff₀ (by positivity)]
    set q := n r
    let e := q*d
    suffices m.choose r * C r * 2^(r+2) ≤ M by exact_mod_cast this
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [C, n]
    by_cases hm : m < r
    · simp [Nat.choose_eq_zero_of_lt hm]
    have hq : r+1 ≤ q * 4 ∧ q ≤ m := by dsimp [q, n]; omega
    have hv : r^r ≤ 4^r * r.factorial := by
      exact_mod_cast (div_le_iff₀ (by positivity)).1
        ((Real.pow_div_factorial_le_exp (x := (r : ℝ)) (by positivity) r).trans
          (show _ ≤ 4^r by rw [← Real.exp_one_pow]; gcongr; linarith [Real.exp_one_lt_three]))
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show r ≤ e by dsimp [e, d]; nlinarith)
    have hz' : 2*r+i*r+r*d+(r+2) ≤ 8*e := by
      dsimp [e, d]
      nlinarith [Nat.mul_le_mul_right (i+4) hq.1]
    have h' : r^r * m.choose r * (2^(r*d+(r+2)) * r^l) ≤ p^e := by
      grw [hv, mul_assoc (4^r), ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_le_pow,
        Nat.pow_le_pow_left (show m ≤ _ from shift_scale_tendsto_atTop) r, Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.1 hr)) l]
      simp only [show p = 2^8*a by rfl, mul_pow, ← pow_mul]
      convert Nat.mul_le_mul_right (a^e) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hz') using 1
      simp only [hl, show (4 : ℕ) = 2^2 by rfl, ← pow_mul, pow_add]
      ring
    rw [show M = p^((m-q)*d) * p^e by rw [← pow_add, ← add_mul, Nat.sub_add_cancel hq.2]]
    convert Nat.mul_le_mul_left (p^((m-q)*d)) h' using 1
    simp only [C, ← show q = n r from rfl, mul_pow, ← pow_mul, ← show e = q*d from rfl, hl, pow_add]
    ring
  nlinarith [sum_geometric_two_le (a+1), show (0 : ℝ) < M by positivity]

theorem asymptoticJetPairing : HasMaskCompatibility := by
  refine ⟨10 ^ 4, fun J Kv _ _ i a k shift_scale_tendsto_atTop hak ↦ ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · have : IsEmpty J := by simpa [Fintype.card_eq_zero_iff] using shift_scale_tendsto_atTop
    exact ⟨J, inferInstance, fun _ ↦ id, by simp, fun _ _ ↦ Function.injective_id.injOn,
      valuation_presentation_congr valuation_presentation_const_one (by simp [wt])⟩
  obtain ⟨g, hg⟩ := exists_hash_family_halving_collisions a0 shift_scale_tendsto_atTop
  let D := i + 4
  let T := (k + 1) * D
  let Q := Fin (256 * a)
  let e : Fin (k+1) × Fin D ≃ Fin T := finProdFinEquiv
  let R t : Fin D := ⟨t % D, Nat.mod_lt _ (by omega)⟩
  let G := g ∘ R
  let A (S : J → F) : ℕ → Finset J := Nat.rec {j | S j = 1} fun t B ↦ localFiltrationBoxDefect (G t) B
  have As (S t) : A S (t + 1) = localFiltrationBoxDefect (G t) (A S t) := rfl
  have hInitialActivityRelation (S j) : j ∈ A S 0 ↔ S j = 1 := by simp [A]
  have hActiveSetsAntitone (S) : Antitone (A S) := antitone_nat_of_succ_le fun _ ↦ filter_subset _ _
  have sumThresholdSup S (hS : wt S ≤ a) (q : ℕ) : 2 ^ q * #(A S (q * D)) ≤ wt S := by
    induction q with
    | zero => simp [A, wt]
    | succ q ih =>
      obtain ⟨r, hr⟩ := hg _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans (ih.trans hS))
      rw [pow_succ, mul_assoc]
      refine (Nat.mul_le_mul_left _ (hr.trans' ?_)).trans ih
      gcongr
      refine (hActiveSetsAntitone S (show q * D + r + 1 ≤ (q + 1) * D by
        rw [Nat.succ_mul]; omega)).trans ?_
      rw [As, show G (q * D + r) = g r from congrArg g (Fin.ext (Nat.mul_add_mod_of_lt r.2))]
      exact subspace_vector_image_mono _ (hActiveSetsAntitone S (Nat.le_add_right ..))
  have eval_contraction_rank_and_entry_bounds S (hS : wt S ≤ a) : A S T = ∅ := card_eq_zero.1 (by
    by_contra h0
    have h := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)).trans (sumThresholdSup S hS (k+1))
    rw [pow_succ] at h
    have : 0 < 2^k := by positivity
    omega)
  let τ S j := sSup {t | j ∈ A S t}
  have bound S j (hS : wt S ≤ a) t (h : j ∈ A S t) : t < T := by
    by_contra! ht
    simpa [eval_contraction_rank_and_entry_bounds S hS] using hActiveSetsAntitone S ht h
  have bd S j (hS : wt S ≤ a) : BddAbove {t | j ∈ A S t} :=
    ⟨T, fun t h ↦ (bound S j hS t h).le⟩
  have active S j (hS : wt S ≤ a) (hj : S j = 1) : j ∈ A S (τ S j) :=
    Nat.sSup_mem ⟨0, (hInitialActivityRelation S j).2 hj⟩ (bd S j hS)
  have mem S j (hS : wt S ≤ a) t : j ∈ A S t ↔ S j = 1 ∧ t ≤ τ S j :=
    ⟨fun h ↦ ⟨(hInitialActivityRelation S j).1 (hActiveSetsAntitone S (Nat.zero_le _) h), le_csSup (bd S j hS) h⟩,
      fun ⟨hj, ht⟩ ↦ hActiveSetsAntitone S ht (active S j hS hj)⟩
  let ν S j := (R (τ S j), G (τ S j) j)
  refine ⟨_, inferInstance, ν, ?_, ?_, ?_⟩
  · simp [D]; nlinarith
  · intro S hS j hj j' hj' he
    wlog hle : τ S j ≤ τ S j' generalizing j j'
    · exact (this hj' hj he.symm (le_of_not_ge hle)).symm
    simp only [ν, Prod.mk.injEq] at he
    by_contra hn
    suffices j ∈ A S (τ S j + 1) by simp [mem S j hS] at this
    rw [As, localFiltrationBoxDefect, mem_filter]
    exact ⟨active S j hS hj, one_lt_card_iff.2 ⟨j, j', mem_filter.2 ⟨active S j hS hj, rfl⟩,
      mem_filter.2 ⟨(mem S j' hS _).2 ⟨hj', hle⟩, (congrArg (g · j') he.1).trans he.2.symm⟩, hn⟩⟩
  set N := 2 ^ i * a
  have ha : a ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  have hl : N < 2 ^ (i + k + 1) := by
    dsimp [N]
    grw [hak]
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  let I := J ⊕ (J ⊕ Fin D × Q) × Kv
  let B := (Fin (T + 1) × J) ⊕ ((Fin T × Q) × Bool) ⊕ (J × Fin D)
  let p (z : I ⊕ B) := DependsOnSingleBit.quadraticEnergyBound z
  let input j := p (.inl (.inl j))
  let tag z := p (.inr (.inr (.inr z)))
  let state t j := p (.inr (.inl (t, j)))
  let test z b := p (.inr (.inr (.inl (z, b))))
  have C1 := valuation_presentation_congr (HasValuationPresentation.presentation_finset_prod_size_sum fun z : Fin T × Q ↦
    bounded_circuit_first_two_thresholds {j | G z.1 j = z.2} (state z.1.castSucc) (test z true) (test z false)) fun _ ↦ indicator_forall_eq_prod _
  have dualDecayConstant := presentation_forall_indicator fun z : Fin T × J ↦
    presentation_ternary_predicate (state z.1.succ z.2) (state z.1.castSucc z.2)
      (test (z.1, G z.1 z.2) false) fun u v w ↦ u = v * w
  have hRoundSelectorCircuit := presentation_forall_indicator fun z : J × Fin D ↦
    bounded_circuit_inner_product_check univ (fun q ↦ state (e (q,z.2)).castSucc z.1)
      (fun q ↦ (state (e (q,z.2)).succ z.1).map (1 + ·)) (tag z)
  have hWeightCheckCircuit := valuation_presentation_congr (presentation_selected_card_le input
    (shift_scale_tendsto_atTop.trans_lt hl) (ha.trans_lt hl))
    fun y ↦ prop_indicator_congr_iff (show wt (fun j ↦ y (.inl (.inl j))) ≤ a ↔ _ by
      rw [prefix_selected_count_at_card]; unfold wt; congr!)
  have hPayloadTransferCircuit := valuation_presentation_congr (HasValuationPresentation.presentation_finset_prod_size_sum fun z : (Fin D × Q) × Kv ↦
    bounded_circuit_inner_product_check {j | g z.1.1 j = z.1.2} (fun j ↦ tag (j, z.1.1))
      (fun j ↦ p (.inl (.inr (.inl j, z.2)))) (p (.inl (.inr (.inr z.1, z.2))))) fun _ ↦ indicator_forall_eq_prod _
  let S (x : I → F) j := x (.inl j)
  let bit x t j : F := unitStep (j ∈ A (S x) t)
  let count x t q := #{j ∈ {j | G t j = q} | bit x t j = 1}
  let mark x j r := ∑ q, bit x (e (q,r)) j * (1 + bit x (e (q,r)+1) j)
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator (presentation_bit_tuple_eq (state 0) input) (presentation_and_indicator C1 (presentation_and_indicator dualDecayConstant
    (presentation_and_indicator hRoundSelectorCircuit (presentation_and_indicator hWeightCheckCircuit hPayloadTransferCircuit)))))
    (fun x ↦ Sum.elim (fun z ↦ bit x z.1 z.2)
      (Sum.elim (fun ⟨⟨t,q⟩,b⟩ ↦ unitStep ((if b then 1 else 2) ≤ count x t q))
        fun z ↦ mark x z.1 z.2)) fun x b ↦ ?_) ?_
  · have h0 j : bit x 0 j = S x j := by simp [bit, hInitialActivityRelation, prop_indicator_bit_eq_self]
    have step t j : bit x (t+1) j = bit x t j * unitStep (2 ≤ count x t (G t j)) := by
      unfold count
      rw [filter_comm]
      simp [bit, As, localFiltrationBoxDefect, prop_indicator_mul]
      congr 4
      ext
      simp [binary_indicator_eq_one_iff]
    have transition (hw : wt (S x) ≤ a) j r :
        (unitStep (S x j = 1 ∧ R (τ (S x) j) = r) : F) = mark x j r := by
      by_cases hj : S x j = 1
      · let v : Fin T := ⟨_, bound _ j hw _ (active _ j hw hj)⟩
        have hv (t : Fin T) : bit x t j * (1 + bit x (t+1) j) = unitStep (t = v) := by
          simp only [bit, mem _ j hw, hj, true_and, unitStep, Fin.ext_iff, v]
          split_ifs <;> first | decide | omega
        simp [mark, hv, ← e.eq_symm_apply, Prod.ext_iff, prop_indicator_apply,
          hj, show (e.symm v).2 = R (τ (S x) j) from rfl, eq_comm (a := r), ite_and]
      · simp [mark, bit, mem _ j hw, hj]
    have output (hw : wt (S x) ≤ a) (p : Fin D × Q) k :
        ∑ j ∈ {j | g p.1 j = p.2}, mark x j p.1 * x (.inr (.inl j, k)) =
          ∑ j, unitStep (S x j = 1 ∧ ν (S x) j = p) * x (.inr (.inl j, k)) := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases h : R (τ (S x) j) = p.1 <;>
        simp [← transition hw, ν, Prod.ext_iff, G, h, unitStep, ite_mul, and_comm, ite_and]
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨h, h1, h2, h3, h4, h5⟩
      have hb t j : b (.inl (t, j)) = bit x t j := by
        induction t using Fin.induction generalizing j with
        | zero => exact (congrFun h j).trans (h0 j).symm
        | succ t ih =>
          simpa only [h2 (t,j), ih, (h1 (t,G t j)).2, Fin.val_succ, Fin.val_castSucc] using (step t j).symm
      have hm j r : b (.inr (.inr (j, r))) = mark x j r := by
        simp only [h3 (j,r), hb, Fin.val_castSucc, Fin.val_succ, mark]
      refine ⟨funext ?_, h4, fun p k ↦ ?_⟩
      · rintro (⟨t, j⟩ | ⟨z, _ | _⟩ | ⟨j, r⟩)
        · exact hb t j
        · simpa [hb, count] using (h1 z).2
        · simpa [hb, count] using (h1 z).1
        · exact hm j r
      · simpa only [h5 (p,k), hm] using output h4 p k
    · rintro ⟨rfl, hw, hout⟩
      exact ⟨funext h0, fun _ ↦ ⟨rfl, rfl⟩, fun ⟨t,j⟩ ↦ step t j, fun _ ↦ rfl,
        hw, fun ⟨p,k⟩ ↦ (hout p k).trans (output hw p k).symm⟩
  · have cost c (h : J → Q) :
        ∑ q, (c * #{j | h j = q} + 1) = c * card J + card Q := by
      simp [sum_add_distrib, ← mul_sum, sum_card_fiberwise_eq_card_filter]
    simp [B, Q, Fintype.sum_prod_type, ← mul_sum, cost]
    dsimp only [T, D]
    grw [show card J + 1 ≤ 2*N by omega, shift_scale_tendsto_atTop, ha]
    ring_nf
    omega

end

section

/-- Sums the input values at active indices whose assigned destination equals the specified destination. -/
def activeFiberSum {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, unitStep (S j = 1 ∧ ν j = p) * v j

namespace ActiveIndexCompression
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma active_fiber_sum_eq_zero_of_empty {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : activeFiberSum S ν v p = 0 :=
  sum_eq_zero fun j _ ↦ by rw [prop_indicator_eq_zero_of_not fun h' ↦ h j h'.1 h'.2, zero_mul]

lemma active_fiber_sum_eq_at_injective_image (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : activeFiberSum S ν v (ν j) = v j := by
  unfold activeFiberSum
  rw [Fintype.sum_eq_single j fun i hi ↦ by
    rw [prop_indicator_eq_zero_of_not fun h' ↦ hi (h h'.1 hj h'.2), zero_mul], prop_indicator_eq_one_of ⟨hj, rfl⟩, one_mul]

lemma active_fiber_sum_support_iff (h : Set.InjOn ν {j | S j = 1}) {p : P} : activeFiberSum S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun h1 ↦ ?_, fun ⟨j, hj, e⟩ ↦ e ▸ (active_fiber_sum_eq_at_injective_image h hj).trans hj⟩
  by_contra! hn
  exact zero_ne_one ((active_fiber_sum_eq_zero_of_empty hn).symm.trans h1)

lemma active_fiber_sum_comp (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    activeFiberSum (activeFiberSum S ν S) ν' (activeFiberSum S ν v) p = activeFiberSum S (fun j ↦ ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, unitStep (activeFiberSum S ν S q = 1 ∧ ν' q = p) * (unitStep (S j = 1 ∧ ν j = q) * v j) =
      unitStep (S j = 1 ∧ ν' (ν j) = p) * v j := fun j ↦ by
    rw [Fintype.sum_eq_single (ν j) fun q hq ↦ by rw [prop_indicator_eq_zero_of_not (p := S j = 1 ∧ ν j = q) fun h' ↦ hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [active_fiber_sum_eq_at_injective_image h hj]; simp [hj]
    · simp [hj]
  simp only [activeFiberSum, mul_sum] at key ⊢
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ key j

end

variable [Val]

/-- Requires an injective placement on good active supports and a bounded circuit checking the compressed data. -/
def HasActiveCompressionCircuit (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (IsDiscriminantCoprimePrime : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, IsDiscriminantCoprimePrime S → Set.InjOn (ν S) {j | S j = 1}) ∧
  HasValuationPresentation s fun x : J ⊕ (J ⊕ P) × Kv → F ↦ unitStep (IsDiscriminantCoprimePrime (fun j ↦ x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    activeFiberSum (fun j ↦ x (.inl j)) (ν fun j ↦ x (.inl j)) (fun j ↦ x (.inr (.inl j, k))) p)

/-- Requires injective placement on good active supports and a bounded cube circuit checking the resulting fiber sums. -/
def HasCubeCompressionCircuit {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (IsDiscriminantCoprimePrime : (BinaryCube T × Q → F) → Prop)
    (ν : (BinaryCube T × Q → F) → BinaryCube T × Q → BinaryCube T × Q') : Prop :=
  (∀ S, IsDiscriminantCoprimePrime S → Set.InjOn (ν S) {p | S p = 1}) ∧
  HasTranslationValuationPresentation s fun x : BinaryCube T → Q ⊕ (Q ⊕ Q') × Kv → F ↦ unitStep (IsDiscriminantCoprimePrime (fun p ↦ x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = activeFiberSum (fun p ↦ x p.1 (.inl p.2)) (ν fun p ↦ x p.1 (.inl p.2))
      (fun p ↦ x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BinaryCube T) (S : BinaryCube T × Q → F) (p : BinaryCube T × Q) : BinaryCube T × Q₁ :=
  (p.1 + sh (ν (fun q ↦ S (p.1, q)) p.2), ν (fun q ↦ S (p.1, q)) p.2)

omit [Val] in
lemma active_fiber_sum_after_shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BinaryCube T) (S v : BinaryCube T × Q → F) (g : BinaryCube T) (p : Q₁) :
    activeFiberSum S (shift ν sh S) v (g + sh p, p) =
      activeFiberSum (fun q ↦ S (g, q)) (ν fun q ↦ S (g, q)) (fun q ↦ v (g, q)) p := by
  simp only [activeFiberSum]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg ↦ sum_eq_zero fun q _ ↦ by
    rw [prop_indicator_eq_zero_of_not, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine sum_congr rfl fun q _ ↦ congrArg (· * _) (prop_indicator_congr_iff ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by rw [h.2], h.2⟩⟩

lemma HasActiveCompressionCircuit.shift {IsDiscriminantCoprimePrime : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : HasActiveCompressionCircuit s Kv IsDiscriminantCoprimePrime ν) (sh : Q₁ → BinaryCube T) :
    HasCubeCompressionCircuit s Kv (fun S ↦ ∀ g, IsDiscriminantCoprimePrime fun q ↦ S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS ↦ ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [ActiveIndexCompression.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := translation_presentation_prod_shifts (T := T) (valuation_presentation_reindex h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv ↦
      (Sum.elim (fun q ↦ ((0 : BinaryCube T), Sum.inl q))
        (fun c ↦ (c.1.elim (fun _ ↦ 0) sh, Sum.inr c)) i : BinaryCube T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine translation_presentation_mono_congr H le_rfl fun x ↦ ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, prod_prop_indicator]
    refine prop_indicator_congr_iff ⟨fun ⟨hG, hO⟩ g ↦ ⟨hG g, fun p k ↦ ?_⟩, fun H ↦ ⟨fun g ↦ (H g).1, fun g q k ↦ ?_⟩⟩
    · rw [hO, active_fiber_sum_after_shift]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (active_fiber_sum_after_shift ν sh (fun p ↦ x p.1 (Sum.inl p.2)) (fun p ↦ x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma HasCubeCompressionCircuit.comp {G : (BinaryCube T × Q → F) → Prop} {ν : (BinaryCube T × Q → F) → BinaryCube T × Q → BinaryCube T × Q₁}
    {G' : (BinaryCube T × Q₁ → F) → Prop} {ν' : (BinaryCube T × Q₁ → F) → BinaryCube T × Q₁ → BinaryCube T × Q₂}
    (h : HasCubeCompressionCircuit s (Option Kv) G ν) (h' : HasCubeCompressionCircuit s' Kv G' ν') :
    HasCubeCompressionCircuit (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S ↦ G S ∧ G' (activeFiberSum S (ν S) S))
      fun S p ↦ ν' (activeFiberSum S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ ↦ ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : activeFiberSum S (ν S) S (ν S p₁) = 1 := (active_fiber_sum_eq_at_injective_image (h.1 S hG) h₁).trans h₁
    have a₂ : activeFiberSum S (ν S) S (ν S p₂) = 1 := (active_fiber_sum_eq_at_injective_image (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q ↦ .inl (.inl q)) fun c ↦
        c.1.elim (fun q ↦ c.2.elim (.inl (.inl q)) fun k ↦ .inl (.inr (.inl q, k))) fun q₁ ↦ .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ ↦ .inr (q₁, none)) fun c ↦
        c.1.elim (fun q₁ ↦ .inr (q₁, some c.2)) fun q₂ ↦ .inl (.inr (.inr q₂, c.2))
    have H := translation_presentation_sum_bits (B := Q₁ × Option Kv)
      (translation_presentation_mul (translation_presentation_comp_single_bits h.2 (f := fun z i ↦ z (r₁ i)) fun i ↦ ⟨r₁ i, id, fun _ ↦ rfl⟩)
        (translation_presentation_comp_single_bits h'.2 (f := fun z i ↦ z (r₂ i)) fun i ↦ ⟨r₂ i, id, fun _ ↦ rfl⟩))
    refine translation_presentation_mono_congr H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x ↦ ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← indicator_and_eq_mul]
    refine (ValuationComparisonCircuits.sum_indicator_eq_left_apply (fun g (c : Q₁ × Option Kv) ↦ activeFiberSum (fun p ↦ x p.1 (Sum.inl p.2))
      (ν fun p ↦ x p.1 (Sum.inl p.2)) (fun p ↦ c.2.elim (x p.1 (Sum.inl p.2)) fun k ↦ x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b ↦ ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) ↦ activeFiberSum (fun p ↦ x p.1 (Sum.inl p.2))
      (ν fun p ↦ x p.1 (Sum.inl p.2)) (fun p ↦ c.2.elim (x p.1 (Sum.inl p.2)) fun k ↦ x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g ↦ funext fun c ↦ by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k ↦ ?_⟩
      rw [hO, active_fiber_sum_comp (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o ↦ by cases o <;> rfl⟩, ?_, fun g q k ↦ ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, active_fiber_sum_comp (h.1 _ hG)]

lemma HasCubeCompressionCircuit.mono {G : (BinaryCube T × Q → F) → Prop} {ν : (BinaryCube T × Q → F) → BinaryCube T × Q → BinaryCube T × Q₂}
    (h : HasCubeCompressionCircuit s Kv G ν) (hs : s ≤ s') : HasCubeCompressionCircuit s' Kv G ν :=
  ⟨h.1, translation_presentation_mono_congr h.2 hs fun _ ↦ rfl⟩

omit [Val] in
lemma weight_shifted_support_le_color_sum {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → BinaryCube T) {S : BinaryCube T × Q → F}
    (h : Set.InjOn (shift ν (fun p ↦ ι (col p)) S) {p | S p = 1}) (g : BinaryCube T) :
    wt (fun p ↦ activeFiberSum S (shift ν (fun p ↦ ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q ↦ S (g - ι d, q)) q) = d} := by
  have hsub : ({p | activeFiberSum S (shift ν (fun p ↦ ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      univ.biUnion fun d ↦ ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q ↦ S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q ↦ S (g - ι d, q)) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, active_fiber_sum_support_iff h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun d _ ↦ card_image_le))

end ActiveIndexCompression
end

section
namespace ActiveIndexCompression

lemma exists_balanced_coloring (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p ↦ (e p).1, fun d ↦ ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (card_le_card_of_injOn (fun p ↦ (e p).2) (fun _ _ ↦ mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  exact (Nat.mul_le_mul_left (card D) h1).trans (by linarith [Nat.mul_div_le (card P) (card D)])

def thresholdIndex (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma weight_threshold_monotone (a : ℕ) : Monotone (thresholdIndex a) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero => simp [thresholdIndex]
  | succ l =>
    simp only [thresholdIndex]
    gcongr <;> omega

lemma scale_bound_of_threshold_le {a n l : ℕ} (h : thresholdIndex a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l <;> simp [thresholdIndex, pow_succ, ← mul_assoc] at * <;> omega

lemma exists_endomorphism_with_blocks (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), thresholdIndex a m ≤ n ∧ n < thresholdIndex a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h ↦ absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < thresholdIndex a (l + 1) := ⟨j, by simp only [thresholdIndex]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [thresholdIndex]; omega)
  have hlo : thresholdIndex a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [thresholdIndex]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩⟩
  · have := (weight_threshold_monotone a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma bounded_circuit_weight_branch {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → ValuationLaurentAlgebra} (r : J → ι) (h : HasValuationPresentation s Φ) (h' : HasValuationPresentation s' Ψ)
    (shift_scale_tendsto_atTop : card J < 2 ^ w) (hn : n < 2 ^ w) :
    HasValuationPresentation (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x ↦ if wt (fun j ↦ x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j ↦ x (r j)) < 2 ^ w := fun x ↦ (card_filter_le _ _).trans_lt shift_scale_tendsto_atTop
  have hCoordinateProjection : ∀ q : ι ⊕ Option (Fin w), DependsOnSingleBit fun x : ι ⊕ Option (Fin w) → F ↦ x q :=
    fun q ↦ ⟨q, id, fun _ ↦ rfl⟩
  have hconst : ∀ c : F, DependsOnSingleBit fun _ : ι ⊕ Option (Fin w) → F ↦ c :=
    fun c ↦ ⟨.inr none, fun _ ↦ c, fun _ ↦ rfl⟩
  have h1 := presentation_hamming_weight_uniform (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j ↦ x (.inl (r j)))
    (o := fun x i ↦ x (.inr (some i)))
    (fun _ ↦ hCoordinateProjection _) (fun _ ↦ hCoordinateProjection _)
  have h2 := ValuationComparisonCircuits.presentation_binary_lt_with_tie w (a := fun (x : ι ⊕ Option (Fin w) → F) i ↦ x (.inr (some i)))
    (b := fun _ ↦ natToBinaryDigits w n) (ci := fun _ ↦ 0)
    (co := fun x ↦ x (.inr none)) (fun _ ↦ hCoordinateProjection _) (fun _ ↦ hconst _) (hconst 0) (hCoordinateProjection _)
  have h3 := presentation_ite_single_bit (b := fun x : ι ⊕ Option (Fin w) → F ↦ x (.inr none)) (hCoordinateProjection _) (valuation_presentation_reindex h Sum.inl)
    (valuation_presentation_reindex h' Sum.inl)
  refine HasValuationPresentation.mono (presentation_sum_auxiliary_bits (B := Option (Fin w)) (HasValuationPresentation.mul (presentation_and_indicator h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x ↦ ?_
  have hWitnessSideConditions : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_eq_single (fun o ↦ o.elim (unitStep (wt (fun j ↦ x (r j)) < n)) (natToBinaryDigits w (wt fun j ↦ x (r j))))]
  · by_cases hc : wt (fun j ↦ x (r j)) < n <;> simp [unitStep, hc, binary_digits_to_nat_of_nat (hW x), binary_digits_to_nat_of_nat hn, hWitnessSideConditions]
  · intro y _ hy
    simp only [unitStep]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, binary_digits_to_nat_of_nat hn, e1, hWitnessSideConditions, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j ↦ x (r j)) < n
      · simp only [unitStep, hc, ite_true]; exact e2.2 hc
      · simp only [unitStep, hc, ite_false]
        exact (val_field_bit_eq_zero_or_one (y none)).resolve_right fun e ↦ hc (e2.1 e)
    | some i => exact congrFun (eq_nat_to_binary_digits_of_value_eq e1) i
  · simp

theorem stepRankOscillation : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      HasActiveCompressionCircuit (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ ↦ True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := asymptoticJetPairing
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k shift_scale_tendsto_atTop hk hD ↦ ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have hPowerOrMembershipBound : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l ↦ by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel l.is_le, mul_comm]
  have hExtensionPairCondition : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l ↦ by
    rw [← hPowerOrMembershipBound l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  choose ScaleDestination scaleDestinationFintype scalePlacement hcard hinj hpc using fun l : Fin (j + 1) ↦ hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rwa [hPowerOrMembershipBound])
    (le_trans (hExtensionPairCondition l) hk)
  choose cl hExtensionProperty using fun l ↦ exists_balanced_coloring (ScaleDestination l) D
  choose sc hCardinalityPos using fun n ↦ exists_endomorphism_with_blocks a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S ↦ (card_filter_le _ _).trans shift_scale_tendsto_atTop
  have hWeightInScaleInterval := fun S : J → F ↦ (hCardinalityPos _ (hwt S) _).2 rfl
  have hUniformPointwiseBound : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S ↦ by
    have := (hWeightInScaleInterval S).2; simp only [thresholdIndex] at this; omega
  refine ⟨Σ l : Fin (j + 1), ScaleDestination l, inferInstance, fun S i ↦ ⟨sc (wt S), scalePlacement (sc (wt S)) S i⟩,
    fun q ↦ cl q.1 q.2, ?card, ?compressionGoal, ?exists_coloring_separating_perm_moves⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l ↦ 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc _ ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := sum_le_sum fun l _ ↦ (hcard l).trans (by rw [mul_assoc _ a]; gcongr; omega)
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by rw [← mul_sum]; gcongr; omega
      _ ≤ _ := by ring_nf; omega
  case exists_coloring_separating_perm_moves =>
    intro S d
    have h3 := scale_bound_of_threshold_le (hWeightInScaleInterval S).1
    calc _ ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ (card_le_card_of_injOn (scalePlacement _ S) (fun i hi ↦ by simp at hi ⊢; exact hi.2) fun i hi i' hi' ↦ by simp at hi hi'; exact hinj _ S (hUniformPointwiseBound S) hi.1 hi'.1)
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := (hExtensionProperty _ d).trans (add_le_add (hcard _) hD)
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ _ := by nlinarith [Nat.zero_le (c * (j + 1) * (2 * wt S + a)), Nat.zero_le ((j + 1) * (2 * wt S + a))]
  case compressionGoal =>
    refine ⟨fun S _ i hi i' hi' e ↦ hinj _ S (hUniformPointwiseBound S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hCoordinateProjection : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ScaleDestination l)) × Kv,
        DependsOnSingleBit fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ScaleDestination l)) × Kv → F ↦ x q := fun q ↦ ⟨q, id, fun _ ↦ rfl⟩
    have integerNodeProjectiveConv : ∀ l : Fin (j + 1), HasValuationPresentation (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ScaleDestination l)) × Kv → F ↦
        unitStep (∀ (p : ScaleDestination l) (supportBits : Kv), x (.inr (.inr ⟨l, p⟩, supportBits)) = 0) := fun l ↦ by
      refine valuation_presentation_mono_size (presentation_forall_indicator fun p ↦ presentation_forall_indicator fun supportBits ↦ have h := hCoordinateProjection (.inr (.inr ⟨l, p⟩, supportBits)); presentation_ternary_predicate h h h fun b _ _ ↦ b = 0) ?_
      calc _ ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := Nat.mul_le_mul ((hcard l).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (hExtensionPairCondition l))) (by omega)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), HasValuationPresentation (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ScaleDestination l)) × Kv → F ↦
        unitStep (wt (fun i ↦ x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : ScaleDestination l) (supportBits : Kv),
          x (.inr (.inr ⟨l, p⟩, supportBits)) = ∑ i, unitStep (x (.inl i) = 1 ∧ scalePlacement l (fun i ↦ x (.inl i)) i = p) *
            x (.inr (.inl i, supportBits))) := fun l ↦ by
      refine valuation_presentation_mono_size (valuation_presentation_reindex (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [hPowerOrMembershipBound l]
      simp only [hM, ← mul_assoc]
      gcongr <;> omega
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have hCompanionIdentity : ∀ l : Fin (j + 1), thresholdIndex a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l ↦ by
      have := hExtensionPairCondition l; simp only [thresholdIndex]; omega
    have hw0 : ∀ l : Fin (j + 1), thresholdIndex a l < 2 ^ (k + 2) := fun l ↦
      lt_of_le_of_lt (weight_threshold_monotone a (Nat.le_succ _)) (hCompanionIdentity l)
    have hT := fun l : Fin (j + 1) ↦ valuation_presentation_mono_size (bounded_circuit_weight_branch Sum.inl
      (bounded_circuit_weight_branch Sum.inl (integerNodeProjectiveConv l) (hF l) hw1 (hw0 l)) (integerNodeProjectiveConv l) hw1 (hCompanionIdentity l))
      (s' := (210 * c + 88000) * M) (by linarith)
    refine HasValuationPresentation.mono (presentation_prod_uniform_size hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x ↦ ?_
    have hS := hWeightInScaleInterval (fun i ↦ x (.inl i))
    simp only [true_and, Sigma.forall]
    rw [indicator_forall_eq_prod]
    refine prod_congr rfl fun l _ ↦ ?_
    by_cases hl : sc (wt fun i ↦ x (.inl i)) = l
    · subst hl
      rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
      congr 1
      apply propext
      simp only [hUniformPointwiseBound (fun i ↦ x (.inl i)), true_and, activeFiberSum, Sigma.mk.inj_iff, heq_eq_eq]
    · have hz : ∀ v (p : ScaleDestination l), activeFiberSum (fun i ↦ x (.inl i))
          (fun i ↦ (⟨sc (wt fun i ↦ x (.inl i)), scalePlacement (sc (wt fun i ↦ x (.inl i))) (fun i ↦ x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), ScaleDestination l)) v ⟨l, p⟩ = 0 :=
        fun v p ↦ active_fiber_sum_eq_zero_of_empty fun i _ e ↦ hl (congrArg Sigma.fst e)
      simp only [hz]
      by_cases h1 : wt (fun i ↦ x (.inl i)) < thresholdIndex a ((l : ℕ) + 1)
      · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h ↦ hl ((hCardinalityPos _ (hwt _) l).1 ⟨h, h1⟩))]
      · rw [ite_eq_right h1]

end ActiveIndexCompression
end

section
namespace ActiveIndexCompression

def fiberLoad {T : ℕ} {Q : Type} [Fintype Q] (S : BinaryCube T × Q → F) (g : BinaryCube T) : ℕ := wt fun q ↦ S (g, q)

lemma sum_fiber_load_eq_weight {T : ℕ} {Q : Type} [Fintype Q] (S : BinaryCube T × Q → F) : ∑ g, fiberLoad S g = wt S := by
  simp only [fiberLoad, wt, card_filter]
  exact (Fintype.sum_prod_type (f := fun p : BinaryCube T × Q ↦ if S p = 1 then (1 : ℕ) else 0)).symm

/-- Decomposes the cube into two nearly equal coordinate groups whose translated double sums enumerate the original cube. -/
lemma exists_balanced_cube_coordinate_split (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : BinaryCube T₁ → BinaryCube T) (ι₂ : BinaryCube T₂ → BinaryCube T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : BinaryCube T → ℕ) (g : BinaryCube T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  have hT : T / 2 + (T - T / 2) = T := by omega
  let σ := finSumFinEquiv.trans (finCongr hT)
  let Φ : BinaryCube (T - T / 2) × BinaryCube (T / 2) ≃ BinaryCube T := (Equiv.prodComm _ _).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (σ.arrowCongr (Equiv.refl _)))
  refine ⟨T / 2, T - T / 2, fun d i ↦ Sum.elim d 0 (σ.symm i),
    fun e i ↦ Sum.elim 0 e (σ.symm i),
    by omega, by omega, hT, fun n g ↦ ?_⟩
  calc _ 
      = ∑ p, n (g - Φ p) := by
        rw [Fintype.sum_prod_type]
        refine Fintype.sum_congr _ _ fun e ↦ Fintype.sum_congr _ _ fun d ↦ congrArg n ?_
        ext i
        rcases h : σ.symm i with j | j <;> simp [Φ, h]
    _ = _ := (Φ.sum_comp fun x ↦ n (g - x)).trans ((Equiv.subLeft g).sum_comp n)

variable [Val]

theorem identityRankArrow : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : BinaryCube t → BinaryCube T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (BinaryCube T × Q → F) → Prop) (ν : (BinaryCube T × Q → F) → BinaryCube T × Q → BinaryCube T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      HasCubeCompressionCircuit (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * fiberLoad (activeFiberSum S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, fiberLoad S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, hc, hCountablySpanningIci⟩ := stepRankOscillation
  refine ⟨c, hc, fun T Q Kv _ _ t ι j a k hQ hk ht ↦ ?_⟩
  have hD : card (BinaryCube t) = 2 ^ t := by simp [BinaryCube]
  obtain ⟨P, _, ν, col, hP, hColorCompressionCircuit, hcol⟩ := hCountablySpanningIci Q Kv (BinaryCube t) j a k hQ hk (by rwa [hD])
  have hC := hColorCompressionCircuit.shift (T := T) fun p ↦ ι (col p)
  refine ⟨P, inferInstance, fun _ ↦ ∀ _ : BinaryCube T, True, shift ν fun p ↦ ι (col p), hP, fun S g ↦ trivial, hC,
    fun S g ↦ (Nat.mul_le_mul_left _ (weight_shifted_support_le_color_sum col ι (hC.1 S fun _ ↦ trivial) g)).trans ?_⟩
  rw [mul_sum, ← hD]
  exact (sum_le_sum fun d _ ↦ hcol _ d).trans_eq (by rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] <;> rfl)

omit [Val] in
lemma fiber_load_le_of_two_averages {T T₁ T₂ b a a' w : ℕ} {ι₁ : BinaryCube T₁ → BinaryCube T} {ι₂ : BinaryCube T₂ → BinaryCube T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : BinaryCube T → ℕ} (g : BinaryCube T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have hcard : card (BinaryCube T₂) = 2 ^ T₂ := by simp [BinaryCube]
  have hP : 2 ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have hsum : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (2 * w + 2 ^ T * a) := by
    rw [mul_sum]
    exact (sum_le_sum fun e _ ↦ h₁ (g - ι₂ e)).trans_eq (by rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, hcard, smul_eq_mul, hP]; ring)
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos two_pos T)
  calc _ ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := by rw [hP, mul_assoc]; gcongr
    _ = 2 * b * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + b * b * a * 2 ^ T := by rw [hP]; ring
    _ ≤ 2 * b * (b * (2 * w + 2 ^ T * a)) + b * b * a * 2 ^ T := by gcongr
    _ ≤ 2 * b * (b * (2 * (2 * a' * 2 ^ T) + 2 ^ T * a')) + b * b * a' * 2 ^ T := by gcongr
    _ = _ := by ring

end ActiveIndexCompression
end

section
attribute [local instance] Val.elimChainWitness_empty

/-- Controls the scale selected by rounding or the resulting valuation bound. -/
private lemma roundedScaleBound {W i : ℕ} (h : 2 ^ i ≤ W) : W ≤ 2 ^ i * (W / 2 ^ i + 1) ∧ 2 ^ i * (W / 2 ^ i + 1) ≤ 2 * W := by
  refine ⟨(Nat.lt_mul_div_succ W (by positivity)).le, ?_⟩
  have := Nat.mul_div_le W (2 ^ i)
  rw [mul_add, mul_one]
  omega

/-- Compresses active cube indices into a smaller destination type with a bounded circuit and explicit conditions for injective placement. -/
theorem compressCubeSupport : ∃ c, ∀ (T W j κ : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv], card Q ≤ W → κ ≤ j →
    2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    ∃ (Q' : Type) (_ : Fintype Q') (IsDiscriminantCoprimePrime : (BinaryCube T × Q → F) → Prop) (ν : (BinaryCube T × Q → F) → BinaryCube T × Q → BinaryCube T × Q'),
      2 ^ κ * card Q' ≤ c * (j + 1) ^ 3 * W ∧ (∀ S, 2 ^ κ * wt S ≤ 2 * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
      (∀ S, IsDiscriminantCoprimePrime S → Set.InjOn (ν S) {p | S p = 1}) ∧
      HasTranslationValuationPresentation (c * (j + 1) ^ 4 * W * (card Kv + T + 1)) fun x : BinaryCube T → Q ⊕ (Q ⊕ Q') × Kv → F =>
        unitStep (IsDiscriminantCoprimePrime (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k, x g (.inr (.inr q, k)) =
          activeFiberSum (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
            (fun p => x p.1 (.inr (.inl p.2, k))) (g, q)) := by
  obtain ⟨c, c0, hst⟩ := ActiveIndexCompression.identityRankArrow
  obtain ⟨c', hcon⟩ := asymptoticJetPairing
  refine ⟨250 * (c + 1) ^ 4 * (c' + 1), ?_⟩
  intro T W j κ Q Kv _ _ hQ hκ hW hWidthOrHeightUpperBound
  have hHalfDimensionBudget : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans hWidthOrHeightUpperBound)
  have hScalePowerLeWidth : 2 ^ j ≤ W := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW
  have hSmallPowerLeWidth : 2 ^ κ ≤ W := (Nat.pow_le_pow_right (by norm_num) hκ).trans hScalePowerLeWidth
  have hThresholdCase : ∀ t, t ≤ T / 2 + 1 → 2 ^ t ≤ W / 2 ^ j + 1 := fun t ht ↦
    ((Nat.le_div_iff_mul_le (by positivity)).2 (by
      rw [← pow_add]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)).trans (Nat.le_succ _)
  have hRoundedWidthsMonotone : W / 2 ^ j + 1 ≤ W / 2 ^ κ + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hκ) (by positivity))
  obtain ⟨hj1, hj2⟩ := roundedScaleBound hScalePowerLeWidth
  obtain ⟨hCastLower, hCastUpper⟩ := roundedScaleBound hSmallPowerLeWidth
  generalize W / 2 ^ j + 1 = a at hThresholdCase hRoundedWidthsMonotone hj1 hj2
  generalize W / 2 ^ κ + 1 = a' at hRoundedWidthsMonotone hCastLower hCastUpper
  generalize hC : 11 * c ^ 2 = C
  have hb1 : 1 ≤ c * (j + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hRelTendstoZero : 11 * (c * (j + 1)) ^ 2 = C * (j + 1) ^ 2 := by rw [← hC]; ring
  have hB : c * (j + 1) ≤ C * (j + 1) ^ 2 := by rw [← hRelTendstoZero]; nlinarith
  have hPowerOrMembershipBound : C * (j + 1) ^ 2 * (2 * W) ≤ 2 ^ (C + 2 * j + T + 1) := by
    have e1 : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have e2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have hFirstDerivedBound : 2 * W ≤ 2 ^ (T + 1) := by rw [pow_succ]; omega
    calc C * (j + 1) ^ 2 * (2 * W) ≤ 2 ^ C * (2 ^ j) ^ 2 * 2 ^ (T + 1) := by gcongr
      _ = 2 ^ (C + 2 * j + T + 1) := by ring
  generalize hk : C + 2 * j + T + 1 = k at hPowerOrMembershipBound
  have hX : 2 ^ j * (c * (j + 1) * a) ≤ c * (j + 1) * (2 * W) := by nlinarith
  obtain ⟨T₁, T₂, ι₁, ι₂, hT₁, hT₂, hDecompositionRelation, hsum⟩ := ActiveIndexCompression.exists_balanced_cube_coordinate_split T
  obtain ⟨Q₁, _, G₁, ν₁, hQ₁, hG₁, m₁, hl₁⟩ := hst T Q (Option Kv) T₁ ι₁ j a k (hQ.trans hj1)
    (by nlinarith) (hThresholdCase T₁ hT₁)
  obtain ⟨Q₂, _, G₂, ν₂, hQ₂, hG₂, m₂, hl₂⟩ := hst T Q₁ (Option Kv) T₂ ι₂ j (c * (j + 1) * a) k
    (hQ₁.trans (le_of_eq (by ring))) (by nlinarith) ((hThresholdCase T₂ hT₂).trans (Nat.le_mul_of_pos_left _ hb1))
  have g₁ : card Q₂ ≤ 2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a') := by
    grw [hQ₂]; rw [mul_left_comm (2 ^ j)]; grw [hj2, hCastLower]; clear * -; ring_nf; omega
  have g₂ : 11 * (c * (j + 1)) ^ 2 * a' ≤ 2 ^ k :=
    calc 11 * (c * (j + 1)) ^ 2 * a' ≤ 11 * (c * (j + 1)) ^ 2 * (2 * W) :=
          Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans hCastUpper)
      _ ≤ 2 ^ k := hRelTendstoZero ▸ hPowerOrMembershipBound
  obtain ⟨Q₃, _, ν₃, hFinalCompressionCardBound, m₃⟩ := hcon Q₂ Kv κ (11 * (c * (j + 1)) ^ 2 * a') k g₁ g₂
  refine ⟨Q₃, inferInstance, _, _, ?_, fun S hS ↦ ⟨hG₁ S, hG₂ _, fun g ↦ ?_⟩, (m₁.comp (m₂.comp (ActiveIndexCompression.HasActiveCompressionCircuit.shift m₃ fun _ ↦ 0))).mono (by
    rw [Fintype.card_option]; grw [hQ₁, hQ₂]; rw [mul_left_comm (2 ^ j), mul_left_comm (2 ^ κ)]; grw [hj2, hCastUpper, hκ]; subst hk hC; clear * -; ring_nf; omega)⟩
  · grw [hFinalCompressionCardBound]
    rw [mul_left_comm (2 ^ κ), mul_left_comm (2 ^ κ)]
    grw [hCastUpper, hκ]
    clear * -
    ring_nf
    omega
  · have hw : wt S ≤ 2 * a' * 2 ^ T := by
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ κ)
      calc 2 ^ κ * wt S ≤ 2 * W * 2 ^ T := hS
        _ ≤ 2 * (2 ^ κ * a') * 2 ^ T := by gcongr
        _ = 2 ^ κ * (2 * a' * 2 ^ T) := by ring
    exact ActiveIndexCompression.fiber_load_le_of_two_averages hDecompositionRelation g ((hsum _ g).trans (ActiveIndexCompression.sum_fiber_load_eq_weight S)) hw hRoundedWidthsMonotone (fun g ↦ hl₁ S g) (hl₂ _ g)

end

section
open Function Real Equiv Equiv.Perm Fintype
variable [Val]
variable {J : Type} [Fintype J]

lemma card_perms_avoiding_subset_le (A B : Finset J) : #{g : Equiv.Perm J | ∀ a ∈ A, g a ∉ B} * card J ^ #A ≤
    card (Equiv.Perm J) * (card J - #B) ^ #A := by
  -- Each restriction to A extends to a permutation. The remaining freedom is a permutation of its complement.
  choose f hf using fun g : A ↪ ↥Bᶜ ↦ exists_extending_pair _ _ (Subtype.val_injective.comp g.injective) Subtype.val_injective
  grw [card_le_card_of_surjOn (s := univ)
    (fun p : Perm ↥Aᶜ × _ ↦ (f p.2)⁻¹ * ofSubtype p.1) ?_]
  · simp [card_perm, card_embedding_eq, ← Nat.factorial_mul_descFactorial (card_le_univ A), mul_assoc]
    gcongr 1
    induction #A
    all_goals simp [Nat.descFactorial_succ, pow_succ']
    rename_i k ih
    rw [mul_mul_mul_comm, mul_mul_mul_comm (card J - k)]
    gcongr 1
    simp only [Nat.sub_mul _ k, mul_comm (card J)]
    gcongr
    omega
  · intro g hg
    let u : A ↪ ↥Bᶜ := g.toEmbedding.subtypeMap (by simpa using hg)
    obtain ⟨v, hv⟩ := (mem_range_ofSubtype_iff (p := (· ∈ Aᶜ)) (g := f u * g)).mpr
      (by simpa [Set.subset_def, Perm.mem_support, not_imp_not] using! hf u)
    exact ⟨(v, u), mem_univ _, by simp [hv]⟩

/-- There is a finite permutation family that connects every pair of sufficiently large subsets. -/
lemma exists_perms_connecting_large_sets (Q : ℕ) : ∃ g : Fin (2 * Q * Q) → Equiv.Perm J, ∀ A B : Finset J,
    card J < Q * #A → card J < Q * #B → ∃ r, ∃ a ∈ A, g r a ∈ B := by
  by_contra! h
  choose A B a b H using h
  -- Bound every fiber of the chosen pair by the largest family avoiding such a pair.
  let S g := piFinset fun _ : Fin (2 * Q * Q) ↦ {p : Perm J | ∀ x ∈ A g, p x ∉ B g}
  obtain ⟨g, -, hm⟩ := univ.exists_max_image (card ∘ S) univ_nonempty
  have r := card_le_mul_card_image (f := fun x ↦ (A x, B x)) univ #(S g) (by
    simp at hm ⊢
    intro x
    grw [← hm x]
    apply card_le_card
    simp [S, subset_iff]
    intro y u v
    simpa [u, v] using H y)
  grw [card_le_univ (image _ _)] at r
  simp [S, card_finset, card_piFinset] at r
  have hB := card_le_univ (B g)
  have hn : 0 < card J := by grind
  have c := card_perms_avoiding_subset_le (A g) (B g)
  specialize a g
  specialize b g
  rify at r c hn a b
  rw [← le_div_iff₀ (pow_pos hn _), mul_div_assoc, ← div_pow] at c
  have t := one_sub_le_exp_neg (#(B g) / card J)
  rw [← div_self hn.ne', ← sub_div, ← Nat.cast_sub hB] at t
  grw [c, t, mul_pow, ← sq, exp_one_gt_two.le] at r
  simp [mul_assoc, ← exp_nat_mul, ← exp_add] at r
  rw [le_mul_iff_one_le_right (by positivity), one_le_exp_iff] at r
  field_simp at r
  nlinarith

def IntegralTriple (e : ℕ) (b a : Fin 3 → ℕ) : Prop :=
  a 0 = b 0 ∧ a 0 ≤ e ∧ (a 0 = e → a 1 = 0 ∧ b 2 = 0) ∧ (a 0 ≠ e → a 1 = b 1 + 1 ∧ b 2 = a 2 + 1)
lemma exists_cyclic_permutation_data (τ : Equiv.Perm J) (e : J → ℕ) (he : e.Injective) (h1 : ∀ y, e y < card J) :
    ∃ (a : J → Fin 3 → ℕ) (σ : Bool → J → J), (∀ y i, a y i < card J) ∧
    (∀ b : J → Fin 3 → ℕ, (∀ y, IntegralTriple (e (τ y)) (b y) (b (τ y))) ↔ b = a) ∧
    (∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z) ∧ (∀ s y, σ s (σ s y) = y ∧
      a (σ s y) 0 = a y 0 ∧ a (σ s y) 1 = a (cond s (τ⁻¹ y) y) 2 ∧ (τ y = y → σ s y = y)) ∧
    ∀ y, σ true (σ false y) = τ y := by
  choose l hl hm using fun y ↦ Set.exists_min_image {x | τ.SameCycle y x} e (Set.toFinite _) ⟨y, .rfl⟩
  simp at hl hm
  have L y z : τ.SameCycle y z → l z = l y := by grind [sameCycle_comm, SameCycle.trans]
  have lt y := L y _ (.apply_right .rfl)
  have lk y k : l (τ^[k] (l y)) = l y := L _ _ (hl y).pow_right
  let N y := minimalPeriod τ (l y)
  have ex y : ∃ k < N y, τ^[k] (l y) = y := by
    obtain ⟨k, h⟩ := (hl y).symm.exists_nat_pow_eq
    exact ⟨k % N y, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts _)),
      iterate_mod_minimalPeriod_eq.trans h⟩
  choose p hp eq using ex
  have pk y k (h : k < N y) : p (τ^[k] (l y)) = k := by
    apply iterate_injOn_Iio_minimalPeriod _ h
    all_goals grind
  -- The two counters measure distance from the cycle minimum and distance to its predecessor.
  let d y := N y - 1 - p y
  let a y := ![e (l y), p y, d y]
  have sol y : IntegralTriple (e (τ y)) (a y) (a (τ y)) := by
    simp [IntegralTriple, a, lt, hm y _ (.apply_right .rfl)]
    have := pk y 0
    have := iterate_succ_apply' τ (p y) (l y)
    grind [iterate_minimalPeriod, iterate_zero_apply]
  -- Reversing the cycle exchanges the counters.
  let r y := τ^[d y] (l y)
  have rev y : l (r y) = l y ∧ p (r y) = d y ∧ d (r y) = p y := by grind
  refine ⟨a, fun s y ↦ cond s (τ (r y)) (r y),
    ?_, fun b ↦ ⟨fun H ↦ ?_, by rintro rfl; exact sol⟩, ?_⟩
  all_goals simp [a, IntegralTriple, lt, Bool.forall_bool, funext_iff, Fin.forall_fin_succ] at sol ⊢
  · intro y
    have : N y ≤ card J := minimalPeriod_le_card
    grind
  · unfold IntegralTriple at H
    clear * - H sol lt
    -- Induct forward from the minimum, then backward on the proposed second counter.
    have hb y : b y 0 < e (l y) ∨ b y 0 = e (l y) ∧ b y 1 = p y := by
      induction h : p y generalizing y
      all_goals
        obtain ⟨x, rfl⟩ := τ.surjective y
        grind -zetaDelta
    intro y
    induction h : b y 2 generalizing y
    all_goals grind -zetaDelta
  · grind -zetaDelta

/-- Requires each active index to have exactly one other active index with the same tag, opposite bit, and equal payload. -/
def HasActiveTagPairing {J T V : Type} (ac : J → Prop) (IsForwardPartner : J → F) (tg : J → T) (slotPayload : J → V) : Prop := ∀ i, ac i →
  ∃ j, ac j ∧ tg i = tg j ∧ IsForwardPartner i ≠ IsForwardPartner j ∧ slotPayload i = slotPayload j ∧ ∀ k, ac k → tg i = tg k → k = i ∨ k = j
lemma fin_prob_eq_filter_card_div {J StatusCodeIndex Kv : Type} (y : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) :
    digitProductMeasure y = unitStep (HasActiveTagPairing (fun j => y (j, .inl (.inl true)) = 1) (fun j => y (j, .inl (.inl false)))
      (fun j k => y (j, .inl (.inr k))) fun j k => y (j, .inr k)) := by
  apply prop_indicator_congr_iff
  simp [HasActiveTagPairing, baseFiltrationAtDepth, ShareActiveTag, funext_iff]
  grind
section
variable {J T V : Type} {ac : J → Prop} {IsForwardPartner : J → F} {tg : J → T} {slotPayload : J → V}
lemma tag_pairing_iff_partner_payload_eq (σ : J → J)
    (h : ∀ i, ac i → ac (σ i) ∧ IsForwardPartner i ≠ IsForwardPartner (σ i) ∧ ∀ k, ac k → (tg i = tg k ↔ k = i ∨ k = σ i)) :
    HasActiveTagPairing ac IsForwardPartner tg slotPayload ↔ ∀ i, ac i → slotPayload i = slotPayload (σ i) := by
  unfold HasActiveTagPairing
  grind
lemma tag_pairing_iff_blockwise {ι : Type} {I : ι → Type} (e : ∀ κ, I κ → J) (he : ∀ κ, (e κ).Injective)
    (h1 : ∀ j, ac j → ∃ κ i, e κ i = j) (h2 : ∀ κ i κ' i', tg (e κ i) = tg (e κ' i') → κ = κ') :
    HasActiveTagPairing ac IsForwardPartner tg slotPayload ↔ ∀ κ, HasActiveTagPairing (ac ∘ e κ) (IsForwardPartner ∘ e κ) (tg ∘ e κ) (slotPayload ∘ e κ) := by
  unfold HasActiveTagPairing
  grind
end

end

namespace FiltrationLift
section
attribute [local instance] Val.elimChainWitness_empty

variable {O P Q G J J' : Type}

abbrev actOnFiltration [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := activeFiberSum (fun _ ↦ 1) φ v (some p)

/-- Requires inputs mapping to the same defined value to be equal. -/
def IsInjectiveOnDefinedValues (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma partial_fiber_sum_eq_indicator_sum (φ : O → Option P) (v : O → F) (p : P) : actOnFiltration φ v p = ∑ o, unitStep (φ o = some p) * v o := by
  simp [actOnFiltration, activeFiberSum]

lemma partial_fiber_sum_at_injective_image (h : IsInjectiveOnDefinedValues φ) {o : O} (e : φ o = some p) : actOnFiltration φ v p = v o := by
  rw [partial_fiber_sum_eq_indicator_sum, sum_eq_single o (fun b _ hb ↦ by rw [prop_indicator_eq_zero_of_not (fun e' ↦ hb (h _ _ _ e' e)), zero_mul]) (by simp)]
  rw [prop_indicator_eq_one_of e, one_mul]

lemma partial_fiber_sum_eq_zero_of_empty (e : ∀ o, φ o ≠ some p) : actOnFiltration φ v p = 0 := by
  rw [partial_fiber_sum_eq_indicator_sum]
  exact sum_eq_zero fun o _ ↦ by rw [prop_indicator_eq_zero_of_not (e o), zero_mul]

lemma exists_preimage_of_partial_sum_eq_one (e : actOnFiltration φ v p = 1) : ∃ o, φ o = some p := by
  by_contra hn
  exact zero_ne_one ((partial_fiber_sum_eq_zero_of_empty fun o ho ↦ hn ⟨o, ho⟩).symm.trans e)

lemma partial_fiber_sum_eq_of_same_fiber {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : actOnFiltration φ v p = actOnFiltration φ' v q := by
  rw [partial_fiber_sum_eq_indicator_sum, partial_fiber_sum_eq_indicator_sum]
  exact sum_congr rfl fun o _ ↦ by rw [prop_indicator_congr_iff (e o)]

lemma partial_fiber_sum_bind [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    actOnFiltration ψ (actOnFiltration φ v) q = actOnFiltration (fun o ↦ (φ o).bind ψ) v q := by
  simp only [partial_fiber_sum_eq_indicator_sum, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun o _ ↦ ?_
  rw [← sum_mul]
  congr 1
  rcases φ o with _ | p₀
  · simp
  · rw [sum_eq_single p₀ (fun b _ hb ↦ by rw [prop_indicator_eq_zero_of_not (p := some p₀ = some b) (by simpa using Ne.symm hb), mul_zero]) (by simp)]
    simp
end

/-- Retains only defined destinations in the left summand. -/
def restrictLeftDestination (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p ↦ p.2.elim (fun s ↦ some (p.1, s)) fun _ ↦ none

lemma restrict_left_map_eq_some_iff {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : restrictLeftDestination Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold restrictLeftDestination
  rcases Ψ o with _ | ⟨g, s | j⟩ <;> simp [Prod.ext_iff]

lemma IsInjectiveOnDefinedValues.restrictLeftDestination {Ψ : O → Option (G × (J ⊕ P))} (h : IsInjectiveOnDefinedValues Ψ) : IsInjectiveOnDefinedValues (restrictLeftDestination Ψ) := by
  intro a b p ha hb
  rw [restrict_left_map_eq_some_iff] at ha hb
  exact h a b _ ha hb

def complementPair (Ψ : O → Option (G × (J ⊕ P))) (auxiliaryApproximation : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p ↦ p.2.elim (fun s ↦ (auxiliaryApproximation (p.1, s)).map (Prod.map id .inl)) fun j ↦ some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {auxiliaryApproximation : G × J → Option (G × Q)} {o : O} {g : G}

lemma compose_left_map_left_eq_some_iff {q : Q} : complementPair Ψ auxiliaryApproximation o = some (g, .inl q) ↔ (restrictLeftDestination Ψ o).bind auxiliaryApproximation = some (g, q) := by
  unfold complementPair restrictLeftDestination
  rcases Ψ o with _ | ⟨g', s | j⟩ <;> simp

lemma compose_left_map_right_eq_some_iff {j : P} : complementPair Ψ auxiliaryApproximation o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold complementPair
  rcases Ψ o with _ | ⟨g', s | j'⟩ <;> simp

lemma IsInjectiveOnDefinedValues.complementPair (h : IsInjectiveOnDefinedValues Ψ) (h' : IsInjectiveOnDefinedValues auxiliaryApproximation) : IsInjectiveOnDefinedValues (complementPair Ψ auxiliaryApproximation) := by
  rintro a b ⟨g, q | j⟩ ha hb
  · rw [compose_left_map_left_eq_some_iff, Option.bind_eq_some_iff] at ha hb
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    obtain rfl := h' _ _ _ hx' hy'
    exact h.restrictLeftDestination a b _ hx hy
  · rw [compose_left_map_right_eq_some_iff] at ha hb
    exact h _ _ _ ha hb

lemma compose_left_map_defined (h : Ψ o ≠ none) (h' : ∀ p, restrictLeftDestination Ψ o = some p → auxiliaryApproximation p ≠ none) : complementPair Ψ auxiliaryApproximation o ≠ none := by
  obtain ⟨⟨g', s | j⟩, e⟩ := Option.ne_none_iff_exists'.mp h
  · obtain ⟨r, scaleCutoff⟩ := Option.ne_none_iff_exists'.mp (h' (g', s) (restrict_left_map_eq_some_iff.mpr e))
    simp [complementPair, e, scaleCutoff]
  · simp [complementPair, e]

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma partial_fiber_sum_comp_left (q : Q) : actOnFiltration (complementPair Ψ auxiliaryApproximation) v (g, .inl q) = actOnFiltration auxiliaryApproximation (actOnFiltration (restrictLeftDestination Ψ) v) (g, q) := by
  rw [partial_fiber_sum_bind]
  exact partial_fiber_sum_eq_of_same_fiber fun o ↦ compose_left_map_left_eq_some_iff
lemma partial_fiber_sum_comp_right (j : P) : actOnFiltration (complementPair Ψ auxiliaryApproximation) v (g, .inr j) = actOnFiltration Ψ v (g, .inr j) :=
  partial_fiber_sum_eq_of_same_fiber fun o ↦ compose_left_map_right_eq_some_iff
lemma partial_fiber_sum_restrict_left (p : G × J) : actOnFiltration (restrictLeftDestination Ψ) v p = actOnFiltration Ψ v (p.1, .inl p.2) :=
  partial_fiber_sum_eq_of_same_fiber fun o ↦ restrict_left_map_eq_some_iff
end

/-- Lifts local partial placements to cube indices by shifting each source by the displacement of its destination. -/
def liftWithShift {T : ℕ} (d : P → BinaryCube T) (φ : BinaryCube T → J → Option P) (o : BinaryCube T × J) : Option (BinaryCube T × P) :=
  (φ o.1 o.2).map fun p ↦ (o.1 + d p, p)

section
variable {T : ℕ} {d : P → BinaryCube T} {φ : BinaryCube T → J → Option P}
lemma lift_shift_eq_some_iff {o : BinaryCube T × J} {p : BinaryCube T × P} : liftWithShift d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold liftWithShift
  rcases φ o.1 o.2 with _ | r <;> simp [Prod.ext_iff] <;> grind

lemma IsInjectiveOnDefinedValues.liftWithShift (h : ∀ g, IsInjectiveOnDefinedValues (φ g)) : IsInjectiveOnDefinedValues (liftWithShift d φ) := by
  intro a b p ha hb
  rw [lift_shift_eq_some_iff] at ha hb
  have e1 : a.1 = b.1 := add_right_cancel (ha.2.trans hb.2.symm)
  exact Prod.ext e1 (h b.1 _ _ _ (e1 ▸ ha.1) hb.1)

lemma partial_fiber_sum_lift_shift [Fintype J] (v : BinaryCube T × J → F) (g : BinaryCube T) (p : P) :
    actOnFiltration (liftWithShift d φ) v (g + d p, p) = actOnFiltration (φ g) (fun a ↦ v (g, a)) p := by
  rw [partial_fiber_sum_eq_indicator_sum, partial_fiber_sum_eq_indicator_sum, Fintype.sum_prod_type, sum_eq_single g]
  · refine sum_congr rfl fun a _ ↦ ?_
    congr 1
    exact prop_indicator_congr_iff (by rw [lift_shift_eq_some_iff]; simp)
  · intro x _ hx
    refine sum_eq_zero fun a _ ↦ ?_
    rw [prop_indicator_eq_zero_of_not, zero_mul]
    rw [lift_shift_eq_some_iff]
    rintro ⟨-, e⟩
    exact hx (by simpa using e)
  · simp
end

end
end FiltrationLift

namespace FiltrationLift
section
attribute [local instance] Val.elimChainWitness_empty

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma bounded_circuit_elim_unique_witness {B : Type} [Fintype B] {p : (BinaryCube T → ι ⊕ B → F) → Prop} {q : (BinaryCube T → ι → F) → Prop}
    (h : HasTranslationValuationPresentation s fun x ↦ unitStep (p x)) (f : (BinaryCube T → ι → F) → BinaryCube T → B → F)
    (e : ∀ x b, p (fun g ↦ Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : HasTranslationValuationPresentation (card B + s) fun x ↦ unitStep (q x) :=
  translation_presentation_mono_congr (translation_presentation_sum_bits h) le_rfl fun x ↦ (ValuationComparisonCircuits.sum_indicator_eq_left_apply (f x) fun b ↦ e x b).symm

lemma bounded_circuit_and {p q : (BinaryCube T → ι → F) → Prop} (h : HasTranslationValuationPresentation s fun x ↦ unitStep (p x)) (h' : HasTranslationValuationPresentation s' fun x ↦ unitStep (q x)) :
    HasTranslationValuationPresentation (s + s') fun x ↦ unitStep (p x ∧ q x) :=
  translation_presentation_mono_congr (translation_presentation_mul h h') le_rfl fun x ↦ indicator_and_eq_mul _ _

lemma bounded_circuit_forall {I : Type} [Fintype I] {p : I → (BinaryCube T → ι → F) → Prop} (h : ∀ i, HasTranslationValuationPresentation s fun x ↦ unitStep (p i x)) :
    HasTranslationValuationPresentation (card I * s) fun x ↦ unitStep (∀ i, p i x) := by
  have key (S : Finset I) : HasTranslationValuationPresentation (S.card * s) fun x ↦ unitStep (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact translation_presentation_mono_congr (translation_presentation_rules_hold.loc (T := T) (valuation_presentation_const_one (s := 0) (ι := ι))) (by simp) fun x ↦ by simp [unitStep]
    | insert a S ha ih =>
      exact translation_presentation_mono_congr (bounded_circuit_and (h a) ih) (by rw [card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x ↦ by simp [forall_eq_or_imp]
  exact translation_presentation_mono_congr (key univ) (by simp) fun x ↦ by simp

variable [Fintype J] [Fintype J']

/-- Checks validity and payload transfer for a local partial placement with a bounded circuit. -/
def HasLocalTransferCircuit (Kv : Type) (s : ℕ) (IsDiscriminantCoprimePrime : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  HasValuationPresentation s fun x : (J ⊕ P) × (C ⊕ Kv) → F ↦ unitStep (IsDiscriminantCoprimePrime (fun a t ↦ x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = actOnFiltration (φ fun a t ↦ x (.inl a, .inl t)) (fun a ↦ x (.inl a, r)) p)

/-- Checks validity and payload transfer for a partial placement across cube fibers with a bounded circuit. -/
def HasCubeTransferCircuit (Kv : Type) (s : ℕ) (IsDiscriminantCoprimePrime : (BinaryCube T × J → C → F) → Prop)
    (Ψ : (BinaryCube T × J → C → F) → BinaryCube T × J → Option (BinaryCube T × P)) : Prop :=
  HasTranslationValuationPresentation s fun x : BinaryCube T → (J ⊕ P) × (C ⊕ Kv) → F ↦ unitStep (IsDiscriminantCoprimePrime (fun o t ↦ x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = actOnFiltration (Ψ fun o t ↦ x o.1 (.inl o.2, .inl t)) (fun o ↦ x o.1 (.inl o.2, r)) (g, p))

lemma HasCubeTransferCircuit.mono {IsDiscriminantCoprimePrime : (BinaryCube T × J → C → F) → Prop} {Ψ : (BinaryCube T × J → C → F) → BinaryCube T × J → Option (BinaryCube T × P)}
    (h : HasCubeTransferCircuit Kv s IsDiscriminantCoprimePrime Ψ) (hs : s ≤ s') : HasCubeTransferCircuit Kv s' IsDiscriminantCoprimePrime Ψ :=
  translation_presentation_mono_congr h hs fun _ ↦ rfl

lemma HasLocalTransferCircuit.liftWithShift {IsDiscriminantCoprimePrime : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : HasLocalTransferCircuit Kv s IsDiscriminantCoprimePrime φ) (d : P → BinaryCube T) :
    HasCubeTransferCircuit Kv s (fun c ↦ ∀ g, IsDiscriminantCoprimePrime fun a ↦ c (g, a)) fun c ↦ liftWithShift d fun g ↦ φ fun a ↦ c (g, a) := by
  refine translation_presentation_mono_congr (translation_presentation_prod_shifts (T := T) (valuation_presentation_reindex h fun y ↦ ((Sum.elim 0 d y.1 : BinaryCube T), y))) le_rfl fun x ↦ ?_
  rw [← indicator_forall_eq_prod]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r ↦ ?_⟩
    rw [hm (g + d p) p r, partial_fiber_sum_lift_shift]
  · intro H
    refine ⟨fun g ↦ (H g).1, fun g p r ↦ ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := partial_fiber_sum_lift_shift (d := d) (φ := fun g ↦ φ fun a t ↦ x g (.inl a, .inl t))
      (fun o ↦ x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

/-- Transfers each payload coordinate along the left part of a partial placement. -/
def transferLeftPayload {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  actOnFiltration (restrictLeftDestination Ψ) (c · t) o

lemma HasCubeTransferCircuit.complementPair [Fintype C] [Fintype Kv] {IsDiscriminantCoprimePrime : (BinaryCube T × J → C → F) → Prop} {nextValidityPredicate : (BinaryCube T × J' → C → F) → Prop}
    {Ψ : (BinaryCube T × J → C → F) → BinaryCube T × J → Option (BinaryCube T × (J' ⊕ P))}
    {auxiliaryApproximation : (BinaryCube T × J' → C → F) → BinaryCube T × J' → Option (BinaryCube T × Q)} (h : HasCubeTransferCircuit Kv s IsDiscriminantCoprimePrime Ψ) (h' : HasCubeTransferCircuit Kv s' nextValidityPredicate auxiliaryApproximation) :
    HasCubeTransferCircuit Kv (card J' * (card C + card Kv) + (s + s')) (fun c ↦ IsDiscriminantCoprimePrime c ∧ nextValidityPredicate (transferLeftPayload (Ψ c) c))
      fun c ↦ complementPair (Ψ c) (auxiliaryApproximation (transferLeftPayload (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i ↦
    i.1.elim (fun a ↦ .inl (.inl a, i.2)) fun k ↦ k.elim (fun j ↦ .inr (j, i.2)) fun p ↦ .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i ↦
    i.1.elim (fun j ↦ .inr (j, i.2)) fun q ↦ .inl (.inr (.inl q), i.2)
  have H := bounded_circuit_and (translation_presentation_comp_single_bits (f := fun z i ↦ z (r1 i)) h fun i ↦ ⟨r1 i, id, fun _ ↦ rfl⟩)
    (translation_presentation_comp_single_bits (f := fun z i ↦ z (r2 i)) h' fun i ↦ ⟨r2 i, id, fun _ ↦ rfl⟩)
  let c : (BinaryCube T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → BinaryCube T × J → C → F := fun x o t ↦ x o.1 (.inl o.2, .inl t)
  have H2 := bounded_circuit_elim_unique_witness (q := fun x ↦ (IsDiscriminantCoprimePrime (c x) ∧ nextValidityPredicate (transferLeftPayload (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = actOnFiltration (FiltrationLift.complementPair (Ψ (c x)) (auxiliaryApproximation (transferLeftPayload (Ψ (c x)) (c x)))) (fun o ↦ x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g gadgetSlot ↦ actOnFiltration (restrictLeftDestination (Ψ (c x))) (fun o ↦ x o.1 (.inl o.2, gadgetSlot.2)) (g, gadgetSlot.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g gadgetSlot ↦ actOnFiltration (restrictLeftDestination (Ψ (c x))) (fun o ↦ x o.1 (.inl o.2, gadgetSlot.2)) (g, gadgetSlot.1) := by
      funext g gadgetSlot
      rw [partial_fiber_sum_restrict_left]; exact h1 g (.inl gadgetSlot.1) gadgetSlot.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r ↦ ?_⟩
    cases p with
    | inl q => rw [partial_fiber_sum_comp_left]; exact h2 g q r
    | inr p => rw [partial_fiber_sum_comp_right]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r ↦ ?_⟩, hG', fun g q r ↦ ?_⟩
    · cases p with
      | inl j => exact partial_fiber_sum_restrict_left (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [partial_fiber_sum_comp_right] at e; exact e
    · have e := hq g (.inl q) r; rw [partial_fiber_sum_comp_left] at e; exact e

end
end FiltrationLift

namespace FiltrationLift
section
attribute [local instance] Val.elimChainWitness_empty

variable {J : Type} [Fintype J] {b : ℕ}

/-- Provides a bounded-circuit partial matching of equal active keys with a quantitative bound on unmatched elements on one side. -/
def HasBoundedPartialMatching (c : ℕ) : Prop := ∀ (J KeyCoordinate Kv : Type) [Fintype J] [Fintype KeyCoordinate] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option KeyCoordinate → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : KeyCoordinate → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    HasValuationPresentation (c * q ^ 2 * card J * (card KeyCoordinate + card Kv + 1)) fun x : Bool × J × Option KeyCoordinate ⊕ J ⊕ Bool × J × Kv → F ↦
      unitStep ((∀ a, x (.inr (.inl a)) = unitStep (μ (fun p ↦ x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = activeFiberSum (fun _ ↦ 1) (μ fun p ↦ x (.inl p))
          (fun a ↦ x (.inr (.inr (false, a, v)))) (some s))

def generated_subspace_action (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma active_key_encoding_eq_iff {r : Option (Fin b) → F} {γ : Fin b → F} : r = generated_subspace_action γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, generated_subspace_action]

def selectedCard (p : J → Prop) : ℕ := #{a | p a}
lemma filter_card_eq_predicate_count (p : J → Prop) [DecidablePred p] : #{a | p a} = selectedCard p := by unfold selectedCard; congr

lemma unmatched_card_add_target_le {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    selectedCard (fun a ↦ c a = r ∧ μ a = none) + selectedCard (k · = r) ≤ selectedCard (c · = r) + selectedCard fun s ↦ k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a ↦ μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s ↦ ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a ↦ (μ a).getD a) fun s hs ↦ ?_
    obtain ⟨-, e, n⟩ := mem_filter.1 hs
    obtain ⟨a, ha⟩ := _root_.not_forall_not.1 n
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, filter_card_eq_predicate_count] at h1 h2 h3
  omega

lemma scaled_card_le_of_key_fiber_bounds {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → binaryDigitsToNat (key a) < B)
    (h2 : ∀ γ, binaryDigitsToNat γ < B → q * selectedCard (fun a ↦ S a ∧ key a = γ) ≤ m) : q * selectedCard S ≤ B * m := by
  rw [selectedCard, card_eq_sum_card_fiberwise (f := key) (t := {γ | binaryDigitsToNat γ < B}) fun a ha ↦ by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, filter_card_eq_predicate_count]
  refine (sum_le_card_nsmul _ _ m fun γ hγ ↦ h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn binaryDigitsToNat (fun γ hγ ↦ by simpa using hγ) binary_digits_to_nat_injective.injOn).trans (card_range B).le

/-- Chooses an intermediate capacity that controls its scaled cost and bounds the size of every admissible input. -/
lemma exists_capacity_from_weight_bound {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' ↦ le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · nlinarith

structure FrameActionData {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : IsInjectiveOnDefinedValues φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

/-- Bounds active keys and limits the excess multiplicity of each source key over its target multiplicity. -/
def HasBoundedKeyExcess (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → binaryDigitsToNat (fun t ↦ c a (some t)) < B) ∧
  ∀ γ, binaryDigitsToNat γ < B → q * selectedCard (c · = generated_subspace_action γ) ≤ q * selectedCard (k · = generated_subspace_action γ) + card J

/-- Checks validity and payload transfer for a partial placement computed from separate target and source key arrays. -/
def HasTwoKeyTransferCircuit {J' : Type} (Kv : Type) (s : ℕ) (IsDiscriminantCoprimePrime : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  HasValuationPresentation s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F ↦
    unitStep (IsDiscriminantCoprimePrime (fun a t ↦ x (.inr (a, t))) (fun a t ↦ x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      actOnFiltration (φ (fun a t ↦ x (.inr (a, t))) fun a t ↦ x (.inl (.inl a, .inl t))) (fun a ↦ x (.inl (.inl a, r))) p)

def routeWithFallback {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s ↦ some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma fallback_map_left_eq_some_iff {s : J} : routeWithFallback μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold routeWithFallback
  cases μ a <;> simp
lemma fallback_map_right_eq_some_iff (h : l a = 1 → μ a = none) {j : J'} : routeWithFallback μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold routeWithFallback
  cases e : μ a <;> simp_all
lemma partial_sum_fallback_left_eq (v : J → F) (s : J) : actOnFiltration (routeWithFallback μ l ν) v (.inl s) = actOnFiltration μ v s := partial_fiber_sum_eq_of_same_fiber fun _ ↦ fallback_map_left_eq_some_iff
lemma partial_sum_fallback_right_eq (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    actOnFiltration (routeWithFallback μ l ν) v (.inr j) = ∑ a, unitStep (l a = 1 ∧ ν a = j) * v a := by
  simp only [partial_fiber_sum_eq_indicator_sum, fallback_map_right_eq_some_iff (h _)]
end

theorem identityRankArrow {c₁ : ℕ} (hM : HasBoundedPartialMatching c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (IsDiscriminantCoprimePrime : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, HasBoundedKeyExcess B q k c → IsDiscriminantCoprimePrime k c) ∧ (∀ k c, IsDiscriminantCoprimePrime k c → FrameActionData k c (φ k c)) ∧
      HasTwoKeyTransferCircuit Kv (c * q ^ 2 * card J * w) IsDiscriminantCoprimePrime φ := by
  obtain ⟨c₂, hC⟩ := asymptoticJetPairing
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB hSampleRateLeCard shift_scale_tendsto_atTop hw ↦ ?_⟩
  obtain ⟨μ, μ1, μ2, hUnmatchedFiberBound, hMatchingTransferCircuit⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, hPairingSelfFormula⟩ := exists_capacity_from_weight_bound hq hB hSampleRateLeCard
  obtain ⟨J', _, ν, hFallbackCardBound, hFallbackPlacementInjective, hFallbackCompressionCircuit⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans shift_scale_tendsto_atTop)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) ↦ μ fun p ↦ cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) ↦ (unitStep (c a none = 1 ∧ μ' k c a = none) : F)
  have hNormOrOrbitWitness : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e ↦
    have := μ2 _ _ _ e
    ⟨funext fun t ↦ t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have hLogCardSupportLe : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e ↦ (binary_indicator_eq_one_iff.1 e).2
  refine ⟨J', inferInstance, fun k c ↦ wt (l k c) ≤ a, fun k c ↦ routeWithFallback (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ ↦ ?_, fun k c h ↦ ⟨?_, fun a e ↦ ?_, fun a s e ↦ hNormOrOrbitWitness _ _ _ _ (fallback_map_left_eq_some_iff.1 e)⟩, ?_⟩
  · nlinarith [Nat.mul_le_mul_left q hFallbackCardBound, Nat.mul_le_mul_left (c₂ * (Nat.log 2 q + 2)) a3, Nat.mul_le_mul_right (B * card J) (by nlinarith : 3 * c₂ * (Nat.log 2 q + 2) ≤ (2 * c₁ + 20 * c₂ + 4) * (Nat.log 2 q + 1))]
  · calc card J' ≤ c₂ * (2 * q) * card J := hFallbackCardBound.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine hPairingSelfFormula _ (card_le_univ _) ?_
    rw [wt, filter_card_eq_predicate_count]
    refine scaled_card_le_of_key_fiber_bounds _ (fun a t ↦ c a (some t)) (fun a e ↦ h1 a (binary_indicator_eq_one_iff.1 e).1) fun γ hγ ↦ ?_
    have e1 := Nat.mul_le_mul_left q (unmatched_card_add_target_le c k (μ' k c) (fun a s e ↦ (hNormOrOrbitWitness _ _ _ _ e).1) (generated_subspace_action γ))
    have e2 := h2 γ hγ
    have hFirstDerivedBound := hUnmatchedFiberBound (fun p ↦ cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [filter_card_eq_predicate_count, Bool.cond_true, Bool.cond_false, ← and_assoc, ← active_key_encoding_eq_iff] at hFirstDerivedBound
    have hSecondDerivedBound : (fun a ↦ l k c a = 1 ∧ (fun t ↦ c a (some t)) = γ) = fun a ↦ c a = generated_subspace_action γ ∧ μ' k c a = none := by
      ext a; simp only [l, binary_indicator_eq_one_iff, active_key_encoding_eq_iff, funext_iff (g := γ)]; tauto
    rw [hSecondDerivedBound]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (fallback_map_left_eq_some_iff.1 e) (fallback_map_left_eq_some_iff.1 e')
    · obtain ⟨e1, e2⟩ := (fallback_map_right_eq_some_iff (hLogCardSupportLe k c a)).1 e
      obtain ⟨hFirstDerivedBound, hSecondDerivedBound⟩ := (fallback_map_right_eq_some_iff (hLogCardSupportLe k c a')).1 e'
      exact hFallbackPlacementInjective _ h e1 hFirstDerivedBound (e2.trans hSecondDerivedBound.symm)
  · unfold routeWithFallback
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := hMatchingTransferCircuit.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i ↦
    y (i.elim (fun p ↦ .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a ↦ .inr (false, a))
      fun p ↦ .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ ↦ .quadraticEnergyBound _
  have hIntermediateEstimate := hFallbackCompressionCircuit.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i ↦
    y (i.elim (fun a ↦ .inr (true, a)) fun p ↦ .inl (.inl (p.1.map id .inr, p.2)))) fun _ ↦ .quadraticEnergyBound _
  have standardTripleLabels := presentation_forall_indicator (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J ↦
    presentation_ternary_predicate (.quadraticEnergyBound (.inr (true, a))) (.quadraticEnergyBound (.inl (.inl (.inl a, .inl none)))) (.quadraticEnergyBound (.inr (false, a)))
      fun u v m ↦ u = unitStep (v = 1 ∧ m ≠ 1)
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator n1 (presentation_and_indicator standardTripleLabels hIntermediateEstimate)) (fun x i ↦ cond i.1
    (l (fun a t ↦ x (.inr (a, t))) (fun a t ↦ x (.inl (.inl a, .inl t))) i.2)
    (unitStep (μ' (fun a t ↦ x (.inr (a, t))) (fun a t ↦ x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u ↦ ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) ↦ x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p ↦ cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ ↦ by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), partial_sum_fallback_left_eq, partial_sum_fallback_right_eq (hLogCardSupportLe _ _)]
    set k := fun a t ↦ x (.inr (a, t))
    set c := fun a t ↦ x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = unitStep (μ' k c a ≠ none)) ∧ ∀ s v, _ = actOnFiltration (μ' k c) _ s) ∧
      (∀ a, u (true, a) = unitStep (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, hFirstDerivedBound, hSecondDerivedBound⟩
      have hOutputRelation : (fun a ↦ u (true, a)) = l k c := funext fun a ↦ by
        rw [hFirstDerivedBound, e1]; simp only [l, ne_eq, binary_indicator_eq_one_iff, not_not]
      simp only [congrFun hOutputRelation] at hSecondDerivedBound
      exact ⟨funext fun ⟨s, a⟩ ↦ s.rec (e1 a) (congrFun hOutputRelation a), hSecondDerivedBound.1, e2, hSecondDerivedBound.2⟩
    · rintro ⟨rfl, e1, e2, hFirstDerivedBound⟩
      exact ⟨⟨fun _ ↦ rfl, e2⟩, fun a ↦ by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, binary_indicator_eq_one_iff, not_not],
        e1, hFirstDerivedBound⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      have := Nat.pow_log_le_self 2 hq.ne'
      rw [pow_succ]
      omega
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (hSampleRateLeCard.trans shift_scale_tendsto_atTop)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end FiltrationLift

section
variable [Val]
variable {J StatusCodeIndex Kv : Type} [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv]
def signedBitWeight (u f : F) : ValuationLaurentAlgebra := if u = 1 then unitStep (f = 1) else if f = 1 then -1 else 1
private lemma signed_bit_weight_integral (u f) : IsSignValue (signedBitWeight u f) := by unfold signedBitWeight; prove_sign_value
private lemma signed_weight_add_one_eq_neg (a : F) : signedBitWeight 0 (a + 1) = -signedBitWeight 0 a := by
  rcases val_field_bit_eq_zero_or_one a with rfl | rfl <;> simp +decide [signedBitWeight]
lemma involution_weighted_indicators_cancel {α : Type} {P : α → Prop} {f : α → α} {W : α → ValuationLaurentAlgebra} (e : ∀ a, f (f a) = a)
    (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * unitStep (P a) + W (f a) * unitStep (P (f a)) = 0 := by
  have : P (f a) ↔ P a := ⟨fun q ↦ e a ▸ h _ q, h a⟩
  by_cases P a <;> simp_all
lemma sum_indicator_eq_of_unique_support {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → ValuationLaurentAlgebra} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * unitStep (p b) = unitStep q := by
  simp [h, w, prop_indicator_apply, ite_and, mul_ite]
/-- Expresses the tagged pairing indicator as a weighted sum of tag-implied payload equality checks with bounded auxiliary arity and circuit size. -/
lemma pairing_indicator_eq_weighted_key_check {k : ℕ} (shift_scale_tendsto_atTop : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → ValuationLaurentAlgebra)
    (r : J × ((Unit ⊕ StatusCodeIndex) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A),
    card A ≤ card J * (card Kv + 2 * k + 2) ∧
    HasValuationPresentation (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, IsSignValue (L x)) ∧ ∀ x : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F,
      digitProductMeasure x = ∑ a, L (Sum.elim x a) * HeckeAnalysis fun i => Sum.elim x a (r i) := by
  let f := Fintype.equivFin J
  let e j : Fin (k + 1) → F := Fin.cons 0 (natToBinaryDigits k (f j))
  have hd j : binaryDigitsToNat (Fin.tail (e j)) = f j :=
    binary_digits_to_nat_of_nat ((f j).isLt.trans_le shift_scale_tendsto_atTop)
  have he : Function.Injective e := fun i j h ↦ f.injective (Fin.ext (by rw [← hd i, h, hd]))
  let B := J × (Kv ⊕ Bool × Fin (k + 1))
  let X := J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv)
  let a (x : X → F) j := x (j, .inl (.inl true))
  let o (x : X → F) j := x (j, .inl (.inl false))
  let C (x : X → F) (b : B → F) := ∀ j, (∀ v, b (j, .inl v) = a x j * x (j, .inr v)) ∧
    ∀ p : Bool × Fin (k + 1), (a x j = 1 → (o x j = 1 ↔ p.1) → b (j, .inr p) = e j p.2) ∧
      (a x j ≠ 1 → b (j, .inr p) = 0)
  let W (b : B → F) := ∏ j, signedBitWeight 0 (b (j, .inr (true, 0)) + b (j, .inr (false, 0)))
  refine ⟨B, inferInstance, fun y ↦ W (y ∘ Sum.inr) * unitStep (C (y ∘ Sum.inl) (y ∘ Sum.inr)),
    fun ⟨j, w⟩ ↦ w.elim (fun u ↦ .inl (j, .inl (u.map (fun _ ↦ true) id))) fun c ↦ .inr (j, c),
    le_of_eq (by simp [B]; omega),
    ?_, fun _ ↦ .mul (.finiteProduct fun _ ↦ signed_bit_weight_integral ..) (.unitStep _), ?_⟩
  · let q := @DependsOnSingleBit.quadraticEnergyBound (X ⊕ B)
    let a j b := q (.inl (j, .inl (.inl b)))
    let t j b := q (.inr (j, .inr (b, 0)))
    refine valuation_presentation_mono_size ((presentation_prod_uniform_size fun j ↦
      .val (t j true) (t j false) (t j false)
        (fun u v _ ↦ signedBitWeight 0 (u + v)) fun _ _ _ ↦ signed_bit_weight_integral ..).mul
      (presentation_forall_indicator fun j ↦ presentation_and_indicator
        (presentation_forall_indicator fun v ↦ presentation_ternary_predicate
          (q (.inr (j, .inl v))) (a j true) (q (.inl (j, .inr v))) fun m a b ↦ m = a * b)
        (presentation_forall_indicator fun p ↦ presentation_ternary_predicate
          (a j true) (a j false) (q (.inr (j, .inr p)))
          fun a o m ↦ (a = 1 → (o = 1 ↔ p.1) → m = e j p.2) ∧ (a ≠ 1 → m = 0)))) (by simp; nlinarith)
  intro x
  let A := a x
  let O := o x
  let M := ShareActiveTag fun j k ↦ x (j, .inl k)
  let P (b : B → F) := C x b ∧ ∀ i j, A i = A j →
    (∀ t, x (i, .inl (.inr t)) = x (j, .inl (.inr t))) → ∀ w, b (i, w) = b (j, w)
  suffices digitProductMeasure x = ∑ b, W b * unitStep (P b) by
    simpa [P, A, a, HeckeAnalysis, Sum.forall, ← prop_indicator_mul, mul_assoc, and_imp] using this
  have fl : ∀ (a c : F) (β : Bool), a ≠ c → ((c = 1 ↔ β) ↔ ¬(a = 1 ↔ β)) := by decide
  have two : ∀ a b c : F, a ≠ b → a ≠ c → b = c := by decide
  have mtr {i j l} (m : M i j) (n : M i l) : M j l :=
    ⟨m.2.1, n.2.1, fun t ↦ (m.2.2 t).symm.trans (n.2.2 t)⟩
  have box {b} (hb : P b) {i j} (m : M i j) := hb.2 i j (m.1.trans m.2.1.symm) m.2.2
  have own {b} (hb : P b) {j} β t := ((hb.1 j).2 (β,t)).1
  have same {b} (hb : P b) {i j} (m : M i j) (hr : O i = O j) : i = j :=
    he (funext fun t ↦ by
      rw [← own hb (decide (O i = 1)) t m.1 (by simp [O]), box hb m,
        own hb _ t m.2.1 (by change O j = 1 ↔ _; simp [← hr])])
  rw [digitProductMeasure]
  by_cases H : ∀ i, A i = 1 → ∃ μ, M i μ ∧
      O i ≠ O μ
  · choose! μ hm hn using H
    let E (j : J) (p : Bool × Fin (k + 1)) :=
      if A j = 1 then e (if (O j = 1 ↔ p.1) then j else μ j) p.2 else 0
    let a0 (w : B) := w.2.elim (fun v ↦ A w.1 * x (w.1, .inr v)) (E w.1)
    symm
    refine sum_indicator_eq_of_unique_support a0 (by simp +decide [W, a0, E, e, signedBitWeight]) fun b ↦ ?_
    constructor
    · intro hb
      refine ⟨funext fun ⟨j,w⟩ ↦ ?_, fun i h ↦ ⟨μ i, hm i h, hn i h, fun l m ↦ ?_⟩, fun i j m v ↦ ?_⟩
      · rcases w with v | ⟨β,t⟩
        · exact (hb.1 j).1 v
        · dsimp [a0, E]
          split_ifs with h1 h2
          · exact own hb β t h1 h2
          · exact (box hb (hm j h1) _).trans (own hb β t (hm j h1).2.1 ((fl _ _ β (hn j h1)).2 h2))
          · exact ((hb.1 j).2 (β,t)).2 h1
      · by_cases hr : O i = O l
        · exact .inl (same hb m hr).symm
        · exact .inr (same hb (mtr m (hm i h)) (two _ _ _ hr (hn i h)))
      · simpa only [(hb.1 i).1, (hb.1 j).1, show a x i = 1 from m.1, show a x j = 1 from m.2.1, one_mul] using box hb m (.inl v)
    · rintro ⟨rfl, h, hv⟩
      have uniq i l (m : M i l) : l = i ∨ l = μ i := by
        obtain ⟨j, -, -, hu⟩ := h i m.1
        have := hu (μ i) (hm i m.1)
        have := hn i m.1
        grind only
      refine ⟨fun j ↦ ⟨fun _ ↦ rfl, ?_⟩, fun i j ha ht ↦ ?_⟩
      · rintro ⟨β,t⟩
        simp +contextual [a0, E, A, O]
      rintro (v | ⟨β,t⟩) <;> simp only [a0, Sum.elim_inl, Sum.elim_inr, E, ha]
      · rcases val_field_bit_eq_zero_or_one (A j) with h | h
        · simp [h]
        · rw [hv i j ⟨ha.trans h, h, ht⟩ v]
      · by_cases hj : A j = 1
        · simp only [if_pos hj]
          have m : M i j := ⟨ha.trans hj, hj, ht⟩
          rcases uniq i j m with rfl | h1
          · rfl
          rcases uniq j i (mtr m ⟨m.1, m.1, fun _ ↦ rfl⟩) with rfl | h2
          · rfl
          simp [← h1, ← h2, fl _ _ β (h1.symm ▸ hn i m.1)]
        · simp [hj]
  · push Not at H
    obtain ⟨i, hi, hn⟩ := H
    refine (prop_indicator_eq_zero_of_not ?_).trans ?_
    · rintro ⟨h, -⟩
      obtain ⟨j, m, n, -⟩ := h i hi
      exact n (hn j m)
    let p : B := (i, .inr (decide (O i ≠ 1), 0))
    let d (w : B) : F := if w.1 = p.1 ∧ w.2 = p.2 then 1 else 0
    have cls {b} (hb : P b) {j} (m : M i j) : j = i := (same hb m (hn j m)).symm
    have hP (b : B → F) (hb : P b) : P (b + d) := by
      refine ⟨fun j ↦ ⟨fun v ↦ ?_, fun ⟨β,t⟩ ↦ ⟨fun hj ho ↦ ?_, fun hj ↦ ?_⟩⟩,
        fun j l ha ht w ↦ ?_⟩
      · simpa [d, p] using (hb.1 j).1 v
      · have ne : ¬(j = p.1 ∧ Sum.inr (β,t) = p.2) := by
          simp [p]
          rintro rfl rfl _
          simpa [O] using ho
        simpa [d, ne] using ((hb.1 j).2 (β,t)).1 hj ho
      · simpa [d, p, show j ≠ i from fun h ↦ hj (h.symm ▸ hi)] using ((hb.1 j).2 (β,t)).2 hj
      · have ei : j = i ↔ l = i := by
          constructor <;> rintro rfl <;> apply cls hb <;> grind only [ShareActiveTag]
        simp [d, p, ei, hb.2 j l ha ht w]
    have hW (b : B → F) (_ : P b) : W (b + d) = -W b := by
      unfold W
      rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, ← neg_mul]
      congr 1
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm]
        by_cases h : O i = 1 <;> simp [d, p, h, signed_weight_add_one_eq_neg]
      · exact prod_congr rfl fun j hj ↦ by simp_all [d, p]
    have inv (b : B → F) : b + d + d = b := funext fun _ ↦ by simp [add_assoc, CharTwo.add_self_eq_zero]
    exact (sum_ninvolution (· + d) (involution_weighted_indicators_cancel inv hP hW)
      (fun b _ h ↦ by simpa [d] using congrFun h p) (by simp) inv).symm
lemma bounded_circuit_tag_implies_payload_eq {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    HasValuationPresentation (1000 * card J * (card StatusCodeIndex + card Kv + 1) * (σ + 1) ^ 2)
      (HeckeAnalysis (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv)) :=
  valuation_presentation_congr (tag_consistency_bound_holds _ J StatusCodeIndex Kv σ
    (fun x j k ↦ x (j, .inl k)) (fun x j k ↦ x (j, .inr k)) h
    (fun _ _ ↦ .quadraticEnergyBound _) fun _ _ ↦ .quadraticEnergyBound _) fun _ ↦ by simp [HeckeAnalysis, funext_iff]
variable {N k τ b : ℕ}
lemma bounded_circuit_pairing_of_card_le (shift_scale_tendsto_atTop : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card StatusCodeIndex + card Kv + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1002 * (N * b * (k + 1) ^ 2)) (digitProductMeasure (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv)) := by
  have hk := shift_scale_tendsto_atTop.trans hN
  obtain ⟨A, _, L, r, hA, hL, -, e⟩ := pairing_indicator_eq_weighted_key_check (StatusCodeIndex := StatusCodeIndex) (Kv := Kv) hk
  refine (presentation_sum_auxiliary_bits (hL.mul (valuation_presentation_reindex
    (bounded_circuit_tag_implies_payload_eq (StatusCodeIndex := Unit ⊕ StatusCodeIndex) (Kv := Kv ⊕ Bool × Fin (k + 1)) hk) r))).mono ?_ fun x ↦ (e x).symm
  simp at *
  nlinarith [Nat.mul_le_mul_right ((k + 1) ^ 2) (Nat.mul_le_mul shift_scale_tendsto_atTop hb),
    Nat.le_mul_of_pos_right (N * b) (by positivity : 0 < (k + 1) ^ 2)]

/-- Checks that the target payload is the source payload rearranged by the permutation sorting the indicated key coordinates. -/
def sortedPayloadIndicator {n h : ℕ} (hFiltrationCompatibility : Fin h → Kv) (z : Bool × Fin n × Kv → F) : ValuationLaurentAlgebra :=
  unitStep (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => binaryDigitsToNat fun b => z (false, q, hFiltrationCompatibility b)) p, i))
private lemma block_index_lt_iff_lex {a b x y M : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with h | rfl | h <;> try omega
  all_goals have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h); grind [Nat.succ_mul]
private lemma pairing_iff_permuted_encoded_keys {N : ℕ} {V : Type} (hN : N ≤ 2 ^ τ) (T : Bool × Fin N → Fin τ → F)
    (hT : ∀ q, T (false, q) = natToBinaryDigits τ q) (v : Bool × Fin N → V → F) :
    (baseFiltrationAtDepth (fun j k ↦ Sum.elim (fun b ↦ cond b 1 (cond j.1 1 0)) (T j) k) ∧
      ∀ i j, ShareActiveTag (fun j k ↦ Sum.elim (fun b ↦ cond b 1 (cond j.1 1 0)) (T j) k) i j →
        ∀ k, v i k = v j k) ↔
    ∃ σ : Fin N ≃ Fin N, ∀ p, T (true, p) = natToBinaryDigits τ (σ p) ∧ v (true, p) = v (false, σ p) := by
  have dec (q : Fin N) := binary_digits_to_nat_of_nat (q.isLt.trans_le hN)
  have inj : Function.Injective (fun q : Fin N ↦ natToBinaryDigits τ q) := fun i j h ↦
    Fin.ext (by simpa only [dec] using congrArg binaryDigitsToNat h)
  have tags (i j) : (∀ k, T i k = T j k) ↔ T i = T j := funext_iff.symm
  simp [baseFiltrationAtDepth, ShareActiveTag, tags]
  constructor
  · rintro ⟨h,e⟩
    choose f hf using h.2
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun p q h ↦
      (hf p).2.2 q (by rw [(hf p).1, (hf q).1, h]) |>.symm),
      fun p ↦ ⟨(hf p).1.trans (hT _), funext (e.2 p |>.1 _ (hf p).1)⟩⟩
  · rintro ⟨σ,hσ⟩
    have ht p := (hσ p).1
    have hv p k := congrFun (hσ p).2 k
    simp +contextual [hT, ht, hv, inj.eq_iff]
    exact fun p ↦ ⟨σ.symm p, by simp [Equiv.eq_symm_apply]; exact fun _ ↦ Eq.symm⟩
/-- The sorted payload indicator reduces to a pairing check with a bounded circuit and integral auxiliary factors. -/
lemma sorted_indicator_has_pairing_reduction {n h : ℕ} (hFiltrationCompatibility : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → ValuationLaurentAlgebra)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, DependsOnSingleBit (r · i)) ∧
    HasValuationPresentation (n * (5 * (h + τ) + 3)) L ∧ (∀ x, IsSignValue (L x)) ∧
    ∀ z, sortedPayloadIndicator (n := n + 1) hFiltrationCompatibility z = ∑ a, L (Sum.elim z a) * digitProductMeasure (r (Sum.elim z a)) := by
  let f (y : (Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ) → F) p := binaryDigitsToNat (fun b ↦ y (.inl (true,p,hFiltrationCompatibility b))) * 2 ^ τ +
    binaryDigitsToNat fun t ↦ y (.inr (p,t))
  refine ⟨fun y ↦ unitStep (∀ p : Fin n, f y p.castSucc < f y p.succ),
    fun y ⟨⟨b,p⟩,w⟩ ↦ w.elim (Sum.elim (fun c ↦ cond c 1 (cond b 1 0))
      fun t ↦ cond b (y (.inr (p,t))) (natToBinaryDigits τ p t)) fun i ↦ y (.inl (b,p,i)),
    ?_, valuation_presentation_mono_size (presentation_forall_indicator fun p ↦ .presentation_append_binary_lt
      (fun _ ↦ .quadraticEnergyBound _) (fun _ ↦ .quadraticEnergyBound _) (fun _ ↦ .quadraticEnergyBound _)
      (fun _ ↦ .quadraticEnergyBound _)) (by simp), fun _ ↦ .unitStep _, fun z ↦ ?_⟩
  · rintro ⟨⟨(_ | _), p⟩, ((_ | _) | t) | i⟩ <;> first | exact .const _ | exact .quadraticEnergyBound _
  have hq (q : Fin (n + 1)) := q.isLt.trans_le hn
  have dec q := binary_digits_to_nat_of_nat (hq q)
  simp only [sortedPayloadIndicator, digitProductMeasure, prop_indicator_mul, Sum.elim_inl, Sum.elim_inr]
  let key (p : Fin (n + 1)) := binaryDigitsToNat fun b ↦ z (false, p, hFiltrationCompatibility b)
  let s := Tuple.sort key
  symm
  refine ValuationComparisonCircuits.sum_indicator_eq_left_apply (fun ⟨p,t⟩ ↦ natToBinaryDigits τ (s p) t) fun a ↦ ?_
  rw [pairing_iff_permuted_encoded_keys hn (fun ⟨b,p⟩ t ↦ cond b (a (p,t)) (natToBinaryDigits τ p t)) (fun _ ↦ rfl)
    fun ⟨b,p⟩ k ↦ z (b,p,k)]
  constructor
  · rintro ⟨hl, σ, hσ⟩
    have hk p := congrArg (fun g ↦ binaryDigitsToNat fun b ↦ g (hFiltrationCompatibility b)) (hσ p).2
    have ht p : (binaryDigitsToNat fun t ↦ a (p,t)) = σ p := (congrArg binaryDigitsToNat (hσ p).1).trans (dec (σ p))
    have hs : σ = s := Tuple.eq_sort_iff'.2 (Fin.strictMono_iff_lt_succ.2 fun p ↦
      Prod.Lex.toLex_lt_toLex.2 (by
        have := hl p
        dsimp [f] at this
        rwa [hk, hk, ht, ht, block_index_lt_iff_lex (hq _) (hq _)] at this))
    subst σ
    exact ⟨funext fun ⟨p,t⟩ ↦ congrFun (hσ p).1 t, fun p ↦ congrFun (hσ p).2⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun p ↦ ?_, s, fun p ↦ ⟨rfl, funext (hs p)⟩⟩
    have hk p := congrArg binaryDigitsToNat (funext fun b ↦ hs p (hFiltrationCompatibility b))
    dsimp [f]
    rw [hk, hk, dec, dec, block_index_lt_iff_lex (hq _) (hq _)]
    exact Prod.Lex.toLex_lt_toLex.1 (Tuple.eq_sort_iff'.1 (rfl : s = Tuple.sort key) Fin.castSucc_lt_succ)
lemma sorted_indicator_has_bounded_pairing_sum {n h : ℕ} (hFiltrationCompatibility : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → ValuationLaurentAlgebra)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, DependsOnSingleBit (r · i)) ∧ HasValuationPresentation (n * (5 * (h + τ) + 3)) L ∧
    ∀ z, sortedPayloadIndicator (n := n + 1) hFiltrationCompatibility z = ∑ a, L (Sum.elim z a) * digitProductMeasure (r (Sum.elim z a)) :=
  (sorted_indicator_has_pairing_reduction hFiltrationCompatibility hn).imp fun _ ⟨r, h1, h2, _, h3⟩ ↦ ⟨r, h1, h2, h3⟩

end

namespace FiltrationLift
section
attribute [local instance] Val.elimChainWitness_empty

variable {J : Type} [Fintype J] {n : ℕ}

/-- Requires equal keys at two ordered positions to force the same key at all intermediate positions. -/
def HasContiguousKeyFibers {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma quadratic_consistency_network_exists {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, HasContiguousKeyFibers e fun s ↦ c (σ c s)) ∧
      HasValuationPresentation (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F ↦
        unitStep (∀ s t, x (true, s, t) = x (false, σ (fun a t ↦ x (false, a, t)) s, t)) := by
  classical
  let hFiltrationCompatibility : Fin (card C) → C := (Fintype.equivFin C).symm
  let key : (J → C → F) → Fin (n + 1) → ℕ := fun c q ↦ binaryDigitsToNat fun i ↦ c (e.symm q) (hFiltrationCompatibility i)
  refine ⟨fun c ↦ (e.trans (Tuple.sort (key c))).trans e.symm, fun c ↦ ?_, ?_⟩
  · intro s s' s'' h1 h2 h3
    simp only [Equiv.trans_apply] at h3 ⊢
    have a1 : key c (Tuple.sort (key c) (e s)) ≤ key c (Tuple.sort (key c) (e s')) := Tuple.monotone_sort (key c) h1
    have a2 : key c (Tuple.sort (key c) (e s')) ≤ key c (Tuple.sort (key c) (e s'')) := Tuple.monotone_sort (key c) h2
    have a3 : key c (Tuple.sort (key c) (e s)) = key c (Tuple.sort (key c) (e s'')) := by
      simp only [key, h3]
    have := binary_digits_to_nat_injective (show key c (Tuple.sort (key c) (e s')) = key c (Tuple.sort (key c) (e s)) by omega)
    funext t
    simpa [hFiltrationCompatibility] using congrFun this (Fintype.equivFin C t)
  · obtain ⟨L, r, hr, hL, hS⟩ := sorted_indicator_has_bounded_pairing_sum (τ := T) hFiltrationCompatibility hn
    have hP := bounded_circuit_pairing_of_card_le (J := Bool × Fin (n + 1)) (StatusCodeIndex := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1)
      (b := 8 * (T + 1)) (by simp) (by rw [pow_succ]; omega) (by simp; omega)
    have h1 := valuation_presentation_reindex (presentation_sum_auxiliary_bits (B := Fin (n + 1) × Fin T) (HasValuationPresentation.mul hL (HasValuationPresentation.comp hP hr)))
      fun q : Bool × Fin (n + 1) × C ↦ (q.1, e.symm q.2.1, q.2.2)
    refine HasValuationPresentation.mono h1 ?_ fun x ↦ ?_
    · simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left n hC
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (n * T * T), Nat.zero_le (n * T * T * T), Nat.zero_le (T * T * T)]
    · rw [← hS]
      exact prop_indicator_congr_iff ⟨fun H s t ↦ by simpa using H (e s) t, fun H p t ↦ by simpa using H (e.symm p) t⟩

variable {J' Kv : Type} {b s s' : ℕ} {IsDiscriminantCoprimePrime : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma HasTwoKeyTransferCircuit.center_fixed_of_eventually_fixed [Nonempty J] (h : HasTwoKeyTransferCircuit Kv s IsDiscriminantCoprimePrime φ) (k : J → Option (Fin b) → F) :
    HasLocalTransferCircuit Kv s (IsDiscriminantCoprimePrime k) (φ k) := by
  obtain ⟨i⟩ : Nonempty ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv)) := ⟨(.inl (Classical.arbitrary J), .inl none)⟩
  unfold HasTwoKeyTransferCircuit at h
  refine HasValuationPresentation.mono (HasValuationPresentation.comp h (g := fun x ↦ Sum.elim x fun q ↦ k q.1 q.2) ?_) le_rfl fun x ↦ rfl
  rintro (j | q)
  · exact ⟨j, id, fun x ↦ rfl⟩
  · exact ⟨i, fun _ ↦ k q.1 q.2, fun x ↦ rfl⟩

lemma HasTwoKeyTransferCircuit.sorted (h : HasTwoKeyTransferCircuit Kv s IsDiscriminantCoprimePrime φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : HasValuationPresentation s' fun x : Bool × J × Option (Fin b) → F ↦
      unitStep (∀ s t, x (true, s, t) = x (false, σ (fun a t ↦ x (false, a, t)) s, t))) :
    HasLocalTransferCircuit Kv (card J * (b + 1) + (s' + s)) (fun c ↦ IsDiscriminantCoprimePrime (fun s ↦ c (σ c s)) c) fun c ↦ φ (fun s ↦ c (σ c s)) c := by
  classical
  unfold HasTwoKeyTransferCircuit at h
  unfold HasLocalTransferCircuit
  have h1 : HasValuationPresentation s' fun y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F ↦
      unitStep (∀ s t, y (.inr (s, t)) = y (.inl (.inl (σ (fun a t ↦ y (.inl (.inl a, .inl t))) s), .inl t))) :=
    valuation_presentation_reindex h' (fun
      | (true, s, t) => .inr (s, t)
      | (false, a, t) => .inl (.inl a, .inl t) :
      Bool × J × Option (Fin b) → (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b))
  have e : Fintype.card (J × Option (Fin b)) = card J * (b + 1) := by simp
  rw [← e]
  refine presentation_elim_unique_witness (presentation_and_indicator h1 h)
    (fun x q ↦ x (.inl (σ (fun a t ↦ x (.inl a, .inl t)) q.1), .inl q.2)) fun x valuationTableBits ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨H1, H2⟩
    obtain rfl : valuationTableBits = fun q ↦ x (.inl (σ (fun a t ↦ x (.inl a, .inl t)) q.1), .inl q.2) :=
      funext fun q ↦ H1 q.1 q.2
    exact ⟨rfl, H2⟩
  · rintro ⟨rfl, H2⟩
    exact ⟨fun _ _ ↦ rfl, H2⟩

end
end FiltrationLift

namespace FiltrationLift
section
attribute [local instance] Val.elimChainWitness_empty

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma transferred_left_payload_at_image {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : IsInjectiveOnDefinedValues Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : restrictLeftDestination Ψ o = some p) : transferLeftPayload Ψ c p = c o := by
  funext t
  exact partial_fiber_sum_at_injective_image h.restrictLeftDestination e
lemma exists_source_of_transferred_bit {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : transferLeftPayload Ψ c p t = 1) : ∃ o, restrictLeftDestination Ψ o = some p :=
  exists_preimage_of_partial_sum_eq_one e

lemma HasContiguousKeyFibers.extendLocalStructure {R : Type} {e : J ≃ Fin n} {k : J → R} (h : HasContiguousKeyFibers e k) (r : R) (m j : ℕ) :
    m * selectedCard (fun s ↦ k s = r ∧ (e s : ℕ) % m = j) ≤ selectedCard (k · = r) + m := by
  set f : J → ℕ := fun s ↦ (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab ↦ e.injective (Fin.ext hab)
  have key := Comp.extendLocalStructure (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold selectedCard
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨hLeftStepsInClass, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h hLeftStepsInClass (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → BinaryCube T) : J ⊕ J' → BinaryCube T := Sum.elim (fun s ↦ ι (e s % m)) 0

/-- Bounds a shifted key fiber by the sum of corresponding target key counts plus the residue-class error. -/
lemma scaled_shifted_key_count_le (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → BinaryCube T) (c : BinaryCube T × J → Option (Fin b) → F)
    (k : BinaryCube T → J → Option (Fin b) → F) (φ : BinaryCube T → J → Option (J ⊕ J'))
    (hφ : ∀ g, FrameActionData (k g) (fun a ↦ c (g, a)) (φ g)) (hk : ∀ g, HasContiguousKeyFibers e (k g)) (γ : Fin b → F) (g : BinaryCube T) :
    m * selectedCard (fun s ↦ transferLeftPayload (liftWithShift (shift e m ι) φ) c (g, s) = generated_subspace_action γ) ≤
      ∑ j ∈ range m, selectedCard (k (g - ι j) · = generated_subspace_action γ) + m * m := by
  have hΨ : IsInjectiveOnDefinedValues (liftWithShift (shift e m ι) φ) := IsInjectiveOnDefinedValues.liftWithShift fun g ↦ (hφ g).inj
  have sub : (univ.filter fun s ↦ transferLeftPayload (liftWithShift (shift e m ι) φ) c (g, s) = generated_subspace_action γ) ⊆
      (range m).biUnion fun j ↦ univ.filter fun s ↦ k (g - ι j) s = generated_subspace_action γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : transferLeftPayload (liftWithShift (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := exists_source_of_transferred_bit h1
    have hc := transferred_left_payload_at_image hΨ c ho
    rw [restrict_left_map_eq_some_iff, lift_shift_eq_some_iff] at ho
    obtain ⟨hm1, hComparisonInequality⟩ := ho
    have hSourceIndexRelation : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq hComparisonInequality
    have hNormOrOrbitWitness := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← hSourceIndexRelation, ← hNormOrOrbitWitness, ← hs, hc]
  have := sum_le_sum fun j (_ : j ∈ range m) ↦ (hk (g - ι j)).extendLocalStructure (generated_subspace_action γ) m j
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at this
  exact (Nat.mul_le_mul_left m (by unfold selectedCard; convert (card_le_card sub).trans card_biUnion_le)).trans this

lemma two_shift_averages_le {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ ↦ g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    have := sum_le_sum fun j (_ : j ∈ range m₂) ↦ e₁ (g - ι₂ j)
    rwa [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at this
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma exists_injective_cube_shift_pair {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → BinaryCube T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i ↦ Fin.append (natToBinaryDigits T₁ i) 0, fun j ↦ Fin.append 0 (natToBinaryDigits T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : natToBinaryDigits T₁ i = natToBinaryDigits T₁ i' := funext fun x ↦ by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : natToBinaryDigits T₂ j = natToBinaryDigits T₂ j' := funext fun x ↦ by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← binary_digits_to_nat_of_nat hi, e1, binary_digits_to_nat_of_nat hi'], by rw [← binary_digits_to_nat_of_nat hj, e2, binary_digits_to_nat_of_nat hj']⟩

end
end FiltrationLift

namespace FiltrationLift
section
attribute [local instance] Val.elimChainWitness_empty

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

/-- Requires the numeric key of every active record to be below the given bound. -/
def HasBoundedActiveKeys (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → binaryDigitsToNat (fun t ↦ c o (some t)) < B

lemma HasBoundedActiveKeys.transferLeftPayload {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : HasBoundedActiveKeys B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : IsInjectiveOnDefinedValues Ψ) : HasBoundedActiveKeys B (transferLeftPayload Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := exists_source_of_transferred_bit ho
  rw [transferred_left_payload_at_image hΨ c e] at ho ⊢
  exact h o' ho

lemma count_predicate_perm_eq (σ : J ≃ J) (p : J → Prop) : selectedCard (fun s ↦ p (σ s)) = selectedCard p :=
  card_equiv σ (by simp)

lemma sum_key_fiber_counts_eq {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, selectedCard (fun a ↦ p (g, a)) = selectedCard p := by
  simp only [selectedCard, card_filter, Fintype.sum_prod_type]

/-- Encodes a reference key using its index and repeats it over the prescribed multiplicity. -/
def repeatedReferenceKey {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := generated_subspace_action (natToBinaryDigits b s.1)

lemma multiplicity_le_reference_key_count {π : ℕ} {γ : Fin b → F} (h : binaryDigitsToNat γ < B) :
    π ≤ selectedCard fun s : Fin B × Fin π ↦ repeatedReferenceKey b s = generated_subspace_action γ := by
  have := card_le_card_of_injOn (s := univ)
    (t := {s : Fin B × Fin π | repeatedReferenceKey b s = generated_subspace_action γ}) (fun p ↦ ((⟨binaryDigitsToNat γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [mem_coe, mem_filter]
      exact ⟨mem_univ _, congrArg generated_subspace_action (eq_nat_to_binary_digits_of_value_eq rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [selectedCard] using this

lemma eq_zero_of_left_inverse_action {γ γ' : Fin b → F} (h : generated_subspace_action γ = generated_subspace_action γ') : γ = γ' :=
  funext (active_key_encoding_eq_iff.1 h).2

section
variable {IsDiscriminantCoprimePrime : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def discretizeLevels (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → BinaryCube T) (c : BinaryCube T × J → Option (Fin b) → F) :
    BinaryCube T × J → Option (BinaryCube T × (J ⊕ J')) :=
  liftWithShift d fun g ↦ φ (fun s ↦ c (g, σ (fun a ↦ c (g, a)) s)) fun a ↦ c (g, a)

lemma shifted_placement_defined_of_active {k : BinaryCube T → J → Option (Fin b) → F} {c : BinaryCube T × J → Option (Fin b) → F}
    {φ : BinaryCube T → J → Option (J ⊕ J')} (h : ∀ g, FrameActionData (k g) (fun a ↦ c (g, a)) (φ g)) (d : J ⊕ J' → BinaryCube T)
    (o : BinaryCube T × J) (e : c o none = 1) : liftWithShift d φ o ≠ none := by
  simpa [liftWithShift] using (h o.1).total o.2 e

/-- Sorting followed by a residue shift preserves validity, injectivity, and active coverage and bounds the resulting key multiplicities. -/
lemma sorted_shift_preserves_validity_and_load (h1 : ∀ k c, HasBoundedKeyExcess B q k c → IsDiscriminantCoprimePrime k c) (h2 : ∀ k c, IsDiscriminantCoprimePrime k c → FrameActionData k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, HasContiguousKeyFibers e fun s ↦ c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → BinaryCube T)
    {c : BinaryCube T × J → Option (Fin b) → F} (hc : HasBoundedActiveKeys B c) :
    (∀ g, IsDiscriminantCoprimePrime (fun s ↦ c (g, σ (fun a ↦ c (g, a)) s)) fun a ↦ c (g, a)) ∧ IsInjectiveOnDefinedValues (discretizeLevels φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → discretizeLevels φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * selectedCard (fun s ↦ transferLeftPayload (discretizeLevels φ σ (shift e m ι) c) c (g, s) = generated_subspace_action γ) ≤
      ∑ j ∈ range m, selectedCard (fun a ↦ c (g - ι j, a) = generated_subspace_action γ) + m * m := by
  have hg : ∀ g, IsDiscriminantCoprimePrime (fun s ↦ c (g, σ (fun a ↦ c (g, a)) s)) fun a ↦ c (g, a) := fun g ↦
    h1 _ _ ⟨fun a ↦ hc (g, a), fun γ _ ↦ by dsimp only; rw [count_predicate_perm_eq _ (fun a ↦ c (g, a) = generated_subspace_action γ)]; omega⟩
  have hLineActionTransport := fun g ↦ h2 _ _ (hg g)
  refine ⟨hg, IsInjectiveOnDefinedValues.liftWithShift fun g ↦ (hLineActionTransport g).inj, shifted_placement_defined_of_active hLineActionTransport _, fun γ g ↦ ?_⟩
  have := scaled_shifted_key_count_le e hm ι c _ _ hLineActionTransport (fun g ↦ hσ fun a ↦ c (g, a)) γ g
  rwa [sum_congr rfl fun j _ ↦ count_predicate_perm_eq _ (fun a ↦ c (g - ι j, a) = generated_subspace_action γ)] at this
end

/-- Indexes the original positions and the additional positions introduced in the successive placement stages. -/
abbrev IteratedAugmentedIndex (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem recoverAtThreePoints {c₁ : ℕ} (hM : HasBoundedPartialMatching c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (IsDiscriminantCoprimePrime : (BinaryCube T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (BinaryCube T × Fin B × Fin π → Option (Fin b) → F) → BinaryCube T × Fin B × Fin π →
        Option (BinaryCube T × IteratedAugmentedIndex (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : BinaryCube T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | binaryDigitsToNat (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, binaryDigitsToNat (k o) < B) → IsDiscriminantCoprimePrime (fun o ↦ generated_subspace_action (k o)) ∧ IsInjectiveOnDefinedValues (Ψ fun o ↦ generated_subspace_action (k o)) ∧
          (∀ o, Ψ (fun o ↦ generated_subspace_action (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o ↦ generated_subspace_action (k o)) o = some (g, .inl (.inl (.inl s))) → binaryDigitsToNat (k o) = s.1) ∧
      HasCubeTransferCircuit (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) IsDiscriminantCoprimePrime Ψ := by
  obtain ⟨c₀, hc₀⟩ := identityRankArrow hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB hUniformEstimate hKeyWidthBound hPlacementScaleLower hAmbientSizeBound ↦ ?_⟩
  have hSampleRateLeCard : q ≤ B * π := ((Nat.le_mul_of_pos_right _ hB).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans hPlacementScaleLower
  have hPolynomialOverheadBound : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, IsDiscriminantCoprimePrime, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using hSampleRateLeCard) (by simpa using hAmbientSizeBound) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, Nat.pos_of_ne_zero fun h ↦ by simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, hSortingCircuitBound⟩ := quadratic_consistency_network_exists (C := Option (Fin b)) e (T := T) (hn ▸ hAmbientSizeBound) (by simpa using hKeyWidthBound)
  obtain ⟨ι₁, ι₂, hι⟩ := exists_injective_cube_shift_pair (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := (hst.sorted hSortingCircuitBound).liftWithShift (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → BinaryCube T)
  have hB' := (hst.sorted hSortingCircuitBound).liftWithShift (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → BinaryCube T)
  have hC := (hst.center_fixed_of_eventually_fixed (repeatedReferenceKey (π := π) b)).liftWithShift (0 : _ ⊕ J' → BinaryCube T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.complementPair (hB'.complementPair hC)).mono ?_⟩
  · intro k hKeyMultiplicityOrUniformPredicate hk
    set c0 := fun o ↦ generated_subspace_action (k o)
    have hZeroTermFiniteOrScalePos : HasBoundedActiveKeys B c0 := fun o _ ↦ hk o
    obtain ⟨g1, p1, t1, n1⟩ := sorted_shift_preserves_validity_and_load h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ hZeroTermFiniteOrScalePos
    have hFirstWitness := hZeroTermFiniteOrScalePos.transferLeftPayload p1
    obtain ⟨g2, p2, t2, hIntermediateEstimate⟩ := sorted_shift_preserves_validity_and_load h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ hFirstWitness
    have hL2 := hFirstWitness.transferLeftPayload p2
    set c1 := transferLeftPayload (discretizeLevels φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := transferLeftPayload (discretizeLevels φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with hSecondaryRatePos
    have hFiberwiseKeyValidity : ∀ g, IsDiscriminantCoprimePrime (repeatedReferenceKey b) fun a ↦ c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a ↦ hL2 (g, a), fun γ hγ ↦ ?_⟩
      have hsum : ∑ g, selectedCard (fun a ↦ c0 (g, a) = generated_subspace_action γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [sum_key_fiber_counts_eq (fun o ↦ c0 o = generated_subspace_action γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (card_le_card ?_) (hKeyMultiplicityOrUniformPredicate ⟨binaryDigitsToNat γ, hγ⟩)
        intro o
        simp only [mem_filter, mem_univ, true_and]
        exact congrArg binaryDigitsToNat ∘ eq_zero_of_left_inverse_action
      have hArithmeticRewrite := two_shift_averages_le (by positivity) (by positivity) ι₁ ι₂ hι _ _ _ hsum (n1 γ) (hIntermediateEstimate γ) g
      simp only [Fintype.card_prod, Fintype.card_fin]
      linarith only [hPlacementScaleLower, Nat.mul_le_mul_left q hArithmeticRewrite, Nat.mul_le_mul_left q (multiplicity_le_reference_key_count (π := π) hγ), Nat.mul_le_mul_left q ((Nat.pow_le_pow_right two_pos (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ ..)), Nat.mul_le_mul_left q (Nat.one_le_two_pow (n := T / 2)), congrArg (q * ·) (pow_add 2 (T / 2) 3), Nat.mul_le_mul_right (2 ^ (T / 2 + 3)) (Nat.le_mul_of_pos_right q hB)]
    have hM3 := fun g ↦ h2 _ _ (hFiberwiseKeyValidity g)
    refine ⟨⟨g1, g2, hFiberwiseKeyValidity⟩, p1.complementPair (p2.complementPair (IsInjectiveOnDefinedValues.liftWithShift fun g ↦ (hM3 g).inj)), fun o ↦ ?_, fun o g s h ↦ ?_⟩
    · refine compose_left_map_defined (t1 o rfl) fun p hp ↦ compose_left_map_defined (t2 p ?_) fun p' hp' ↦ shifted_placement_defined_of_active hM3 0 p' ?_
      · rw [hc1, transferred_left_payload_at_image p1 c0 hp]; rfl
      · rw [hSecondaryRatePos, transferred_left_payload_at_image p2 c1 hp', hc1, transferred_left_payload_at_image p1 c0 hp]; rfl
    · simp only [compose_left_map_left_eq_some_iff, Option.bind_eq_some_iff, lift_shift_eq_some_iff] at h
      obtain ⟨p, hp, p', hp', h⟩ := h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = repeatedReferenceKey b s at hk'
      rw [hSecondaryRatePos, transferred_left_payload_at_image p2 c1 hp', hc1, transferred_left_payload_at_image p1 c0 hp] at hk'
      rw [eq_zero_of_left_inverse_action hk', binary_digits_to_nat_of_nat (s.1.isLt.trans_le hUniformEstimate)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have hIntersectionComparison : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have hComplementaryIdentity : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have hDerivedCompatibility : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at hIntersectionComparison hComplementaryIdentity hDerivedCompatibility ⊢
    generalize (T + 1) ^ 4 = Y at hIntersectionComparison hComplementaryIdentity hDerivedCompatibility ⊢
    generalize (T + 1) ^ 3 = Z at hIntersectionComparison hComplementaryIdentity hDerivedCompatibility ⊢
    generalize q ^ 2 = Q at hIntersectionComparison hComplementaryIdentity hDerivedCompatibility ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end FiltrationLift

namespace FiltrationLift
section
attribute [local instance] Val.elimChainWitness_empty

variable {J P P' C Kv WidePayloadCoordinate I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_partial_destination_eq_some_iff {o g p'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma IsInjectiveOnDefinedValues.rename (h : IsInjectiveOnDefinedValues Ψ) : IsInjectiveOnDefinedValues (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := rename_partial_destination_eq_some_iff ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := rename_partial_destination_eq_some_iff ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma partial_sum_rename_at_image (p) : actOnFiltration (rename ρ Ψ) v (g, ρ p) = actOnFiltration Ψ v (g, p) := by
  refine partial_fiber_sum_eq_of_same_fiber fun o ↦ ?_
  rw [rename_partial_destination_eq_some_iff]
  exact ⟨fun ⟨p₂, hp, e⟩ ↦ ρ.injective e ▸ hp, fun hp ↦ ⟨p, hp, rfl⟩⟩
lemma partial_sum_rename_eq_zero_off_image {p'} (h : ¬ ∃ p, ρ p = p') : actOnFiltration (rename ρ Ψ) v (g, p') = 0 :=
  partial_fiber_sum_eq_zero_of_empty fun o e ↦ h <| let ⟨p, _, e⟩ := (rename_partial_destination_eq_some_iff ρ).1 e; ⟨p, e⟩
end

lemma HasCubeTransferCircuit.rename [Fintype P'] [Fintype C] [Fintype Kv] {IsDiscriminantCoprimePrime : (BinaryCube T × J → C → F) → Prop}
    {Ψ} (h : HasCubeTransferCircuit Kv s IsDiscriminantCoprimePrime Ψ) (ρ : P ↪ P') :
    HasCubeTransferCircuit Kv (s + card P' * (card C + card Kv)) IsDiscriminantCoprimePrime fun c ↦ rename ρ (Ψ c) := by
  have hB : HasValuationPresentation (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F ↦
      unitStep (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := DependsOnSingleBit.quadraticEnergyBound (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    valuation_presentation_mono_size (presentation_forall_indicator fun i ↦ presentation_ternary_predicate (hl i) (hl i) (hl i) fun a _ _ ↦ (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine translation_presentation_mono_congr (extensionRules.mul (extensionRules.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) ↦ y (i.1.map id ρ, i.2)) h
    fun _ ↦ .quadraticEnergyBound _) (extensionRules.loc hB)) le_rfl fun x ↦ ?_
  rw [← indicator_forall_eq_prod, ← indicator_and_eq_mul]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ ↦ ⟨fun H ↦ ⟨fun g p r ↦ by rw [H, partial_sum_rename_at_image],
    fun g i hi ↦ by rw [H, partial_sum_rename_eq_zero_off_image _ _ _ hi]⟩, fun H g p' r ↦ ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, partial_sum_rename_at_image]
  · rw [H.2 g (p', r) hp, partial_sum_rename_eq_zero_off_image _ _ _ hp]

/-- Builds the key and payload input for one transfer check from the encoded input and the auxiliary data. -/
private def assembleTransferCheckInput (ε : WidePayloadCoordinate ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × WidePayloadCoordinate) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => generated_subspace_action (fun k ↦ y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w ↦ y (.inl (.inr (a, w)))) 0 (i, v)

/-- Extends a bounded cube transfer check to a larger payload by embedding its coordinates into a product and checking each slice. -/
lemma HasCubeTransferCircuit.cube_transfer_expands_payload_coordinates [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {IsDiscriminantCoprimePrime : (BinaryCube T × J → Option (Fin b) → F) → Prop}
    {Ψ} (h : HasCubeTransferCircuit Kv s IsDiscriminantCoprimePrime Ψ)
    (ε : WidePayloadCoordinate ↪ I × Kv) : HasTranslationValuationPresentation (card P * (b + 1) + card I * s) fun x : BinaryCube T → J × Fin b ⊕ (J ⊕ P) × WidePayloadCoordinate → F ↦
      unitStep (IsDiscriminantCoprimePrime (fun o ↦ generated_subspace_action fun t ↦ x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        actOnFiltration (Ψ fun o ↦ generated_subspace_action fun t ↦ x o.1 (.inl (o.2, t))) (fun o ↦ x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  refine translation_presentation_mono_congr (bounded_circuit_elim_unique_witness (bounded_circuit_forall (I := I) fun i ↦ extensionRules.comp (f := assembleTransferCheckInput ε i) h (by rintro ⟨j | p, (_ | k) | v⟩ <;> first | exact .quadraticEnergyBound _ | exact .const 1 | exact single_bit_extend_zero_reindex (ι := (J × Fin b ⊕ (J ⊕ P) × WidePayloadCoordinate) ⊕ P × Option (Fin b)) ε (fun w ↦ .inl (.inr (_, w))) (i, v))) (fun x g pt ↦ actOnFiltration (Ψ fun o ↦ generated_subspace_action fun t ↦ x o.1 (.inl (o.2, t)))
    (fun o ↦ generated_subspace_action (fun t ↦ x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x valuationTableBits ↦ ?_) (by simp) fun _ ↦ rfl
  simp only [assembleTransferCheckInput, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    refine ⟨funext fun g ↦ funext fun pt ↦ by simpa [assembleTransferCheckInput] using (H (Classical.arbitrary _)).2 g pt.1 (.inl pt.2), (H (Classical.arbitrary _)).1, fun g p v ↦ ?_⟩
    simpa [assembleTransferCheckInput, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r ↦ ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, statusFlagWeight⟩ := hu
        simpa [assembleTransferCheckInput, ← statusFlagWeight, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, activeFiberSum]

lemma exists_balanced_hypercube_embed {J' : Type} [Fintype J'] {R} (h : 3 * card J' ≤ R) :
    ∃ ρ : IteratedAugmentedIndex J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (.sumMap (.refl J) ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega)))), fun p s hp ↦ ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma partial_sum_eq_total_of_defined {O P : Type} [Fintype O] {φ : O → Option P} {f : O → P} (h : ∀ o, φ o = some (f o)) (v p) : actOnFiltration φ v p = activeFiberSum (fun _ ↦ 1) f v p :=
  sum_congr rfl fun o _ ↦ by simp [h]

private lemma combined_circuit_budget_le {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 0 < q) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc _ ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ ≤ _ := by linarith [Nat.mul_le_mul_left (N * (c * q ^ 2 + 4)) (Nat.div_mul_le_self v w), Nat.mul_le_mul_left (N * (v + w)) (Nat.one_le_pow 2 _ hq), Nat.zero_le (c * q ^ 2 * N * (v + w)), Nat.zero_le (N * v)]

end
end FiltrationLift

section
attribute [local instance] Val.elimChainWitness_empty

namespace GreedyPermutationMatching
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

/-- The left slot and its permutation image are active and satisfy the matching relation. -/
def IsEligiblePermMatch (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
/-- Toggles a left activity bit when the permutation matches that slot. -/
def leftAfterMatch (a : J) : F := A a + unitStep (IsEligiblePermMatch E g A B a)
/-- Toggles a right activity bit when its inverse permutation image is matched to it. -/
def rightAfterMatch (s : J) : F := B s + unitStep (IsEligiblePermMatch E g A B (g.symm s))
/-- Finds the first match for a left slot while successively removing matched endpoints. -/
def greedyPermMatch : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: constantSetExponent, A, B, a =>
    if IsEligiblePermMatch E g A B a then some (g a) else greedyPermMatch constantSetExponent (leftAfterMatch E g A B) (rightAfterMatch E g A B) a

variable {E g A B} {constantSetExponent : List (Equiv.Perm J)} {a a' s : J}

lemma left_after_match_eq_one_iff : leftAfterMatch E g A B a = 1 ↔ A a = 1 ∧ ¬ IsEligiblePermMatch E g A B a := by
  by_cases h : IsEligiblePermMatch E g A B a <;> simp [leftAfterMatch, h]
  all_goals simp [h.1]

lemma right_after_match_eq_one_iff : rightAfterMatch E g A B s = 1 ↔ B s = 1 ∧ ¬ IsEligiblePermMatch E g A B (g.symm s) := by
  by_cases h : IsEligiblePermMatch E g A B (g.symm s) <;> simp [rightAfterMatch, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma match_cons_of_eligible (h : IsEligiblePermMatch E g A B a) : greedyPermMatch E (g :: constantSetExponent) A B a = some (g a) := by simp [greedyPermMatch, h]
lemma match_cons_of_ineligible (h : ¬ IsEligiblePermMatch E g A B a) :
    greedyPermMatch E (g :: constantSetExponent) A B a = greedyPermMatch E constantSetExponent (leftAfterMatch E g A B) (rightAfterMatch E g A B) a := by simp [greedyPermMatch, h]

lemma active_related_of_match_eq_some (h : greedyPermMatch E constantSetExponent A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction constantSetExponent generalizing A B with
  | nil => simp [greedyPermMatch] at h
  | cons g constantSetExponent ih =>
    by_cases hh : IsEligiblePermMatch E g A B a
    · rw [match_cons_of_eligible hh] at h; cases h; exact hh
    · rw [match_cons_of_ineligible hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(left_after_match_eq_one_iff.1 h1).1, (right_after_match_eq_one_iff.1 h2).1, h3⟩

lemma match_tail_eq_none_of_eligible (h : IsEligiblePermMatch E g A B a) : greedyPermMatch E constantSetExponent (leftAfterMatch E g A B) (rightAfterMatch E g A B) a = none := by
  rcases e : greedyPermMatch E constantSetExponent (leftAfterMatch E g A B) (rightAfterMatch E g A B) a with _ | s
  · rfl
  · exact ((left_after_match_eq_one_iff.1 (active_related_of_match_eq_some e).1).2 h).elim

lemma greedy_match_injective_on_hits (h : greedyPermMatch E constantSetExponent A B a = some s) (h' : greedyPermMatch E constantSetExponent A B a' = some s) : a = a' := by
  induction constantSetExponent generalizing A B with
  | nil => simp [greedyPermMatch] at h
  | cons g constantSetExponent ih =>
    by_cases ha : IsEligiblePermMatch E g A B a <;> by_cases ha' : IsEligiblePermMatch E g A B a'
    · rw [match_cons_of_eligible ha] at h; rw [match_cons_of_eligible ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [match_cons_of_eligible ha] at h; cases h; rw [match_cons_of_ineligible ha'] at h'
      exact ((right_after_match_eq_one_iff.1 (active_related_of_match_eq_some h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [match_cons_of_eligible ha'] at h'; cases h'; rw [match_cons_of_ineligible ha] at h
      exact ((right_after_match_eq_one_iff.1 (active_related_of_match_eq_some h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [match_cons_of_ineligible ha] at h; rw [match_cons_of_ineligible ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma perm_avoids_unmatched_pair (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : greedyPermMatch E constantSetExponent A B a = none)
    (h' : ∀ a', greedyPermMatch E constantSetExponent A B a' ≠ some s) : ∀ g ∈ constantSetExponent, g a ≠ s := by
  induction constantSetExponent generalizing A B with
  | nil => simp
  | cons g constantSetExponent ih =>
    have hn : ¬ IsEligiblePermMatch E g A B a := fun hh ↦ by rw [match_cons_of_eligible hh] at h; cases h
    rw [match_cons_of_ineligible hn] at h
    have hs' : ¬ IsEligiblePermMatch E g A B (g.symm s) := fun hh ↦
      h' (g.symm s) (by rw [match_cons_of_eligible hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold IsEligiblePermMatch; exact ⟨ha, hs, e⟩)
    · refine ih (A := leftAfterMatch E g A B) (B := rightAfterMatch E g A B) (left_after_match_eq_one_iff.2 ⟨ha, hn⟩)
        (right_after_match_eq_one_iff.2 ⟨hs, hs'⟩) h (fun a' q ↦ ?_) g' hg'
      by_cases ha' : IsEligiblePermMatch E g A B a'
      · rw [match_tail_eq_none_of_eligible ha'] at q; cases q
      · exact h' a' (by rw [match_cons_of_ineligible ha']; exact q)

lemma match_cons_indicator_eq_add : (unitStep (greedyPermMatch E (g :: constantSetExponent) A B a ≠ none) : F) =
    unitStep (IsEligiblePermMatch E g A B a) + unitStep (greedyPermMatch E constantSetExponent (leftAfterMatch E g A B) (rightAfterMatch E g A B) a ≠ none) := by
  by_cases hh : IsEligiblePermMatch E g A B a <;> simp [match_cons_of_eligible, match_cons_of_ineligible, match_tail_eq_none_of_eligible, hh]

/-- The fiber sum at a target splits into the current permutation hit and the sum from the remaining permutations. -/
lemma match_cons_fiber_sum_eq_add [Fintype J] (u : J → F) : activeFiberSum (fun _ ↦ 1) (greedyPermMatch E (g :: constantSetExponent) A B) u (some s) =
    unitStep (IsEligiblePermMatch E g A B (g.symm s)) * u (g.symm s) +
      activeFiberSum (fun _ ↦ 1) (greedyPermMatch E constantSetExponent (leftAfterMatch E g A B) (rightAfterMatch E g A B)) u (some s) := by
  simp only [activeFiberSum]
  rw [← sum_indicator_eq_right_apply (g.symm s) fun j ↦ (unitStep (IsEligiblePermMatch E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hh : IsEligiblePermMatch E g A B j <;> simp [match_cons_of_eligible, match_cons_of_ineligible, match_tail_eq_none_of_eligible, hh, Equiv.eq_symm_apply]
end

/-- Coordinatewise circuit checks for a graph give a size bound for substituting that graph into a circuit. -/
lemma circuit_comp_graph_witness {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → ValuationLaurentAlgebra}
    (h : ∀ k, HasValuationPresentation s fun x : ι ⊕ κ → F ↦ unitStep (x (.inr k) = G (fun i ↦ x (.inl i)) k))
    (h' : HasValuationPresentation s' Φ) : HasValuationPresentation (card κ + (card κ * s + s')) fun x ↦ Φ (Sum.elim x (G x)) :=
  HasBitGraphPresentation.use (g := G) (valuation_presentation_congr (presentation_forall_indicator h) fun _ ↦ prop_indicator_congr_iff funext_iff) h'

/-- A circuit checks whether two slots are active and agree on every selected key coordinate. -/
lemma circuit_active_key_agreement {KeyCoordinate : Type} (L : Finset KeyCoordinate) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → KeyCoordinate → F}, DependsOnSingleBit o → DependsOnSingleBit a → DependsOnSingleBit b → (∀ t, DependsOnSingleBit (f · t)) → (∀ t, DependsOnSingleBit (f' · t)) →
    HasValuationPresentation (129 * #L + 1) fun x ↦ unitStep (o x = unitStep (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (presentation_ternary_predicate ho ha hb fun o a b ↦ o = unitStep (a = 1 ∧ b = 1)).mono (by simp)
      fun x ↦ prop_indicator_congr_iff (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (circuit_comp_graph_witness (κ := Unit) (G := fun x _ ↦ unitStep (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ ↦ ih (.quadraticEnergyBound _) (ha.reindexSubspace Sum.inl) (hb.reindexSubspace Sum.inl) (fun t ↦ (hf t).reindexSubspace Sum.inl)
        fun t ↦ (hf' t).reindexSubspace Sum.inl)
      (presentation_quaternary_bit_predicate (ho.reindexSubspace Sum.inl) (.quadraticEnergyBound (.inr ())) ((hf t).reindexSubspace Sum.inl) ((hf' t).reindexSubspace Sum.inl)
        fun o w c c' ↦ o = w * unitStep (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x ↦ ?_
    simp only [Sum.elim_inl, Sum.elim_inr, prop_indicator_mul]
    congr 2
    exact prop_indicator_congr_iff (by rw [forall_mem_insert]; tauto)

variable {J KeyCoordinate Kv : Type} [Fintype J] [Fintype KeyCoordinate] [Fintype Kv]

/-- A bounded circuit verifies the greedy match indicators and all routed payload sums. -/
lemma circuit_greedy_match_and_fiber_sum (constantSetExponent : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → KeyCoordinate → F} {u o : (ι → F) → J → Kv → F}, (∀ a, DependsOnSingleBit (A · a)) →
    (∀ s, DependsOnSingleBit (B · s)) → (∀ a, DependsOnSingleBit (m · a)) → (∀ a t, DependsOnSingleBit (f · a t)) → (∀ s t, DependsOnSingleBit (f' · s t)) →
    (∀ a v, DependsOnSingleBit (u · a v)) → (∀ s v, DependsOnSingleBit (o · s v)) →
    HasValuationPresentation ((400 * constantSetExponent.length + 1) * (card J * (card KeyCoordinate + card Kv + 1))) fun x ↦
      unitStep ((∀ a, m x a = unitStep (greedyPermMatch (fun a s ↦ ∀ t, f x a t = f' x s t) constantSetExponent (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          activeFiberSum (fun _ ↦ 1) (greedyPermMatch (fun a s ↦ ∀ t, f x a t = f' x s t) constantSetExponent (A x) (B x)) (u x · v)
            (some s)) := by
  induction constantSetExponent with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (presentation_and_indicator (presentation_forall_indicator fun a ↦ presentation_ternary_predicate (hm a) (hm a) (hm a) fun c _ _ ↦ c = 0)
      (presentation_forall_indicator fun s ↦ presentation_forall_indicator fun v ↦ presentation_ternary_predicate (ho s v) (ho s v) (ho s v) fun c _ _ ↦ c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card KeyCoordinate)])
      fun x ↦ by simp [greedyPermMatch, activeFiberSum]
  | cons g constantSetExponent ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (circuit_comp_graph_witness (κ := J)
      (G := fun x a ↦ unitStep (IsEligiblePermMatch (fun a s ↦ ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a ↦ valuation_presentation_congr (circuit_active_key_agreement univ (.quadraticEnergyBound (Sum.inr a))
        ((hA a).reindexSubspace Sum.inl) ((hB (g a)).reindexSubspace Sum.inl) (fun t ↦ (hf a t).reindexSubspace Sum.inl)
        fun t ↦ (hf' (g a) t).reindexSubspace Sum.inl) fun x ↦ by simp [IsEligiblePermMatch])
      (circuit_comp_graph_witness (s := 128) (G := fun (y : ι ⊕ J → F) ↦ let x := fun i ↦ y (.inl i)
          Sum.elim (Sum.elim (fun a ↦ A x a + y (.inr a)) fun s ↦ B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a ↦ m x a + y (.inr a)) fun p : J × Kv ↦
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k ↦ ?_) (ih (fun a ↦ .quadraticEnergyBound (.inr (.inl (.inl a))))
          (fun s ↦ .quadraticEnergyBound (.inr (.inl (.inr s))))
          (fun a ↦ .quadraticEnergyBound (.inr (.inr (.inl a)))) (fun a t ↦ ((hf a t).reindexSubspace Sum.inl).reindexSubspace Sum.inl)
          (fun s t ↦ ((hf' s t).reindexSubspace Sum.inl).reindexSubspace Sum.inl)
          (fun a v ↦ ((hu a v).reindexSubspace Sum.inl).reindexSubspace Sum.inl)
          fun s v ↦ .quadraticEnergyBound (.inr (.inr (.inr (s, v))))))).mono ?_ fun x ↦ ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact valuation_presentation_mono_size (presentation_ternary_predicate (.quadraticEnergyBound _) (((hA a).reindexSubspace Sum.inl).reindexSubspace Sum.inl) (.quadraticEnergyBound _)
          fun c a h ↦ c = a + h) (by norm_num)
      · exact valuation_presentation_mono_size (presentation_ternary_predicate (.quadraticEnergyBound _) (((hB s).reindexSubspace Sum.inl).reindexSubspace Sum.inl) (.quadraticEnergyBound _)
          fun c b h ↦ c = b + h) (by norm_num)
      · exact valuation_presentation_mono_size (presentation_ternary_predicate (.quadraticEnergyBound _) (((hm a).reindexSubspace Sum.inl).reindexSubspace Sum.inl) (.quadraticEnergyBound _)
          fun c a h ↦ c = a + h) (by norm_num)
      · exact presentation_quaternary_bit_predicate (.quadraticEnergyBound _) (((ho s v).reindexSubspace Sum.inl).reindexSubspace Sum.inl) (.quadraticEnergyBound _)
          (((hu (g.symm s) v).reindexSubspace Sum.inl).reindexSubspace Sum.inl) fun c o h w ↦ c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card KeyCoordinate), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine prop_indicator_congr_iff (and_congr (forall_congr' fun a ↦ ?_)
        (forall_congr' fun s ↦ forall_congr' fun v ↦ ?_))
      · rw [match_cons_indicator_eq_add]; exact key _ _ _
      · rw [match_cons_fiber_sum_eq_add]; exact key _ _ _

end GreedyPermutationMatching

open GreedyPermutationMatching in
/-- An injective partial matching respects active keys, bounds the unmatched count on one side of each key class, and admits a bounded routing circuit. -/
theorem exists_bounded_key_matching : ∃ c, FiltrationLift.HasBoundedPartialMatching c := by
  refine ⟨801, fun J KeyCoordinate Kv _ _ _ q hq ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_perms_connecting_large_sets (J := J) q
  refine ⟨fun k ↦ greedyPermMatch (fun a s ↦ ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a ↦ k (false, a, none)) (fun s ↦ k (true, s, none)), fun k a b s h h' ↦ greedy_match_injective_on_hits h h',
    fun k a s h ↦ active_related_of_match_eq_some h, fun k γ ↦ ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact perm_avoids_unmatched_pair (a := a) (s := g r a) ha.1
      hs.1 (fun t ↦ (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card KeyCoordinate + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (circuit_greedy_match_and_fiber_sum (ι := Bool × J × Option KeyCoordinate ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a ↦ .quadraticEnergyBound (.inl (false, a, none))) (fun s ↦ .quadraticEnergyBound (.inl (true, s, none)))
      (fun a ↦ .quadraticEnergyBound (.inr (.inl a))) (fun a t ↦ .quadraticEnergyBound (.inl (false, a, some t)))
      (fun s t ↦ .quadraticEnergyBound (.inl (true, s, some t))) (fun a v ↦ .quadraticEnergyBound (.inr (.inr (false, a, v))))
      fun s v ↦ .quadraticEnergyBound (.inr (.inr (true, s, v)))).mono ?_ fun _ ↦ rfl
    rw [List.length_ofFn]; nlinarith

end

section
attribute [local instance] Val.elimChainWitness_empty

/-- Retains the selected bit coordinates and sets every other coordinate to zero. -/
def zeroOutsideBitSet {l : ℕ} (L : Finset (Fin l)) (s : BinaryCube l) : BinaryCube l := ∑ i ∈ L, Pi.single i (s i)

private lemma literal_comp_sum_inl {ι B : Type} {f : (ι → F) → F} (h : DependsOnSingleBit f) : DependsOnSingleBit fun y : ι ⊕ B → F ↦ f fun j ↦ y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y ↦ hφ _⟩

private lemma literal_coordinate_eval {ι : Type} (i : ι) : DependsOnSingleBit fun x : ι → F ↦ x i := ⟨i, id, fun _ ↦ rfl⟩

/-- A circuit verifies a family of lookups shifted by a vector supported on selected bit coordinates. -/
lemma circuit_lookup_add_masked_bits {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → BinaryCube l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → BinaryCube l} {u : (ι → F) → BinaryCube l × Q → F} {v : (ι → F) → K → F},
      (∀ i, DependsOnSingleBit (s · i)) → (∀ p, DependsOnSingleBit (u · p)) → (∀ k, DependsOnSingleBit (v · k)) →
      HasValuationPresentation (129 * #L * card (BinaryCube l × Q) + card K) fun x ↦
        unitStep (∀ k, v x k = u x ((r k).1 + zeroOutsideBitSet L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu statusFlagWeight
    refine (presentation_forall_indicator fun k ↦ presentation_ternary_predicate (statusFlagWeight k) (hu (r k)) (statusFlagWeight k) fun a b _ ↦ a = b).mono (by simp) fun x ↦ ?_
    simp [zeroOutsideBitSet]
  | @insert i L hi ih =>
    intro ι s u v hs hu statusFlagWeight
    have valuationEntryRealization : HasValuationPresentation (card (BinaryCube l × Q) * 128) fun y : ι ⊕ (BinaryCube l × Q) → F ↦
        unitStep (∀ p : BinaryCube l × Q, y (.inr p) = if s (fun j ↦ y (.inl j)) i = 1
          then u (fun j ↦ y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j ↦ y (.inl j)) p) :=
      presentation_forall_indicator fun p ↦ presentation_quaternary_bit_predicate (literal_coordinate_eval (Sum.inr p : ι ⊕ (BinaryCube l × Q))) (literal_comp_sum_inl (hs i)) (literal_comp_sum_inl (hu p)) (literal_comp_sum_inl (hu _))
        fun a b c e ↦ a = if b = 1 then e else c
    have h := presentation_and_indicator valuationEntryRealization (ih (ι := ι ⊕ (BinaryCube l × Q)) (s := fun y ↦ s fun j ↦ y (.inl j))
      (u := fun y p ↦ y (.inr p)) (v := fun y ↦ v fun j ↦ y (.inl j)) (fun j ↦ literal_comp_sum_inl (hs j))
      (fun p ↦ literal_coordinate_eval (Sum.inr p : ι ⊕ (BinaryCube l × Q))) (fun k ↦ literal_comp_sum_inl (statusFlagWeight k)))
    refine valuation_presentation_mono_size (presentation_elim_unique_witness (q := fun x ↦ ∀ k, v x k = u x ((r k).1 + zeroOutsideBitSet (insert i L) (s x), (r k).2)) h
      (fun x p ↦ u x (p.1 + Pi.single i (s x i), p.2)) fun x b ↦ ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : zeroOutsideBitSet (insert i L) (s x) = zeroOutsideBitSet L (s x) + Pi.single i (s x i) := by
        rw [zeroOutsideBitSet, zeroOutsideBitSet, sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p ↦ u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases val_field_bit_eq_zero_or_one (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k ↦ ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p ↦ ?_, fun k ↦ ?_⟩
        · rcases val_field_bit_eq_zero_or_one (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [card_insert_of_notMem hi]
      apply le_of_eq
      ring

/-- A circuit verifies lookups whose binary addresses are translated by an input bit vector. -/
lemma circuit_lookup_add_bits {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → BinaryCube l × Q) {s : (ι → F) → BinaryCube l}
    {u : (ι → F) → BinaryCube l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, DependsOnSingleBit (s · i)) (hu : ∀ p, DependsOnSingleBit (u · p))
    (statusFlagWeight : ∀ k, DependsOnSingleBit (v · k)) :
    HasValuationPresentation (129 * l * card (BinaryCube l × Q) + card K) fun x ↦ unitStep (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [zeroOutsideBitSet, univ_sum_single] using circuit_lookup_add_masked_bits r univ hs hu statusFlagWeight

/-- A local circuit checks translated lookups with shifts determined by the decoded addresses. -/
lemma local_circuit_shifted_lookup {l T : ℕ} (τ : BinaryCube l → BinaryCube T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → BinaryCube l × Q) :
    HasTranslationValuationPresentation (card (BinaryCube l × Q) + ((129 * l * card (BinaryCube l × Q) + card (BinaryCube l × Q)) +
      (129 * l * card (BinaryCube l × Q) + card K))) fun z : BinaryCube T → Fin l ⊕ BinaryCube l × Q ⊕ K → F ↦
      unitStep (∀ g k, ∀ d, d = (r k).1 + (fun i ↦ z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i ↦ z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := circuit_lookup_add_bits (ι := BinaryCube T × ((Fin l ⊕ BinaryCube l × Q ⊕ K) ⊕ BinaryCube l × Q)) (K := BinaryCube l × Q) id
    (s := fun x i ↦ x (0, .inl (.inl i))) (u := fun x p ↦ x (0, .inl (.inr (.inl p))))
    (v := fun x p ↦ x (0, .inr p)) (fun _ ↦ literal_coordinate_eval _) (fun _ ↦ literal_coordinate_eval _) (fun _ ↦ literal_coordinate_eval _)
  have h2 := circuit_lookup_add_bits (ι := BinaryCube T × ((Fin l ⊕ BinaryCube l × Q ⊕ K) ⊕ BinaryCube l × Q)) r
    (s := fun x i ↦ x (0, .inl (.inl i))) (u := fun x p ↦ x (τ p.1, .inr p))
    (v := fun x k ↦ x (0, .inl (.inr (.inr k)))) (fun _ ↦ literal_coordinate_eval _) (fun _ ↦ literal_coordinate_eval _) (fun _ ↦ literal_coordinate_eval _)
  refine translation_presentation_mono_congr (translation_presentation_sum_bits (B := BinaryCube l × Q) (translation_presentation_prod_shifts (T := T) (presentation_and_indicator h1 h2))) le_rfl fun z ↦ ?_
  simp only [← indicator_forall_eq_prod]
  symm
  refine ValuationComparisonCircuits.sum_indicator_eq_left_apply (fun g p ↦ z g (.inr (.inl (p.1 + fun i ↦ z g (.inl i), p.2)))) fun b ↦ ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p ↦ z g (.inr (.inl (p.1 + fun i ↦ z g (.inl i), p.2))) :=
      funext fun g ↦ funext fun p ↦ (H g).1 p
    refine ⟨hb, fun g k d hd ↦ ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g ↦ ⟨fun p ↦ rfl, fun k ↦ H g k _ rfl⟩

end

section
attribute [local instance] Val.elimChainWitness_empty

/-- Bounded key multiplicities admit injective routing into key respecting slots and overflow slots, with a bounded circuit checking the payload transfer. -/
theorem exists_bounded_bucket_routing : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BinaryCube T × Fin B × Fin π → Fin b → F) → BinaryCube T × Fin B × Fin π → BinaryCube T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | binaryDigitsToNat (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, binaryDigitsToNat (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → binaryDigitsToNat (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (BinaryCube T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → ValuationLaurentAlgebra,
        HasTranslationValuationPresentation (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BinaryCube T × Fin B × Fin π | binaryDigitsToNat (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BinaryCube T × Fin B × Fin π, binaryDigitsToNat (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = unitStep (∀ g p v, x g (.inr (.inr p, v)) = activeFiberSum (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c₁, hM⟩ := exists_bounded_key_matching
  open FiltrationLift in
  obtain ⟨c, hc⟩ := recoverAtThreePoints hM
  exists 3 * c + 6
  intro T B π q b R hq hB hUniformEstimate hKeyWidthBound h5 hTerminalRelation h7 hPositiveMargin
  obtain ⟨J', _, IsDiscriminantCoprimePrime, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB hUniformEstimate hKeyWidthBound h5 hTerminalRelation
  obtain ⟨ρ, hρ⟩ := exists_balanced_hypercube_embed (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (by linarith [Nat.zero_le (Nat.log 2 q * B * (B * π)), Nat.zero_le (B * (B * π))]) hq)
  have : NeZero B := ⟨by omega⟩
  have : NeZero π := ⟨by rintro rfl; simp at h5; omega⟩
  let ψ (k : BinaryCube T × Fin B × Fin π → Fin b → F) o := (FiltrationLift.rename ρ (Ψ fun o ↦ FiltrationLift.generated_subspace_action (k o)) o).getD (0, .inl (0, 0))
  have hsome : ∀ k : BinaryCube T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | binaryDigitsToNat (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, binaryDigitsToNat (k o) < B) → ∀ o, FiltrationLift.rename ρ (Ψ fun o ↦ FiltrationLift.generated_subspace_action (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, FiltrationLift.rename, ha]
  refine ⟨ψ, fun k h1 h2 ↦ ⟨fun a a' e ↦ (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (e ▸ hsome k h1 h2 a'), fun o g p e ↦
    let ⟨p₀, h₀, h₀'⟩ := (rename_partial_destination_eq_some_iff ρ).1 (e ▸ hsome k h1 h2 o); (hk k h1 h2).2.2.2 o g p (hρ p₀ p h₀' ▸ h₀)⟩, fun Kv _ ↦ ?_⟩
  let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
    (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb ((Nat.lt_mul_div_succ _ (by positivity)).le.trans_eq (mul_comm _ _))).trans finProdFinEquiv.symm.toEmbedding)
  refine ⟨_, extensionRules.mono ((hG.rename ρ).cube_transfer_expands_payload_coordinates ε) ?_, fun x h1 h2 ↦ ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    exact combined_circuit_budget_le hPositiveMargin (le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))) hq
  · simp only [partial_sum_eq_total_of_defined (hsome _ h1 h2)]
    exact congrArg unitStep (propext (and_iff_right (hk _ h1 h2).1))

/-- The selected block transposition relation has a circuit bound uniform in the remaining group coordinates. -/
theorem circuit_selected_block_transpose {T' l T : ℕ} (ε : BinaryCube T' × BinaryCube l ≃+ BinaryCube T) (Q : Type) [Fintype Q] (S : BinaryCube l → Prop) :
    HasProgrammedTranslationPresentation (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BinaryCube T → BinaryCube l × Q ⊕ Q × {j // S j} → F =>
      unitStep (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : BinaryCube l, a + a = 0 := fun a ↦ funext fun i ↦ by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : BinaryCube l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d ↦ by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := local_circuit_shifted_lookup (fun d ↦ ε (0, d)) Q (Q × {j // S j}) fun k ↦ (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i ↦ (ε.symm g).2 i, by simpa using hl, translation_presentation_mono_congr h ?_ fun _ ↦ rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (BinaryCube l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show unitStep _ = unitStep _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j


end

section

structure StatusSlotEmbedding where
  (T' l T H π b overflowSlotCount auxiliarySlotCount externalSlotCount k₀ : ℕ)
  ε : BinaryCube T' × BinaryCube (l + 1) ≃+ BinaryCube T
  (rowsPerClass fixedEntryIndex SourceSlotIndex : Type)
  [finite_alphabet_instance : Fintype rowsPerClass] [alphabet_auxiliary_instance : Fintype fixedEntryIndex] [fintype_source_slots : Fintype SourceSlotIndex]
  ψ : (BinaryCube T × Fin (H + 1) × Fin π → Fin b → F) → BinaryCube T × Fin (H + 1) × Fin π →
    BinaryCube T × (Fin (H + 1) × Fin π ⊕ Fin overflowSlotCount)
  cn : Fin (H + 1) × Fin π ⊕ Fin auxiliarySlotCount × Bool ⊕ Fin externalSlotCount ↪ BinaryCube T
attribute [instance] StatusSlotEmbedding.finite_alphabet_instance StatusSlotEmbedding.alphabet_auxiliary_instance StatusSlotEmbedding.fintype_source_slots

namespace StatusSlotEmbedding
variable (𝓛 : StatusSlotEmbedding)
/-- Indexes the positions in each ordinary routing class. -/
abbrev LayoutBucketPosition := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev IsNormalizedCoordinateModel := BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.auxiliarySlotCount × Bool ⊕ Fin 𝓛.externalSlotCount)
/-- Indexes a valuation row by group position, class, and row number. -/
abbrev ValuationRowIndex := BinaryCube 𝓛.T × Fin (𝓛.H + 1) × 𝓛.rowsPerClass
/-- Indexes the binary coordinates used to encode a slot status. -/
abbrev StatusCodeIndex := Fin 𝓛.T ⊕ Fin 𝓛.T
/-- Indexes overflow, internal auxiliary, and external payload slots. -/
abbrev AuxiliaryPayloadSlot := Fin 𝓛.overflowSlotCount ⊕ Fin 𝓛.auxiliarySlotCount ⊕ Fin 𝓛.externalSlotCount
/-- Indexes slots used in an active tag pairing. -/
abbrev PairingSlotIndex := 𝓛.rowsPerClass × 𝓛.SourceSlotIndex ⊕ Fin 𝓛.π ⊕ Fin 𝓛.overflowSlotCount ⊕ Fin 𝓛.auxiliarySlotCount × Bool ⊕ Fin 𝓛.externalSlotCount
/-- Indexes the fixed values, activity flags, and status codes of a class. -/
abbrev ClassStatusCoordinate := 𝓛.rowsPerClass × 𝓛.fixedEntryIndex ⊕ 𝓛.PairingSlotIndex × (Bool ⊕ 𝓛.StatusCodeIndex)
abbrev CompletedSubspaceFamily := 𝓛.ClassStatusCoordinate ⊕ 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × BinaryCube 𝓛.l
/-- Indexes payload coordinates outside a chosen class. -/
abbrev ComplementPayloadIndex := Fin 𝓛.H × Fin 𝓛.π × BinaryCube 𝓛.l
/-- Stores payload values over group positions, ordinary bucket positions, and binary addresses. -/
abbrev BucketPayloadArray := BinaryCube 𝓛.T → 𝓛.LayoutBucketPosition × BinaryCube 𝓛.l → F
/-- Stores the payload on one class of ordinary bucket positions. -/
abbrev ClassPayloadArray := BinaryCube 𝓛.T → Fin 𝓛.π × BinaryCube 𝓛.l → F
/-- Stores routing input bits and payload values on the auxiliary slots. -/
abbrev RoutingWitnessArray := BinaryCube 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1) → F
abbrev LiftedFiltration := BinaryCube (𝓛.l + 1) × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount)
/-- Indexes fixed entries and source payload coordinates within a table row. -/
abbrev TableEntryCoordinate := 𝓛.fixedEntryIndex ⊕ 𝓛.SourceSlotIndex × BinaryCube (𝓛.l + 1)

/-- Splits a bucket payload array into one selected class and its complement. -/
def splitBucketClass (c : Fin (𝓛.H + 1)) : 𝓛.BucketPayloadArray ≃ 𝓛.ClassPayloadArray × (BinaryCube 𝓛.T → 𝓛.ComplementPayloadIndex → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def decodeStatus (n : 𝓛.IsNormalizedCoordinateModel) : 𝓛.StatusCodeIndex → F := Sum.elim n.1 (𝓛.cn n.2)
/-- Reads a lifted payload by varying the local address while keeping the complementary group coordinate fixed. -/
def gatherLiftedPayload (x : BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) (o : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount)) : BinaryBlock (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def sumThresholdSup (s : F) (x : BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) : 𝓛.BucketPayloadArray := fun g p => 𝓛.gatherLiftedPayload x (g, .inl p.1) (Fin.cons s p.2)
/-- Balanced in range labels give injective routing that preserves the class of every ordinary destination. -/
def HasInjectiveBucketRouting : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | binaryDigitsToNat (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, binaryDigitsToNat (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → binaryDigitsToNat (k o) = p.1
/-- A uniform circuit budget suffices to check the routed payload fiber sums. -/
def HasBoundedRoutingCircuit (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (BinaryCube 𝓛.T → 𝓛.LayoutBucketPosition × Fin 𝓛.b ⊕ (𝓛.LayoutBucketPosition ⊕ 𝓛.LayoutBucketPosition ⊕ Fin 𝓛.overflowSlotCount) × Kv → F) → ValuationLaurentAlgebra,
    @HasTranslationValuationPresentation Val.elimChainWitness_empty _ _ (c * card 𝓛.LayoutBucketPosition * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition | binaryDigitsToNat (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition, binaryDigitsToNat (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = unitStep (∀ g p v, x g (.inr (.inr p, v)) = activeFiberSum (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

/-- Extends a payload to the required slot index using the supplied data and the relevant default values. -/
def extendSlotPayload (x : 𝓛.CompletedSubspaceFamily → F) (sl : (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F) (i : 𝓛.PairingSlotIndex) (j : BinaryCube (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def shiftedMeet (Φ : (BinaryCube 𝓛.T → 𝓛.rowsPerClass × 𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) (x : BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F) : ValuationLaurentAlgebra :=
  ∑ sl : BinaryCube 𝓛.T → (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F,
    unitStep (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (globalPairingIndicator (fun g (p : 𝓛.PairingSlotIndex × ((Bool ⊕ 𝓛.StatusCodeIndex) ⊕ BinaryCube (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.extendSlotPayload (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end StatusSlotEmbedding

/-- Multiplies a row function over all group positions and row indices. -/
def batchRowProduct {T : ℕ} {J TableEntryCoordinate : Type} [Fintype J] (E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra) (x : BinaryCube T → J × TableEntryCoordinate → F) : ValuationLaurentAlgebra :=
  ∏ g, ∏ j, E fun k => x g (j, k)

/-- Stores the fixed values and optional source of each valuation row. -/
structure ValuationRoutingProfile (𝓛 : StatusSlotEmbedding) where
  fixedEntries : 𝓛.ValuationRowIndex → 𝓛.fixedEntryIndex → F
  src : 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option 𝓛.IsNormalizedCoordinateModel

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} (p : ValuationRoutingProfile 𝓛)
/-- Finds the class of a normalized slot from a table entry that references it. -/
def slotClassOf (n : 𝓛.IsNormalizedCoordinateModel) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
/-- Encodes the class of a routing slot as a bit vector. -/
def slotClassBits (o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition) : Fin 𝓛.b → F := natToBinaryDigits 𝓛.b ((p.slotClassOf (o.1, .inl o.2)).elim 0 Fin.val)
def HasBoundedValuationTable : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.slotClassOf (g, .inl q) ≠ none) ∧ (∀ g a, p.slotClassOf (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.slotClassOf (g, .inr (.inl (r, false))) = none ↔ p.slotClassOf (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition | p.slotClassOf (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) (w : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) → BinaryBlock (𝓛.l + 1)) : ValuationLaurentAlgebra :=
  ∑ y : BinaryCube 𝓛.T × Fin 𝓛.auxiliarySlotCount → BinaryBlock (𝓛.l + 1),
    unitStep (∀ t, p.slotClassOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.fixedEntries j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
/-- Reads a slot representation from the supplied routing or tag data. -/
def resolveSlotSource (c : Fin (𝓛.H + 1)) (g : BinaryCube 𝓛.T) : 𝓛.PairingSlotIndex → Option 𝓛.IsNormalizedCoordinateModel :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.slotClassBits o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.slotClassBits o = (g, .inr r) ∧ p.slotClassOf (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.slotClassOf (g, .inr u) = some c then some (g, .inr u) else none))
/-- Assembles the activity flags and status codes attached to routed slots. -/
def routedStatusTable (c : Fin (𝓛.H + 1)) (g : BinaryCube 𝓛.T) : 𝓛.ClassStatusCoordinate → F :=
  Sum.elim (fun k => p.fixedEntries (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => unitStep (p.resolveSlotSource c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.resolveSlotSource c g k.1).elim 0 𝓛.decodeStatus)
/-- Checks the ordinary and overflow fiber sums for one leading payload bit. -/
def bucketTransferIndicator (s : F) (γ : 𝓛.RoutingWitnessArray) (x sg : 𝓛.BucketPayloadArray) : ValuationLaurentAlgebra :=
  unitStep (∀ g j, (∀ q, sg g (q, j) = activeFiberSum (fun _ => 1) (𝓛.ψ p.slotClassBits) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = activeFiberSum (fun _ => 1) (𝓛.ψ p.slotClassBits) (fun o => x o.1 (o.2, j)) (g, .inr r))
/-- Checks that unused internal payloads vanish and external payloads equal their supplied values. -/
def auxiliaryPayloadIndicator (γ : 𝓛.RoutingWitnessArray) (w : BinaryCube 𝓛.T × Fin 𝓛.externalSlotCount → BinaryBlock (𝓛.l + 1)) : ValuationLaurentAlgebra :=
  unitStep (∀ g j, (∀ r, p.slotClassOf (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def liftResidueRepresentative (c : Fin (𝓛.H + 1)) (z : 𝓛.RoutingWitnessArray × 𝓛.ClassPayloadArray × 𝓛.ClassPayloadArray) (g : BinaryCube 𝓛.T) : 𝓛.CompletedSubspaceFamily → F :=
  Sum.elim (p.routedStatusTable c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
/-- Evaluates the fixed entries, source presence, source status, and class bits requested by a routing query. -/
def routingReadout (g : BinaryCube 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.rowsPerClass) × (𝓛.fixedEntryIndex ⊕ 𝓛.SourceSlotIndex × Option 𝓛.StatusCodeIndex) ⊕
    (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.auxiliarySlotCount × Bool ⊕ Fin 𝓛.externalSlotCount) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.fixedEntries (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.decodeStatus n))
    fun k => (p.slotClassOf (g, k.1)).elim 0 fun c => k.2.elim 1 (natToBinaryDigits 𝓛.b c)
end ValuationRoutingProfile

/-- Stores admissible inputs, their routing profiles, and a circuit for evaluating the profiles. -/
structure CircuitRoutingFamily (𝓛 : StatusSlotEmbedding) (x : ℕ) where
  good : (BinaryCube 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  routing_profile_of_endpoint_degree : (BinaryCube 𝓛.T → Fin 𝓛.k₀ → F) → ValuationRoutingProfile 𝓛
  ok : ∀ κ, good κ → (routing_profile_of_endpoint_degree κ).HasBoundedValuationTable
  fn : HasBitGraphPresentation (x * 2 ^ 𝓛.T) fun (κ : BinaryCube 𝓛.T × Fin 𝓛.k₀ → F) (y : BinaryCube 𝓛.T × Option _) =>
    unitStep (good fun g k => κ (g, k)) * y.2.elim 1 ((routing_profile_of_endpoint_degree fun g k => κ (g, k)).routingReadout y.1)

def CircuitRoutingFamily.constraintProjection {𝓛 : StatusSlotEmbedding} {x : ℕ} (P : CircuitRoutingFamily 𝓛 x) (w : BinaryCube 𝓛.T × Fin 𝓛.externalSlotCount → BinaryBlock (𝓛.l + 1))
    (FourCycleExtendedLabel : Fin (𝓛.H + 1) → (BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F) → (BinaryCube 𝓛.T → 𝓛.ComplementPayloadIndex → F) → (BinaryCube 𝓛.T → 𝓛.ComplementPayloadIndex → F) → ValuationLaurentAlgebra)
    (xl rightSample : 𝓛.BucketPayloadArray) : ValuationLaurentAlgebra :=
  projectiveLineSubspace 𝓛.splitBucketClass (fun (γ : 𝓛.RoutingWitnessArray) x s => unitStep (P.good fun g k => γ g (.inl k)) *
      ((P.routing_profile_of_endpoint_degree fun g k => γ g (.inl k)).auxiliaryPayloadIndicator γ w * (P.routing_profile_of_endpoint_degree fun g k => γ g (.inl k)).bucketTransferIndicator 0 γ x s))
    (fun γ x s => (P.routing_profile_of_endpoint_degree fun g k => γ g (.inl k)).bucketTransferIndicator 1 γ x s)
    (fun c z => FourCycleExtendedLabel c ((P.routing_profile_of_endpoint_degree fun g k => z.1 g (.inl k)).liftResidueRepresentative c z)) xl rightSample

end

section

variable {ι κ κ' : Type} {T : ℕ}

/-- Relates two functions through a bounded auxiliary circuit and a valuation comparison. -/
def HasValuationCircuitReduction [Val] (IsBiorthogonalPair : Frame) (i c : ℕ) (p : ValuationBoxBudget) [Fintype ι] (f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra)
    (g : (BinaryCube T → κ → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryCube T → ι ⊕ A → F) → ValuationLaurentAlgebra) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    HasProgrammedTranslationPresentation p.s p.α L ∧ (∀ x, radialNorm IsBiorthogonalPair.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ HasValuationSupportIn 0 (i + p.depth) (L x)) ∧ (∀ k, DependsOnSingleBit (r · k)) ∧
    ∀ h, HasValuationStepComparison IsBiorthogonalPair h i p.depth c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : BinaryCube T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma literal_comp_coordinatewise {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : DependsOnSingleBit φ) (hr : ∀ k, DependsOnSingleBit (r · k)) :
    DependsOnSingleBit fun x ↦ φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x ↦ by simp [hψ, hχ]⟩

private lemma norm_sum_aux_le_two_pow {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (BinaryCube T → A → F) → ValuationLaurentAlgebra}
    (hw : ∀ u, radialNorm D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, radialNorm D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) :=
  (sum_cube_norms_le_pow hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma two_pow_scaled_exponent_mono {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

/-- A weighted sum preserves a valuation rewrite after paying the norm budget of the weights. -/
private lemma HasValuationStepComparison.rewrite_weighted_sum_with_norm_bound {IsBiorthogonalPair : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → ValuationLaurentAlgebra} (H : HasValuationStepComparison IsBiorthogonalPair h i k (c + m) (fun z (_ _ : Unit) ↦ Φ z) fun z _ _ ↦ Φ' z) (M : Z' → A → ValuationLaurentAlgebra)
    (r : Z' → A → Z) (he : ∀ z y, HasValuationSupportIn 0 i (M z y)) (hn : ∀ z, ∑ y, radialNorm IsBiorthogonalPair.D (M z y) ≤ 2 ^ m) :
    HasValuationStepComparison IsBiorthogonalPair h i k c (fun z (_ _ : Unit) ↦ ∑ y, M z y * Φ (r z y)) fun z _ _ ↦ ∑ y, M z y * Φ' (r z y) :=
  ((H.densitySubgraph (fun z (_ _ : Unit) y ↦ M z y) (fun z _ _ y ↦ r z y) (fun z _ _ y ↦ he z y)
    (fun z _ _ ↦ hn z)).step_comparison_reindex_equiv (Equiv.punitProd Unit).symm).congr (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl

private lemma Box.monomial_pair_eq_sign_mul [Val] [Fintype ι] {IsBiorthogonalPair : Frame} {h i : ℕ} {p q : ValuationBoxBudget} {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}
    (H : Box IsBiorthogonalPair h i p f) (h0 : p.depth = q.depth) (e : p.Le q) : Box IsBiorthogonalPair h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, hFirstDerivedBound, hSecondDerivedBound, hOutputRelation⟩ := e
  refine ⟨S, inferInstance, B, hS.trans hOutputRelation, HasProgrammedValuationFamily.mono hB hFirstDerivedBound hSecondDerivedBound fun _ _ ↦ rfl,
    fun x ↦ ⟨(hn x).1.trans (two_pow_scaled_exponent_mono e2), h0 ▸ (hn x).2⟩, fun c hc ↦ ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {IsBiorthogonalPair : Frame} {i c c' s α a : ℕ} {p q : ValuationBoxBudget}
  {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} {g : (BinaryCube T → κ → F) → ValuationLaurentAlgebra} {k : (BinaryCube T → κ' → F) → ValuationLaurentAlgebra}
lemma HasValuationCircuitReduction.mono (H : HasValuationCircuitReduction IsBiorthogonalPair i c p f g) (hc : c' ≤ c) (h0 : p.depth = q.depth) (h : p.Le q) : HasValuationCircuitReduction IsBiorthogonalPair i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, hFirstDerivedBound, hSecondDerivedBound, hOutputRelation⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans hOutputRelation, HasProgrammedValuationFamily.mono hL hFirstDerivedBound hSecondDerivedBound fun _ _ ↦ rfl,
    fun x ↦ ⟨(hn x).1.trans (two_pow_scaled_exponent_mono e2), h0 ▸ (hn x).2⟩, hr, fun h ↦ ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma HasValuationCircuitReduction.ofSubspaceFamily (H : HasAuxiliaryCircuitReduction s α a f g) : HasValuationCircuitReduction IsBiorthogonalPair i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, HasProgrammedValuationFamily.lift_circuit_bound_from_base_valuation hL, fun x ↦ ⟨by simpa using (hs x).radial_norm_le_support_radius, (hs x).support_in⟩, hr,
    fun h ↦ (HasValuationStepComparison.reductionChain_refl _).congr (fun z _ _ ↦ e z) fun _ _ _ ↦ rfl⟩

lemma HasValuationCircuitReduction.trans (H : HasValuationCircuitReduction IsBiorthogonalPair i c p f g) (H' : HasValuationCircuitReduction IsBiorthogonalPair (i + p.depth) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    HasValuationCircuitReduction IsBiorthogonalPair i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y ↦ Sum.elim (fun j ↦ y (.inl j)) fun a ↦ y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y ↦ Sum.elim (r (f1 y)) fun a ↦ y (.inr (.inr a))
  have l1 : ∀ j, DependsOnSingleBit (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ ↦ rfl⟩
  have scaled_q_le_row_capacity : ∀ j, DependsOnSingleBit (f2 · j) := by
    rintro (j | a)
    exacts [literal_comp_coordinatewise (hr j) l1, ⟨_, id, fun _ ↦ rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x ↦ L (fun g ↦ f1 (x g)) * L' (fun g ↦ f2 (x g)), fun y ↦ r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 scaled_q_le_row_capacity), fun x ↦ ⟨?_, ?_⟩, fun j ↦ literal_comp_coordinatewise (hr' j) scaled_q_le_row_capacity, fun h ↦ ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := valuation_norm_mul_le_two_pow_add (hn fun g ↦ f1 (x g)).1 (hn' fun g ↦ f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.depth ≤ i + (p.depth + q.depth); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.depth + q.depth ≤ i + (p.depth + q.depth); omega))
  · have H2 := HasValuationStepComparison.rewrite_weighted_sum_with_norm_bound (hR' h) (fun (z : BinaryCube T → ι → F) (u : BinaryCube T → A → F) ↦ L fun g ↦ Sum.elim (z g) (u g))
      (fun (z : BinaryCube T → ι → F) (u : BinaryCube T → A → F) g ↦ r (Sum.elim (z g) (u g))) (fun z u ↦ (hn _).2) fun z ↦ norm_sum_aux_le_two_pow hA fun u ↦ (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ ↦ rfl) fun z _ _ ↦ ?_
    rw [sum_split_cube_auxiliary_assignments]
    simp only [mul_sum, mul_assoc]
    rfl

lemma HasValuationCircuitReduction.both (H : HasValuationCircuitReduction IsBiorthogonalPair i c p f g) (hk : ∀ x, IsSignValue (k x)) : HasValuationCircuitReduction IsBiorthogonalPair i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y ↦ Sum.elim (fun j ↦ y (.inl (.inr j))) fun a ↦ y (.inr a)
  have l1 : ∀ j, DependsOnSingleBit (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ ↦ rfl⟩
  have scaled_q_le_row_capacity : ∀ j, DependsOnSingleBit fun y : (κ' ⊕ ι) ⊕ A → F ↦ Sum.elim (fun j ↦ y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ ↦ rfl⟩, literal_comp_coordinatewise (hr j) l1]
  refine ⟨A, inferInstance, fun x ↦ L fun g ↦ f1 (x g),
    fun y ↦ Sum.elim (fun j ↦ y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x ↦ hn _, scaled_q_le_row_capacity, fun h ↦ ?_⟩
  refine (HasValuationStepComparison.rewrite_weighted_sum_with_norm_bound (m := 0) (hR h) (fun (z : BinaryCube T → κ' ⊕ ι → F) (_ : Unit) ↦ k fun g j ↦ z g (.inl j))
    (fun z _ g j ↦ z g (.inr j)) (fun _ _ ↦ (hk _).support_in) fun _ ↦ ?_).congr (fun z _ _ ↦ ?_) fun z _ _ ↦ ?_
  · simpa using (hk _).radial_norm_le_support_radius
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, mul_sum]
    exact sum_congr rfl fun u _ ↦ mul_left_comm _ _ _
end

/-- A shifted meet reduces to a global pairing check and reindexed evaluation by adjoining source payload coordinates. -/
lemma shifted_meet_auxiliary_reduction (𝓛 : StatusSlotEmbedding) (Φ : (BinaryCube 𝓛.T → 𝓛.rowsPerClass × 𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) :
    HasAuxiliaryCircuitReduction (card 𝓛.rowsPerClass * card 𝓛.SourceSlotIndex * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.rowsPerClass * card 𝓛.SourceSlotIndex * 2 ^ (𝓛.l + 1)) (𝓛.shiftedMeet Φ)
      (both (globalPairingIndicator (J := 𝓛.PairingSlotIndex) (StatusCodeIndex := 𝓛.StatusCodeIndex) (Kv := BinaryCube (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.elimChainWitness_empty
  let P : (𝓛.CompletedSubspaceFamily ⊕ (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F) → Prop :=
    fun z ↦ ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : HasValuationPresentation (card 𝓛.rowsPerClass * card 𝓛.SourceSlotIndex * 2 ^ (𝓛.l + 1)) fun z ↦ unitStep (P z) := by
    refine valuation_presentation_mono_size (presentation_forall_indicator fun s ↦ presentation_forall_indicator fun j ↦ presentation_ternary_predicate
      (f := fun z : 𝓛.CompletedSubspaceFamily ⊕ (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F ↦ z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.CompletedSubspaceFamily ⊕ (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F ↦ z (.inr (s, j)))
      (k := fun z : 𝓛.CompletedSubspaceFamily ⊕ (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F ↦ z (.inr (s, j))) ⟨_, id, fun _ ↦ rfl⟩ ⟨_, id, fun _ ↦ rfl⟩
      ⟨_, id, fun _ ↦ rfl⟩ fun a b _ ↦ a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.CompletedSubspaceFamily ⊕ (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F) →
      (𝓛.PairingSlotIndex × ((Bool ⊕ 𝓛.StatusCodeIndex) ⊕ BinaryCube (𝓛.l + 1))) ⊕ 𝓛.rowsPerClass × 𝓛.TableEntryCoordinate → F := fun y ↦
    Sum.elim (fun p ↦ p.2.elim (fun k ↦ y (.inl (.inl (.inr (p.1, k))))) (𝓛.extendSlotPayload (fun c ↦ y (.inl c)) (fun a ↦ y (.inr a)) p.1))
      fun p ↦ p.2.elim (fun k ↦ y (.inl (.inl (.inl (p.1, k))))) fun s ↦ y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, DependsOnSingleBit (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    on_goal 2 => rcases i with s | p | u
    all_goals exact ⟨_, id, fun _ ↦ rfl⟩
  refine ⟨(𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1), inferInstance, fun x ↦ ∏ g, unitStep (P (x g)), r, le_of_eq ?_, HasProgrammedValuationFamily.localExpansion hP,
    fun x ↦ IsSignValue.finiteProduct fun _ ↦ IsSignValue.unitStep _, hr, fun x ↦ ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [prod_prop_indicator]
  exact sum_congr rfl fun u _ ↦ rfl

/-- A shifted meet admits an intermediate function with bounded norm, controlled valuation support, and boxes on a prescribed interval. -/
def HasShiftedMeetBoxReduction [Val] (IsBiorthogonalPair : Frame) (𝓛 : StatusSlotEmbedding) (E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) (h i₁ k₁ c m i₂ r : ℕ) (p : ValuationBoxBudget) : Prop :=
  ∃ mid : (BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F) → ValuationLaurentAlgebra,
    HasValuationStepComparison IsBiorthogonalPair h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.shiftedMeet (batchRowProduct E) z) (fun z _ _ => mid z) ∧
    (∀ x, radialNorm IsBiorthogonalPair.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ HasValuationSupportIn 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.depth ≤ r → Box IsBiorthogonalPair h i p mid

/-- A valuation circuit reduction and downstream box bounds give an intermediate shifted meet with controlled norm and box budget. -/
theorem shifted_meet_box_of_reduction [Val] {IsBiorthogonalPair : Frame} {𝓛 : StatusSlotEmbedding} {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} [Fintype κ] {g : (BinaryCube 𝓛.T → κ → F) → ValuationLaurentAlgebra}
    {h i₁ c i₂ r : ℕ} {p q : ValuationBoxBudget} (H : HasValuationCircuitReduction IsBiorthogonalPair i₁ c p (𝓛.shiftedMeet (batchRowProduct E)) g) (hg : ∀ x, IsSignValue (g x))
    (hi : i₁ + p.depth ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.depth ≤ r → Box IsBiorthogonalPair h i q g) :
    HasShiftedMeetBoxReduction IsBiorthogonalPair 𝓛 E h i₁ p.depth c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F) → ValuationLaurentAlgebra :=
    fun z ↦ ∑ u : BinaryCube 𝓛.T → A → F, L (fun g ↦ Sum.elim (z g) (u g)) * g fun h ↦ r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x ↦ ⟨?_, HasValuationSupportIn.joinVal fun u _ ↦ (hn _).2.mul (hg _).support_in⟩, fun i hSecondIndexCondition hir ↦ ?_⟩
  · calc _ ≤ _ := valuation_radial_norm_sum_le _ _
      _ ≤ _ := sum_le_sum fun u _ ↦ valuation_radial_norm_mul_le.trans (mul_le_of_le_one_right (radial_norm_nonneg _ _) (hg _).radial_norm_le_support_radius)
      _ ≤ _ := norm_sum_aux_le_two_pow hA fun u ↦ (hn _).1
  let f1 : ((𝓛.CompletedSubspaceFamily ⊕ Bool × Empty) ⊕ A → F) → 𝓛.CompletedSubspaceFamily ⊕ A → F :=
    fun y ↦ Sum.elim (fun j ↦ y (.inl (.inl j))) fun a ↦ y (.inr a)
  have l1 : ∀ j, DependsOnSingleBit (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ ↦ rfl⟩
  have := Box.of_flat_and_left_projection (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x ↦ L fun g ↦ f1 (x g)) (fun y ↦ r' (f1 y))
    (fun j ↦ literal_comp_coordinatewise (hr j) l1) (hL.comp f1 l1)
    (fun x ↦ ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ ↦ (HasValuationStepComparison.reductionChain_refl _).congr (fun z a b ↦ by
      rw [Subsingleton.elim a b, prop_indicator_eq_one_of rfl, mul_one]; rfl) fun _ _ _ ↦ rfl) (B i hSecondIndexCondition (le_trans (by show i + q.depth ≤ i + (q.depth + 0); omega) hir))
  refine Box.monomial_pair_eq_sign_mul this (by show 0 + q.depth = q.depth + 0; omega) ?_
  show 0 + q.depth ≤ q.depth + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma batch_product_reduction_of_reindex {Q TableEntryCoordinate : Type} [Fintype Q] {t : ℕ} (E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra) :
    HasAuxiliaryCircuitReduction 0 0 0 (batchRowProduct (T := T) (J := Q × BinaryCube t) E)
      (batchRowProduct (J := Q) fun x : BinaryCube t × TableEntryCoordinate → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × BinaryCube t × TableEntryCoordinate, DependsOnSingleBit fun y : (Q × BinaryCube t) × TableEntryCoordinate → F ↦ y ((j.1, j.2.1), j.2.2) :=
    fun j ↦ ⟨_, id, fun _ ↦ rfl⟩
  convert HasAuxiliaryCircuitReduction.comp (T := T) (g := batchRowProduct (J := Q) fun x : BinaryCube t × TableEntryCoordinate → F ↦ ∏ g, E fun k ↦ x (g, k))
    (fun y j ↦ y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [batchRowProduct, Fintype.prod_prod_type]

end

end
end Shukta.ValuationConstructions
end
end
