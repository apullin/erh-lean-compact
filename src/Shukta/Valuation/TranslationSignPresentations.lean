module

public import Shukta.ShuktaDegree.MatrixDefectPresentations
public import Shukta.TensorRestriction.BinaryTensorSpectra

/-! Bounds restricted kernel ranks and truncation errors using finite exponent quotients and constructs translation-invariant sign presentations by tagged consistency, counting, compaction, and lookup. -/

section
section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset Classical
open Fintype (card)
noncomputable section
namespace DyadicEvaluationBounds

def reducedSubspaceHom (i k : ℕ) : ValuationExponentVector →+ (Fin i → ZMod k) where
  toFun e j := (e j : ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def box (i d : ℕ) : Set ValuationExponentVector := {e | (∀ j ∈ e.support, j < i) ∧ presentationRank e ≤ d}

lemma abs_exponent_le_presentation_rank (e : ValuationExponentVector) (j : ℕ) : (e j).natAbs ≤ presentationRank e := by
  by_cases h : j ∈ e.support
  · exact single_le_sum (f := fun k ↦ (e k).natAbs) (fun _ _ ↦ Nat.zero_le _) h
  simp_all

/-- Restricted evaluation on a bounded exponent box factors through the finite quotient of the exponent coordinates. -/
lemma exists_eval_factor_mod_exponent_box (i d : ℕ) (P : ValuationExponentVector → Prop) :
    ∃ φ : AddMonoidAlgebra ℤ (Fin i → ZMod (2 * d + 1)) →+ ℚ, ∀ w : ValuationLaurentAlgebra, (∀ e ∈ w.coeff.support, e ∈ box i d) →
      evalRestrictedValuation P w = φ (AddMonoidAlgebra.mapDomainRingHom ℤ (reducedSubspaceHom i (2 * d + 1)) w) := by
  have inj : Set.InjOn (reducedSubspaceHom i (2 * d + 1)) (box i d) := by
    intro e he e' he' h
    ext j
    by_cases hj : j < i
    · have := congrFun h ⟨j, hj⟩
      simp [reducedSubspaceHom, ZeroHom.coe_mk, ZMod.intCast_eq_intCast_iff_dvd_sub] at this
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by
        have := (abs_exponent_le_presentation_rank e j).trans he.2
        have := (abs_exponent_le_presentation_rank e' j).trans he'.2
        omega)
      omega
    · rw [Finsupp.notMem_support_iff.1 fun h ↦ hj (he.1 j h), Finsupp.notMem_support_iff.1 fun h ↦ hj (he'.1 j h)]
  set s := Function.invFunOn (reducedSubspaceHom i (2 * d + 1)) (box i d)
  refine ⟨.mk' (fun v ↦ evalRestrictedValuation P (AddMonoidAlgebra.mapDomain s v)) fun v v' ↦ by
    rw [AddMonoidAlgebra.mapDomain_add, eval_restricted_valuation_add], fun w hw ↦ ?_⟩
  simp [AddMonoidAlgebra.mapDomain]
  rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (f := s ∘ reducedSubspaceHom i (2 * d + 1)) (g := id)
    (fun e he ↦ inj.leftInvOn_invFunOn (hw e he)), Finsupp.mapDomain_id]

lemma add_hom_mul_eq_coeff_sum {G : Type} [Fintype G] [AddMonoid G] (φ : AddMonoidAlgebra ℤ G →+ ℚ)
    (a b : AddMonoidAlgebra ℤ G) : φ (a * b) = ∑ g, a.coeff g * φ (.single g 1 * b) := by
  conv_lhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ AddMonoidAlgebra.single_zero _), sum_mul, map_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [show (AddMonoidAlgebra.single g (a.coeff g) : AddMonoidAlgebra ℤ G) = a.coeff g • .single g 1 by
    simp, smul_mul_assoc, map_zsmul, zsmul_eq_mul]

variable {X : Type} [Fintype X]

lemma abs_det_le_factorial_mul_row_bounds (A : Matrix X X ℚ) (r : X → ℚ) (h : ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (card X).factorial * ∏ x, r x := by
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ ∏ x, r x) fun σ _ ↦ ?_).trans_eq (by simp [Fintype.card_perm]))
  rw [abs_mul, show |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
    one_mul, abs_prod, ← Equiv.prod_comp σ r]
  gcongr
  simp_all

/-- The determinant after a bounded perturbation is controlled by the rank of the original matrix and the two entry bounds. -/
lemma abs_det_add_le_of_entry_bounds (A B : Matrix X X ℚ) {a ε : ℚ} (hε : 0 < ε) (ha : ε ≤ a) (hA : ∀ x y, |A x y| ≤ a)
    (hE : ∀ x y, |B x y - A x y| ≤ ε) :
    |B.det| ≤ 2 ^ card X * ((card X).factorial * (ε ^ card X * (a / ε) ^ A.rank)) := by
  have h1 := (one_le_div hε).2 ha
  rw [show B = A + (B - A) by simp, show (A + (B - A)).det = ∑ S : Finset X, Matrix.det (S.piecewise A (B - A)) from
    (Matrix.detRowAlternating (R := ℚ)).toMultilinearMap.map_add_univ _ _]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ (card X).factorial * (ε ^ card X * (a / ε) ^ A.rank))
    fun S _ ↦ ?_).trans_eq (by simp))
  by_cases hd : Matrix.det (S.piecewise A (B - A)) = 0
  · rw [hd, abs_zero]
    positivity
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero hd).comp ((↑) : S → X) Subtype.val_injective
  rw [show ((fun i ↦ S.piecewise A (B - A) i) ∘ ((↑) : S → X)) = fun x : S ↦ A.row x by
    funext x
    ext
    simp [piecewise]] at hli
  refine (abs_det_le_factorial_mul_row_bounds _ (fun x ↦ ε * if x ∈ S then a / ε else 1) fun x y ↦ ?_).trans ?_
  · by_cases hx : x ∈ S <;> simp [piecewise, hx, mul_div_cancel₀ _ hε.ne', hA, hE]
  rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const]
  gcongr
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

lemma one_le_abs_det_one_sub_two_smul (Z : Matrix X X ℤ) : 1 ≤ |(1 - 2 • Z).det| := by
  refine Int.one_le_abs fun h ↦ ?_
  have := congrArg (Int.castRingHom (ZMod 2)) h
  rw [RingHom.map_det, map_zero, show (Int.castRingHom (ZMod 2)).mapMatrix (1 - 2 • Z) = 1 by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, eq_intCast, Matrix.one_apply]
    aesop, Matrix.det_one] at this
  simp_all

end DyadicEvaluationBounds
open FiniteContractionCombinatorics DyadicEvaluationBounds
variable {D i : ℕ} {H : ℕ → ℕ}

/-- Bounds the number of occurrences of each nonneutral split state separately. -/
def HasBoundedSplitStateCounts {U : Type} [Fintype U] (σ : ℕ) (st : U → ValuationSplitState) : Prop := ∀ b, #{u | st u = some b} ≤ σ

/-- Replacing indicators by truncated splits at the next valuation coordinate preserves the prefix evaluation up to the stated error modulo integers. -/
theorem prefix_eval_close_of_split_truncation {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : ValuationSplitBounds} (L : Y → ValuationLaurentAlgebra)
    (I : Y → U → Prop)
    (g : Y → U → ValuationSplitState → ValuationLaurentAlgebra) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, HasValuationSupportIn 0 i (L y))
    (hn : ∑ y, radialNorm D (L y) ≤ 2 ^ c) (hg : ∀ y u, IsValuationIndicatorSplit D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.IsAdmissiblePartitionPair h u σ) :
    IsCloseModuloIntegers (2 / 2 ^ s) (pairCompatibility H i (∑ y, L y * ∏ u, unitStep (I y u)))
      (pairCompatibility H (i + 1) (∑ y, L y * ∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g y u (st u))) := by
  have hTruncatedSplitSupport : ∀ y, HasValuationSupportIn i (i + 1) (∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g y u (st u)) := fun y ↦
    .joinVal fun st _ ↦ (IsSignValue.unitStep _).support_in.mul (.finiteProduct fun u _ ↦ (hg y u).support_in _)
  have hEvaluationFinsetSum : ∀ f : (U → ValuationSplitState) → ValuationLaurentAlgebra, ev (∑ j, f j) = ∑ j, ev (f j) :=
    fun _ ↦ eval_restricted_valuation_sum _ _
  have ex : ∀ b : Y → ValuationLaurentAlgebra, (∀ y, HasValuationSupportIn i (i + 1) (b y)) →
      pairCompatibility H i (∑ y, L y * b y) = ∑ y, pairCompatibility H i (L y) * ev (b y) := fun b hb ↦ by
    simp [pairCompatibility, eval_restricted_valuation_sum]
    exact sum_congr rfl fun y _ ↦ eval_restricted_mul_at_coordinate (bounded_prefix_sums_add_late_coord le_rfl) (hb y)
  have ht := trunc (H := H) (s := s) (c := c + u * (p.m + 2)) (.joinVal fun y _ ↦ ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((hTruncatedSplitSupport y).mono (Nat.zero_le _) le_rfl)) (by
      refine (valuation_radial_norm_sum_le _ _).trans ((sum_le_sum fun y _ ↦ valuation_radial_norm_mul_le.trans
        (mul_le_mul_of_nonneg_left ?_ (radial_norm_nonneg _ _))).trans (by rw [← sum_mul, pow_add]
                                                                           gcongr))
      calc _ ≤ ∑ st : U → ValuationSplitState, ∏ v, radialNorm D (g y v (st v)) := (valuation_radial_norm_sum_le _ _).trans (sum_le_sum
            fun st _ ↦ valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_left (radial_norm_nonneg _ _)
              (valuation_norm_prop_indicator_le_one _)).trans (valuation_radial_norm_prod_le _ _)))
        _ = ∏ v, ∑ t, radialNorm D (g y v t) := sum_prod_dependent_assignments fun v t ↦ radialNorm D (g y v t)
        _ ≤ ∏ _v : U, (2 : ℝ) ^ (p.m + 2) := prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦
            radial_norm_nonneg _ _) fun v _ ↦ by
            rw [sum_valuation_split_states, pow_add]
            linarith [(hg y v).norm none, (hg y v).norm (some true), (hg y v).norm (some false), pow_pos (two_pos (α := ℝ)) p.m]
        _ ≤ _ := by
          rw [prod_const, card_univ, ← pow_mul, mul_comm]
          bound) (by omega)
  rw [ex _ fun y ↦ .finiteProduct fun u _ ↦ (IsSignValue.unitStep _).support_in]
  rw [ex _ hTruncatedSplitSupport] at ht
  simp [hEvaluationFinsetSum, eval_valuation_mul, eval_valuation_prop_indicator, eval_valuation_finset_prod] at ht ⊢
  refine ((?_ : IsCloseModuloIntegers (1 / 2 ^ s) _ _).trans ht).mono (le_of_eq (by ring))
  have hf2 := (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2
  set E := fun y ↦ ∑ st : U → ValuationSplitState, unitStep (σ < #{u | st u = some false}) * ∏ u, ev (g y u (st u))
  set Z := fun y ↦ ∑ st : U → ValuationSplitState,
    unitStep (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, ev (g y u (st u))
  have hsplit : ∀ y, ∏ u, (unitStep (I y u) : ℚ) =
      ∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, ev (g y u (st u)) + E y + Z y := fun y ↦ by
    have e : ∀ u, (unitStep (I y u) : ℚ) = ∑ t, ev (g y u t) := fun u ↦ (hg y u).sum.symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ ↦ (one_mul _).symm.trans
      (congrArg (· * _) (indicator_split_count_cases (σ := σ) fun b ↦ #{u | st u = some b}))
  have hE : |∑ y, pairCompatibility H i (L y) * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ ↦ (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_sum_excess_false_states_le (fun u t ↦ ev (g y u t)) (fun u ↦ by
        rw [(hg y u).sum]
        grind) fun u ↦ (hg y u).small)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc _ ≤ (2 : ℚ) ^ c * 2 ^ (2 * card U) * 2 ^ s := by
          gcongr
          exact_mod_cast (sum_le_sum fun y _ ↦ abs_prefix_eval_le_valuation_norm hi (hL y)).trans hn
      _ ≤ _ := by rw [← pow_add, ← pow_add]
                  exact pow_le_pow_right₀ one_le_two (by have := hp.1
                                                         omega)
  obtain ⟨z, hz⟩ : IsDyadicMultiple 0 (∑ y, pairCompatibility H i (L y) * Z y) := by
    refine dyadic_multiple_finset_sum fun y _ ↦ dyadic_multiple_of_exponent_le (dyadic_multiple_mul (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (dyadic_multiple_of_exponent_le (k' := -(h : ℤ)) (prefix_eval_dyadic_of_support hi (hL y)) (by omega))
      (dyadic_multiple_finset_sum fun st _ ↦ ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [prop_indicator_eq_one_of hs, one_mul]
        exact dyadic_multiple_prod_of_true_count (fun u t ↦ ev (g y u t)) (fun u ↦ by rw [(hg y u).sum]
                                                                                      exact dyadic_multiple_indicator_at_zero _)
          (fun u ↦ (hg y u).pole) (fun u ↦ (hg y u).div) st hs.2
      · rw [prop_indicator_eq_zero_of_not hs, zero_mul]
        exact dyadic_multiple_zero
    omega
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp [hsplit, mul_add, sum_add_distrib]
  ring

/-- Extends a construction by a neutral step while preserving the existing evaluated data. -/
lemma IsValuationIndicatorSplit.pad_with_identity (p : ValuationSplitBounds) : IsValuationIndicatorSplit D i p True fun s => unitStep (s = none) := by
  refine ⟨fun _ ↦ (IsSignValue.unitStep _).support_in, ?_, ?_, ?_, ?_, fun _ ↦ (valuation_norm_prop_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩ <;>
    simp only [sum_valuation_split_states, eval_valuation_prop_indicator] <;> simp [dyadic_multiple_zero]

lemma IsValuationIndicatorSplit.mono {p p' : ValuationSplitBounds} {I : Prop} {g : ValuationSplitState → ValuationLaurentAlgebra} (h : IsValuationIndicatorSplit D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : IsValuationIndicatorSplit D i p' I g :=
  ⟨h.support_in, h.sum, h.small.trans (by bound), dyadic_multiple_of_exponent_le h.pole (by omega),
    dyadic_multiple_of_exponent_le h.div (by omega),
    fun s ↦ (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩


/-- A separated valuation kernel with bounded support and presentation rank satisfies the associated finite quotient rank bound after restricted evaluation. -/
theorem rank_le_of_bounded_valuation_support {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : ValuationExponentVector → Prop)
    (T : X → Y → ValuationLaurentAlgebra)
    (hT : HasSeparationRankBound n T) (he : ∀ x y, HasValuationSupportIn 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, presentationRank e ≤ d) :
    ((Matrix.of fun x y ↦ evalRestrictedValuation P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  obtain ⟨φ, hφ⟩ := exists_eval_factor_mod_exponent_box i d P
  rw [show (Matrix.of fun x y ↦ evalRestrictedValuation P (T x y)) =
      (Matrix.of fun x (q : (Fin i → ZMod (2 * d + 1)) × M) ↦
        (((AddMonoidAlgebra.mapDomainRingHom ℤ (reducedSubspaceHom i (2 * d + 1)) (A q.2 x)).coeff q.1 : ℤ) : ℚ)) *
      Matrix.of fun (q : (Fin i → ZMod (2 * d + 1)) × M) y ↦ φ (.single q.1 1 * AddMonoidAlgebra.mapDomainRingHom ℤ (reducedSubspaceHom i (2 * d + 1)) (B q.2 y)) by
    ext x y
    rw [Matrix.of_apply, hφ _ fun e h ↦ ⟨fun j hj ↦ (he x y e h j hj).2, hd x y e h⟩, hAB, map_sum, map_sum]
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun m _ ↦ by rw [map_mul, add_hom_mul_eq_coeff_sum]]
  refine (Nat.cast_le.2 ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))).trans ?_
  simp
  gcongr

/-- Entry bounded matrices approximating half the identity modulo integers obey the logarithmic rank lower bound. -/
theorem rank_lower_bound_mod_half_diagonal {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, IsCloseModuloIntegers (1 / (16 * card X)) (unitStep (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := by
  rcases Nat.eq_zero_or_pos (card X) with hN | hN
  · simp_all
  choose z hz using hc
  have hN' : (1 : ℚ) ≤ card X := by simpa
  have up := abs_det_add_le_of_entry_bounds (ε := 1 / (16 * card X)) A ((1 / 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (1 - 2 • .of z))
    (by positivity) (((div_le_one (by positivity)).2 (by linarith)).trans (one_le_pow₀ one_le_two)) hA fun x y ↦ by
      convert hz x y using 2
      simp [Matrix.one_apply, unitStep]
      linarith
  rw [Matrix.det_smul, ← RingHom.map_det, eq_intCast, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2),
    div_div_eq_mul_div, div_one] at up
  have := (pow_le_pow_iff_right₀ one_lt_two).1 (by
    calc (2 : ℚ) ^ (2 * card X) = 8 ^ card X * (1 / 2) ^ card X := by rw [pow_mul, ← mul_pow]
                                                                      norm_num
      _ ≤ 8 ^ card X * (2 ^ card X * (card X ^ card X * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank))) := by
        gcongr
        exact (le_mul_of_one_le_right (by positivity) (by exact_mod_cast one_le_abs_det_one_sub_two_smul (.of z))).trans
          (up.trans (by gcongr
                        exact_mod_cast Nat.factorial_le_pow _))
      _ = 8 ^ card X * ((2 * card X * (1 / (16 * card X))) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank) := by
        simp [mul_pow, mul_assoc]
      _ ≤ (2 ^ (h + Nat.log 2 (card X) + 5)) ^ A.rank := by
        rw [show (2 : ℚ) * card X * (1 / (16 * card X)) = 1 / 8 by grind, ← mul_assoc, ← mul_pow,
          show (8 : ℚ) * (1 / 8) = 1 by norm_num, one_pow, one_mul]
        gcongr
        calc (2 : ℚ) ^ h * (16 * card X) ≤ 2 ^ h * (16 * 2 ^ (Nat.log 2 (card X) + 1)) := by
              gcongr
              exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le
          _ = _ := by ring
      _ = _ := by rw [← pow_mul])
  nlinarith

namespace HasSeparationRankBound
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → ValuationLaurentAlgebra}
lemma mono (h : HasSeparationRankBound n T) (e : n ≤ n') : HasSeparationRankBound n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : HasSeparationRankBound n T) (e : ∀ x y, T' x y = T x y) : HasSeparationRankBound n T' :=
  by simp_all [HasSeparationRankBound]
lemma comp (h : HasSeparationRankBound n T) (f : X' → X) (g : Y' → Y) : HasSeparationRankBound n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x ↦ A m (f x), fun m y ↦ B m (g y), h1, fun _ _ ↦ h2 _ _⟩
lemma swap (h : HasSeparationRankBound n T) : HasSeparationRankBound n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y ↦ (h2 y x).trans (sum_congr rfl fun _ _ ↦ mul_comm _ _)⟩
lemma right (f : Y → ValuationLaurentAlgebra) : HasSeparationRankBound 1 fun (_ : X) y ↦ f y :=
  ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ y ↦ f y, by simp, fun _ _ ↦ by simp⟩
lemma triv [Fintype X] (T : X → Y → ValuationLaurentAlgebra) : HasSeparationRankBound (card X) T :=
  ⟨X, inferInstance, fun m x ↦ unitStep (m = x), fun m y ↦ T m y, le_rfl,
    fun x y ↦ (sum_indicator_eq_right_apply x fun m ↦ T m y).symm⟩
lemma mul (h : HasSeparationRankBound n T) (h' : HasSeparationRankBound n' T') : HasSeparationRankBound (n * n') fun x y ↦ T x y * T' x y :=
  let ⟨M, _, A, B, h1, h2⟩ := h
  let ⟨M', _, A', B', h1', h2'⟩ := h'
  ⟨M × M', inferInstance, fun m x ↦ A m.1 x * A' m.2 x, fun m y ↦ B m.1 y * B' m.2 y,
    by simpa using mul_le_mul h1 h1' (by positivity) ((Nat.cast_nonneg _).trans h1),
    fun x y ↦ by simp [h2, h2', sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm]⟩
lemma shiftedFiltrationWindow [Fintype J] {T : J → X → Y → ValuationLaurentAlgebra} (h : ∀ j, HasSeparationRankBound n (T j)) :
    HasSeparationRankBound (card J * n) fun x y ↦ ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  exact ⟨Σ j, M j, inferInstance, fun q x ↦ A q.1 q.2 x, fun q y ↦ B q.1 q.2 y,
    by simpa using sum_le_sum fun j (_ : j ∈ univ) ↦ h1 j, fun x y ↦ by simp [Fintype.sum_sigma, h2]⟩
lemma joinVal [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) :
    HasSeparationRankBound n fun x y ↦ ∑ a, ∑ b, T (x, a) (y, b) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x ↦ ∑ a, A m (x, a), fun m y ↦ ∑ b, B m (y, b), h1, fun x y ↦ by
    simp [h2, sum_mul_sum]
    exact (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm⟩
lemma entropyProfile_nonneg {T : X → Y → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) : 0 ≤ n := by
  obtain ⟨_, _, _, _, hc, -⟩ := h
  linarith

lemma separation_bound_sum_right [Fintype Y'] {T : X → Y × Y' → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) : HasSeparationRankBound n fun x y ↦ ∑ b, T x (y, b) := by
  simpa using (h.comp (Prod.fst : X × Unit → X) id).joinVal

lemma mul_right_preserves_separation_bound {T : X → Y → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) (f : Y → ValuationLaurentAlgebra) : HasSeparationRankBound n fun x y ↦ T x y * f y := by
  simpa using h.mul (.right f)

lemma index [Fintype J] (A : J → X → ValuationLaurentAlgebra) (B : Y → ValuationLaurentAlgebra) (j : Y → J) : HasSeparationRankBound (card J) fun x y ↦ A (j y) x * B y := by
  simpa using ((triv A).swap.comp id j).mul (.right B)
end HasSeparationRankBound

open W (F)
/-- Bounds the separation rank across a Boolean partition of the input coordinates by a power of two. -/
def HasSplitLogRankBound {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → ValuationLaurentAlgebra) : Prop :=
  HasSeparationRankBound (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace HasSplitLogRankBound
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → ValuationLaurentAlgebra}
lemma mono (h : HasSplitLogRankBound sd b T) (e : b ≤ b') : HasSplitLogRankBound sd b' T :=
  HasSeparationRankBound.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : HasSplitLogRankBound sd b T) (e : ∀ x, T' x = T x) : HasSplitLogRankBound sd b T' :=
  by grind [HasSplitLogRankBound]
lemma inducedConstruction : HasSplitLogRankBound sd b fun _ => 0 :=
  ⟨Empty, inferInstance, nofun, nofun, by simp
                                          positivity, by simp⟩
lemma subtractProfiles {reindexedSide : Λ' → Bool} (h : HasSplitLogRankBound sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, reindexedSide j = sd i → x j = y j) → g x i = g y i) :
    HasSplitLogRankBound reindexedSide b fun x => T (g x) :=
  (HasSeparationRankBound.comp h g g).congr fun x y ↦ congrArg T <| funext fun i ↦ by
    aesop
lemma reindexSubspace {reindexedSide : Λ' → Bool} (h : HasSplitLogRankBound sd b T) (r : Λ → Λ') (e : ∀ i, reindexedSide (r i) = sd i) :
    HasSplitLogRankBound reindexedSide b fun x => T fun i => x (r i) :=
  h.subtractProfiles (fun x i ↦ x (r i)) fun i _ _ hxy ↦ hxy _ (e i)
lemma localExpansion (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : HasSplitLogRankBound sd 0 T := by
  unfold HasSplitLogRankBound
  rw [Real.rpow_zero]
  cases p
  · exact (HasSeparationRankBound.right T).swap.congr fun x y ↦ h _ _ fun j hj ↦ by simp_all
  · exact (HasSeparationRankBound.right T).congr fun x y ↦ h _ _ fun j hj ↦ by simp_all
lemma mul (h : HasSplitLogRankBound sd b T) (h' : HasSplitLogRankBound sd b' T') : HasSplitLogRankBound sd (b + b') fun x => T x * T' x := by
  unfold HasSplitLogRankBound
  rw [Real.rpow_add two_pos]
  exact HasSeparationRankBound.mul h h'
lemma finiteProduct [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → ValuationLaurentAlgebra} (h : ∀ j, HasSplitLogRankBound sd (b j) (T j)) :
    HasSplitLogRankBound sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih ↦ ?_
  · simpa using localExpansion (sd := sd) (T := fun _ ↦ 1) true fun _ _ _ ↦ rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma joinVal [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → ValuationLaurentAlgebra} (p : Λ' → Bool) (h : HasSplitLogRankBound (Sum.elim sd p) b T) :
    HasSplitLogRankBound sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ ↦ F
  refine (HasSeparationRankBound.comp h
    (fun q ↦ Sum.elim q.1 fun k ↦ e.symm (0, q.2) k)
    (fun q ↦ Sum.elim q.1 fun k ↦ e.symm (q.2, 0) k)).joinVal.congr
    fun x y ↦ ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ congrArg T (funext fun j ↦ ?_)
  aesop
lemma diagonalLift (i j : Λ) : HasSplitLogRankBound sd (if sd i = sd j then 0 else 1) fun x => unitStep (x i = x j) := by
  split_ifs with hs
  · exact localExpansion (sd i) fun x y hxy ↦ by simp_all
  have w : HasSeparationRankBound (2 ^ (1 : ℝ)) fun a b : F ↦ (unitStep (a = b) : ValuationLaurentAlgebra) := (HasSeparationRankBound.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y ↦ by simp_all
  · exact (w.comp (· i) (· j)).swap.congr fun x y ↦ by simp_all
lemma shiftedFiltrationWindow [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → ValuationLaurentAlgebra}
    (h : ∀ j, HasSplitLogRankBound sd b (T j)) : HasSplitLogRankBound sd (b + n) fun x => ∑ j, T j x := by
  refine (HasSeparationRankBound.shiftedFiltrationWindow h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end HasSplitLogRankBound
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
/-- Sums the valuation algebra weights of all elements mapping to the specified target. -/
def pushforwardValuationWeights (w : Y → ValuationLaurentAlgebra) (r : Y → X) (x : X) : ValuationLaurentAlgebra := ∑ y, unitStep (x = r y) * w y

lemma valuation_support_pushforward {w : Y → ValuationLaurentAlgebra} (h : ∀ y, HasValuationSupportIn lo hi (w y)) (r : Y → X) (x : X) : HasValuationSupportIn lo hi (pushforwardValuationWeights w r x) :=
  HasValuationSupportIn.joinVal fun y _ ↦ (IsSignValue.unitStep _).support_in.mul (h y)

variable [Fintype X]
lemma sum_pushforward_mul_eq (w : Y → ValuationLaurentAlgebra) (r : Y → X) (G : X → ValuationLaurentAlgebra) : ∑ x, pushforwardValuationWeights w r x * G x = ∑ y, w y * G (r y) := by
  simp [pushforwardValuationWeights, sum_mul, mul_assoc]
  rw [sum_comm]
  simp

lemma sum_norm_pushforward_le (w : Y → ValuationLaurentAlgebra) (r : Y → X) : ∑ x, radialNorm D (pushforwardValuationWeights w r x) ≤ ∑ y, radialNorm D (w y) := by
  refine (sum_le_sum fun x _ ↦ valuation_radial_norm_sum_le _ _).trans_eq ?_
  rw [sum_comm]
  simp [prop_indicator_apply, apply_ite (radialNorm D)]
end

lemma sum_sum_norm_mul_le_of_bounds {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → ValuationLaurentAlgebra} {M : A → B → ValuationLaurentAlgebra}
    (hL : ∑ a, radialNorm D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, radialNorm D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, radialNorm D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc _ ≤ ∑ a, radialNorm D (L a) * 2 ^ m := sum_le_sum fun a _ ↦ (sum_le_sum fun b _ ↦ valuation_radial_norm_mul_le).trans
        (by rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hM a) (radial_norm_nonneg ..))
    _ ≤ _ := by rw [← sum_mul, pow_add]
                gcongr

lemma sum_norm_le_pow_of_card_le {A : Type} [Fintype A] {g m : ℕ} {f : A → ValuationLaurentAlgebra} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, radialNorm D (f a) ≤ 2 ^ m) : ∑ a, radialNorm D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_sum fun a _ ↦ hf a).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, pow_add]
  gcongr
  exact_mod_cast hA

lemma valuation_norm_mul_le_two_pow_add {a b : ValuationLaurentAlgebra} {c m : ℕ} (ha : radialNorm D a ≤ 2 ^ c) (hb : radialNorm D b ≤ 2 ^ m) :
    radialNorm D (a * b) ≤ 2 ^ (c + m) :=
  valuation_radial_norm_mul_le.trans (by rw [pow_add]
                                         exact mul_le_mul ha hb (radial_norm_nonneg _ _) (by positivity))

/-- Uniform bounds on local norm sums give an exponential bound on the sum of products over all paired assignments. -/
lemma sum_prod_norm_le_pow_card_bound {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → ValuationLaurentAlgebra}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, radialNorm D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, radialNorm D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, radialNorm D (M q a b) := by rw [Fintype.sum_prod_type]
                                                       simp [Fintype.prod_sum]
    _ ≤ ∏ _q : Q, (2 : ℝ) ^ m := prod_le_prod₀ (fun q _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ radial_norm_nonneg ..) fun q _ ↦ hM q
    _ ≤ _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
                bound

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_three_indices_rotate (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

lemma sum_reindex_nested_state_pairs (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x ↦ ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2)),
    fun y ↦ ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
end


lemma rational_matrix_rank_add_le {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.middle_regime_residual {IsBiorthogonalPair : Frame} {i i' j h : ℕ} (hF : IsBiorthogonalPair.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ IsBiorthogonalPair.H (j - 1) ≤ h ∧ h ≤ IsBiorthogonalPair.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.subtractProfiles e e'.le le_rfl
  simp_all

lemma prefix_eval_eq_across_flat_frame {IsBiorthogonalPair : Frame} {i k h : ℕ} {w : ValuationLaurentAlgebra} (hF : IsBiorthogonalPair.Flat i (i + k) h) (he : HasValuationSupportIn 0 i w) :
    pairCompatibility IsBiorthogonalPair.H (i + k) w = pairCompatibility IsBiorthogonalPair.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.middle_regime_residual (j := i + k) (by omega) (by omega)
    rw [← add_assoc, prefix_eval_succ_eq_of_height_mono h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.subtractProfiles le_rfl (by omega) (by omega))]

variable {S : Type} [Fintype S]

/-- Applies a sequence of valuation algebra transition matrices to a terminal vector. -/
def applyTransferChain : {B : ℕ} → (Fin B → S → S → ValuationLaurentAlgebra) → (S → ValuationLaurentAlgebra) → S → ValuationLaurentAlgebra
  | 0, _, v => v
  | _ + 1, transitionKernel, v => fun s ↦ ∑ s', transitionKernel 0 s s' * applyTransferChain (fun c ↦ transitionKernel c.succ) v s'

lemma pair_transfer_chain_succ {B : ℕ} (u : S → ValuationLaurentAlgebra) (transitionKernel : Fin (B + 1) → S → S → ValuationLaurentAlgebra) (v : S → ValuationLaurentAlgebra) :
    ∑ s, u s * applyTransferChain transitionKernel v s = ∑ s', (∑ s, u s * transitionKernel 0 s s') * applyTransferChain (fun c ↦ transitionKernel c.succ) v s' := by
  simp [applyTransferChain, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma sum_fin_succ_split_head {n : ℕ} (G : (Fin (n + 1) → S) → ValuationLaurentAlgebra) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ S) _ _ fun _ ↦ rfl).symm

/-- Contracting over all state paths equals pairing the initial weights with the transferred terminal vector. -/
lemma path_product_sum_eq_transfer {B : ℕ} (u : S → ValuationLaurentAlgebra) (transitionKernel : Fin B → S → S → ValuationLaurentAlgebra) (v : S → ValuationLaurentAlgebra) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, transitionKernel c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * applyTransferChain transitionKernel v s := by
  induction B generalizing u with
  | zero => rw [sum_fin_succ_split_head]
            aesop
  | succ B ih =>
    rw [pair_transfer_chain_succ, ← ih, sum_fin_succ_split_head, sum_comm]
    refine sum_congr rfl fun sg _ ↦ ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

lemma valuation_support_transfer_chain {B : ℕ} {transitionKernel : Fin B → S → S → ValuationLaurentAlgebra} {v : S → ValuationLaurentAlgebra} (h : ∀ c s s', HasValuationSupportIn lo hi (transitionKernel c s s'))
    (statusFlagWeight : ∀ s, HasValuationSupportIn lo hi (v s)) (s : S) : HasValuationSupportIn lo hi (applyTransferChain transitionKernel v s) := by
  induction B generalizing s with
  | zero => aesop
  | succ B ih => exact HasValuationSupportIn.joinVal fun s' _ ↦ (h 0 s s').mul (ih (fun c ↦ h c.succ) s')

/-- A transfer chain has a norm bound exponential in its length, the state cardinality exponent, and the local norm exponent. -/
lemma transfer_chain_valuation_norm_le {B g m : ℕ} {transitionKernel : Fin B → S → S → ValuationLaurentAlgebra} {v : S → ValuationLaurentAlgebra} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', radialNorm D (transitionKernel c s s') ≤ 2 ^ m) (statusFlagWeight : ∀ s, radialNorm D (v s) ≤ 2 ^ m) (s : S) :
    radialNorm D (applyTransferChain transitionKernel v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => aesop
  | succ B ih => exact (valuation_radial_norm_sum_le ..).trans ((sum_norm_le_pow_of_card_le hS fun s' ↦
      valuation_norm_mul_le_two_pow_add (h 0 s s') (ih (fun c ↦ h c.succ) s')).trans_eq (by ring))

lemma split_indicator_eq_one_iff (p : Prop) : (unitStep p : F) = 1 ↔ p := by
  simp [unitStep]

lemma exists_unique_split_state_of_exclusive (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : ValuationSplitState, ∀ c, a c = unitStep (s = some c) := by
  simp [prop_indicator_apply, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

/-- Under mutual exclusion of the active bits, the truncated split sum equals a sum over bit assignments with the corresponding count bounds. -/
lemma truncated_split_sum_eq_bit_sum [Fintype B] (σ : ℕ) (g : V → ValuationSplitState → ValuationLaurentAlgebra) (g' : V → (Bool ⊕ B → F) → ValuationLaurentAlgebra)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, unitStep (∀ c, b (.inl c) = unitStep (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, unitStep (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_prop_indicator, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [← sum_mul]
  by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · choose s hs hu using fun v ↦ exists_unique_split_state_of_exclusive (fun c ↦ β v (.inl c)) (hb v)
    have key : ∀ st : V → ValuationSplitState, (∀ v c, β v (.inl c) = unitStep (st v = some c)) ↔ st = s := fun st ↦
      ⟨fun H ↦ funext fun v ↦ hu v _ (H v), by grind⟩
    simp_rw [prop_indicator_congr_iff (key _), mul_comm (unitStep (HasBoundedSplitStateCounts σ _) : ValuationLaurentAlgebra), sum_indicator_eq_right_apply]
    refine congrArg (· * _) (prop_indicator_congr_iff (forall_congr' fun c ↦ ?_))
    simp_rw [hs, split_indicator_eq_one_iff]
  · push Not at hb
    obtain ⟨v, h1, h2⟩ := hb
    rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma sum_split_register_assignments {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → ValuationLaurentAlgebra) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r ↦ ω q (.inl r)) (fun v b ↦ ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (⟨fun ω ↦ (fun q r ↦ ω q (.inl r), fun v b ↦ ω v.1 (.inr (v.2, b))),
    fun p q ↦ Sum.elim (p.1 q) fun x ↦ p.2 (q, x.1) x.2, fun ω ↦ by aesop,
    fun p ↦ rfl⟩ : (Q → R ⊕ U × C → F) ≃ _) _ _ fun ω ↦ rfl

def Frame.ρ (IsBiorthogonalPair : Frame) (h i : ℕ) : ℝ := 2 * (2 * (IsBiorthogonalPair.D * h) + 1) ^ i

section
variable {Z T extendedSamples rightSampleType : Type} [Fintype Z] [Fintype T]
/-- Records valuation support, a total norm bound, and separation rank bounds for the two groupings of a contraction kernel. -/
structure HasContractionKernelBounds (D i c : ℕ) (n : ℝ) (L : extendedSamples → rightSampleType → Z → T → T → ValuationLaurentAlgebra) : Prop where
  support_in : ∀ xl rightSample z hTailDecay tr, HasValuationSupportIn 0 i (L xl rightSample z hTailDecay tr)
  norm : ∀ xl rightSample, ∑ z, ∑ hTailDecay, ∑ tr, radialNorm D (L xl rightSample z hTailDecay tr) ≤ 2 ^ c
  left : HasSeparationRankBound n fun (p : extendedSamples × T) (q : rightSampleType × Z × T) ↦ L p.1 q.1 q.2.1 p.2 q.2.2
  right : HasSeparationRankBound n fun (p : extendedSamples × Z × T) (q : rightSampleType × T) ↦ L p.1 q.1 p.2.1 p.2.2 q.2
/-- Sums the products of a testing kernel and a tested kernel over their shared label and pair of fiber states. -/
def contractValuationKernel (L : extendedSamples → rightSampleType → Z → T → T → ValuationLaurentAlgebra) (Φ : Z → T → T → ValuationLaurentAlgebra) (xl : extendedSamples) (rightSample : rightSampleType) : ValuationLaurentAlgebra :=
  ∑ z, ∑ hTailDecay, ∑ tr, L xl rightSample z hTailDecay tr * Φ z hTailDecay tr
end

def IsReductionCompatible {extendedSamples rightSampleType : Type} [Fintype rightSampleType] (s h k : ℕ) (r : ℝ) (A B : extendedSamples → rightSampleType → ℚ) : Prop :=
  ∃ endpointAlphabet : Matrix extendedSamples rightSampleType ℚ, (endpointAlphabet.rank : ℝ) ≤ r ∧ (∀ x y, |endpointAlphabet x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, IsCloseModuloIntegers (2 * k / 2 ^ s) (A x y) (B x y + endpointAlphabet x y)

namespace IsReductionCompatible
variable {extendedSamples rightSampleType : Type} [Fintype rightSampleType] {s h k k' : ℕ} {r r' : ℝ} {A B C : extendedSamples → rightSampleType → ℚ}
lemma mono (H : IsReductionCompatible s h k r A B) (e : r ≤ r') : IsReductionCompatible s h k r' A B := by grind [IsReductionCompatible]

lemma low_rank_comparison_of_close (hr : 0 ≤ r) (H : ∀ x y, IsCloseModuloIntegers (2 * k / 2 ^ s) (A x y) (B x y)) : IsReductionCompatible s h k r A B :=
  ⟨0, by simpa, by simp, by simpa⟩

lemma congr {A' B' : extendedSamples → rightSampleType → ℚ} (H : IsReductionCompatible s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    IsReductionCompatible s h k r A' B' :=
  by grind [IsReductionCompatible]

lemma trans : IsReductionCompatible s h k r A B → IsReductionCompatible s h k' r' B C → IsReductionCompatible s h (k + k') (r + r') A C
  | ⟨D, d, u, a⟩, ⟨E, e, v, b⟩ => ⟨D + E, (Nat.cast_le.2 (rational_matrix_rank_add_le ..)).trans (by grind),
    fun x y ↦ by simpa [add_mul] using (abs_add_le ..).trans (add_le_add (u x y) (v x y)),
    fun x y ↦ by simpa [mul_add, add_div, add_right_comm, add_assoc] using (a x y).trans ((b x y).add_common_term (D x y))⟩

end IsReductionCompatible

lemma Frame.frame_rank_factor_mono_level (IsBiorthogonalPair : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : IsBiorthogonalPair.ρ h i ≤ IsBiorthogonalPair.ρ h j := by
  unfold Frame.ρ
  bound

section
variable {Z T extendedSamples rightSampleType : Type} [Fintype Z] [Fintype T] {D i i' c m : ℕ} {n : ℝ} {L : extendedSamples → rightSampleType → Z → T
    → T → ValuationLaurentAlgebra}
  {Φ : Z → T → T → ValuationLaurentAlgebra}
lemma HasContractionKernelBounds.entropyProfile_nonneg (H : HasContractionKernelBounds D i c n L) : 0 ≤ n :=
  H.left.entropyProfile_nonneg

lemma HasContractionKernelBounds.valuation_support_contraction (H : HasContractionKernelBounds D i c n L) (e : i ≤ i') (he : ∀ z a b, HasValuationSupportIn 0 i' (Φ z a b)) (xl rightSample) :
    HasValuationSupportIn 0 i' (contractValuationKernel L Φ xl rightSample) := by
  iterate 3 refine .joinVal fun _ _ ↦ ?_
  exact ((H.support_in _ _ _ _ _).mono le_rfl e).mul (he _ _ _)

lemma HasContractionKernelBounds.contract_valuation_norm_le (H : HasContractionKernelBounds D i c n L) (hn : ∀ z a b, radialNorm D (Φ z a b) ≤ 2 ^ m) (xl rightSample) :
    radialNorm D (contractValuationKernel L Φ xl rightSample) ≤ 2 ^ (c + m) := by
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (H.norm xl rightSample) (by positivity))
  simp [sum_mul]
  iterate 3 refine (valuation_radial_norm_sum_le ..).trans (sum_le_sum fun _ _ ↦ ?_)
  exact valuation_radial_norm_mul_le.trans (mul_le_mul_of_nonneg_left (hn ..) (radial_norm_nonneg ..))

end

/-- Requires all bounded test contractions to satisfy the specified low rank comparison between initial and later prefix evaluations. -/
def HasValuationStepComparison (IsBiorthogonalPair : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → ValuationLaurentAlgebra) :
    Prop :=
  ∀ (extendedSamples rightSampleType : Type) [Fintype extendedSamples] [Fintype rightSampleType] (n : ℝ) (L : extendedSamples → rightSampleType → Z → T → T → ValuationLaurentAlgebra), HasContractionKernelBounds IsBiorthogonalPair.D i c n L
      →
    IsReductionCompatible IsBiorthogonalPair.s h k (k * IsBiorthogonalPair.ρ h (i + k) * n * card T / 2 ^ IsBiorthogonalPair.Δ)
      (fun xl rightSample => pairCompatibility IsBiorthogonalPair.H i (contractValuationKernel L Φ xl rightSample)) fun xl rightSample => pairCompatibility IsBiorthogonalPair.H (i + k) (contractValuationKernel L Φ' xl rightSample)

namespace HasValuationStepComparison
variable {IsBiorthogonalPair : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T]
    [Fintype T']
  {Φ Φ' finalComparisonKernel : Z → T → T → ValuationLaurentAlgebra}
lemma reductionChain_refl (Φ : Z → T → T → ValuationLaurentAlgebra) : HasValuationStepComparison IsBiorthogonalPair h i 0 c Φ Φ := by
  unfold HasValuationStepComparison
  intros
  exact .low_rank_comparison_of_close (by simp) fun _ _ ↦ .reductionChain_refl (by simp) _

lemma mono (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (e : c' ≤ c) : HasValuationStepComparison IsBiorthogonalPair h i k c' Φ Φ' :=
  fun _ _ _ _ _ _ l ↦ H _ _ _ _ ⟨l.1, (l.2 · · |>.trans (pow_le_pow_right₀ one_le_two e)), l.3, l.4⟩

lemma congr {Ψ auxiliaryApproximation} (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, auxiliaryApproximation z a b
    = Φ' z a b) :
    HasValuationStepComparison IsBiorthogonalPair h i k c Ψ auxiliaryApproximation :=
  funext₃ e ▸ funext₃ e' ▸ H

lemma trans (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (H' : HasValuationStepComparison IsBiorthogonalPair h (i + k) k' c Φ' finalComparisonKernel) : HasValuationStepComparison IsBiorthogonalPair h i (k + k') c Φ finalComparisonKernel
    := by
  intro _ _ _ _ n L l
  rw [← add_assoc]
  refine ((H _ _ _ _ l).trans (H' _ _ _ _ ⟨(l.1 · · · · · |>.mono le_rfl le_self_add), l.2, l.3, l.4⟩)).mono ?_
  have := l.entropyProfile_nonneg
  simp [add_mul, add_div]
  gcongr
  exact IsBiorthogonalPair.frame_rank_factor_mono_level _ le_self_add

lemma pad_with_identity {h'} (hF : IsBiorthogonalPair.Flat i (i + k) h') (he : ∀ z a b, HasValuationSupportIn 0 i (Φ z a b)) : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ := by
  intro _ _ _ _ _ _ l
  have := l.entropyProfile_nonneg
  exact .low_rank_comparison_of_close (by unfold Frame.ρ
                                          positivity) fun x y ↦
    prefix_eval_eq_across_flat_frame hF (l.valuation_support_contraction le_rfl he x y) ▸ .reductionChain_refl (by positivity) _

/-- Coordinate evaluation equivalence with bounded support and norm gives a one step comparison on a flat frame. -/
lemma step_comparison_of_coordinate_eval_eq {m h'} (hF : IsBiorthogonalPair.Flat i (i + 1) h') (hE : ∀ z a b, IsEvaluationEquivalentAtCoordinate i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, HasValuationSupportIn 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, radialNorm IsBiorthogonalPair.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + IsBiorthogonalPair.s ≤ h') :
    HasValuationStepComparison IsBiorthogonalPair h i 1 c Φ Φ' := by
  intro _ _ _ _ _ _ l
  have := l.entropyProfile_nonneg
  refine .low_rank_comparison_of_close (by unfold Frame.ρ
                                           positivity) fun x y ↦ ?_
  refine .mono (ε := 1 / 2 ^ IsBiorthogonalPair.s) ?_ (by bound)
  convert trunc (l.valuation_support_contraction le_self_add he x y) (l.contract_valuation_norm_le hn x y)
    (hc.trans (hF.2.2 i le_rfl (by omega)).ge) using 1
  simp [contractValuationKernel, pairCompatibility, eval_restricted_valuation_sum]
  iterate 3 refine sum_congr rfl fun _ _ ↦ ?_
  exact ((hE _ _ _).pairCompatibility _).symm

/-- An admissible collection of valuation splits gives a one step comparison after truncation. -/
lemma step_comparison_of_split_truncation {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : ValuationSplitBounds} (hF : IsBiorthogonalPair.Flat i (i + 1)
    h')
    (L : Z → T → T → Y → ValuationLaurentAlgebra) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → ValuationSplitState → ValuationLaurentAlgebra)
    (hL : ∀ z a b y, HasValuationSupportIn 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, radialNorm IsBiorthogonalPair.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, IsValuationIndicatorSplit IsBiorthogonalPair.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + IsBiorthogonalPair.s ≤ h') (hp : p.IsAdmissiblePartitionPair h' u σ) :
    HasValuationStepComparison IsBiorthogonalPair h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, unitStep (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g z a b y u (st u) := by
  intro _ _ _ _ n E l
  have := l.entropyProfile_nonneg
  refine .low_rank_comparison_of_close (by unfold Frame.ρ
                                           positivity) fun x y ↦ ?_
  obtain ⟨a, b, d⟩ := hF.middle_regime_residual le_rfl (by omega)
  simp [contractValuationKernel, ← Fintype.sum_prod_type']
  simp [mul_sum _ _ (E ..), ← Fintype.sum_prod_type', ← mul_assoc]
  refine prefix_eval_close_of_split_truncation _ _ _ a b d
    (fun _ ↦ (l.support_in _ _ _ _ _).mul (hL _ _ _ _)) ?_ (fun _ _ ↦ hg ..) hU hc hp
  rw [Fintype.sum_prod_type]
  dsimp only
  refine sum_sum_norm_mul_le_of_bounds ?_ (fun _ ↦ hn ..)
  simpa [Fintype.sum_prod_type] using l.norm x y

lemma drop {m : ℕ} {leftRankCorrection rightRankCorrection : Z → T → T → ValuationLaurentAlgebra} (hF : IsBiorthogonalPair.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + leftRankCorrection z a b + rightRankCorrection z a b)
    (he : ∀ z a b, HasValuationSupportIn 0 i (Φ' z a b) ∧ HasValuationSupportIn 0 i (leftRankCorrection z a b) ∧ HasValuationSupportIn 0 i (rightRankCorrection z a b))
    (hn : ∀ z a b, radialNorm IsBiorthogonalPair.D (leftRankCorrection z a b) ≤ 2 ^ m ∧ radialNorm IsBiorthogonalPair.D (rightRankCorrection z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : HasSeparationRankBound (card T / 2 ^ IsBiorthogonalPair.Δ) fun a (q : Z × T) => leftRankCorrection q.1 a q.2)
    (hr : HasSeparationRankBound (card T / 2 ^ IsBiorthogonalPair.Δ) fun (q : Z × T) b => rightRankCorrection q.1 q.2 b) : HasValuationStepComparison IsBiorthogonalPair h i 1 c Φ Φ' := by
  intro _ _ _ _ n L l
  have B {K r} (w : HasSeparationRankBound r (contractValuationKernel L K)) s v :=
    let S := l.valuation_support_contraction le_rfl s
    let N x y := (l.contract_valuation_norm_le v x y).trans (pow_le_pow_right₀ one_le_two hc)
    And.intro (rank_le_of_bounded_valuation_support (HasBoundedPositivePrefixSums IsBiorthogonalPair.H i) _ w S
      fun x y _ ↦ presentation_rank_le_of_norm_bound IsBiorthogonalPair.valuation_scale_pos (N x y))
      fun x y ↦ (abs_prefix_eval_le_valuation_norm (H := IsBiorthogonalPair.H) hF.1 (S x y)).trans (N x y)
  obtain ⟨a, u⟩ := B
    ((l.left.mul (hl.comp Prod.snd Prod.snd)).joinVal.congr fun x y ↦ by
      simp [Fintype.sum_prod_type]
      exact sum_comm)
    (he · · · |>.2.1) (hn · · · |>.1)
  obtain ⟨b, v⟩ := B
    ((l.right.mul (hr.comp Prod.snd Prod.snd)).joinVal.congr fun x y ↦ by
      simp [contractValuationKernel, Fintype.sum_prod_type])
    (he · · · |>.2.2) (hn · · · |>.2)
  let A K := Matrix.of fun x y ↦ pairCompatibility IsBiorthogonalPair.H i (contractValuationKernel L K x y)
  refine ⟨A leftRankCorrection + A rightRankCorrection, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have := l.entropyProfile_nonneg
    refine (Nat.cast_le.2 (rational_matrix_rank_add_le ..)).trans ?_
    push_cast at a b ⊢
    refine (add_le_add a b).trans ?_
    rw [← two_mul, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (IsBiorthogonalPair.frame_rank_factor_mono_level h i.le_succ)
      (by positivity)).trans_eq ?_
    ring
  · refine (abs_add_le ..).trans ?_
    simp [pow_succ, mul_two]
    exact_mod_cast add_le_add (u x y) (v x y)
  · simp [↓prefix_eval_eq_across_flat_frame hF
        (l.valuation_support_contraction le_rfl (he · · · |>.1) x y), contractValuationKernel, e, mul_add, sum_add_distrib, pairCompatibility, eval_restricted_valuation_add, add_assoc]
    exact .reductionChain_refl (by positivity) _

lemma densitySubgraph {A : Type} [Fintype A] {m : ℕ} (H : HasValuationStepComparison IsBiorthogonalPair h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    ValuationLaurentAlgebra)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, HasValuationSupportIn 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, radialNorm IsBiorthogonalPair.D (M z a b y) ≤ 2 ^ m) :
    HasValuationStepComparison IsBiorthogonalPair h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L l
  let f {V} : (V × Z × T) × Z' × T' × A → _ :=
    fun ⟨⟨y, _, b⟩, w, u, _⟩ ↦ (y, w, u, b)
  refine ((H _ _ (card T' * n) (fun x y z a b ↦ pushforwardValuationWeights (fun q : (Z' × T' × T') × A ↦ L x y q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q ↦ r q.1.1 q.1.2.1 q.1.2.2 q.2) z)
    ⟨fun _ _ _ _ _ ↦ valuation_support_pushforward (fun q ↦ (l.support_in _ _ _ _ _).mul (he _ _ _ _)) _ _,
     fun x y ↦ ?_, ?_, ?_⟩).mono ?rank).congr ?original ?replacement
  · rw [sum_three_indices_rotate]
    refine (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_norm_pushforward_le ..).trans ?_
    have G := sum_reindex_nested_state_pairs (fun ⟨⟨z, a, b⟩, u⟩ ↦
      radialNorm IsBiorthogonalPair.D (L x y z a b * M z a.1 b.1 u))
    rw [← G, Fintype.sum_prod_type]
    refine sum_sum_norm_mul_le_of_bounds ?_ fun _ ↦ hn ..
    simpa [Fintype.sum_prod_type] using l.norm x y
  refine .congr (.shiftedFiltrationWindow fun t ↦
      .separation_bound_sum_right (.mul_right_preserves_separation_bound
        (l.left.comp (.map id (t, ·)) f)
        fun ⟨⟨y, z, b⟩, w, u, v⟩ ↦ unitStep (z = r w t u v) * M w t u v)) ?_
  swap
  refine .congr (.swap (.shiftedFiltrationWindow fun t ↦
      .separation_bound_sum_right (.mul_right_preserves_separation_bound
        (l.right.swap.comp (.map id (t, ·)) f)
        fun ⟨⟨x, z, a⟩, w, u, v⟩ ↦ unitStep (z = r w u t v) * M w u t v))) ?_
  case rank => simp [mul_assoc, mul_left_comm]
  case original | replacement =>
    intro x y
    congr 1
    conv_lhs =>
      simp only [contractValuationKernel, ← Fintype.sum_prod_type']
      simp [mul_sum, ← Fintype.sum_prod_type', ← mul_assoc]
      rw [sum_reindex_nested_state_pairs]
    conv_rhs => rw [contractValuationKernel, sum_three_indices_rotate]
    simp [sum_pushforward_mul_eq]
  all_goals
    intro x y
    simp only [f, pushforwardValuationWeights, Fintype.sum_prod_type,
      mul_left_comm _ (L ..)]
  · exact (sum_three_indices_rotate _).symm
  exact sum_comm

lemma step_comparison_reindex_equiv (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (e : T' ≃ T) :
    HasValuationStepComparison IsBiorthogonalPair h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro X Y _ _ n L l
  rw [Fintype.card_congr e]
  refine (H X Y n (fun x y z a b ↦ L x y z (e.symm a) (e.symm b))
    ⟨fun _ _ _ _ _ ↦ l.support_in _ _ _ _ _, fun x y ↦ by simpa [← e.symm.sum_comp] using l.norm x y,
      l.left.comp (.map id e.symm) (.map id (.map id e.symm)),
      l.right.comp (.map id (.map id e.symm)) (.map id e.symm)⟩).congr
    ?_ ?_
  all_goals simp [contractValuationKernel, ← e.sum_comp]

end HasValuationStepComparison

def projectiveLineSubspace {Γ BucketPayloadArray O T extendedSamples rightSampleType : Type} [Fintype Γ] [Fintype BucketPayloadArray] {B : ℕ} (e : Fin B → (BucketPayloadArray ≃ O × T))
    (Ll : Γ → extendedSamples → BucketPayloadArray → ValuationLaurentAlgebra) (Lr : Γ → rightSampleType → BucketPayloadArray → ValuationLaurentAlgebra) (FourCycleExtendedLabel : Fin B → Γ × O × O → T → T → ValuationLaurentAlgebra) (xl : extendedSamples)
        (rightSample : rightSampleType) : ValuationLaurentAlgebra :=
  ∑ γ, ∑ sg : Fin (B + 1) → BucketPayloadArray, Ll γ xl (sg 0) * Lr γ rightSample (sg (.last B)) *
    ∏ c, FourCycleExtendedLabel c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

private def shiftedMeet {Γ S O T : Type} (e : S ≃ O × T) (C : Γ × O × O → T → T → ValuationLaurentAlgebra) (γ : Γ) (s s' : S) : ValuationLaurentAlgebra :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2

/-- Stagewise valuation comparisons and uniform bounds combine into a low rank comparison of the full path contractions. -/
theorem path_contraction_comparison_of_steps {IsBiorthogonalPair : Frame} {Γ BucketPayloadArray O T extendedSamples rightSampleType : Type} [Fintype Γ] [Fintype BucketPayloadArray] [Fintype O] [Fintype
    T] [Fintype extendedSamples]
    [Fintype rightSampleType] {B h i k c m g : ℕ} (e : Fin B → (BucketPayloadArray ≃ O × T)) (Ll : Γ → extendedSamples → BucketPayloadArray → ValuationLaurentAlgebra) (Lr : Γ → rightSampleType
        → BucketPayloadArray → ValuationLaurentAlgebra)
    (FourCycleExtendedLabel replacementTransitionKernel : Fin B → Γ × O × O → T → T → ValuationLaurentAlgebra) (H : ∀ j, HasValuationStepComparison IsBiorthogonalPair h (i + j.1 * k) k c (FourCycleExtendedLabel j) (replacementTransitionKernel j))
    (e1 : ∀ γ x s, HasValuationSupportIn 0 i (Ll γ x s)) (e2 : ∀ γ x s, HasValuationSupportIn 0 i (Lr γ x s)) (hFirstDerivedBound : ∀ j z a b, HasValuationSupportIn 0 i (FourCycleExtendedLabel
        j z a b))
    (hSecondDerivedBound : ∀ j z a b, HasValuationSupportIn 0 (i + (j.1 + 1) * k) (replacementTransitionKernel j z a b))
    (n1 : ∀ γ x s, radialNorm IsBiorthogonalPair.D (Ll γ x s) ≤ 2 ^ m) (hIntermediateEstimate : ∀ γ x s, radialNorm IsBiorthogonalPair.D (Lr γ x s) ≤ 2 ^ m)
    (standardTripleLabels : ∀ j z a b, radialNorm IsBiorthogonalPair.D (FourCycleExtendedLabel j z a b) ≤ 2 ^ m) (hReplacementTransitionNorm : ∀ j z a b, radialNorm IsBiorthogonalPair.D (replacementTransitionKernel j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card BucketPayloadArray ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    IsReductionCompatible IsBiorthogonalPair.s h (B * k) (B * k * IsBiorthogonalPair.ρ h (i + B * k) * card Γ * card BucketPayloadArray / 2 ^ IsBiorthogonalPair.Δ)
      (fun xl rightSample => pairCompatibility IsBiorthogonalPair.H i (projectiveLineSubspace e Ll Lr FourCycleExtendedLabel xl rightSample))
      fun xl rightSample => pairCompatibility IsBiorthogonalPair.H (i + B * k) (projectiveLineSubspace e Ll Lr replacementTransitionKernel xl rightSample) := by
  have f (K : _ → _) x y :=
    sum_congr (s₁ := univ) rfl fun γ _ ↦ path_product_sum_eq_transfer (Ll γ x) (fun j ↦ shiftedMeet (e j) (K j) γ) (Lr γ y)
  unfold shiftedMeet at f
  simp [projectiveLineSubspace, f]
  generalize hl : m = l at n1
  replace hc : l + 2 * g + B * (g + m) ≤ c := by nlinarith
  clear f hl
  induction B generalizing i l Ll with
  | zero => exact .low_rank_comparison_of_close (by simp) fun _ _ ↦ by simpa using .reductionChain_refl le_rfl _
  | succ B ih =>
    rw [add_one_mul] at hc
    let R γ x := applyTransferChain (fun j ↦ shiftedMeet (e j.succ) (FourCycleExtendedLabel j.succ) γ) (Lr γ x)
    let d := (e 0).symm
    have H0 := H 0
    have s := hSecondDerivedBound 0
    simp at H0 s
    have A := H0 _ _ (card (Γ × O)) (fun x y z a b ↦ Ll z.1 x (d (z.2.1, a)) * R z.1 y (d (z.2.2, b)))
      ⟨fun _ _ _ _ _ ↦ (e1 _ _ _).mul
        (valuation_support_transfer_chain (fun j _ _ ↦ hFirstDerivedBound _ _ _ _) (e2 _ _) _),
       fun x y ↦ by
        simp [← Fintype.sum_prod_type']
        refine (sum_norm_le_pow_of_card_le (g := g + g + g) ?_ fun q ↦
          valuation_norm_mul_le_two_pow_add (n1 ..) (transfer_chain_valuation_norm_le hS
            (fun j _ _ ↦ standardTripleLabels ..) (hIntermediateEstimate _ _) _)).trans (pow_le_pow_right₀ one_le_two (by omega))
        simp [Fintype.card_congr (e 0)] at hS ⊢
        convert Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS) using 1 <;> ring,
       .congr (.index (fun ⟨γ, o⟩ ⟨x, t⟩ ↦ Ll γ x (d (o, t))) (fun ⟨y, ⟨γ, _, o⟩, t⟩ ↦ R γ y (d (o, t)))
         fun ⟨_, ⟨γ, o, _⟩, _⟩ ↦ (γ, o)) fun _ _ ↦ rfl,
       .congr (.swap (.index (fun ⟨γ, o⟩ ⟨x, t⟩ ↦ R γ x (d (o, t)))
         (fun ⟨x, ⟨γ, o, _⟩, t⟩ ↦ Ll γ x (d (o, t))) fun ⟨_, ⟨γ, _, o⟩, _⟩ ↦ (γ, o))) fun _ _ ↦ mul_comm ..⟩
    have step j : i + (j + 1) * k = i + k + j * k := by ring
    have J := @ih (i + k) (Fin.tail e)
      (fun γ x t ↦ ∑ u, Ll γ x u * shiftedMeet (e 0) (replacementTransitionKernel 0) γ u t)
      (Fin.tail FourCycleExtendedLabel) (Fin.tail replacementTransitionKernel)
      (fun j ↦ by simpa [step] using! H j.succ)
      (fun γ x t ↦ .joinVal fun u _ ↦ ((e1 γ x u).mono le_rfl le_self_add).mul (s _ _ _ _ _))
      (e2 · · · |>.mono le_rfl le_self_add)
      (fun _ _ _ _ ↦ (hFirstDerivedBound _ _ _ _).mono le_rfl le_self_add)
      (fun j ↦ by simpa only [step] using! hSecondDerivedBound j.succ)
      (Fin.tail standardTripleLabels) (Fin.tail hReplacementTransitionNorm) _
      (fun γ x t ↦ (valuation_radial_norm_sum_le ..).trans (sum_norm_le_pow_of_card_le hS
        fun u ↦ valuation_norm_mul_le_two_pow_add (n1 γ x u) (hReplacementTransitionNorm 0 ..)))
      (by omega)
    rw [step, add_one_mul, add_comm (B * k)]
    simp only [pair_transfer_chain_succ]
    refine ((A.congr ?_ ?_).trans J).mono ?rank
    case rank =>
      rw [Fintype.card_congr (e 0), add_comm]
      simp [add_mul, add_div, mul_assoc]
      gcongr
      exact IsBiorthogonalPair.frame_rank_factor_mono_level _ le_self_add
    all_goals
      intro x y
      congr 1
      simp [R, contractValuationKernel, shiftedMeet, d, ← d.sum_comp,
        Fintype.sum_prod_type, sum_mul, mul_right_comm _ (applyTransferChain ..)]
      refine sum_congr rfl fun _ _ ↦ ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_three_indices_rotate _

def comparisonMap {R : Type} [Fintype R] (indexedStep : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | indexedStep r = some j ∧ κ r = 1}

/-- Bundles the frame, height, starting coordinate, sample budget, coefficient bound, and truncation threshold. -/
structure ValuationExpansionParameters where
  IsBiorthogonalPair : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

/-- Compares products of the original function against a truncated expansion at a later evaluation level under support and norm bounds. -/
def HasTruncatedValuationExpansion (p : ValuationExpansionParameters) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → ValuationLaurentAlgebra) (indexedStep : R → Option (ℕ ×
    Bool))
    (V : (R → F) → X → ValuationLaurentAlgebra) : Prop :=
  (∀ r j, indexedStep r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → ValuationLaurentAlgebra, (∀ x, HasValuationSupportIn 0 p.i₀ (L x)) →
    ∑ x, radialNorm p.IsBiorthogonalPair.D (L x) ≤ 2 ^ p.c →
    IsCloseModuloIntegers (2 * k / 2 ^ p.IsBiorthogonalPair.s) (pairCompatibility p.IsBiorthogonalPair.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (pairCompatibility p.IsBiorthogonalPair.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace HasTruncatedValuationExpansion
variable {p : ValuationExpansionParameters} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → ValuationLaurentAlgebra}
  {indexedStep : R → Option (ℕ × Bool)} {V : (R → F) → X → ValuationLaurentAlgebra}

lemma reductionChain_refl (f : X → ValuationLaurentAlgebra) : HasTruncatedValuationExpansion p 0 (R := Empty) f nofun fun _ => f :=
  ⟨nofun, fun _ _ _ _ _ _ ↦ by simp [comparisonMap]
                               simp [IsCloseModuloIntegers]⟩

lemma pad_with_identity (H : HasTruncatedValuationExpansion p k f indexedStep V) (hF : p.IsBiorthogonalPair.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, HasValuationSupportIn 0 (p.i₀ +
    k) (V κ x)) :
    HasTruncatedValuationExpansion p (k + 1) f indexedStep V := by
  refine ⟨fun r j hr ↦ (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn ↦ ?_⟩
  rw [← add_assoc, prefix_eval_eq_across_flat_frame (hF.subtractProfiles le_self_add le_self_add le_rfl) ?_]
  · exact (H.2 Q hQ L hL hn).mono (by bound)
  exact .joinVal fun x _ ↦ ((hL x).mono le_rfl le_self_add).mul
    (.joinVal fun κ _ ↦ (IsSignValue.unitStep _).support_in.mul (.finiteProduct fun q _ ↦ he _ _))

theorem add_degree_step (H : HasTruncatedValuationExpansion p k f indexedStep V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t :
    ValuationSplitBounds}
    (hF : p.IsBiorthogonalPair.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → ValuationLaurentAlgebra) (I : (R → F) → X → A → U →
        Prop)
    (g : (R → F) → X → A → U → ValuationSplitState → ValuationLaurentAlgebra) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → ValuationLaurentAlgebra)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, unitStep (I κ x a u))
    (hM : ∀ κ x a, HasValuationSupportIn 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, radialNorm p.IsBiorthogonalPair.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, IsValuationIndicatorSplit p.IsBiorthogonalPair.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, unitStep (∀ c, b (.inl c) = unitStep (s = some c)) *
        g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.IsBiorthogonalPair.s ≤ p.h) (ht : t.IsAdmissiblePartitionPair p.h
        (p.Q * u) p.σ) :
    HasTruncatedValuationExpansion p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim indexedStep fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω
          (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hN ↦ ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e <;> simp at e
    · exact (H.1 r j e).imp_right Nat.lt_succ_of_lt
    aesop
  obtain ⟨a, b, d⟩ := hF.middle_regime_residual le_self_add (Nat.lt_succ_self _)
  refine ((H.2 Q hQ L hL hN).trans (ε' := 2 / 2 ^ p.IsBiorthogonalPair.s) ?_).mono (le_of_eq (by grind))
  have S (x κ α : _ → _) :=
    truncated_split_sum_eq_bit_sum p.σ _ _
      (fun v : Q × U ↦ hg' (κ v.1) (x v.1) (α v.1) v.2) fun v ↦ hz _ _ _ _
  convert prefix_eval_close_of_split_truncation
    (Y := (Q → _) × (Q → _) × (Q → _))
    (fun ⟨x, κ, α⟩ ↦ L x * (unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ p.σ) *
        ∏ q, M (κ q) (x q) (α q))) _ _ a b d
    (fun y ↦ ((hL y.1).mono le_rfl le_self_add).mul
      ((IsSignValue.unitStep _).support_in.mul (.finiteProduct fun q _ ↦ hM _ _ _)))
    (by
      rw [Fintype.sum_prod_type]
      refine sum_sum_norm_mul_le_of_bounds hN fun x ↦ ?_
      refine (sum_le_sum fun z _ ↦ ?_).trans (sum_prod_norm_le_pow_card_bound
        hQ fun q ↦ hn (x q))
      exact valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_left (radial_norm_nonneg ..)
        (valuation_norm_prop_indicator_le_one _)).trans (valuation_radial_norm_prod_le ..)))
    (fun y (v : Q × U) ↦ hg (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (by rw [Fintype.card_prod]
        gcongr) hc ht using 2
  all_goals simp only [hV, ↓S, Fintype.prod_sum, prod_mul_distrib, mul_sum, Fintype.sum_prod_type, Fintype.prod_prod_type]
  · ring
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_congr rfl fun κ _ ↦ sum_comm, ← sum_split_register_assignments]
    refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun α _ ↦ ?_
    rw [mul_assoc (L x), mul_mul_mul_comm, prop_indicator_mul]
    congr 3
    have z r b : indexedStep r ≠ some (p.i₀ + k, b) := fun h ↦ (H.1 r _ h).2.false
    simp [comparisonMap, card_filter, Fintype.sum_prod_type, sum_add_distrib, ite_and, -sum_boole]
    constructor
    · intro h
      exact ⟨fun a ↦ (h a).imp (le_self_add.trans ·) (le_self_add.trans ·), by simpa [z] using h (p.i₀ + k)⟩
    rintro ⟨h, t⟩ a
    by_cases ha : p.i₀ + k = a
    · subst a
      simpa [z] using! t
    simpa [ha] using! h a

theorem rw (H : HasTruncatedValuationExpansion p k f indexedStep V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h
    c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → ValuationLaurentAlgebra) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, HasValuationSupportIn 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, radialNorm p.IsBiorthogonalPair.D (M z a b y) ≤ 2 ^ m) (hc
        : c + m ≤ p.c) :
    HasValuationStepComparison p.IsBiorthogonalPair h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  intro _ _ _ _ n E l
  have := l.entropyProfile_nonneg
  refine .low_rank_comparison_of_close (by unfold Frame.ρ
                                           positivity) fun x y ↦ ?_
  simpa only [↓sum_pushforward_mul_eq, Fintype.sum_prod_type, contractValuationKernel, mul_sum, mul_assoc] using
    H.2 Q hQ (pushforwardValuationWeights (Y := (_ × _ × _) × _)
    (fun ⟨⟨z, a, b⟩, w⟩ ↦ E x y z a b * M z a b w)
    fun ⟨⟨z, a, b⟩, w⟩ ↦ r z a b w)
    (valuation_support_pushforward (fun q ↦ (l.support_in _ _ _ _ _).mul (he _ _ _ _)) _) (by
      refine (sum_norm_pushforward_le ..).trans (le_trans ?_ (pow_le_pow_right₀ one_le_two hc))
      rw [Fintype.sum_prod_type]
      refine sum_sum_norm_mul_le_of_bounds ?_ fun _ ↦ hn ..
      simpa [Fintype.sum_prod_type] using l.norm x y)

end HasTruncatedValuationExpansion


structure DigitBlock (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

/-- Indexes the main approximation terms, the original indicator, and three classes of digit terms. -/
abbrev IndicatorTermIndex (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X BatchIndex : Type} {J z : ℕ}
def DigitBlock.clippedFractionalDigit (B : DigitBlock X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def DigitBlock.term (B : DigitBlock X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : IndicatorTermIndex J z → ValuationLaurentAlgebra :=
  Sum.elim (fun j => (B.t j x : ValuationLaurentAlgebra) * mono i (1, -B.h j)) fun o =>
    o.elim (unitStep (I x)) fun d => mono i (B.clippedFractionalDigit lo hi d.1 d.2 x)
def DigitBlock.Spec (B : DigitBlock X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (unitStep (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc


/-- Produces a signed digit decomposition of an indicator approximation with the required main terms and a bounded low-digit remainder. -/
theorem exists_signed_digit_approximation {I : X → Prop} {_ : DecidablePred I} {IsDiscriminantCoprimePrime : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : HasDyadicValuationApproximation (fun x => if I x then 1 else 0) IsDiscriminantCoprimePrime J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : DigitBlock X J z, (∀ j, IsDiscriminantCoprimePrime (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  have : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by rw [← pow_add, add_comm]
                                              bound
  choose a ha using fun x ↦ exists_uniform_digit_model (c := z) (z := E x) (by
    have h := (h2 x).2.1
    rw [abs_div, abs_pow, abs_two, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h
    exact_mod_cast le_of_mul_le_mul_right (h.trans this) (by positivity))
  choose b hb using fun x ↦ exists_uniform_digit_model (h2 x).2.2
  refine ⟨⟨t, e, fun c k x ↦ cond c (b x k) (a x k)⟩, fun j ↦ (h1 j).1, fun j ↦ (h1 j).2, fun x ↦ ?_⟩
  have l : ∑ k : Fin (z + 1), ((a x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := by
    simp [ha x, sum_div, zpow_sub₀, mul_div_assoc]
  have u : ∑ k : Fin (z + 1), ((b x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := by
    simp [hb x, mul_sum, pow_add, mul_left_comm]
  simp only [cond_false, cond_true, l, u]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]
  simp [unitStep]

/-- Counts the assignments that select a specified class of terms. -/
def countTermClass [Fintype BatchIndex] (st : BatchIndex → IndicatorTermIndex J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def IsAdmissibleRowAddition [Fintype BatchIndex] (κ : ℕ) (s : ValuationSplitState) (st : BatchIndex → IndicatorTermIndex J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ countTermClass st 2 = 0 ∧ countTermClass st 0 ≤ κ ∧ countTermClass st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ countTermClass st 2 = 0 ∧ countTermClass st 0 ≤ κ ∧ κ < countTermClass st 1)
      ((∀ b j, st b ≠ .inl j) ∧ countTermClass st 1 = 0 ∧ κ < countTermClass st 0)
def DigitBlock.mapGeneratedSubspace [Fintype BatchIndex] (B : DigitBlock X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : BatchIndex → X) (s : ValuationSplitState) : ValuationLaurentAlgebra :=
  ∑ st : BatchIndex → IndicatorTermIndex J z, unitStep (IsAdmissibleRowAddition κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

/-- Tests whether a term index selects a digit in the specified class. -/
private def IsIndicatorDigitClass (c : Fin 3) (s : IndicatorTermIndex J z) : Prop := ∃ k, s = .inr (some (c, k))
/-- Selects terms outside the main approximation list and the high-digit class. -/
private def IsLowDigitTailTerm (s : IndicatorTermIndex J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ IsIndicatorDigitClass 1 s
/-- Selects the main and original digit terms used in the indicator expansion. -/
private def IsMainExpansionTerm (s : IndicatorTermIndex J z) : Prop := s ≠ .inr none ∧ ¬ IsIndicatorDigitClass 2 s

section values
variable {B : DigitBlock X J z} {lo hi acc i : ℕ} {I : X → Prop}

/-- Evaluates the signed low-order digit contribution to the indicator approximation. -/
private def DigitBlock.lowerDigitContribution (B : DigitBlock X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma eval_main_approximation_term (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [DigitBlock.term, eval_valuation_mul, evaluation_images_monotone, eval_valuation_int_cast, mul_comm]
private lemma eval_original_indicator_term (x : X) : ev (B.term lo hi i I x (.inr none)) = unitStep (I x) := by
  simp [DigitBlock.term, eval_valuation_prop_indicator]
private lemma eval_low_digit_term (x : X) k :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) ∧
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [DigitBlock.term, DigitBlock.clippedFractionalDigit, evaluation_images_monotone, ← zpow_natCast]

private lemma sum_low_tail_terms_eq (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, unitStep (v = decide (IsIndicatorDigitClass 0 s)) * (unitStep (IsLowDigitTailTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.lowerDigitContribution lo x) (unitStep (I x) - B.lowerDigitContribution lo x) ∧
    ∑ s, unitStep (v = decide (IsIndicatorDigitClass 0 s)) * (unitStep (IsMainExpansionTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.lowerDigitContribution lo x) (unitStep (I x) - B.lowerDigitContribution lo x) := by
  have e := (h.2 x).1
  simp [unitStep] at e
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, eval_main_approximation_term, eval_original_indicator_term, eval_low_digit_term]
  refine ⟨?_, ?_⟩ <;> cases v <;> simp [IsIndicatorDigitClass, IsLowDigitTailTerm, IsMainExpansionTerm, DigitBlock.lowerDigitContribution, unitStep] <;> linarith

private lemma high_digit_term_valuation (x : X) {s : IndicatorTermIndex J z} (hs : IsIndicatorDigitClass 1 s) : IsDyadicMultiple hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  show IsDyadicMultiple _ (ev (mono i _))
  rw [evaluation_images_monotone]
  exact dyadic_multiple_of_exponent_le ⟨_, mul_comm _ _⟩ (by simp [DigitBlock.clippedFractionalDigit])

private lemma indicator_term_lower_valuation (h : B.Spec lo hi acc I) (x : X) (s : IndicatorTermIndex J z) :
    IsDyadicMultiple (-lo) (ev (B.term lo hi i I x s)) := by
  rcases s with j | _ | ⟨c, k⟩
  · rw [eval_main_approximation_term]
    exact dyadic_multiple_of_exponent_le ⟨_, rfl⟩ (h.1 j).1
  · rw [eval_original_indicator_term]
    exact dyadic_multiple_of_exponent_le (dyadic_multiple_indicator_at_zero _) (by simp)
  · show IsDyadicMultiple _ (ev (mono i _))
    rw [evaluation_images_monotone]
    exact dyadic_multiple_of_exponent_le ⟨_, mul_comm _ _⟩ (by fin_cases c <;> simp [DigitBlock.clippedFractionalDigit] <;> omega)

private lemma indicator_term_supported_at_level (x : X) (s : IndicatorTermIndex J z) : HasValuationSupportIn i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  exacts [(HasValuationSupportIn.valuation_support_int_cast _).mul (valuation_support_signed_single _ le_rfl i.lt_succ_self),
    (IsSignValue.unitStep _).support_in, valuation_support_signed_single _ le_rfl i.lt_succ_self]

variable [Fintype BatchIndex] {κ : ℕ}

private lemma eval_batch_sum_eq (x : BatchIndex → X) (s : ValuationSplitState) : ev (B.mapGeneratedSubspace lo hi i κ I x s) =
    ∑ st : BatchIndex → IndicatorTermIndex J z, unitStep (IsAdmissibleRowAddition κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [DigitBlock.mapGeneratedSubspace, ev, eval_restricted_valuation_sum]
  refine sum_congr rfl fun st _ ↦ ?_
  change ev _ = _
  rw [eval_valuation_mul, eval_valuation_prop_indicator, eval_valuation_finset_prod]

private lemma count_term_class_eq_filter_card (st : BatchIndex → IndicatorTermIndex J z) (c : Fin 3) : countTermClass st c = #{b | IsIndicatorDigitClass c (st b)} := by
  unfold countTermClass IsIndicatorDigitClass
  grind

/-- Regroups the product expansion by the Boolean mask indicating which factors choose a low-digit term. -/
private lemma sum_by_low_digit_support (w : ℕ → Prop) (L : IndicatorTermIndex J z → Prop) (g : BatchIndex → IndicatorTermIndex J z → ℚ) :
    ∑ st : BatchIndex → IndicatorTermIndex J z, unitStep ((∀ b, L (st b)) ∧ w (countTermClass st 0)) * ∏ b, g b (st b) =
      ∑ S : BatchIndex → Bool, unitStep (w #{b | S b = true}) *
        ∏ b, ∑ s, unitStep (S b = decide (IsIndicatorDigitClass 0 s)) * (unitStep (L s) * g b s) := by
  simp_rw [← sum_prod_dependent_assignments, mul_sum]
  rw [sum_comm]
  simp_rw [prod_mul_distrib, prod_prop_indicator, ← funext_iff, mul_left_comm _ (unitStep (_ = _)), sum_indicator_eq_right_apply, ← mul_assoc, prop_indicator_mul, count_term_class_eq_filter_card]
  simp [and_comm]

private lemma count_term_class_eq_zero_iff {st : BatchIndex → IndicatorTermIndex J z} {c : Fin 3} : countTermClass st c = 0 ↔ ∀ b, ¬ IsIndicatorDigitClass c (st b) := by
  simp [count_term_class_eq_filter_card]

private lemma eval_low_tail_eq_large_support_sum (h : B.Spec lo hi acc I) (x : BatchIndex → X) : ev (B.mapGeneratedSubspace lo hi i κ I x (some false)) =
    ∑ S : BatchIndex → Bool, unitStep (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.lowerDigitContribution lo (x b)) (unitStep (I (x b)) - B.lowerDigitContribution lo (x b)) := by
  rw [eval_batch_sum_eq]
  have e (st : BatchIndex → IndicatorTermIndex J z) : IsAdmissibleRowAddition κ (some false) st ↔ (∀ b, IsLowDigitTailTerm (st b)) ∧ κ < countTermClass st 0 := by
    simp [IsAdmissibleRowAddition, Bool.cond_false, IsLowDigitTailTerm, count_term_class_eq_zero_iff, forall_and, and_assoc]
  simp_rw [prop_indicator_congr_iff (e _)]
  rw [sum_by_low_digit_support (κ < ·) IsLowDigitTailTerm fun b s ↦ ev (B.term lo hi i I (x b) s)]
  simp_rw [(sum_low_tail_terms_eq h _ _).1]

/-- Gives a lower valuation bound for a batch sum when every contributing assignment has enough high-digit terms. -/
private lemma batch_term_valuation_of_high_digit_count (h : B.Spec lo hi acc I) (x : BatchIndex → X) (s : ValuationSplitState) {n : ℕ}
    (hn : ∀ st : BatchIndex → IndicatorTermIndex J z, IsAdmissibleRowAddition κ s st → n ≤ countTermClass st 1) :
    IsDyadicMultiple (hi * n - lo * card BatchIndex) (ev (B.mapGeneratedSubspace lo hi i κ I x s)) := by
  rw [eval_batch_sum_eq]
  refine dyadic_multiple_finset_sum fun st _ ↦ ?_
  by_cases ha : IsAdmissibleRowAddition κ s st
  · rw [prop_indicator_eq_one_of ha, one_mul]
    have hk b : IsDyadicMultiple ((if IsIndicatorDigitClass 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      split_ifs with hb
      exacts [dyadic_multiple_of_exponent_le (high_digit_term_valuation _ hb) (by omega), by simpa using indicator_term_lower_valuation h _ _]
    refine dyadic_multiple_of_exponent_le (dyadic_multiple_finset_prod _ hk) ?_
    have := hn st ha
    rw [count_term_class_eq_filter_card] at this
    simp [← sum_filter]
    nlinarith
  simp_all [IsDyadicMultiple]
end values

/-- Sufficient digit accuracy, valuation range, and size bounds yield a valuation approximation to the batch conjunction. -/
theorem batch_indicator_has_valuation_approx [Fintype BatchIndex] {B : DigitBlock X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : ValuationSplitBounds} (h1 : p.e + 2 * card BatchIndex ≤ acc * κ) (h2 : lo * card BatchIndex ≤ p.b) (h3 : p.ζ + lo * card BatchIndex ≤ hi * κ)
    (x : BatchIndex → X) (h4 : ∀ s, radialNorm D (B.mapGeneratedSubspace lo hi i κ I x s) ≤ 2 ^ p.m) :
    IsValuationIndicatorSplit D i p (∀ b, I (x b)) (B.mapGeneratedSubspace lo hi i κ I x) := by
  refine ⟨fun s ↦ .joinVal fun st _ ↦ (IsSignValue.unitStep _).support_in.mul (.finiteProduct fun b _ ↦ indicator_term_supported_at_level _ _), ?_, ?_,
    dyadic_multiple_of_exponent_le (batch_term_valuation_of_high_digit_count h x _ fun _ _ ↦ Nat.zero_le _) (by omega),
    dyadic_multiple_of_exponent_le (batch_term_valuation_of_high_digit_count h x _ fun st hst ↦ hst.2.2.2.le) (by omega), h4⟩
  · have e (st : BatchIndex → IndicatorTermIndex J z) : (unitStep (IsAdmissibleRowAddition κ none st) : ℚ) + unitStep (IsAdmissibleRowAddition κ (some true) st) =
        unitStep ((∀ b, IsMainExpansionTerm (st b)) ∧ countTermClass st 0 ≤ κ) := by
      by_cases hc : countTermClass st 1 ≤ κ
      · simp [IsAdmissibleRowAddition, IsMainExpansionTerm, hc, hc.not_gt, count_term_class_eq_zero_iff, forall_and, and_assoc]
      · simp [IsAdmissibleRowAddition, IsMainExpansionTerm, hc, not_le.mp hc, count_term_class_eq_zero_iff, forall_and, and_assoc]
    have e' (n : ℕ) : (unitStep (n ≤ κ) : ℚ) + unitStep (κ < n) = 1 := by unfold unitStep
                                                                          aesop
    rw [sum_valuation_split_states, eval_low_tail_eq_large_support_sum h, ← add_assoc, eval_batch_sum_eq, eval_batch_sum_eq, ← sum_add_distrib]
    simp_rw [← add_mul, e]
    rw [sum_by_low_digit_support (· ≤ κ) IsMainExpansionTerm fun b s ↦ ev (B.term lo hi i I (x b) s), ← sum_add_distrib]
    simp_rw [(sum_low_tail_terms_eq h _ _).2, ← add_mul, e', one_mul]
    rw [sum_prod_dependent_assignments (fun b v ↦ cond v (B.lowerDigitContribution lo (x b)) (unitStep (I (x b)) - B.lowerDigitContribution lo (x b)))]
    simp [prod_prop_indicator]
    rfl
  set g := fun b (t : ValuationSplitState) ↦ t.elim (unitStep (I (x b)) - B.lowerDigitContribution lo (x b)) fun c ↦ cond c 0 (B.lowerDigitContribution lo (x b))
  have hs b : ∑ t, g b t = unitStep (I (x b)) := by aesop
  have e := sum_split_states_grouped_by_false (fun S ↦ (unitStep (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [eval_low_tail_eq_large_support_sum h]
  refine ((congrArg abs e).symm.le.trans (abs_sum_excess_false_states_le g (fun b ↦ by rw [hs]
                                                                                       unfold unitStep
                                                                                       aesop) fun b ↦ (h.2 (x b)).2)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  bound


lemma valuation_norm_antitone_in_denom {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : ValuationLaurentAlgebra) : radialNorm D' w ≤ radialNorm D w := by
  refine sum_le_sum fun e _ ↦ ?_
  have : (D : ℝ) ≤ D' := by simp_all
  bound
lemma IsValuationIndicatorSplit.complement_le_of_element_le {D D' i : ℕ} {p : ValuationSplitBounds} {I : Prop} {g : ValuationSplitState → ValuationLaurentAlgebra} (H : IsValuationIndicatorSplit D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    IsValuationIndicatorSplit D' i p I g :=
  { H with norm := fun s ↦ (valuation_norm_antitone_in_denom h0 h _).trans (H.norm s) }

end
end Shukta.ValuationConstructions
namespace Shukta.ValuationConstructions
open Finset hiding card_fin card_pos card_sigma sum_sigma
open FiniteContractionCombinatorics Classical
open TensorRestrictionTheory
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (equivFin card_pos card_sigma sum_sigma card_congr prod_prod_type'
  card card_bool card_fin card_fun
  card_option card_prod card_sum card_unit prod_of_injective
  prod_option prod_prod_type prod_sum_type sum_bool sum_equiv sum_of_injective sum_option sum_prod_type
  sum_sum_type sum_unique)
open Sum (elim inl inr elim_inl elim_inr)
open Function.Embedding (nonempty_of_card_le)
open Fin (card_filter_val_lt)
open Nat (mul_le_mul_left mul_le_mul_right)
open Function (extend extend_apply' extend_injective comp_apply comp_id)
open Comp.DependsOnSingleBit (quadraticEnergyBound const single_coord_dite)
open ValuationComparisonCircuits (presentation_binary_lt_with_tie)
noncomputable section

section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

/-- Decodes the tag portion of a tagged bit tuple into a natural ordering key. -/
def tagKey (u : Fin n ⊕ K → F) : ℕ := binaryDigitsToNat fun i ↦ u (.inl i)
/-- Chooses one of two rows using their decoded tags and a proposition specifying the comparison direction. -/
def selectTaggedRow (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ tagKey u < tagKey v then u else v
/-- Orders a tagged bit tuple lexicographically by its decoded tag and then by its finite enumeration index. -/
def tagLexKey (u : Fin n ⊕ K → F) := toLex (tagKey u, equivFin _ u)
lemma tag_lex_key_eq_iff {u v : Fin n ⊕ K → F} : tagLexKey u = tagLexKey v ↔ u = v := by
  simp +contextual [tagLexKey]

private lemma of_lex_tag_key_fst (u : Fin n ⊕ K → F) : (ofLex (tagLexKey u)).1 = tagKey u := rfl

private lemma forall_cube_append_iff {T σ : ℕ} (c : BinaryCube (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ ↦ h _, fun h p ↦ Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma comparator_on_lex_keys_eq_tagged_select {u} (l : BinaryCube u × Fin u) (it : BinaryCube u → Fin n ⊕ K → F)
    (h : ∀ p, tagKey (it p) = tagKey (it (p + l.1)) → it p = it (p + l.1)) :
    applyBinaryComparator l (fun p ↦ tagLexKey (it p)) = fun p ↦ tagLexKey (selectTaggedRow (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [applyBinaryComparator, selectTaggedRow, min_def, max_def, tagLexKey,
    Prod.Lex.toLex_le_toLex]
  split_ifs <;> grind

lemma bit_eq_indicator_iff_one_iff {a : F} {p : Prop} : a = unitStep p ↔ (a = 1 ↔ p) := by
  unfold unitStep
  split_ifs <;> simp [*]
  revert a
  decide

/-- The consistency check and output of one tagged comparison admit a valuation presentation linear in the total row width. -/
lemma presentation_tagged_compare_exchange {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : DependsOnSingleBit b) (hu : ∀ k, DependsOnSingleBit (u · k))
    (statusFlagWeight : ∀ k, DependsOnSingleBit (v · k)) (ho : ∀ k, DependsOnSingleBit (o · k)) : HasValuationPresentation (13 * (n + card K + 1)) fun x ↦
      unitStep $ (tagKey (u x) = tagKey (v x) → u x = v x) ∧ o x = selectTaggedRow (b x = 0) (u x) (v x) := by
  have L {f : (ι → F) → Fin n ⊕ K → F} (h : ∀ k, DependsOnSingleBit (f · k)) k :=
    (h k).reindexSubspace (inl (β := Fin 4))
  have W j := quadraticEnergyBound (ι := ι ⊕ Fin 4) $ .inr j
  have c i t :=
    presentation_binary_lt_with_tie n (fun k ↦ L hu $ .inl k) (fun k ↦ L statusFlagWeight $ .inl k) ((W 0).map fun _ ↦ t) (W i)
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator (presentation_and_indicator (presentation_and_indicator (presentation_and_indicator
    (c 0 0) $ c 1 1)
    (presentation_ternary_predicate (W 2) (W 0) (W 1) fun r s t ↦ r = 1 ↔ s ≠ 1 ∧ t = 1))
    (presentation_ternary_predicate (W 3) (hb.reindexSubspace inl) (W 0) fun r s t ↦ r = 1 ↔ (s = 0 ↔ t = 1)))
    $ presentation_forall_indicator fun k ↦ presentation_and_indicator (presentation_and_indicator (presentation_ternary_predicate (W 2) (L hu k) (L statusFlagWeight k) fun r s t ↦ r = 1 → s = t)
      $ presentation_ternary_predicate (W 3) (L ho k) (L hu k) fun r s t ↦ r = 1 → s = t)
      $ presentation_ternary_predicate (W 3) (L ho k) (L statusFlagWeight k) fun r s t ↦ r ≠ 1 → s = t)
    (fun x ↦ ![unitStep $ tagKey (u x) < tagKey (v x), unitStep $ tagKey (u x) ≤ tagKey (v x), unitStep $ tagKey (u x) = tagKey (v x),
      unitStep $ b x = 0 ↔ tagKey (u x) < tagKey (v x)]) fun x w ↦ ?_)
    $ by
      simp
      omega
  simp only [elim_inl, elim_inr]
  refine (and_congr_left' ⟨fun h ↦ ?_, ?_⟩).trans $ and_congr_right fun h ↦ ?_
  funext j
  fin_cases j <;> simp [bit_eq_indicator_iff_one_iff, tagKey] <;> grind
  rintro rfl
  simp [unitStep, tagKey]
  grind
  subst h
  by_cases hc : b x = 0 ↔ tagKey (u x) < tagKey (v x) <;> simp [unitStep, selectTaggedRow, hc, funext_iff] <;> grind

omit [Val] in
private lemma pow_clog_bound {m : ℕ} (hm : 0 < m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases le_or_gt m 1 with h | h
  simp [Nat.clog_of_right_le_one h]
  omega
  have := Nat.pow_pred_clog_lt_self one_lt_two h
  rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]
  omega

/-- A comparator schedule yields a translation invariant presentation checking equal tag consistency of all compared rows. -/
lemma exists_translation_comparator_check [Nonempty K] {T σ : ℕ} (ly : List (BinaryCube (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → BinaryCube σ → Fin n ⊕ K → F), (∀ q k, DependsOnSingleBit (it · q k)) → ∃ Θ,
    HasTranslationValuationPresentation (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = unitStep (HasConsistentComparatorPayloads (fun a ↦ (ofLex a).1) ly fun p ↦
        tagLexKey $ it (x fun i ↦ p (i.castAdd σ)) fun i ↦ p (i.natAdd T)) := by
  induction ly with
  | nil => exact fun {_} _ _ _ ↦ ⟨_, translation_presentation_rules_hold.loc valuation_presentation_const_one, fun x _ ↦ by simp [HasConsistentComparatorPayloads, prop_indicator_eq_one_of]⟩
  | cons l fixedEntries ih =>
    intro ι ad it hrow
    obtain ⟨Θ, hΘ, e⟩ := ih (inl ∘ ad)
      (fun y q k ↦ y $ .inr (q, k)) fun _ _ ↦ quadraticEnergyBound _
    obtain ⟨l1, idx⟩ := l
    have hb (q : BinaryCube σ) : DependsOnSingleBit fun y : BinaryCube T × (ι ⊕ BinaryCube σ × (Fin n ⊕ K)) → F ↦
        Fin.append (fun i ↦ y (0, .inl $ ad i)) q idx := by
      induction idx using Fin.addCases <;> simp
      exacts [quadraticEnergyBound _, const _]
    set a : BinaryCube T := fun i ↦ l1 (i.castAdd σ)
    set a' : BinaryCube σ := fun i ↦ l1 (i.natAdd T)
    refine ⟨_, translation_presentation_rules_hold.mono (translation_presentation_sum_bits $ translation_presentation_mul (translation_presentation_prod_shifts $ presentation_prod_uniform_size fun q ↦ presentation_tagged_compare_exchange (hb q)
      (fun k ↦ (hrow q k).reindexSubspace fun i ↦ (0, .inl i))
      (fun k ↦ (hrow (q + a') k).reindexSubspace fun i ↦ (a, .inl i))
      fun k ↦ quadraticEnergyBound (0, .inr (q, k))) hΘ) ?_, fun x hx ↦ ?_⟩
    simp
    nlinarith [Nat.zero_le $ 2 ^ σ]
    simp only [e, comp_apply, elim_inl, elim_inr, hx, add_zero, implies_true,
      ← indicator_and_eq_mul, ← indicator_forall_eq_prod]
    refine ValuationComparisonCircuits.sum_indicator_eq_left_apply (fun g r ↦ selectTaggedRow (Fin.append g r.1 idx = 0) (it (x g) r.1)
      (it (x $ g + a) $ r.1 + a') r.2) fun b ↦ ?_
    have hl (g : BinaryCube T) (q : BinaryCube σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i
      induction i using Fin.addCases <;> simp [a, a']
    simp only [HasConsistentComparatorPayloads, of_lex_tag_key_fst, tag_lex_key_eq_iff, forall_cube_append_iff, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    rw [and_assoc, and_left_comm]
    refine and_congr_right fun he ↦ and_congr_right fun h ↦ ?_
    simp only [he, Fin.append_castAdd_natAdd, comparator_on_lex_keys_eq_tagged_select (l1, idx)
      (fun p ↦ it (x fun i ↦ p $ i.castAdd σ) fun i ↦ p $ i.natAdd T)
      fun p h' ↦ funext $ h _ _ h']
    rfl

/-- Equal tag consistency across all addressed cube rows has the specified translation invariant presentation bound. -/
theorem has_global_tag_consistency_presentation : HasGlobalTagConsistencyPresentation := by
  intro ι J Kt Kv _ _ _ σ T ad tag val hcard ht hv
  cases isEmpty_or_nonempty J <;> cases isEmpty_or_nonempty Kv
  iterate 3 exact ⟨_, translation_presentation_rules_hold.loc valuation_presentation_const_one, fun x _ ↦ by simp [funext_iff]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ _ := pow_clog_bound card_pos
  obtain ⟨e⟩ : Nonempty (J ↪ BinaryCube τ) := nonempty_of_card_le $ by simpa using Nat.le_pow_clog one_lt_two (card J)
  have hd := Function.invFun_surjective e.injective
  obtain ⟨ly, hComparatorScheduleLength, hs⟩ := sortedPayloadIndicator.quadratic_consistency_network_exists (T + τ)
  obtain ⟨Θ, hΘ, hComparatorCheckEval⟩ := exists_translation_comparator_check ly ad
    (fun y q ↦ elim (tag y (Function.invFun e q) ∘ (equivFin Kt).symm) (val y $ Function.invFun e q)) fun q k ↦ by
    cases k <;> simp [ht, hv]
  refine ⟨Θ, translation_presentation_rules_hold.mono hΘ ?_, fun x hx ↦ ?_⟩
  have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
    hComparatorScheduleLength.trans (Nat.pow_le_pow_left (by
      have := Nat.clog_le_of_le_pow hcard
      omega) 2)
  nlinarith [Nat.mul_le_mul hL $ add_le_add_right (mul_le_mul_right
    (14 * (card Kt + card Kv + 1)) h2) 1, mul_le_mul_left ((σ + T + 1) ^ 2)
    (mul_pos card_pos (by omega) : 1 ≤ card J * (card Kt + card Kv + 1))]
  rw [hComparatorCheckEval x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine prop_indicator_congr_iff ?_
  simp only [of_lex_tag_key_fst, tag_lex_key_eq_iff, tagKey, elim_inl, binary_digits_to_nat_injective.eq_iff, forall_cube_append_iff,
    (equivFin Kt).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' ↦ by grind

/-- Equal tag consistency for finite rows has the specified valuation presentation bound. -/
theorem tag_consistency_bound_holds : HasTagConsistencyPresentation := by
  intro ι J Kt Kv _ _ _ σ tag val hcard ht hv
  obtain ⟨Θ, hΘ, e⟩ := has_global_tag_consistency_presentation ι J Kt Kv σ 0 Fin.elim0 tag val hcard ht hv
  refine valuation_presentation_mono_size (valuation_presentation_congr (valuation_presentation_reindex (translation_presentation_to_local hΘ) Prod.snd) fun x ↦ by simp [e _ fun _ i ↦ i.elim0]) $ by simp
end

section
open W Comp Comp.DependsOnSingleBit Sum Function ZMod Fintype
variable [Val]

/-- Addition of two binary numbers and a carry bit admits a valuation presentation of size at most six times the width plus one. -/
lemma presentation_binary_add_with_carry (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, DependsOnSingleBit (a · i)) → (∀ i, DependsOnSingleBit (b · i)) → (∀ i, DependsOnSingleBit (c · i)) → DependsOnSingleBit ci →
    HasValuationPresentation (6 * n + 1) fun x ↦ unitStep (binaryDigitsToNat (c x) = binaryDigitsToNat (a x) + binaryDigitsToNat (b x) + (ci x).val) := by
  induction n
  exact fun _ _ _ h ↦ by
    simpa [binary_digits_to_nat_eq_sum] using presentation_ternary_predicate h h h fun i _ _ ↦ 0 = i.val
  rename_i n ih
  intro ι a b _ ci ha hb hc hi
  have v t := @quadraticEnergyBound (ι ⊕ Bool) $ inr t
  -- The two witness bits store the XOR of the low input bits and the carry into the tail.
  have low := v false
  have carry := v true
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator
    (presentation_ternary_predicate low (reindexSubspace (ha 0) inl) (reindexSubspace (hb 0) inl) fun y p q ↦ y = p + q)
    $ presentation_and_indicator (presentation_ternary_predicate low carry (reindexSubspace (ha 0) inl)
       fun y z p ↦ y = 0 → z = p)
    $ presentation_and_indicator (presentation_ternary_predicate low carry (reindexSubspace hi inl)
       fun y z i ↦ y = 1 → z = i)
    $ presentation_and_indicator (presentation_ternary_predicate (reindexSubspace (hc 0) inl) low (reindexSubspace hi inl)
       fun r y i ↦ r = y + i)
    $ ih (fun i ↦ reindexSubspace (ha i.succ) inl) (fun i ↦ reindexSubspace (hb i.succ) inl)
      (fun i ↦ reindexSubspace (hc i.succ) inl) carry)
    (fun x t ↦ cond t (if a x 0 = b x 0 then a x 0 else ci x) $ a x 0 + b x 0)
    fun x u ↦ ?_) $ by
      simp
      omega
  simp [funext_iff, binary_digits_to_nat_eq_sum, Fin.sum_univ_succ, pow_succ, ← mul_assoc, ← sum_mul]
  eta_reduce
  simp only [← (val_injective 2).eq_iff, ZMod.val]
  grind

def centeredFiberComparison {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma prefix_selected_count_at_card {J : Type} [Fintype J] (S : J → Prop) : centeredFiberComparison S (card J) = #{j | S j} := by
  simp [centeredFiberComparison]

/-- Checking all selected prefix counts admits a valuation presentation bounded by the number and bit width of the count registers. -/
lemma presentation_prefix_selected_counts {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, DependsOnSingleBit (act · j))
    (hr : ∀ t k, DependsOnSingleBit (r · t k)) :
    HasValuationPresentation ((card J + 1) * (6 * w + 1)) fun x ↦
      unitStep (∀ t, binaryDigitsToNat (r x t) = centeredFiberComparison (act x · = 1) t) := by
  let e := (equivFin J).symm
  have z (_ : Fin w) := @const ι _ 0
  refine (presentation_and_indicator
    (presentation_binary_add_with_carry w z z (hr 0) $ const 0)
    $ presentation_forall_indicator fun t ↦ presentation_binary_add_with_carry w (hr t.castSucc)
      z (hr t.succ) $ ha $ e t).mono (by
        simp
        grind) fun x ↦ prop_indicator_congr_iff ?_
  set c := centeredFiberComparison (act x · = 1)
  have step (t : Fin $ card J) : c (t + 1) = c t + (act x $ e t).val := by
    simp only [c, centeredFiberComparison, card_filter]
    rw [← sum_ite_eq' (e t) fun j ↦ (act x j).val, ← sum_add_distrib]
    congr 1
    funext j
    grind [Equiv.eq_symm_apply, Fin.ext_iff, val_lt, val_eq_one]
  have z0 : c 0 = 0 := by simp [c, centeredFiberComparison]
  simp [binary_digits_to_nat_eq_sum, -sum_eq_zero_iff]
  constructor
  · intro _ t
    induction t using Fin.induction
    all_goals grind
  intro h
  simp [h, step, z0]

/-- Bounded valuation presentations satisfy the uniform gate overhead bound. -/
theorem valuation_gate_bound_holds : HasValuationGatePresentation := has_valuation_gate_presentation
/-- Stable compaction of selected rows with zero padding satisfies the uniform valuation presentation bound. -/
theorem has_active_compaction_presentation : HasActiveCompactionPresentation := by
  rintro ι J K _ _ σ (_ | n) act val out h ha hv ho
  exact valuation_presentation_congr valuation_presentation_const_one fun _ ↦ by simp
  let N := Fin (n + 1)
  let B := Fin (card J + 1) × Fin σ ⊕ N
  -- The second half of each tag encodes none for active and output rows, or some j for inactive row j.
  obtain ⟨code⟩ : Nonempty (Option J ↪ BinaryCube σ) := nonempty_of_card_le $ by
    simp
    omega
  have v p := @quadraticEnergyBound (ι ⊕ B) $ inr p
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator
    (presentation_and_indicator
      (presentation_prefix_selected_counts (fun j ↦ reindexSubspace (ha j) inl) fun t k ↦ v $ inl (t, k))
      $ presentation_forall_indicator fun i : N ↦ presentation_binary_lt_with_tie σ
        (fun k ↦ const $ natToBinaryDigits σ i k) (fun k ↦ v $ inl (Fin.last _, k)) (const 0) $ v $ inr i)
    $ presentation_and_indicator
      (presentation_forall_indicator fun p : N × K ↦ presentation_ternary_predicate (v $ inr p.1)
        (reindexSubspace (ho p.1 p.2) inl) (v $ inr p.1) fun f o _ ↦ f ≠ 1 → o = 0)
      $ tag_consistency_bound_holds _ _ _ _ σ
        (fun y ↦ elim (fun j ↦ elim (fun k ↦ y $ inr $ inl ((equivFin J j).castSucc, k))
          (code $ if act (y ∘ inl) j = 1 then none else some j))
          fun i : N ↦ elim (natToBinaryDigits σ i) $ code none)
        (fun y ↦ elim (val $ y ∘ inl) $ out (y ∘ inl))
        (by simpa [N]) (by
          rintro (j | i) (k | k)
          exacts [v _,
            (reindexSubspace (ha j) inl).map fun a ↦ code (if a = 1 then none else some j) k, const _, const _])
        (by
          rintro (j | i) k
          exacts [reindexSubspace (hv j k) _, reindexSubspace (ho i k) _]))
    (fun x ↦
      let c := centeredFiberComparison (act x · = 1)
      elim (fun p ↦ natToBinaryDigits σ (c p.1) p.2) fun i ↦ unitStep $ i.val < c (card J))
    fun x b ↦ ?_) $ by
      simp [B, N]
      grind
  simp [elim_eq_iff]
  set S := (act x · = 1)
  have dc t := @binary_digits_to_nat_of_nat σ (centeredFiberComparison S t) $ (card_le_univ _).trans_lt $ by omega
  have di (i : N) := @binary_digits_to_nat_of_nat σ i $ by omega
  refine (and_congr_left' ?_).trans $ and_congr_right fun h ↦ ?_
  simp [B, funext_iff, bit_eq_indicator_iff_one_iff, di]
  simp [← funext_iff, ← binary_digits_to_nat_injective.eq_iff, dc]
  simp +contextual [funext_iff]
  subst b
  have rank j : centeredFiberComparison S (equivFin J j) = endomorphismRank S j := rfl
  simp [rank, ← binary_digits_to_nat_injective.eq_iff, di,
    prefix_selected_count_at_card, split_indicator_eq_one_iff]
  have ge := @select_active_value_eq_zero_of_card_le _ _ _ _ _ S (val x)
  simp [funext_iff] at ge
  constructor
  intro _ i
  have := @exists_selected_index_of_rank_lt_card _ _ _ S i
  grind [select_active_value_at_rank]
  intro H
  simp [H]
  grind [select_active_value_at_rank, eq_of_selected_rank_eq]

/-- There is a size bounded translation invariant presentation programmable to realize every sign presentation in the given budget. -/
theorem has_universal_translation_presentation : HasUniversalTranslationPresentation := by
  intro P _ T s σ hs hT
  let I := Fin (s + 1)
  let Q := I × Option (Fin 3)
  let R := (Fin 3 → F) × SignType
  -- The extra input supplies zero even when there are no input or auxiliary names.
  let U := Unit ⊕ P
  obtain ⟨_, hc, ht⟩ := has_global_tag_consistency_presentation
    (((Fin T ⊕ I × R ⊕ (Q ⊕ U) × Fin (σ + T)) ⊕ P) ⊕ Q)
    _ _ Unit (σ + 2) T (inl ∘ inl ∘ inl)
    (fun w j k ↦ w $ inl $ inl $ inr $ inr (j, k))
    (fun w j _ ↦ elim (w ∘ inr) (elim 0 (w ∘ inl ∘ inr)) j)
    (by
      simp [Q, I, U, pow_add]
      omega) (fun _ _ ↦ quadraticEnergyBound _) fun j _ ↦ by
      rcases j with q | i | p
      exacts [quadraticEnergyBound _, const 0, quadraticEnergyBound _]
  refine ⟨_, inferInstance, _, ?_,
    translation_presentation_rules_hold.mono (translation_presentation_sum_bits
      $ translation_presentation_mul hc $ translation_presentation_rules_hold.loc $ presentation_prod_uniform_size fun i ↦
        presentation_prod_uniform_size fun r : R ↦ presentation_gated_local_relation
          (quadraticEnergyBound $ inl $ inl $ inr $ inl (i, r))
          (elim (fun t ↦ inr (i, some t)) fun _ ↦ inr (i, none))
          $ inl fun y ↦ if y = r.1 then r.2 else 1) ?_, ?_⟩
  rotate_right
  rintro _ ⟨A, C, _, _, arg, rel, ha, hc, hΦ⟩
  let G := BinaryCube T
  obtain ⟨e⟩ : Nonempty (A ↪ G × I) := nonempty_of_card_le $ by
    simp [G, I]
    grind
  obtain ⟨f⟩ : Nonempty (C ↪ G × I) := nonempty_of_card_le $ by
    simp [G, I]
    grind
  obtain ⟨code⟩ : Nonempty (G × U ⊕ A ↪ BinaryCube (σ + T)) := nonempty_of_card_le $ by
    simp [G, U, pow_add]
    nlinarith [Nat.zero_le $ 2 ^ T]
  -- Use none for auxiliary names and some t for the arguments of each relation.
  let nm : G × Q → G × U ⊕ A := fun ⟨g, i, o⟩ ↦ o.elim (extend e inr ofNonempty (g, i))
    fun t ↦ extend f (fun c ↦ (arg c $ inl t).map (Prod.map id inr) id) ofNonempty (g, i)
  -- Unused relation slots contribute a factor of one.
  let ρ := extend f (elim id nofun ∘ rel) 1
  refine ⟨fun g ↦ elim g $ elim (fun ⟨i, y, r⟩ ↦ unitStep $ ρ (g, i) y = r) fun ⟨j, k⟩ ↦
    code (elim (curry nm g) (inl ∘ Prod.mk g) j) k, fun x ↦ ?_⟩
  rw [hΦ, ← sum_prod_function_curry]
  let v (p : G × U) := elim (0 : Unit → F) (x p.1) p.2
  let n i : G × Q := ((e i).1, (e i).2, none)
  have hn i : nm (n i) = inr i := by simp [n, nm, e.injective.extend_apply]
  symm
  refine sum_of_injective (fun a j ↦ elim v a $ nm j) (fun a b h ↦
    funext fun i ↦ by simpa [hn] using congrFun h $ n i) _ _ (fun u hu ↦ ?_) fun a ↦ ?_
  rw [ht _ fun _ _ ↦ rfl, prop_indicator_eq_zero_of_not, zero_mul]
  intro h
  simp [funext_iff, comp_def] at h
  refine hu ⟨u ∘ n, funext fun j ↦ ?_⟩
  cases hj : nm j <;> simp [v] <;> grind
  rw [ht _ fun _ _ ↦ rfl, prop_indicator_eq_one_of, one_mul]
  simp [R, ValuationLocalRelation.ev, prod_prod_type, split_indicator_eq_one_iff, apply_ite]
  rw [← prod_prod_type']
  refine prod_of_injective f f.injective _ _ (fun i hi ↦ by simp [ρ, extend_apply' _ _ _ hi]) fun c ↦ ?_
  simp [v, ρ, nm, f.injective.extend_apply, elim_map]
  rcases rel c with r | ⟨⟨⟩, _⟩
  rfl
  simp [funext_iff, comp_def, v]
  grind
  all_goals
    simp [Q, U, I, show card R = 24 from rfl]
    grind

/-- Provides the operations used to extend a local construction and preserve its structural conditions. -/
theorem extensionRules : TranslationPresentationRules := translation_presentation_rules_hold
end

section
variable [Val]
variable {ι κ : Type} {s s' : ℕ}

lemma presentation_sign_map_comp_single_bits {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, DependsOnSingleBit (g · k))
    (Φ : (K → F) → ValuationLaurentAlgebra) (hΦ : ∀ x, IsSignValue (Φ x) := by prove_sign_value) :
    HasValuationPresentation (8 * 2 ^ card K) fun x ↦ Φ (g x) :=
  (exists_presentation_of_finite_sign_map K Φ hΦ).comp hg
lemma presentation_bit_tuple_eq {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, DependsOnSingleBit (f · k))
    (hg : ∀ k, DependsOnSingleBit (g · k)) :
    HasValuationPresentation (card K) fun x ↦ unitStep (f x = g x) :=
  (presentation_forall_indicator fun k ↦ presentation_ternary_predicate (hf k) (hg k) (hf k) fun a b _ ↦ a = b).mono (by simp)
    fun x ↦ prop_indicator_congr_iff funext_iff.symm
lemma binary_value_eq_low_bit_add_double {n} (c : Fin (n + 1) → F) : binaryDigitsToNat c = (c 0).val + 2 * binaryDigitsToNat fun i ↦ c i.succ := by
  simp [binary_digits_to_nat_eq_sum, Fin.sum_univ_succ, pow_succ, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring
lemma eq_nat_to_binary_digits_of_value_eq {n k} {a : Fin n → F} (h : binaryDigitsToNat a = k) : a = natToBinaryDigits n k :=
  h ▸ binary_digits_to_nat_injective (binary_digits_to_nat_of_nat $ binary_digits_to_nat_lt_two_pow a).symm

/-- Truncates or zero extends a bit tuple to the requested length. -/
def zeroPadBits {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma binary_value_zero_pad {n w} (h : n ≤ w) (a : Fin n → F) : binaryDigitsToNat (zeroPadBits w a) = binaryDigitsToNat a := by
  simp only [binary_digits_to_nat_eq_sum]
  symm
  refine sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  intro j hj
  have h' : ¬j < n := fun l ↦ hj ⟨⟨j, l⟩, rfl⟩
  simp [zeroPadBits, h']
  intro i
  simp [zeroPadBits]
lemma single_bit_zero_pad [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, DependsOnSingleBit (a · i)) (i) :
    DependsOnSingleBit fun x ↦ zeroPadBits w (a x) i := by
  unfold zeroPadBits
  exact single_coord_dite (fun _ ↦ h _) fun _ ↦ const 0

/-- Substituting bounded naturals into a predicate presentation can be implemented with their binary graph and the stated auxiliary bit cost. -/
lemma presentation_elim_encoded_naturals {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (statusFlagWeight : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : HasValuationPresentation s fun x : ι ⊕ G × Fin w → F ↦
      unitStep (∀ g, binaryDigitsToNat (fun i ↦ x (.inr (g, i))) = v (fun i ↦ x (.inl i)) g))
    (h' : HasValuationPresentation s' fun x : ι ⊕ G × Fin w → F ↦
      unitStep (p (fun i ↦ x (.inl i)) fun g ↦ binaryDigitsToNat fun i ↦ x (.inr (g, i)))) :
    HasValuationPresentation (card G * w + (s + s')) fun x ↦ unitStep (p x (v x)) := by
  have hv' x g := binary_digits_to_nat_of_nat $ statusFlagWeight x g
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator h h') (fun x q ↦ natToBinaryDigits w (v x q.1) q.2) fun x b ↦ ?_) $ by simp
  refine (and_congr_left' ⟨fun hb ↦ funext fun q ↦ congrFun (eq_nat_to_binary_digits_of_value_eq $ hb q.1) q.2,
    by
      rintro rfl g
      exact hv' x g⟩).trans $ and_congr_right ?_
  rintro rfl
  simp [hv']

/-- Validating a batch of lookups in a finite binary table has a valuation presentation controlled by tag consistency. -/
lemma presentation_batched_lookup [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, DependsOnSingleBit (a · j k)) (ho : ∀ j k, DependsOnSingleBit (o · j k))
    (hg : ∀ j k, DependsOnSingleBit (g · j k)) :
    HasValuationPresentation (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x ↦ unitStep (∀ j, o x j = g x (a x j)) := by
  refine (tag_consistency_bound_holds ι (J ⊕ (K1 → F)) K1 K2 σ (fun x ↦ elim (a x) id)
    (fun x ↦ elim (o x) $ g x) (by simpa using h)
    (by
      rintro (j | y) k
      exacts [ha j k, const _])
    $ by
      rintro (j | y) k
      exacts [ho j k, hg y k]).mono (by simp)
    fun x ↦ prop_indicator_congr_iff ⟨fun H j ↦ H (.inl j) (.inr $ a x j) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp_all

/-- A cardinality bound on the indices selected by single bit functions admits the stated valuation presentation. -/
lemma presentation_selected_card_le {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, DependsOnSingleBit (act · j)) (shift_scale_tendsto_atTop : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    HasValuationPresentation (20 * (card J + 1) * (w + 1)) fun x ↦ unitStep (centeredFiberComparison (act x · = 1) (card J) ≤ n) := by
  refine valuation_presentation_mono_size (presentation_elim_encoded_naturals
    (v := fun x (t : Fin $ card J + 1) ↦ centeredFiberComparison (act x · = 1) t)
    (p := fun _ c ↦ c (Fin.last _) ≤ n)
    (fun _ _ ↦ (card_le_univ _).trans_lt shift_scale_tendsto_atTop)
    (presentation_prefix_selected_counts (fun j ↦ (ha j).reindexSubspace inl)
      fun _ _ ↦ quadraticEnergyBound _)
    $ valuation_presentation_congr (presentation_binary_lt_with_tie (w + 1)
      (fun k ↦ quadraticEnergyBound $ inr (Fin.last _, k))
      (fun k ↦ const $ natToBinaryDigits (w + 1) n k)
      (const 1) $ const 1) fun x ↦ by
        simp [binary_digits_to_nat_of_nat hn, ← le_iff_lt_or_eq]) $ by
    simp
    nlinarith

lemma presentation_quaternary_bit_predicate {ι : Type} {a b c e : (ι → F) → F} (ha : DependsOnSingleBit a) (hb : DependsOnSingleBit b) (hc : DependsOnSingleBit c) (he : DependsOnSingleBit e)
    (p : F → F → F → F → Prop) : HasValuationPresentation 128 fun x ↦ unitStep (p (a x) (b x) (c x) (e x)) :=
  valuation_presentation_mono_size (presentation_sign_map_comp_single_bits
    (g := fun x ↦ ![a x, b x, c x, e x])
    (by
      intro i
      fin_cases i <;> assumption)
    fun y ↦ unitStep (p (y 0) (y 1) (y 2) $ y 3)) $ by simp
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma select_active_value_congr (h : ∀ j, S j → v j = v' j) : selectActiveValue S v = selectActiveValue S v' := by
  funext i
  unfold selectActiveValue
  split_ifs with hi
  exact h _ hi.choose_spec.1
  rfl
lemma select_active_value_apply {K : Type} (v : J → K → F) (i k) : selectActiveValue S v i k = selectActiveValue S (v · k) i := by
  unfold selectActiveValue
  split_ifs <;> rfl
lemma binary_indicator_eq_one_iff {p : Prop} : (unitStep p : F) = 1 ↔ p :=
  bit_eq_indicator_iff_one_iff.1 rfl
end
lemma extend_zero_eq_iff_of_embedding {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = extend s g 0 b) ↔ ∀ a, f a = g a := by
  simpa only [← funext_iff] using (extend_injective s.injective 0).eq_iff
lemma single_bit_extend_zero_reindex {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    DependsOnSingleBit fun x : ι → F ↦ Function.extend s (fun a ↦ x (r a)) 0 b := by
  unfold extend
  exact single_coord_dite (fun _ ↦ quadraticEnergyBound _) fun _ ↦ const 0

lemma presentation_fix_left_bits {D : Type} {Φ : (D ⊕ ι → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) (d : D → F) :
    HasValuationPresentation (s + 2) fun x ↦ Φ (Sum.elim d x) := by
  have u := quadraticEnergyBound (ι := ι ⊕ Unit) $ .inr ()
  refine (presentation_sum_auxiliary_bits $ (presentation_ternary_predicate u u u
    fun a _ _ ↦ a = 0).mul $ h.comp (g := fun y : ι ⊕ Unit → F ↦ elim d fun i ↦ y $ .inl i)
      $ by
        rintro (j | i)
        exacts [const _, quadraticEnergyBound _]).mono
    (by
      simp
      omega) fun x ↦ ?_
  exact (sum_equiv (Equiv.funUnique Unit F) _ (fun c ↦ unitStep (c = 0) * Φ (elim d x))
    fun _ ↦ rfl).trans $ by simp

/-- Every fixed power of an affine function of a natural number is eventually bounded by the corresponding power of two. -/
lemma eventually_affine_pow_le_two_pow (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine ⟨N + κ + 2, fun b hb ↦ ?_⟩
  have h1 := (div_lt_one $ by positivity).1 $ hN b $ by omega
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith
  exact (Nat.pow_le_pow_left h3 a).trans $ by
    rw [← pow_mul]
    exact_mod_cast h1.le

lemma val_field_bit_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma presentation_ite_single_bit {Φ Ψ : (ι → F) → ValuationLaurentAlgebra} {b : (ι → F) → F} (hb : DependsOnSingleBit b) (h : HasValuationPresentation s Φ) (h' : HasValuationPresentation s' Ψ) :
    HasValuationPresentation (10 * s + 10 * s') fun x ↦ if b x = 1 then Φ x else Ψ x := by
  refine ((valuation_gate_bound_holds _ _ _ _ hb h).mul $ valuation_gate_bound_holds _ _ _ _ (hb.map (· + 1)) h').mono le_rfl fun x ↦ ?_
  rcases val_field_bit_eq_zero_or_one (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma ite_indicator_eq_indicator_conditions (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then unitStep p else unitStep q : ValuationLaurentAlgebra) = unitStep ((c → p) ∧ (¬ c → q)) := by
  by_cases c <;> simp [*]
lemma presentation_sign_map_of_coord_bound {A : ℕ} {Φ : (ι → F) → ValuationLaurentAlgebra} (h : DependsOnAtMostCoordinates A Φ) (hΦ : ∀ x, IsSignValue (Φ x) := by prove_sign_value) :
    HasValuationPresentation (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, hDeterminedBySelectedCoords⟩ := h
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_sign_map_comp_single_bits (K := S)
    (g := fun (x : ι → F) k ↦ x k) (fun k ↦ quadraticEnergyBound _)
    (fun y ↦ Φ fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else 0) fun y ↦ hΦ _)
      fun x ↦ hDeterminedBySelectedCoords x _ fun i hi ↦ by simp [hi]) $ mul_le_mul_left 8 $ Nat.pow_le_pow_right two_pos $ by simpa using hS
lemma sum_zero_padded_bits_eq {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → ValuationLaurentAlgebra) :
    ∑ y, unitStep (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_padded_assignments_eq 0 e e.injective fun y ↦ H $ extend e y 0]
  refine sum_congr rfl fun y _ ↦ ?_
  unfold unitStep
  split_ifs with hy
  congr 2
  funext b
  by_cases hb : ∃ a, e a = b
  obtain ⟨a, rfl⟩ := hb
  rw [e.injective.extend_apply]
  simp [extend_apply' _ _ _ hb, hy b hb]
  simp
def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def subspaceRank (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_assignments_sum_split {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → ValuationLaurentAlgebra) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) :=
  sum_function_on_sum_type f
end

section
variable [V : Val]
namespace BinaryCountingPresentations

lemma presentation_binary_value_eq {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, DependsOnSingleBit (a · i)) (hb : ∀ i, DependsOnSingleBit (b · i)) : HasValuationPresentation (m + n) fun x ↦ unitStep (binaryDigitsToNat (a x) = binaryDigitsToNat (b x)) := by
  refine (presentation_bit_tuple_eq (single_bit_zero_pad (w := m + n) ha) $ single_bit_zero_pad hb).mono (by simp) fun x ↦ prop_indicator_congr_iff ?_
  rw [← binary_digits_to_nat_injective.eq_iff, binary_value_zero_pad $ Nat.le_add_right m n, binary_value_zero_pad $ Nat.le_add_left n m]

omit V in
lemma sum_binary_values_lt_pow_of_card_le {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, binaryDigitsToNat (a j) < 2 ^ (v + n) := by
  rw [pow_add, mul_comm]
  refine (sum_le_card_nsmul _ _ (2 ^ v - 1) fun j _ ↦ Nat.le_sub_one_of_lt
    (binary_digits_to_nat_lt_two_pow _)).trans_lt ?_
  exact (mul_le_mul_right _ h).trans_lt
    (mul_lt_mul_of_pos_left (Nat.sub_one_lt $ by positivity) $ by positivity)
/-- A sum of at most a power of two binary integers admits a common bounded size presentation using balanced summation. -/
lemma exists_balanced_binary_sum_presentation {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, DependsOnSingleBit (a · j i)) → (∀ i, DependsOnSingleBit (o · i)) →
      HasValuationPresentation s fun x ↦ unitStep (binaryDigitsToNat (o x) = ∑ j ∈ S, binaryDigitsToNat (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho ↦ ?_⟩
    simp [Nat.le_one_iff_eq_zero_or_eq_one, card_eq_one] at hS
    obtain rfl | ⟨j, rfl⟩ := hS
    exact (presentation_binary_value_eq (b := fun _ ↦ (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x ↦ by simp [binary_digits_to_nat_eq_sum]
    exact (presentation_binary_value_eq ho (ha j)).mono (by omega) fun x ↦ by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho ↦ ?_⟩
    obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (min_le_right (2 ^ n) #S)
    -- Each half fits in v + n bits. Pad both partial sums for the final carry.
    let H b := cond b (S \ A) A
    have hH (b) : #(H b) ≤ 2 ^ n := by
      rw [pow_succ] at hS
      cases b <;> simp [H, card_sdiff_of_subset hA, hc]; omega
    refine (presentation_elim_encoded_naturals (v := fun x b ↦ ∑ j ∈ H b, binaryDigitsToNat (a x j))
      (p := fun x c ↦ binaryDigitsToNat (o x) = c true + c false) (fun x b ↦ sum_binary_values_lt_pow_of_card_le (hH b) _)
      (presentation_forall_indicator fun b ↦ ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x ↦ a fun i ↦ x $ .inl i)
        (fun x i ↦ x $ .inr (b, i)) (hH b) (fun j i ↦ (ha j i).reindexSubspace inl) fun i ↦ quadraticEnergyBound _)
      (valuation_presentation_congr (presentation_binary_add_with_carry (v + (n + 1)) (a := fun x ↦ zeroPadBits _ fun i ↦ x $ .inr (true, i))
        (b := fun x ↦ zeroPadBits _ fun i ↦ x $ .inr (false, i)) (single_bit_zero_pad fun _ ↦ quadraticEnergyBound _) (single_bit_zero_pad fun _ ↦ quadraticEnergyBound _)
        (fun i ↦ (ho i).reindexSubspace inl) $ const 0) fun x ↦ ?_)).mono (by simp) fun x ↦ by simp [H, sum_sdiff hA]
    simp [binary_value_zero_pad]

variable {ι J : Type} [Nonempty ι] [Fintype J]

/-- A finite sum of binary integers has a valuation presentation linear in the number and size of the inputs and the output width. -/
lemma presentation_fintype_binary_sum {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnSingleBit (a · j i))
    (ho : ∀ i, DependsOnSingleBit (o · i)) :
    HasValuationPresentation (45 * (card J * (v + 1)) + w) fun x ↦ unitStep (binaryDigitsToNat (o x) = ∑ j, binaryDigitsToNat (a x j)) := by
  cases isEmpty_or_nonempty J
  exact (presentation_binary_value_eq (b := fun _ ↦ (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x ↦ by simp [binary_digits_to_nat_eq_sum]
  let n := Nat.clog 2 (card J)
  have h1 : card J ≤ 2 ^ n := Nat.le_pow_clog one_lt_two _
  obtain ⟨s, hs, ht⟩ := exists_balanced_binary_sum_presentation (J := J) (v := v) n
  refine (presentation_elim_encoded_naturals (v := fun x _ ↦ ∑ j, binaryDigitsToNat (a x j))
    (p := fun x c ↦ binaryDigitsToNat (o x) = c ()) (fun x _ ↦ sum_binary_values_lt_pow_of_card_le h1 _)
    (presentation_forall_indicator fun b ↦ ht univ (ι ⊕ Unit × Fin (v + n)) (fun x ↦ a fun i ↦ x $ .inl i)
      (fun x i ↦ x $ .inr (b, i)) h1 (fun j i ↦ (ha j i).reindexSubspace inl) fun i ↦ quadraticEnergyBound _)
    (presentation_binary_value_eq (fun i ↦ (ho i).reindexSubspace inl) fun i ↦ quadraticEnergyBound (inr ((), i)))).mono ?_ fun x ↦ rfl
  simp
  nlinarith [mul_le_mul_right (15 * (v + 1)) $ pow_clog_bound $ card_pos (α := J)]

omit V [Nonempty ι] in
lemma normalized_weight_le (a : J → F) : wt a ≤ card J := card_le_univ _

lemma presentation_weight {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, DependsOnSingleBit (a · j))
    (ho : ∀ i, DependsOnSingleBit (o · i)) : HasValuationPresentation (90 * card J + w) fun x ↦ unitStep (binaryDigitsToNat (o x) = wt (a x)) :=
  (presentation_fintype_binary_sum (a := fun x j (_ : Fin 1) ↦ a x j) (fun j _ ↦ ha j) ho).mono (by omega) fun x ↦ by
    rw [wt, card_filter]
    congr 2
    exact sum_congr rfl fun j _ ↦ by
      rcases val_field_bit_eq_zero_or_one (a x j) with e | e <;> simp [e, binary_digits_to_nat_eq_sum, ZMod.val_one]

/-- Gives the predecessor of a finite index, with zero fixed. -/
def finPredSaturating {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, by omega⟩

/-- An initial segment of true bits is characterized by predecessor closure and the stated weight conditions. -/
lemma prefix_bits_iff_left_closed_and_weight {n N : ℕ} (o : Fin n → F) : (∀ j, o j = unitStep (j.1 < N)) ↔
    (∀ j, o j = 1 → o (finPredSaturating j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [bit_eq_indicator_iff_one_iff]
  have key : (∀ j, o j = 1 → o (finPredSaturating j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j ↦ by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi ↦ ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) $ h _ hi]
  constructor
  intro h
  simp [h, wt, card_filter_val_lt, finPredSaturating]
  grind
  rintro ⟨mono, h1, h2⟩ j
  grind [key mono j]
end BinaryCountingPresentations
end

section
namespace BinaryCountingPresentations
variable {T : ℕ}

def toActionUnit (T i : ℕ) : BinaryCube T := fun j ↦ if j.1 = i then 1 else 0

/-- Iteratively adds the translate in the next basis direction to obtain partial cube sums. -/
def cubePartialSum (c : BinaryCube T → ℕ) : ℕ → BinaryCube T → ℕ
  | 0, g => c g
  | i + 1, g => cubePartialSum c i g + cubePartialSum c i (g + toActionUnit T i)

variable {c : BinaryCube T → ℕ} {m : ℕ}

lemma cube_partial_sum_le_pow_mul (h : ∀ g, c g ≤ m) : ∀ i g, cubePartialSum c i g ≤ 2 ^ i * m
  | 0, g => by simpa [cubePartialSum] using h g
  | i + 1, g => (add_le_add (cube_partial_sum_le_pow_mul h i g) (cube_partial_sum_le_pow_mul h i _)).trans_eq (by ring)

lemma sum_cube_partial_sum : ∀ i, ∑ g, cubePartialSum c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [cubePartialSum]
  | i + 1 => by
    simp only [cubePartialSum, sum_add_distrib]
    erw [Equiv.sum_comp (Equiv.addRight (toActionUnit T i)) (cubePartialSum c i), sum_cube_partial_sum i]
    ring

lemma cube_partial_sum_shift_invariant : ∀ i j, j < i → ∀ g, cubePartialSum c i (g + toActionUnit T j) = cubePartialSum c i g
  | 0, _, h, _ => by omega
  | i + 1, j, h, g => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    rw [cubePartialSum, cubePartialSum, cube_partial_sum_shift_invariant i j h, add_right_comm, cube_partial_sum_shift_invariant i j h]
    rw [cubePartialSum, cubePartialSum, add_assoc, show toActionUnit T j + toActionUnit T j = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _, add_zero, add_comm]

lemma cube_partial_sum_full_eq_total (g) : cubePartialSum c T g = ∑ g, c g := by
  have hc (x) : cubePartialSum c T x = cubePartialSum c T 0 := by
    simpa [unitStep] using @cube_function_eq_zero_vertex_of_invariant Val.elimChainWitness_empty T
      (fun y ↦ unitStep $ cubePartialSum c T y = cubePartialSum c T 0) (fun y i ↦ by
        rw [show Pi.single i 1 = toActionUnit T i by ext; simp [toActionUnit, Pi.single_apply, Fin.ext_iff, eq_comm], cube_partial_sum_shift_invariant T i i.2]) x
  simpa [hc, BinaryCube] using sum_cube_partial_sum (c := c) T

lemma cube_partial_sum_iff_recurrence (r : BinaryCube T → Fin (T + 1) → ℕ) : (∀ g i, r g i = cubePartialSum c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + toActionUnit T i) i.castSucc := by
  refine ⟨fun h g ↦ by simp [h, cubePartialSum], fun h g i ↦ ?_⟩
  induction i using Fin.induction generalizing g <;> simp_all [cubePartialSum]

end BinaryCountingPresentations
end

section
variable [Val] {ι : Type}

/-- Checking a finite sum of binary inputs against a binary output admits the stated linear valuation presentation bound. -/
lemma presentation_binary_sum [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnSingleBit (a · j i)) (ho : ∀ i, DependsOnSingleBit (o · i)) :
    HasValuationPresentation (300 * (card J + 1) * (w + 1)) fun x ↦ unitStep (binaryDigitsToNat (o x) = ∑ j, binaryDigitsToNat (a x j)) :=
  valuation_presentation_mono_size (BinaryCountingPresentations.presentation_fintype_binary_sum ha ho) (by nlinarith)
end

section
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

private lemma local_relation_bounds (f : ValuationLocalRelation) (hV : V.HasBoundedValuationTable D lo hi) (v) :
    radialNorm D (f.ev v) ≤ 2 ∧ HasValuationSupportIn lo hi (f.ev v) := by
  rcases f with f | c <;> simp [ValuationLocalRelation.ev]
  exact ⟨(IsSignValue.coe _).radial_norm_le_support_radius.trans one_le_two, (IsSignValue.coe _).support_in⟩
  split_ifs
  exact ⟨norm_signed_single_le_two $ (hV c.1).2.2 _, valuation_support_signed_single _ (hV c.1).1 (hV c.1).2.1⟩
  exact ⟨by norm_num, IsSignValue.trivialObject.support_in⟩

omit V in
private lemma radial_product_bound [Fintype ι] {f : ι → ValuationLaurentAlgebra} {b : ℝ}
    (h : ∀ i, radialNorm D (f i) ≤ b) : radialNorm D (∏ i, f i) ≤ b ^ card ι :=
  (valuation_radial_norm_prod_le _ _).trans
    ((prod_le_prod₀ (fun _ _ ↦ radial_norm_nonneg _ _) fun i _ ↦ h i).trans_eq $ by simp)
lemma HasValuationPresentation.radial_norm_le_support_radius {Φ : (ι → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) (hV : V.HasBoundedValuationTable D lo hi) (x) :
    radialNorm D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, (2 : ℝ) ^ card C := (valuation_radial_norm_sum_le _ _).trans <|
        sum_le_sum fun a _ ↦ radial_product_bound fun c ↦ (local_relation_bounds (rel c) hV _).1
    _ = 2 ^ (card A + card C) := by simp [ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma HasValuationPresentation.support_in {Φ : (ι → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) (hV : V.HasBoundedValuationTable D lo hi) (x) : HasValuationSupportIn lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  exact e x ▸ HasValuationSupportIn.joinVal fun a _ ↦ HasValuationSupportIn.finiteProduct fun c _ ↦ (local_relation_bounds (rel c) hV _).2

lemma presentation_hamming_weight_uniform [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, DependsOnSingleBit (a · j)) (ho : ∀ i, DependsOnSingleBit (o · i)) :
    HasValuationPresentation (1000 * (card J + w + 1)) fun x ↦ unitStep (binaryDigitsToNat (o x) = wt (a x)) :=
  valuation_presentation_mono_size (BinaryCountingPresentations.presentation_weight ha ho) (by omega)
lemma presentation_binary_sum_uniform_bound [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnSingleBit (a · j i)) (ho : ∀ i, DependsOnSingleBit (o · i)) :
    HasValuationPresentation (1000 * (card J * (v + 1) + w + 1)) fun x ↦ unitStep (binaryDigitsToNat (o x) = ∑ j, binaryDigitsToNat (a x j)) :=
  valuation_presentation_mono_size (BinaryCountingPresentations.presentation_fintype_binary_sum ha ho) (by nlinarith)
open BinaryCountingPresentations

/-- The total Hamming weight test on translated inputs admits the stated translation invariant presentation. -/
lemma presentation_cube_hamming_weight_le {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, DependsOnSingleBit (a · j)) (σ : ℕ)
    (shift_scale_tendsto_atTop : card J ≤ 2 ^ T) : HasTranslationValuationPresentation (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : BinaryCube T → ι → F ↦
      unitStep (∑ g, wt (a (x g)) ≤ σ) := by
  let w := 2 * T + 1
  let m := min σ (2 ^ w - 1)
  have hm : m < 2 ^ w := (min_le_right _ _).trans_lt (Nat.sub_one_lt $ by positivity)
  let B := Fin (T + 1) × Fin w
  have hR g i k :=
    quadraticEnergyBound (ι := BinaryCube T × (ι ⊕ B)) (g, .inr (i, k))
  refine translation_presentation_mono_congr (translation_presentation_sum_bits $ translation_presentation_prod_shifts $ presentation_and_indicator (presentation_weight (fun j ↦ (ha j).reindexSubspace fun i ↦ (0, .inl i)) $ hR 0 0) $ presentation_and_indicator (presentation_forall_indicator fun i : Fin T ↦
    presentation_binary_add_with_carry w (hR 0 i.castSucc) (hR (toActionUnit T i) i.castSucc)
      (hR 0 i.succ) $ const 0) (presentation_binary_lt_with_tie w (hR 0 (Fin.last T))
    (fun i ↦ const $ natToBinaryDigits w m i) (const 1) $ const 1)) ?_ fun x ↦ ?_
  simp [B, w]
  nlinarith
  simp [prod_prop_indicator, binary_digits_to_nat_of_nat hm, ← le_iff_lt_or_eq]
  let c := fun g ↦ wt (a $ x g)
  have hf (i : Fin $ T + 1) (g) : cubePartialSum c i g < 2 ^ w := by
    exact ((cube_partial_sum_le_pow_mul (fun g ↦ normalized_weight_le _) i g).trans $ Nat.mul_le_mul (Nat.pow_le_pow_right two_pos $ Nat.lt_succ_iff.1 i.2) shift_scale_tendsto_atTop).trans_lt (by rw [← pow_add, show w = 2 * T + 1 from rfl]; exact Nat.pow_lt_pow_right one_lt_two $ by omega)
  symm
  refine ValuationComparisonCircuits.sum_indicator_eq_left_apply (fun g (p : B) ↦ natToBinaryDigits w (cubePartialSum c p.1 g) p.2) fun b ↦ ⟨fun H ↦ ?_, ?_⟩
  have hr := (cube_partial_sum_iff_recurrence fun g i ↦ binaryDigitsToNat fun k ↦ b g (i, k)).2
    fun g ↦ ⟨(H g).1, (H g).2.1⟩
  refine ⟨funext fun g ↦ funext fun p ↦ congrFun (eq_nat_to_binary_digits_of_value_eq $ hr g p.1) p.2, ?_⟩
  simpa [hr, cube_partial_sum_full_eq_total] using (H 0).2.2.trans (min_le_left _ _)
  rintro ⟨rfl, hs⟩ g
  have hr (g) (i : Fin $ T + 1) := binary_digits_to_nat_of_nat (hf i g)
  have e := (cube_partial_sum_iff_recurrence _).1 hr g
  exact ⟨e.1, e.2, (hr g $ Fin.last T).trans_le $ le_min (by simpa [cube_partial_sum_full_eq_total]) $ Nat.le_sub_one_of_lt $ hf _ _⟩

/-- Converting a binary number to an initial segment indicator has a valuation presentation linear in the input and output widths. -/
lemma presentation_prefix_bits_uniform_bound [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, DependsOnSingleBit (a · i)) (ho : ∀ i, DependsOnSingleBit (o · i)) :
    HasValuationPresentation (1000 * (n + w + 1)) fun x ↦ unitStep (∀ j, o x j = unitStep (j.1 < binaryDigitsToNat (a x))) := by
  have c t := quadraticEnergyBound (ι := ι ⊕ Option (Fin $ n + w)) (.inr t)
  have ho' := fun j ↦ (ho j).reindexSubspace (inl : ι → ι ⊕ Option (Fin $ n + w))
  have ha' := single_bit_zero_pad (w := n + w) fun j ↦ (ha j).reindexSubspace (inl : ι → ι ⊕ Option (Fin $ n + w))
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator (presentation_and_indicator (presentation_weight ho' fun i ↦ c $ some i)
    (presentation_binary_lt_with_tie (n + w) (fun i ↦ c $ some i) ha' (const 0) $ c none))
    (presentation_and_indicator (presentation_forall_indicator fun j ↦ presentation_ternary_predicate (ho' j) (ho' $ finPredSaturating j) (ho' j) fun p q _ ↦ p = 1 → q = 1)
    (presentation_and_indicator (presentation_binary_lt_with_tie (n + w) (fun i ↦ c $ some i) ha' (const 1) $ const 1)
      (presentation_forall_indicator fun j ↦ presentation_ternary_predicate (c none) (ho' j) (ho' j) fun p q _ ↦ p = 1 → q = 1))))
    (fun x t ↦ t.elim (unitStep $ wt (o x) < binaryDigitsToNat (a x)) $ natToBinaryDigits (n + w) $ wt (o x)) fun x u ↦ ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((normalized_weight_le _).trans $ by simp).trans_lt Nat.lt_two_pow_self
  simp [binary_value_zero_pad $ Nat.le_add_left w n, ← le_iff_lt_or_eq, prefix_bits_iff_left_closed_and_weight]
  refine (and_congr_left' ⟨fun h ↦ funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [bit_eq_indicator_iff_one_iff.2 $ h.1 ▸ h.2, congrFun (eq_nat_to_binary_digits_of_value_eq h.1) i]
  all_goals rintro rfl; simp [binary_digits_to_nat_of_nat hlt, binary_indicator_eq_one_iff, imp_forall_iff]

namespace HasProgrammedValuationFamily
variable {Φ Ψ : I → (BinaryCube T → ι → F) → ValuationLaurentAlgebra}
lemma ofSubspaceFamily {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} (h : HasTranslationValuationPresentation s Θ) : HasProgrammedValuationFamily s 0 fun _ : I ↦ Θ :=
  ⟨Empty, inferInstance, _, fun _ _ ↦ nofun, by simp,
    translation_presentation_comp_single_bits (f := (· ∘ inr)) h fun i ↦ quadraticEnergyBound $ inr i, fun _ _ ↦ rfl⟩
lemma localExpansion {f : (ι → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s f) :
    HasProgrammedValuationFamily s 0 fun (_ : I) (x : BinaryCube T → ι → F) ↦ ∏ g, f (x g) :=
  ofSubspaceFamily (translation_presentation_mono_congr (translation_presentation_prod_shifts $ valuation_presentation_reindex h fun i ↦ ((0 : BinaryCube T), i)) le_rfl fun x ↦ by simp)
lemma mono (h : HasProgrammedValuationFamily s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : HasProgrammedValuationFamily s' α' Ψ :=
  let ⟨D, _, Θ, d, hD, hΘ, r⟩ := h; ⟨D, _, Θ, d, hD.trans b, translation_presentation_mono_congr hΘ a fun _ ↦ rfl, fun i x ↦ Eq.trans (r i x) $ e i x⟩
lemma reindexApproximation {I' : Type} (h : HasProgrammedValuationFamily s α Φ) (r : I' → I) : HasProgrammedValuationFamily s α fun i ↦ Φ (r i) :=
  let ⟨D, _, Θ, d, hD, hΘ, e⟩ := h; ⟨D, _, Θ, d ∘ r, hD, hΘ, fun i ↦ e $ r i⟩
lemma comp (h : HasProgrammedValuationFamily s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, DependsOnSingleBit (f · i)) :
    HasProgrammedValuationFamily s α fun i x ↦ Φ i fun g ↦ f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, translation_presentation_comp_single_bits (f := fun z ↦ elim (z ∘ inl) $ f $ z ∘ inr) hΘ ?_,
    fun i x ↦ r _ _⟩
  rintro (c | i)
  exacts [quadraticEnergyBound $ inl c, (hf i).reindexSubspace inr]
lemma reindexSubspace (h : HasProgrammedValuationFamily s α Φ) (r : ι → κ) : HasProgrammedValuationFamily s α fun i x ↦ Φ i fun g j ↦ x g (r j) :=
  h.comp (fun z j ↦ z $ r j) fun j ↦ quadraticEnergyBound (r j)
lemma mul (h : HasProgrammedValuationFamily s α Φ) (h' : HasProgrammedValuationFamily s' α' Ψ) : HasProgrammedValuationFamily (s + s') (α + α') fun i x ↦ Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, correctionSampleType, d', hD', hProgrammedTranslationPresentation, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g ↦ elim (d i g) $ d' i g, by rw [card_sum]; omega,
    translation_presentation_mul (translation_presentation_comp_single_bits (f := fun z ↦ elim (z ∘ inl ∘ inl) $ z ∘ inr) hΘ ?_)
      (translation_presentation_comp_single_bits (f := fun z ↦ elim (z ∘ inl ∘ inr) $ z ∘ inr) hProgrammedTranslationPresentation ?_),
    fun i x ↦ congrArg₂ (· * ·) (r i x) $ r' i x⟩
  all_goals rintro (c | j) <;> exact quadraticEnergyBound _
lemma finiteProduct {J : Type} [Fintype J] {Φ : J → I → (BinaryCube T → ι → F) → ValuationLaurentAlgebra} (h : ∀ j, HasProgrammedValuationFamily s α (Φ j)) :
    HasProgrammedValuationFamily (card J * s) (card J * α) fun i x ↦ ∏ j, Φ j i x := by
  have key (S : Finset J) : HasProgrammedValuationFamily (#S * s) (#S * α) fun i x ↦ ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (localExpansion $ valuation_presentation_const_one (s := 0)).mono (by simp) (by simp) fun _ _ ↦ by simp
    | @insert a S ha ih =>
      refine ((h a).mul ih).mono ?_ ?_ (fun i x ↦ by simp [ha]) <;> simp [ha, add_mul, add_comm]
  simpa using key univ
lemma joinVal [Fintype κ] {Φ : I → (BinaryCube T → ι ⊕ κ → F) → ValuationLaurentAlgebra} (h : HasProgrammedValuationFamily s α Φ) :
    HasProgrammedValuationFamily (card κ + s) α fun i x ↦ ∑ b : BinaryCube T → κ → F, Φ i fun g ↦ Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, translation_presentation_sum_bits $ translation_presentation_comp_single_bits (f := fun z ↦
    elim (z ∘ inl ∘ inl) $ elim (z ∘ inl ∘ inr) $ z ∘ inr) hΘ ?_,
    fun i x ↦ sum_congr rfl fun b _ ↦ r i _⟩
  rintro (c | i | k) <;> exact quadraticEnergyBound _
lemma programmed_presentation_fix_extra_bits [Fintype κ] {Φ : I → (BinaryCube T → ι ⊕ κ → F) → ValuationLaurentAlgebra} (h : HasProgrammedValuationFamily s α Φ) (c : I → BinaryCube T → κ → F) :
    HasProgrammedValuationFamily s (α + card κ) fun i x ↦ Φ i fun g ↦ Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g ↦ elim (d i g) $ c i g, by rw [card_sum]; omega,
    translation_presentation_comp_single_bits (f := fun z ↦
      elim (z ∘ inl ∘ inl) $ elim (z ∘ inr) $ z ∘ inl ∘ inr) hΘ ?_,
    fun i x ↦ r i _⟩
  rintro (a | i | k) <;> exact quadraticEnergyBound _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @HasProgrammedValuationFamily V _ _ _ s α Φ) : @HasProgrammedValuationFamily V' _ _ _ s α Φ :=
  let ⟨D, _, Θ, d, hD, hΘ, r⟩ := H; ⟨D, _, Θ, d, hD, hΘ.lift' h, r⟩
lemma sumCopyFamily [Fintype κ] (time_ge_ten_pow_eight : 10 ^ 8 ≤ T) {f : I → (BinaryCube T × κ → F) → ValuationLaurentAlgebra}
    (h : ∀ i, HasSignPresentation (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    HasProgrammedValuationFamily (x * T ^ 4) (x * T ^ 2) fun i (y : BinaryCube T → κ → F) ↦ f i fun p ↦ y p.1 p.2 := by
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    has_universal_translation_presentation κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i ↦ hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, translation_presentation_mono_congr hΘ ?_ fun _ ↦ rfl, hd⟩
  calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
    _ ≤ x * T ^ 2 := by nlinarith [mul_le_mul_left (x * T) $ show 600 ≤ T by omega]
  calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
    _ ≤ x * T ^ 4 := by nlinarith [mul_le_mul_left (x * T ^ 3) $ show 54000000 ≤ T by omega]
lemma gradeScalarEndomorphism [Fintype κ] (time_ge_ten_pow_eight : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (BinaryCube T → ι ⊕ κ → F) → ValuationLaurentAlgebra} (H : HasProgrammedValuationFamily s α Φ)
    (r : μ → ι) (G : I → (BinaryCube T × μ → F) → BinaryCube T × κ → F) (h : ∀ i, HasBitGraphPresentation (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : HasProgrammedValuationFamily (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y ↦ Φ i fun g ↦ Sum.elim (y g) fun k ↦ G i (fun p ↦ y p.1 (r p.2)) (g, k) := by
  refine ((((sumCopyFamily (κ := μ ⊕ κ) time_ge_ten_pow_eight
    (fun i ↦ valuation_presentation_reindex (V₀ := Val.elimChainWitness_empty) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2).reindexSubspace $ Sum.map r id).mul H).joinVal).mono (by omega) le_rfl
    fun i y ↦ (sum_congr rfl fun b _ ↦ ?_).trans (sum_indicator_eq_right_apply
      (fun g k ↦ G i (fun p ↦ y p.1 $ r p.2) (g, k)) fun b ↦ Φ i fun g ↦ elim (y g) $ b g)
  simp [funext_iff]
end HasProgrammedValuationFamily
end

section
attribute [local instance] Val.elimChainWitness_empty
/-- Stores a finite family of base gadgets with finite argument types over a common binary block dimension. -/
structure ValuationGadgetLibrary (l : ℕ) where
  gadgetIndex : Type
  ValuationRelationSlot : gadgetIndex → Type
  [finite_alphabet_instance : Fintype gadgetIndex] [alphabet_auxiliary_instance : ∀ k, Fintype (ValuationRelationSlot k)]
  base : ∀ k, (ValuationRelationSlot k → BinaryBlock l) → ValuationLaurentAlgebra
attribute [instance] ValuationGadgetLibrary.finite_alphabet_instance ValuationGadgetLibrary.alphabet_auxiliary_instance
/-- Identifies local factors allowed at the specified stage, including shifted and reindexed base gadgets where applicable. -/
def ValuationGadgetLibrary.IsAdmissibleLocalFactor {l} (𝓜 : ValuationGadgetLibrary l) (Λ : Type) (f : (Λ → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  ∃ (k : 𝓜.gadgetIndex) (arg : 𝓜.ValuationRelationSlot k → Option Λ) (sh : 𝓜.ValuationRelationSlot k → BinaryCube l),
    ∀ a, f a = 𝓜.base k fun r p ↦ (arg r).elim 0 a (p + sh r)
/-- Factors a function through a bounded number of bits whose graph has a bounded sign presentation. -/
def HasBoundedBitDecoder {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ HasBitGraphPresentation S μ
def IsSaturated {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace ValuationContraction
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def shiftedReference (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ HasBitGraphPresentation S μ
lemma shiftedReference.mono (h : shiftedReference M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : shiftedReference M' S' ν :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, dec, a.trans h1, b, valuation_presentation_mono_size c h2⟩
lemma shiftedReference.map (h : shiftedReference M S ν) (g : N → α) : shiftedReference M S fun ω ↦ g (ν ω) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, g ∘ dec, a, fun ω ↦ congrArg g $ b ω, c⟩
lemma shiftedReference.comp (h : shiftedReference M S ν) (r : R → R') : shiftedReference M S fun ω ↦ ν fun i ↦ ω (r i) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h
  ⟨I, i, fun ω ↦ μ fun j ↦ ω (r j), dec, a, fun _ ↦ b _, valuation_presentation_reindex c $ Sum.map r id⟩
lemma shiftedReference.const (n : N) : shiftedReference 1 0 fun _ : R → F ↦ n :=
  ⟨Empty, inferInstance, fun _ ↦ nofun, fun _ ↦ n, by simp, fun _ ↦ rfl,
    valuation_presentation_congr valuation_presentation_const_one fun _ ↦ prop_indicator_eq_one_of $ funext nofun⟩
lemma shiftedReference.commonRefinement {ν' : (R → F) → α} (h : shiftedReference M S ν) (h' : shiftedReference M' S' ν') :
    shiftedReference (M * M') (S + S') fun ω ↦ (ν ω, ν' ω) :=
  let ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  let ⟨I', _, μ', dec', h1', h2', h3'⟩ := h'
  ⟨I ⊕ I', inferInstance, fun ω ↦ elim (μ ω) $ μ' ω,
    fun b ↦ (dec $ b ∘ inl, dec' $ b ∘ inr), by simpa [pow_add] using Nat.mul_le_mul h1 h1', fun ω ↦ Prod.ext (h2 ω) $ h2' ω, valuation_presentation_congr (presentation_and_indicator (valuation_presentation_reindex h3 $ Sum.map id inl) $ valuation_presentation_reindex h3' $ Sum.map id inr)
      fun x ↦
      prop_indicator_congr_iff $ by simp [funext_iff, Sum.forall]⟩
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : ExpansionParameters (Fin z) z}
lemma contraction_budget_mono (h : c ≤ c') : Γ.expansionSizeBound c ≤ Γ.expansionSizeBound c' := expansion_size_mono h
lemma base_pow_le_contraction_budget : z ^ c ≤ Γ.expansionSizeBound c := base_pow_le_expansion_size
/-- Requires a bounded graph presentation for a code whose number of possible bit words is controlled by the alphabet power. -/
def HasSmallDecodedRange (Γ : ExpansionParameters (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := shiftedReference (z ^ (c + 2)) (Γ.expansionSizeBound c) ν
/-- Bounds both the code range and its graph presentation by the same expansion size budget. -/
def HasUniformDecoderBudget (Γ : ExpansionParameters (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := shiftedReference (Γ.expansionSizeBound c) (Γ.expansionSizeBound c) ν
lemma HasSmallDecodedRange.mono (h : HasSmallDecodedRange Γ c ν) (hc : c ≤ c') : HasSmallDecodedRange Γ c' ν := shiftedReference.mono h (base_pow_mono_exponent $ by omega) (contraction_budget_mono hc)
lemma HasUniformDecoderBudget.mono (h : HasUniformDecoderBudget Γ c ν) (hc : c ≤ c') : HasUniformDecoderBudget Γ c' ν := shiftedReference.mono h (contraction_budget_mono hc) (contraction_budget_mono hc)
lemma HasSmallDecodedRange.bounded_code_to_uniform_budget (h : HasSmallDecodedRange Γ c ν) : HasUniformDecoderBudget Γ (c + 2) ν := shiftedReference.mono h base_pow_le_contraction_budget (contraction_budget_mono $ by omega)
private lemma expansion_le_up : Γ.expansionSizeBound c ≤ (Γ.up c).expansionSizeBound 0 := by
  simp [ExpansionParameters.up, ExpansionParameters.expansionSizeBound]
lemma HasUniformDecoderBudget.up (h : HasUniformDecoderBudget Γ c ν) : HasUniformDecoderBudget (Γ.up c) 0 ν :=
  shiftedReference.mono h expansion_le_up expansion_le_up
lemma HasSmallDecodedRange.map (h : HasSmallDecodedRange Γ c ν) (g : N → α) : HasSmallDecodedRange Γ c fun ω ↦ g (ν ω) := shiftedReference.map h g
lemma HasSmallDecodedRange.congr (h : HasSmallDecodedRange Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : HasSmallDecodedRange Γ c ν' :=
  funext e ▸ h
lemma HasSmallDecodedRange.comp (h : HasSmallDecodedRange Γ c ν) (r : R → R') : HasSmallDecodedRange Γ c fun ω ↦ ν fun i ↦ ω (r i) := shiftedReference.comp h r
lemma HasSmallDecodedRange.const (n : N) : HasSmallDecodedRange Γ c fun _ : R → F ↦ n :=
  (shiftedReference.const n).mono (Nat.one_le_pow _ _ $ two_pos.trans_le hz.out) zero_le
lemma HasSmallDecodedRange.indexedSubspaceProduct [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, HasSmallDecodedRange Γ c (ν i)) :
    HasSmallDecodedRange Γ (card ι * (c + 2) + c) fun ω i ↦ ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k ↦ μ k.1 ω k.2, fun b i ↦ dec i fun a ↦ b ⟨i, a⟩,
    ?_, fun ω ↦ funext fun i ↦ h2 i ω, ?_⟩
  rw [card_sigma, ← prod_pow_eq_pow_sum]
  refine (prod_le_pow_card _ _ _ fun i _ ↦ h1 i).trans ?_
  rw [card_univ, ← pow_mul]
  exact base_pow_mono_exponent (by nlinarith)
  refine valuation_presentation_mono_size
    (valuation_presentation_congr (presentation_forall_indicator fun i ↦
      valuation_presentation_reindex (h3 i) $ Sum.map id (Sigma.mk i)) fun x ↦
      prop_indicator_congr_iff $ by simp [funext_iff, Sigma.forall]) ?_
  exact (mul_le_expansion_size _).trans (contraction_budget_mono $ by nlinarith)
lemma HasSmallDecodedRange.commonRefinement {ν' : (R → F) → α} (h : HasSmallDecodedRange Γ c ν) (h' : HasSmallDecodedRange Γ c' ν') :
    HasSmallDecodedRange Γ (2 + (c + c')) fun ω ↦ (ν ω, ν' ω) :=
  (shiftedReference.commonRefinement h h').mono (by rw [← pow_add]; exact base_pow_mono_exponent $ by omega) (add_le_expansion_size le_rfl le_rfl)

variable {B : Type} [Fintype B]

/-- Summands may read a whole block of bits. A missing input supplies zero. -/
lemma HasSmallDecodedRange.sumBits [Fintype ι] (h : HasSmallDecodedRange Γ c ν)
    (r : ι → B → Option R) (f : ι → N → (B → F) → ℕ)
    (hι : HasCardinalityPowerBound z c' ι) {m : ℕ} (hm : m ≤ z ^ c')
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    shiftedReference (2 * m) (Γ.expansionSizeBound (2 * c + 2 * c' + card B + 409)) fun ω ↦
      ∑ j, f j (ν ω) fun b ↦ (r j b).elim 0 ω := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  let w := Nat.log 2 m + 1
  have lt n b := (hw n b).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)
  have h2 : 2 ^ w ≤ 2 * m := (pow_succ' 2 _).trans_le (mul_le_mul_left _ $ Nat.pow_log_le_self 2 h0.ne')
  refine ⟨Fin w, inferInstance, _, binaryDigitsToNat, by simpa using h2,
    fun ω ↦ (binary_digits_to_nat_of_nat $ lt _ _).symm, ?_⟩
  have hg : HasBitGraphPresentation (Γ.expansionSizeBound c) fun x : R ⊕ Fin w → F ↦ μ fun i ↦ x (.inl i) :=
    valuation_presentation_reindex hμ (Sum.map inl id)
  have hf (x : (R ⊕ Fin w) ⊕ I → F) j :
      f j (dec fun i ↦ x $ .inr i) (fun b ↦ (r j b).elim 0 fun i ↦ x $ .inl $ .inl i) < 2 ^ w :=
    (single_le_sum (fun _ _ ↦ zero_le) $ mem_univ j).trans_lt (lt _ fun _ ↦ _)
  refine valuation_presentation_congr (valuation_presentation_mono_size (HasBitGraphPresentation.use hg <|
    presentation_elim_encoded_naturals hf
      (p := fun x V ↦ binaryDigitsToNat (fun k ↦ x $ .inl $ .inr k) = ∑ j, V j)
      (presentation_forall_indicator fun j ↦ presentation_sign_map_comp_single_bits
        (g := fun y : ((R ⊕ Fin w) ⊕ I) ⊕ ι × Fin w → F ↦ elim (fun b ↦ (r j b).elim 0 fun i ↦ y $ .inl $ .inl $ .inl i)
          (elim (fun i ↦ y $ .inl $ .inr i) fun k ↦ y $ .inr (j, k)))
        (by rintro (b | i | k)
            · simp only [elim_inl]; cases r j b
              exacts [DependsOnSingleBit.const 0, quadraticEnergyBound _]
            all_goals exact quadraticEnergyBound _)
        fun z ↦ unitStep (binaryDigitsToNat (fun k ↦ z $ .inr $ .inr k) =
          f j (dec fun i ↦ z $ .inr $ .inl i) fun b ↦ z $ .inl b))
      (presentation_binary_sum (fun _ _ ↦ quadraticEnergyBound _)
        fun _ ↦ quadraticEnergyBound _)) ?_) fun x ↦ ?_
  · refine le_trans ?_ ((add_le_expansion_size (le_refl $ Γ.expansionSizeBound c) $ (mul_le_pow_add_of_bounds (mul_le_pow_add_of_bounds
        (mul_le_pow_add_of_bounds (nat_le_base_pow_self 350)
          (add_le_pow_add_succ_of_bounds hι (pow_zero z).ge))
        (mul_le_pow_add_of_bounds (Nat.pow_le_pow_left hz.out $ card B) hI))
        (h2.trans $ mul_le_pow_add_of_bounds (nat_le_base_pow_self 2) hm)).trans base_pow_le_contraction_budget).trans
      (contraction_budget_mono $ by omega))
    simp [pow_add]
    have hi := Nat.lt_two_pow_self (n := card I)
    have ht := Nat.lt_two_pow_self (n := w)
    have hi' := Nat.le_mul_of_pos_left (2 ^ card I) (Nat.one_le_two_pow (n := card B))
    nlinarith [mul_le_mul_left (card ι) $ Nat.le_mul_of_pos_left (2 ^ w) $ show 0 < 2 ^ card B * 2 ^ card I by positivity]
  · simp only [hν]
    exact prop_indicator_congr_iff ⟨fun e ↦ (congrArg binaryDigitsToNat e).trans
      (binary_digits_to_nat_of_nat $ lt _ _), eq_nat_to_binary_digits_of_value_eq⟩

lemma HasSmallDecodedRange.sum' [Fintype ι] (h : HasSmallDecodedRange Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ)
    (hι : HasCardinalityPowerBound z c' ι) {m : ℕ} (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m)
    (h0 : 0 < m) :
    shiftedReference (2 * m) (Γ.expansionSizeBound (2 * c + 2 * c' + 410)) fun ω ↦ ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  simpa [Nat.add_assoc] using
    h.sumBits (fun i (_ : Unit) ↦ r i) (fun i n b ↦ f i n $ b ()) hι hm (fun n b ↦ hw n (b · ())) h0

lemma HasSmallDecodedRange.bounded_description_count [Fintype ι] (h : HasSmallDecodedRange Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : HasCardinalityPowerBound z c' ι) :
    HasSmallDecodedRange Γ (2 * c + 2 * c' + card B + 409) fun ω ↦ #{j | p j (ν ω) fun b ↦ ω (r j b)} := by
  refine HasSmallDecodedRange.congr ((h.sumBits (fun j b ↦ r j b)
    (fun j n b ↦ if p j n b then 1 else 0) hι le_rfl
    (fun n b ↦ by simpa using (card_filter_le _ _).trans hι) (by have := hz.out; positivity)).mono
    ((mul_le_pow_add_of_bounds (nat_le_base_pow_self 2) le_rfl).trans $ base_pow_mono_exponent $ by omega)
    (contraction_budget_mono $ by omega)) fun _ ↦ card_filter _ _
lemma HasSmallDecodedRange.comparisonMap [Fintype ι] (h : HasSmallDecodedRange Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : HasCardinalityPowerBound z c' ι) :
    HasSmallDecodedRange Γ (2 * c + 2 * c' + 410) fun ω ↦ #{j | p j (ν ω) (ω (r j))} :=
  h.bounded_description_count (fun j (_ : Unit) ↦ r j) (fun j n b ↦ p j n $ b ()) hι
lemma HasSmallDecodedRange.truncateToFinset (r : R) : HasSmallDecodedRange Γ 412 fun ω ↦ ω r := by
  refine HasSmallDecodedRange.congr ((((HasSmallDecodedRange.const (c := 0) ()).comparisonMap (c' := 0) (fun _ : Unit ↦ r)
    (fun _ _ t ↦ t = 1) $ by simp [HasCardinalityPowerBound]).map fun k : ℕ ↦ (k : F)).mono $ by omega) fun ω ↦ ?_
  rcases val_field_bit_eq_zero_or_one (ω r) with e | e <;> simp [e]
lemma HasSmallDecodedRange.up {n : (R → F) → ℕ} (h : HasSmallDecodedRange Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    HasSmallDecodedRange (Γ.up c') 0 n := by
  have := hz.out
  refine HasSmallDecodedRange.congr ((h.sum' (c' := 1) (m := z) (fun _ : Unit ↦ none) (fun _ k _ ↦ min k z)
    (by simp [HasCardinalityPowerBound]; omega) (by simp) (by simp) $ by omega).mono (by simp [sq]; nlinarith)
    ((contraction_budget_mono $ by omega).trans expansion_le_up)) fun ω ↦ by simp [min_eq_left $ hn ω]
lemma HasUniformDecoderBudget.isLeftConst_ite_le {p : (R → F) → Prop} (h : HasUniformDecoderBudget Γ c ν) (hp : HasSmallDecodedRange Γ c' p) (g : N → α) (d : α) :
    HasUniformDecoderBudget Γ (c + 2 * c' + 414) fun ω ↦ if p ω then g (ν ω) else d := by
  have hs := hp.sum' (c' := 0) (fun _ : Unit ↦ none) (fun _ q _ ↦ if q then 1 else 0)
    (by simp [HasCardinalityPowerBound])
    (by simp) (fun q _ ↦ by split_ifs <;> simp) one_pos
  simp at hs
  exact (show (fun ω ↦ if p ω then g (ν ω) else d) = fun ω ↦
    if (if p ω then 1 else (0 : ℕ)) = 1 then g (ν ω) else d by simp) ▸
    ((hs.commonRefinement h).map fun q ↦ if q.1 = 1 then g q.2 else d).mono
    ((mul_le_expansion_size 2).trans $ contraction_budget_mono $ by omega)
    ((add_le_expansion_size le_rfl le_rfl).trans $ contraction_budget_mono $ by omega)
end ValuationContraction
end

section
attribute [local instance] Val.elimChainWitness_empty
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma le_pow_one_of_le (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma pow_le_base_pow_mul (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma le_mul_pow_zero_of_le (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mul_le_scaled_pow_add (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma mul_le_scaled_pow_add_comm (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mul_le_scaled_pow_add h h'
lemma add_le_scaled_pow_add_succ [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact mul_le_mul_left _ $ add_le_pow_add_succ_of_bounds le_rfl le_rfl)
lemma mul_pow_bound_mono_exponent [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (mul_le_mul_left _ $ base_pow_mono_exponent h')
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact le_pow_one_of_le (by omega)
  | ((with_reducible apply add_le_pow_add_succ_of_bounds) <;> pb) | ((with_reducible apply mul_le_pow_add_of_bounds) <;> pb) | ((with_reducible apply pow_le_base_pow_mul); pb))
syntax "prove_scaled_power_bound" : tactic
macro_rules | `(tactic| prove_scaled_power_bound) => `(tactic| first
  | with_reducible assumption | exact le_mul_pow_zero_of_le (by omega) | ((with_reducible apply add_le_scaled_pow_add_succ) <;> prove_scaled_power_bound)
  | ((with_reducible apply mul_le_scaled_pow_add); (case h' => pb); prove_scaled_power_bound) | ((with_reducible apply mul_le_scaled_pow_add_comm); (case h' => pb); prove_scaled_power_bound))
macro "nb" : tactic => `(tactic| (apply mul_pow_bound_mono_exponent; (case h => prove_scaled_power_bound); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma HasBitGraphPresentation.le {g g' : (ι → F) → κ → F} (h : HasBitGraphPresentation s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : HasBitGraphPresentation s' g' :=
  funext e ▸ valuation_presentation_mono_size h hs
lemma HasBitGraphPresentation.reindexSubspace {g : (ι → F) → κ → F} (h : HasBitGraphPresentation s g) (r : ι → R) : HasBitGraphPresentation s fun x ↦ g fun i ↦ x (r i) :=
  valuation_presentation_reindex h (Sum.map r id)
lemma HasBitGraphPresentation.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : HasBitGraphPresentation s g) (h' : HasBitGraphPresentation s' f) :
    HasBitGraphPresentation (card κ + (s + s')) fun x ↦ f (g x) :=
  (h.reindexSubspace (R := ι ⊕ R) .inl).use
    (valuation_presentation_reindex h' (elim inr fun r ↦ inl $ inr r) :)
lemma HasBitGraphPresentation.indexedSubspaceProduct [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, HasBitGraphPresentation s (g j)) :
    HasBitGraphPresentation (card N * s) fun x (p : N × κ) ↦ g p.1 x p.2 :=
  valuation_presentation_congr (presentation_forall_indicator fun j ↦ valuation_presentation_reindex (h j) (Sum.map id (j, ·))) fun x ↦ by simp [funext_iff]
lemma HasBitGraphPresentation.bitSupport [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, HasBitGraphPresentation s fun x (_ : Unit) ↦ g x k) :
    HasBitGraphPresentation (card κ * s) g :=
  valuation_presentation_congr (presentation_forall_indicator fun k ↦ valuation_presentation_reindex (h k) $ Sum.map id fun _ ↦ k) fun x ↦ by simp [funext_iff]
lemma HasBitGraphPresentation.bit_graph_of_finite_bit_function [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    HasBitGraphPresentation (16 * 2 ^ card κ) fun x (_ : Unit) ↦ g fun k ↦ x (r k) :=
  valuation_presentation_mono_size (valuation_presentation_reindex (exists_presentation_of_finite_sign_map (κ ⊕ Unit) fun y ↦ unitStep ((fun k ↦ y $ .inr k) = fun _ ↦ g fun k ↦ y $ .inl k))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma HasBitGraphPresentation.selectActiveValue {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : HasBitGraphPresentation (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) ↦ selectActiveValue (fun j ↦ x (act j) = 1) (fun j k ↦ x (val j k)) p.1 p.2 :=
  valuation_presentation_congr (has_active_compaction_presentation _ J V σ n _ _ _ h (fun j ↦ quadraticEnergyBound $ inl $ act j) (fun j k ↦ quadraticEnergyBound (.inl $ val j k))
    fun i k ↦ quadraticEnergyBound $ .inr (i, k)) fun x ↦ by simp [funext_iff]

lemma HasBoundedBitDecoder.reindexMatrix {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : HasBoundedBitDecoder m S ν)
    (h' : ∀ i, HasBoundedBitDecoder m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    HasBitGraphPresentation ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) ↦ g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  have encode {A : Type} {f : (R → F) → A} : HasBoundedBitDecoder m S f →
      ValuationContraction.shiftedReference (2 ^ m) S f := fun ⟨I, _, μ, d, hm, he⟩ ↦
    ⟨I, _, μ, d, two_pow_mono_exponent hm, he⟩
  refine valuation_presentation_congr (valuation_presentation_mono_size (presentation_forall_indicator (p := fun (o : Option Λ) x ↦ sl (ν fun i ↦ x $ .inl i) = o →
    x (.inr ()) = g (ν fun i ↦ x $ .inl i) (o.map (σ · fun i ↦ x $ .inl i))) fun o ↦ ?_) $ by simp; rfl)
    fun x ↦ by simp [funext_iff, Unique.forall_iff]
  have hs : ValuationContraction.shiftedReference (2 ^ m) S (fun ω ↦ o.map (σ · ω)) := by
    cases o; exacts [(ValuationContraction.shiftedReference.const none).mono Nat.one_le_two_pow zero_le, (encode $ h' _).map some]
  obtain ⟨I, _, μ, dec, hI, he, hg⟩ := (encode h).commonRefinement hs
  let test (a : F) (q : N × Option N') : ValuationLaurentAlgebra := unitStep (sl q.1 = o → a = g q.1 q.2)
  refine valuation_presentation_congr (valuation_presentation_mono_size
    ((hg.reindexSubspace (R := R ⊕ Unit) .inl).use
      (valuation_presentation_reindex (exists_presentation_of_finite_sign_map (Unit ⊕ I) fun y ↦
        test (y $ .inl ()) $ dec fun i ↦ y $ .inr i) $ Sum.map .inr id)) ?_) fun x ↦
    congrArg (test _) (he _)
  have := (Nat.pow_le_pow_iff_right one_lt_two).1 (hI.trans_eq (pow_add _ _ _).symm)
  simp [pow_add, sq]; omega

/-- Returns the selected index with the given rank, or no index when the rank is out of range. -/
def selectActiveIndex {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ endomorphismRank S j = i then some h.choose else none
lemma select_active_value_eq_option_elim {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    selectActiveValue S v i = (selectActiveIndex S i).elim 0 v := by unfold selectActiveValue selectActiveIndex; split_ifs <;> rfl
lemma select_active_index_eq_some_iff {J : Type} [Fintype J] {S : J → Prop} {i j} : selectActiveIndex S i = some j ↔ S j ∧ endomorphismRank S j = i := by
  unfold selectActiveIndex; split_ifs with h
  exact ⟨by rintro ⟨⟩; exact h.choose_spec,
    fun e ↦ congrArg _ $ eq_of_selected_rank_eq h.choose_spec.1 e.1 $ h.choose_spec.2.trans e.2.symm⟩
  simpa using fun a b ↦ h ⟨j, a, b⟩
lemma exists_option_bit_encoding_zero {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o ↦ e o - e none, fun a b h ↦ by simpa using h⟩, sub_self _⟩
lemma prod_option_elim_eq_of_unique_nontrivial {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → ValuationLaurentAlgebra)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s ↦ ∏ c, if o s = some c then f c else 1) fun s _ ↦ by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ ↦ ?_
  by_cases q : f c = 1
  simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e ↦ ite_eq_right fun r ↦ e $ b t r, ite_eq_left a]
lemma sum_indicator_eq_of_selected_bijection {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → ValuationLaurentAlgebra} {g : B → ValuationLaurentAlgebra} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, unitStep (p a) * f a = ∑ b, unitStep (q b) * g b := by
  simp [prop_indicator_apply, ite_mul, ← sum_filter]
  exact sum_bij (fun a _ ↦ φ a) (fun a h ↦ by simp_all)
    (fun a h b h' ↦ h2 a b (by simp_all) $ by simp_all) (by simpa using h3)
    fun a h ↦ by simp_all

def selectedCard {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma select_active_index_eq_none_iff {J : Type} [Fintype J] {S : J → Prop} {i} : selectActiveIndex S i = none ↔ selectedCard S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi ↦ let ⟨j, a⟩ := exists_selected_index_of_rank_lt_card hi; h j $ select_active_index_eq_some_iff.2 a,
    fun h j a ↦ h $ (select_active_index_eq_some_iff.1 a).2 ▸ selected_rank_lt_card (select_active_index_eq_some_iff.1 a).1⟩
lemma indicator_eq_one_prop (p : Prop) : ((unitStep p : F) = 1) = p := propext (bit_eq_indicator_iff_one_iff.1 rfl)
end

section
attribute [local instance] Val.elimChainWitness_empty
variable {ι : Type} {l hScaledFiltrationFixed : ℕ}

lemma bit_graph_addressed_cube_shift (sh : Fin l → ι) (u : BinaryCube l → ι) :
    HasBitGraphPresentation (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p ↦ x (u (p + fun i ↦ x (sh i))) := by
  refine (presentation_batched_lookup (ι := ι ⊕ BinaryCube l) (J := BinaryCube l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k ↦ j k + x (.inl $ sh k)) (o := fun x j _ ↦ x $ .inr j)
    (g := fun x v _ ↦ x $ .inl $ u v) (by simp [pow_succ, mul_two])
    (fun j k ↦ (quadraticEnergyBound _).map (j k + ·)) (fun _ _ ↦ quadraticEnergyBound _) $ fun _ _ ↦ quadraticEnergyBound _).mono
    (by simp) fun x ↦ prop_indicator_congr_iff ?_
  simp only [funext_iff, forall_const]; rfl

lemma bit_graph_tag_match (tagBitCoordinate : Fin hScaledFiltrationFixed → ι) (c : Fin hScaledFiltrationFixed → F) :
    HasBitGraphPresentation (5 * hScaledFiltrationFixed + 1) fun x (_ : Unit) ↦ unitStep ((fun i ↦ x (tagBitCoordinate i)) = c) := by
  refine (presentation_binary_lt_with_tie hScaledFiltrationFixed (ι := ι ⊕ Unit) (a := fun x i ↦ x (.inl $ tagBitCoordinate i) + c i)
    (b := fun _ _ ↦ 0) (fun i ↦ (quadraticEnergyBound _).map (· + c i)) (fun _ ↦ const 0) (const 1)
    (quadraticEnergyBound $ .inr ())).mono
    le_rfl fun x ↦ prop_indicator_congr_iff ?_
  rw [funext_iff, Unique.forall_iff, bit_eq_indicator_iff_one_iff, binary_digits_to_nat_injective.eq_iff]
  simp [binary_digits_to_nat_eq_sum, funext_iff, show ∀ a b : F, a + b = 0 ↔ a = b by decide]
end

section
set_option maxRecDepth 8000
variable {l a n hScaledFiltrationFixed : ℕ} {𝓜 : ValuationGadgetLibrary l} (e : ∀ k, 𝓜.ValuationRelationSlot k ↪ Fin a) (cd : 𝓜.gadgetIndex → Fin hScaledFiltrationFixed → F)
/-- Indexes the tag bits, the shifts at each argument, and the name code bits of a gadget. -/
abbrev GadgetRegister (hScaledFiltrationFixed l a n : ℕ) := Fin hScaledFiltrationFixed ⊕ Fin a × Fin l ⊕ Fin a × Fin n
/-- Evaluates the base gadgets whose tags match, with their input blocks reindexed and shifted by the supplied bits. -/
def evalTaggedShiftedGadget (tagBitCoordinate : Fin hScaledFiltrationFixed → F) (sh : Fin a × Fin l → F) (u : Fin a → BinaryBlock l) : ValuationLaurentAlgebra :=
  ∏ k, if tagBitCoordinate = cd k then 𝓜.base k fun r p ↦ u (e k r) (p + fun i ↦ sh (e k r, i)) else 1
/-- Requires equal tags to give equal values after adjoining an absent index with tag and value zero. -/
def IsZeroExtendedTagConsistent {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
/-- Consistency under an injective option code is equivalent to factoring the values through that option label with zero default. -/
lemma tag_consistent_iff_option_factor {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : IsZeroExtendedTagConsistent (fun j ↦ c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 (j : Option J) : j.elim 0 (fun j ↦ c $ t j) = c (j.bind t) := by
    cases j <;> simp [hc]
  constructor
  intro h
  refine ⟨fun i ↦ if hi : ∃ j, t j = some i then v hi.choose else 0,
    fun i hi ↦ by simp_all, fun j ↦ ?_⟩
  rcases hO : t j with _ | i
  simpa using h (some j) none (by simp [hO, hc])
  have hi : ∃ j, t j = some i := ⟨j, hO⟩
  simpa [hi] using h (some j) (some hi.choose) (by simp [hO, hi.choose_spec])
  rintro ⟨w, -, hw⟩ j j' h
  simp only [e1, c.injective.eq_iff] at h
  cases j <;> cases j' <;> grind

variable {BucketPathCoordinate outputNameType : Type} [Fintype BucketPathCoordinate] [Fintype outputNameType]
def RepresentsMeasurableSet (groupActionCoordinate : BucketPathCoordinate → GadgetRegister hScaledFiltrationFixed l a n → F) (approximation_constraint : outputNameType → Fin n → F) (w : outputNameType → BinaryBlock l) : ValuationLaurentAlgebra :=
  ∑ u : BucketPathCoordinate × Fin a → BinaryBlock l, unitStep (IsZeroExtendedTagConsistent (Sum.elim (fun j k ↦ groupActionCoordinate j.1 (.inr (.inr (j.2, k)))) approximation_constraint)
      (elim u w)) *
    ∏ j, evalTaggedShiftedGadget e cd (fun k ↦ groupActionCoordinate j (.inl k)) (fun k ↦ groupActionCoordinate j (.inr (.inl k))) fun r ↦ u (j, r)

/-- Contracting tagged gadgets subject to name consistency has the stated valuation presentation bound. -/
private lemma presentation_named_gadget_contraction [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, HasBlockValuationPresentation s (𝓜.base k))
    (groupActionCoordinate : BucketPathCoordinate → GadgetRegister hScaledFiltrationFixed l a n → ι) (approximation_constraint : outputNameType → Fin n → ι) (w : outputNameType → BinaryCube l → ι) (hi : card BucketPathCoordinate ≤ N)
    (ho : card outputNameType ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.gadgetIndex + hScaledFiltrationFixed ≤ q) (h3 : a + 999 ≤ q) (hPullbackComparison : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (hTerminalRelation : 2 ^ l ≤ s) : HasValuationPresentation (N * (s * q ^ 50)) fun x ↦
      RepresentsMeasurableSet e cd (fun j k ↦ x (groupActionCoordinate j k)) (fun j k ↦ x (approximation_constraint j k)) fun j k ↦ x (w j k) := by
  let R := ι ⊕ (BucketPathCoordinate × Fin a) × BinaryCube l
  have e1 : card BucketPathCoordinate * a + card outputNameType + 1 ≤ N * (a + 2) := by nlinarith [mul_le_mul_right a hi]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow hTerminalRelation
  have cons := tag_consistency_bound_holds R (Option $ BucketPathCoordinate × Fin a ⊕ outputNameType) (Fin n) (BinaryCube l) σ
    (fun y j ↦ j.elim 0 (elim (fun gadgetSlot k ↦ y $ .inl $ groupActionCoordinate gadgetSlot.1 $ .inr $ .inr (gadgetSlot.2, k))
      fun o k ↦ y $ .inl $ approximation_constraint o k))
    (fun y j ↦ j.elim 0 (elim (fun gadgetSlot p ↦ y $ .inr (gadgetSlot, p)) fun o p ↦ y $ .inl $ w o p))
    (by simpa using e1.trans hσ)
    (by rintro (_ | _ | _) k <;> first | exact const 0 | exact quadraticEnergyBound _)
    (by rintro (_ | _ | _) p <;> first | exact const 0 | exact quadraticEnergyBound _)
  have tags (j) := HasBitGraphPresentation.bitSupport fun k ↦ bit_graph_tag_match (ι := R)
    (fun i ↦ .inl $ groupActionCoordinate j $ .inl i) (cd k)
  have args (j) := HasBitGraphPresentation.indexedSubspaceProduct fun r ↦ bit_graph_addressed_cube_shift
    (ι := R ⊕ 𝓜.gadgetIndex) (fun i ↦ .inl $ .inl $ groupActionCoordinate j $ .inr $ .inl (r, i))
    fun p ↦ .inl (.inr ((j, r), p))
  have ops := presentation_prod_uniform_size fun k ↦ valuation_gate_bound_holds _ _ _
    (fun z : (R ⊕ 𝓜.gadgetIndex) ⊕ Fin a × BinaryCube l → F ↦ z $ .inl $ .inr k) (quadraticEnergyBound _)
    (valuation_presentation_reindex (h k) fun gadgetArgumentBit : 𝓜.ValuationRelationSlot k × BinaryCube l ↦ .inr (e k gadgetArgumentBit.1, gadgetArgumentBit.2))
  have gated (j) := valuation_presentation_mono_size (s' := s * q ^ 25) ((tags j).use $ (args j).use ops) (by
    have hK : card 𝓜.gadgetIndex ≤ s * q ^ 1 := by nlinarith
    have ht : 5 * hScaledFiltrationFixed + 1 ≤ q ^ 2 := by nlinarith
    have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
    simp only [card_prod, card_fin, card_fun, ZMod.card]
    generalize 2 ^ l = t at *
    nb)
  refine (presentation_sum_auxiliary_bits $ cons.mul $ presentation_prod_uniform_size gated).mono ?_ fun x ↦ by
    rw [RepresentsMeasurableSet, ← sum_prod_function_curry]
    simp [evalTaggedShiftedGadget, indicator_eq_one_prop, IsZeroExtendedTagConsistent]
  simp only [card_prod, card_option, card_sum, card_fin,
    card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      nb)

variable (J M γ : ℕ)
/-- Indexes groups at each scale with the number of groups decreasing dyadically with the scale. -/
abbrev ScaleGroupIndex := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
/-- Indexes the output slots over every scale group. -/
abbrev GroupedOutputSlot := Σ p : ScaleGroupIndex J M, Fin (2 ^ p.1.1 * 1)
/-- Indexes group labels, sides, slots, and local gadget registers for the grouped construction. -/
abbrev GroupedGadgetRegister (hScaledFiltrationFixed l a : ℕ) := ScaleGroupIndex J M × Bool × Fin (2 ^ J * γ + 1) × GadgetRegister hScaledFiltrationFixed l a J
end
section
variable {l a hScaledFiltrationFixed : ℕ} {𝓜 : ValuationGadgetLibrary l} (e : ∀ k, 𝓜.ValuationRelationSlot k ↪ Fin (a + 1)) (cd : 𝓜.gadgetIndex → Fin hScaledFiltrationFixed → F)
  (J M γ : ℕ)
/-- Contracts one named gadget system per scale group and multiplies the resulting values. -/
def evalGroupedGadgetProduct (x : GroupedGadgetRegister J M γ hScaledFiltrationFixed l (a + 1) ⊕ GroupedOutputSlot J M × BinaryCube l → F) : ValuationLaurentAlgebra :=
  ∏ p : ScaleGroupIndex J M, RepresentsMeasurableSet e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k ↦ x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k ↦ x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b ↦ x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_scale_group_slots (h : J ≤ M) (t : ℕ) : ∑ p : ScaleGroupIndex J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have hj (j : Fin $ J + 1) : 2 ^ (M - j) * (2 ^ j.1 * t) = 2 ^ M * t := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel $ j.is_le.trans h]
  simp [sum_sigma, hj, mul_assoc]
lemma card_grouped_output_slots (h : J ≤ M) : card (GroupedOutputSlot J M) = (J + 1) * 2 ^ M := by
  simpa using sum_scale_group_slots h 1
lemma card_grouped_gadget_register_le (h : J ≤ M) :
    card (GroupedGadgetRegister J M γ hScaledFiltrationFixed l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (hScaledFiltrationFixed + a * (l + J)) := by
  have hP : card (ScaleGroupIndex J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p ↦ (⟨p, ⟨0, by positivity⟩⟩ : GroupedOutputSlot J M))
      fun _ _ ↦ congrArg Sigma.fst).trans (card_grouped_output_slots h).le
  simp only [card_prod, card_bool, card_fin, card_sum]
  exact (mul_le_mul_right _ hP).trans_eq (by ring)
lemma grouped_gadget_eval_zero (h0 : ∀ k, cd k ≠ 0) : evalGroupedGadgetProduct e cd J M γ 0 = 1 := by
  unfold evalGroupedGadgetProduct RepresentsMeasurableSet
  refine prod_eq_one fun p _ ↦ ?_
  rw [ Fintype.sum_eq_single 0 fun u hu ↦ by
    rw [prop_indicator_eq_zero_of_not, zero_mul]; exact fun h ↦ hu $ funext fun j ↦ h (some $ .inl j) none rfl,
    prop_indicator_eq_one_of, one_mul]
  exact prod_eq_one fun j _ ↦ prod_eq_one fun k _ ↦ ite_eq_right fun h ↦ h0 k h.symm
  rintro (_ | _ | _) (_ | _ | _) _ <;> rfl
/-- The grouped gadget product has a valuation presentation bounded by its number of slots times the uniform gadget presentation budget. -/
theorem presentation_grouped_gadget_product [Val] {s q : ℕ} (h : ∀ k, HasBlockValuationPresentation s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.gadgetIndex + hScaledFiltrationFixed ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (hTerminalRelation : 2 ^ l ≤ s) :
    HasValuationPresentation ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (evalGroupedGadgetProduct e cd J M γ) := by
  refine (HasValuationPresentation.presentation_finset_prod_size_sum fun p : ScaleGroupIndex J M ↦ presentation_named_gadget_contraction e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp; omega)
    (mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) hTerminalRelation).mono ?_ fun x ↦ rfl
  rw [pow_add]
  exact Nat.mul_le_mul ((mul_le_mul_right _ $ Nat.pow_le_pow_right two_pos p.1.is_le).trans h1) (by have := Nat.lt_two_pow_self (n := q); omega)
  simp [mul_assoc, sum_scale_group_slots hM]
/-- Grouped gadget evaluation inherits the common support interval and has a norm bound controlled by the group and gadget sizes. -/
theorem grouped_gadget_norm_and_support {D factorNormExponent lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, radialNorm D (𝓜.base k x) ≤ 2 ^ factorNormExponent ∧ HasValuationSupportIn lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    radialNorm D (evalGroupedGadgetProduct e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + factorNormExponent)) ∧
      HasValuationSupportIn lo hi (evalGroupedGadgetProduct e cd J M γ x) := by
  have hs (t sh u) : radialNorm D (evalTaggedShiftedGadget e cd t sh u) ≤ 2 ^ factorNormExponent ∧
      HasValuationSupportIn lo hi (evalTaggedShiftedGadget e cd t sh u) := by
    unfold evalTaggedShiftedGadget
    by_cases ht : ∃ k, t = cd k
    obtain ⟨k, rfl⟩ := ht
    rw [Fintype.prod_eq_single k fun k' hk' ↦ ite_eq_right fun h' ↦ hk' $ hc h'.symm, ite_eq_left rfl]
    exact h _ _
    rw [prod_eq_one fun k _ ↦ ite_eq_right fun h' ↦ ht ⟨k, h'⟩, valuation_radial_norm_one]
    exact ⟨one_le_pow₀ one_le_two, IsSignValue.trivialObject.support_in⟩
  unfold evalGroupedGadgetProduct RepresentsMeasurableSet
  refine ⟨(valuation_radial_norm_prod_le _ _).trans ?_, HasValuationSupportIn.finiteProduct fun _ _ ↦
    HasValuationSupportIn.joinVal fun u _ ↦ (IsSignValue.unitStep _).support_in.mul
      (HasValuationSupportIn.finiteProduct fun _ _ ↦ (hs _ _ _).2)⟩
  refine (prod_le_prod₀ (fun _ _ ↦ radial_norm_nonneg _ _) (g := fun p : ScaleGroupIndex J M ↦
    2 ^ (2 ^ p.1.1 * γ * ((a + 1) * 2 ^ l + factorNormExponent))) fun p _ ↦ ?_).trans ?_
  refine (valuation_radial_norm_sum_le _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (2 ^ p.1.1 * γ * factorNormExponent)) fun u _ ↦ ?_).trans ?_)
  refine valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_left (radial_norm_nonneg _ _)
    (valuation_norm_prop_indicator_le_one _)).trans ?_)
  refine (radial_product_bound fun _ ↦ (hs _ _ _).1).trans ?_
  simp [← pow_mul, mul_comm]
  simp; apply le_of_eq; ring
  rw [prod_pow_eq_pow_sum, ← sum_mul, sum_scale_group_slots hM]
end

namespace ValuationContraction
section
def predicateCard {α : Type} [Fintype α] (p : α → Prop) : ℕ := #{x | p x}
lemma predicate_card_eq_filter_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : predicateCard p = #{x | p x} := by
  unfold predicateCard; congr
lemma predicate_card_eq_sum_ite {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    predicateCard p = ∑ x, if p x then 1 else 0 := by
  rw [predicate_card_eq_filter_card, card_filter]
lemma predicate_card_eq_subtype_card {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] :
    predicateCard p = card {x // p x} := by
  rw [predicateCard, Fintype.card_of_subtype]; simp
lemma predicate_card_le_of_surj_on {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : predicateCard p ≤ predicateCard q :=
  card_le_card_of_surjOn f fun a ha ↦ by simpa using h a (by simpa using ha)
@[simp] lemma predicate_card_true {α : Type} [Fintype α] : predicateCard (fun _ : α ↦ True) = Fintype.card α := by
  simp [predicateCard]
@[simp] lemma predicate_card_false {α : Type} [Fintype α] : predicateCard (fun _ : α ↦ False) = 0 := by
  simp [predicateCard]
/-- Specifies a finite alphabet and a class of factors closed under zero padded reindexing and containing equality and constant indicators. -/
structure LocalFactorSystem where
  W : Type
  [finite_alphabet_instance : Fintype W] [alphabet_auxiliary_instance : Zero W]
  IsAdmissibleLocalFactor : ∀ Λ : Type, ((Λ → W) → ValuationLaurentAlgebra) → Prop
  reindexSubspace : ∀ {Λ Λ' f}, IsAdmissibleLocalFactor Λ f → ∀ r : Λ → Option Λ', IsAdmissibleLocalFactor Λ' fun a ↦ f fun i ↦ (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), IsAdmissibleLocalFactor Λ fun a ↦ unitStep (a i = a j)
  constantLift : ∀ {Λ} (c : ValuationLaurentAlgebra), c = 0 ∨ c = 1 → IsAdmissibleLocalFactor Λ fun _ ↦ c
attribute [instance] LocalFactorSystem.finite_alphabet_instance LocalFactorSystem.alphabet_auxiliary_instance
variable {𝓦 : LocalFactorSystem} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V}
  {n n' : P → ℕ} {g g' : (V → Λ → 𝓦.W) → ValuationLaurentAlgebra}
lemma LocalFactorSystem.comp {f} (h : 𝓦.IsAdmissibleLocalFactor Λ f) (r : Λ → Λ') : 𝓦.IsAdmissibleLocalFactor Λ' fun a ↦ f fun i ↦ a (r i) :=
  𝓦.reindexSubspace h (some ∘ r)

def levelSliceRel (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop :=
  k.elim (fun p ↦ ∃ b, en p b = v) (· = v)
/-- Presents a kernel as a contraction of admissible vertex factors over bounded auxiliary variables supported at vertices or incident edges. -/
def HasBoundedLocalContraction (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → ValuationLaurentAlgebra) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V)
    (A : C → (Λ ⊕ Θ → 𝓦.W) → ValuationLaurentAlgebra),
    card Θ + card C ≤ N ∧ (∀ p, predicateCard (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.IsAdmissibleLocalFactor _ (A c)) ∧
    (∀ c x θ θ', (∀ t, levelSliceRel en (k t) (h c) → θ t = θ' t) →
      A c (Sum.elim x θ) = A c (elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (elim (x (h c)) θ)

lemma HasBoundedLocalContraction.mono (h : HasBoundedLocalContraction N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : HasBoundedLocalContraction N' en n' g :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1.trans hc, fun p ↦ (h2 p).trans $ hn p, h3⟩
lemma HasBoundedLocalContraction.congr (h : HasBoundedLocalContraction N en n g) (e : ∀ x, g' x = g x) : HasBoundedLocalContraction N en n g' :=
  funext e ▸ h
lemma HasBoundedLocalContraction.finiteProduct [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → ValuationLaurentAlgebra} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, HasBoundedLocalContraction (N i) en (n i) (g i)) :
    HasBoundedLocalContraction (∑ i, N i) en (fun p ↦ ∑ i, n i p) fun x ↦ ∏ i, g i x := by
  choose Θ C _ _ k hh A h1 h2 h3 h4 h5 using h
  refine ⟨Sigma Θ, Sigma C, inferInstance, inferInstance, fun t ↦ k t.1 t.2,
    fun c ↦ hh c.1 c.2, fun c a ↦ A c.1 c.2 $ a ∘ Sum.map id (Sigma.mk c.1), ?_, fun p ↦ ?_,
    fun c ↦ LocalFactorSystem.comp (h3 c.1 c.2) _, fun c x θ θ' e ↦ ?_, fun x ↦ ?_⟩
  simpa [← sum_add_distrib] using sum_le_sum fun i _ ↦ h1 i
  simp only [predicate_card_eq_sum_ite, sum_sigma] at h2 ⊢; exact sum_le_sum fun i _ ↦ h2 i p
  simp only [Sum.elim_comp_map, comp_id]; exact h4 _ _ x _ _ fun t ht ↦ e ⟨_, t⟩ ht
  simp only [h5, Fintype.prod_sigma, ← sum_prod_sigma_assignments, Sum.elim_comp_map, comp_id]; rfl
lemma HasBoundedLocalContraction.mul (h : HasBoundedLocalContraction N en n g) (h' : HasBoundedLocalContraction N' en n' g') :
    HasBoundedLocalContraction (N + N') en (fun p ↦ n p + n' p) fun x ↦ g x * g' x := by
  refine ((HasBoundedLocalContraction.finiteProduct (N := fun b ↦ cond b N N') (n := fun b ↦ cond b n n')
    (g := fun b ↦ cond b g g') fun b ↦ b.rec h' h).mono (by simp)
    fun p ↦ by simp).congr fun x ↦ by simp
lemma HasBoundedLocalContraction.localExpansion (v : V) {f : (Λ → 𝓦.W) → ValuationLaurentAlgebra} (h : 𝓦.IsAdmissibleLocalFactor _ f) : HasBoundedLocalContraction 1 en n fun x ↦ f (x v) :=
  ⟨Empty, Unit, inferInstance, inferInstance, nofun, fun _ ↦ v, fun _ a ↦ f $ a ∘ .inl,
    by simp, fun p ↦ by simp [predicateCard], fun _ ↦ LocalFactorSystem.comp h _, fun _ _ _ _ _ ↦ rfl, fun x ↦ by simp⟩
/-- Requires arbitrary coordinate equalities between the specified vertex pairs to admit a contraction with the prescribed global and edge budgets. -/
def HasBoundedEqualityContraction (𝓦 : LocalFactorSystem) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl rightEqualityCoordinate : J → Λ),
    HasBoundedLocalContraction N en n fun x : V → Λ → 𝓦.W ↦ unitStep (∀ j, x (a j) (cl j) = x (b j) (rightEqualityCoordinate j))
variable {a b c : J → V} [Fintype J]
lemma HasBoundedEqualityContraction.mono (h : HasBoundedEqualityContraction 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) :
    HasBoundedEqualityContraction 𝓦 N' en n' a b :=
  fun Λ cl rightEqualityCoordinate ↦ (h Λ cl rightEqualityCoordinate).mono hc hn
lemma HasBoundedEqualityContraction.trans (h : HasBoundedEqualityContraction 𝓦 N en n a b) (h' : HasBoundedEqualityContraction 𝓦 N' en n' b c) :
    HasBoundedEqualityContraction 𝓦 (card J + (N + N')) en (fun p ↦ n p + n' p) a c := by
  intro Λ cl d
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ :=
    (h (Λ ⊕ J) (.inl ∘ cl) .inr).mul (h' (Λ ⊕ J) .inr $ .inl ∘ d)
  let R (c : C) : (Λ ⊕ J) ⊕ Θ → Option (Λ ⊕ (J ⊕ Θ)) := elim (elim (some ∘ .inl)
    fun l ↦ if b l = hh c then some (.inr $ .inl l) else none) (some ∘ .inr ∘ .inr)
  have hR (c x θ) : A c (fun i ↦ (R c i).elim 0 (elim x θ)) =
      A c (elim (elim x fun l ↦ if b l = hh c then θ (.inl l) else 0) $ θ ∘ .inr) :=
    congrArg (A c) (funext fun i ↦ by
      rcases i with (l | l) | t <;> simp [R]; split_ifs <;> rfl)
  refine ⟨J ⊕ Θ, C, inferInstance, inferInstance, elim (fun l ↦ .inr $ b l) k, hh,
    fun c a ↦ A c fun i ↦ (R c i).elim 0 a, by simp; omega, fun p ↦ ?_,
    fun c ↦ 𝓦.reindexSubspace (h3 c) $ R c, fun c x θ θ' hθ ↦ ?_, fun x ↦ ?_⟩
  exact (predicate_card_le_of_surj_on inr fun t ht ↦ by cases t <;> simp_all).trans (h2 p)
  beta_reduce; rw [hR, hR, show (fun l ↦ if b l = hh c then θ (.inl l) else 0) =
    fun l ↦ if b l = hh c then θ' (.inl l) else 0 from funext fun l ↦ ite_congr rfl (hθ (.inl l)) fun _ ↦ rfl]
  exact h4 c _ _ _ fun s hs ↦ hθ (.inr s) hs
  rw [sum_function_on_sum_type]
  have he (y : J → 𝓦.W) := h5 fun v ↦ elim (x v) fun l ↦ if b l = v then y l else 0
  simp only [comp_apply, elim_inl, elim_inr, ↓reduceIte, ← funext_iff] at he
  simp only [hR, elim_inl, Sum.elim_comp_inr, ← he]
  rw [sum_indicator_eq_left_apply, funext_iff]
/-- Realizes the required identifications using incidences at individual edges. -/
lemma HasBoundedEqualityContraction.edgeLocalRealization (k : J → Option P)
    (hk : ∀ j, (k j).elim (a j = b j) fun p ↦ ∃ o o', en p o = a j ∧ en p o' = b j) :
    HasBoundedEqualityContraction 𝓦 (3 * card J) en (fun p ↦ predicateCard (k · = some p)) a b := by
  intro Λ cl rightEqualityCoordinate
  refine ⟨J, J × Bool, inferInstance, inferInstance, fun j ↦ (k j).elim (.inr $ a j) .inl,
    fun c ↦ if c.2 then a c.1 else b c.1,
    fun c y ↦ unitStep $ y (.inl $ if c.2 then cl c.1 else rightEqualityCoordinate c.1) = y (.inr c.1),
    by simp; omega,
    fun p ↦ predicate_card_le_of_surj_on id fun j hj ↦ ⟨j, by cases h : k j <;> simp_all, rfl⟩, fun c ↦ 𝓦.eq _ _,
    fun c x θ θ' hθ ↦ ?_, fun x ↦ ?_⟩
  obtain ⟨j, o⟩ := c
  refine congrArg (fun w ↦ unitStep $ _ = w) (hθ j ?_)
  have := hk j
  cases h : k j <;> cases o <;> simp_all [levelSliceRel]
  simp only [elim_inl, elim_inr, prod_prop_indicator]
  exact (sum_indicator_of_unique_witness (fun θ hθ j ↦ (hθ (j, true)).trans (hθ (j, false)).symm) fun hp ↦
    ⟨fun j ↦ x (a j) $ cl j, fun ⟨j, o⟩ ↦ by cases o <;> simp_all,
      fun θ hθ ↦ funext fun j ↦ (hθ (j, true)).symm⟩).symm

/-- Presents a contraction by bounded local operations with inactive slots zeroed and paired slots satisfying the edge completion conditions. -/
def HasLocalCompletionForm {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → ValuationLaurentAlgebra) (cl : P × Fin z → U) (lv : V → U → Prop)
    (op : V → C → (Λ ⊕ U → 𝓦.W) → ValuationLaurentAlgebra) : Prop :=
  (∀ v c, 𝓦.IsAdmissibleLocalFactor _ (op v c)) ∧ ∑ v, (predicateCard (lv v) + predicateCard (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, unitStep (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * unitStep (ArithmeticShuktaCompletion en n fun v s ↦ y v (cl s))

lemma HasBoundedLocalContraction.tailExceptionalSet [Fintype P] {z Z : ℕ} (h : HasBoundedLocalContraction N en n g) (hn : ∀ p, n p ≤ z) (integerNodeProjectiveConv : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _,
      HasLocalCompletionForm (U := P × Fin z ⊕ Fin Z) (card V * N) en n g inl lv op := by
  have : Val := Val.elimChainWitness_empty
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ : Nonempty (Θ ↪ Fin Z) := nonempty_of_card_le (by simp; omega)
  obtain ⟨f'⟩ : Nonempty (C ↪ Fin Z) := nonempty_of_card_le (by simp; omega)
  have hr (t p) (ht : k t = .inl p) : endomorphismRank (k · = .inl p) t < n p :=
    (selected_rank_lt_card (S := (k · = _)) ht).trans_le (h2 p)
  let e (t : Θ) : P × Fin z ⊕ Fin Z := (k t).elim (fun p ↦
    if h : endomorphismRank (k · = .inl p) t < n p then .inl (p, ⟨_, h.trans_le $ hn p⟩) else .inr (f t))
    fun _ ↦ .inr (f t)
  have he : e.Injective := fun t t' h ↦ by
    rcases ht : k t with p | p <;> rcases ht' : k t' with q | q <;>
      simp [e, ht, ht', hr] at h
    obtain ⟨rfl, h⟩ := h; exact eq_of_selected_rank_eq ht ht' h
    exact h
  let ho t := (k t).elim (en · true) id
  have hLevelSliceRel (t) : levelSliceRel en (k t) (ho t) := by
    cases h : k t <;> simp [levelSliceRel, ho, h]
  let lv v s := ∃ t, e t = s ∧ levelSliceRel en (k t) v
  let Y (θ : Θ → 𝓦.W) v s := if lv v s then extend e θ 0 s else 0
  have hLocalComponentIdentity (θ t v) (hi : levelSliceRel en (k t) v) : Y θ v (e t) = θ t :=
    (ite_eq_left ⟨t, rfl, hi⟩).trans (he.extend_apply ..)
  let op (v : V) := extend f' (fun c ↦ if hh c = v then fun a ↦ A c (a ∘ Sum.map id e)
    else fun _ ↦ 1) fun _ _ ↦ (1 : ValuationLaurentAlgebra)
  refine ⟨lv, op, fun v c' ↦ ?_, (sum_le_card_nsmul univ _ N fun v _ ↦ ?_).trans $ by simp,
    fun x ↦ ?_⟩
  simp only [op, Function.extend_def]
  split_ifs <;> first | exact 𝓦.constantLift 1 (.inr rfl) | exact LocalFactorSystem.comp (h3 _) _
  refine (add_le_add (predicate_card_le_of_surj_on e fun s ⟨t, hs, _⟩ ↦ ⟨t, trivial, hs⟩)
    (predicate_card_le_of_surj_on f' (q := fun _ ↦ True) fun c' hc ↦ ?_)).trans (by simpa [predicateCard] using h1)
  simp only [op, Function.extend_def] at hc
  split_ifs at hc with h <;> first | exact (hc rfl).elim | simp_all
  rw [h5]
  refine sum_of_injective Y (fun θ θ' h ↦ funext fun t ↦ by
    simpa only [hLocalComponentIdentity _ _ _ $ hLevelSliceRel t] using congrFun (congrFun h $ ho t) $ e t) _ _
    (fun y hy ↦ ?_) fun θ ↦ ?_
  by_contra hSideCondition
  refine hy ⟨fun t ↦ y (ho t) $ e t, funext₂ fun v s ↦ ?_⟩
  by_cases hs : lv v s
  obtain ⟨t, rfl, hi⟩ := hs
  rw [hLocalComponentIdentity _ _ _ hi]
  rcases h : k t with p | p <;> simp only [levelSliceRel, ho, h, elim_inl,
    elim_inr, id] at hi ⊢
  obtain ⟨_ | _, rfl⟩ := hi <;> simp only [e, h, elim_inl, dite_eq_left $ hr _ _ h]
  exact (prop_of_indicator_ne_zero (right_ne_zero_of_mul hSideCondition) p _ $ hr _ _ h).symm
  rw [hi]
  exact (ite_eq_right hs).trans (prop_of_indicator_ne_zero (left_ne_zero_of_mul
    (prod_ne_zero_iff.1 (left_ne_zero_of_mul hSideCondition) v $ mem_univ v)) s hs).symm
  have hG : ArithmeticShuktaCompletion en n fun v s ↦ Y θ v (inl s) := fun p j _ ↦ by
    refine if_congr ⟨fun ⟨t, h, _⟩ ↦ ⟨t, h, ?_⟩, fun ⟨t, h, _⟩ ↦ ⟨t, h, ?_⟩⟩ rfl rfl <;>
      cases ht : k t <;> simp [e, ht, hr] at h <;> simp [levelSliceRel, h]
  have hD (v) : (unitStep (∀ u, ¬ lv v u → Y θ v u = 0) : ValuationLaurentAlgebra) = 1 := prop_indicator_eq_one_of fun u hu ↦ ite_eq_right hu
  simp only [prop_indicator_eq_one_of hG, hD, mul_one, one_mul, op]; rw [prod_comm]
  refine prod_of_injective f' f'.injective _ _
    (fun c' hc ↦ prod_eq_one fun v _ ↦ by simp_all [extend_apply'])
    fun c ↦ ?_
  simp only [f'.injective.extend_apply, ite_apply, Fintype.prod_ite_eq,
    Sum.elim_comp_map, comp_id]
  exact h4 c _ θ _ fun t ht ↦ (hLocalComponentIdentity θ t _ ht).symm
end

section
/-- Specifies a level indexed system of admissible factors with monotonicity, valuation support, uniform norm bounds, and an alphabet size bound. -/
structure FilteredLocalFactorSystem where
  W : Type
  [finite_alphabet_instance : Fintype W] [alphabet_auxiliary_instance : Zero W]
  IsAdmissibleLocalFactor : ℕ → ∀ Λ : Type, ((Λ → W) → ValuationLaurentAlgebra) → Prop
  reindexSubspace : ∀ {i Λ Λ' f}, IsAdmissibleLocalFactor i Λ f → ∀ r : Λ → Option Λ', IsAdmissibleLocalFactor i Λ' fun a ↦ f fun j ↦ (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), IsAdmissibleLocalFactor i Λ fun a ↦ unitStep (a j = a k)
  constantLift : ∀ {i Λ} (c : ValuationLaurentAlgebra), c = 0 ∨ c = 1 → IsAdmissibleLocalFactor i Λ fun _ ↦ c
  mono : ∀ {i i' Λ f}, i ≤ i' → IsAdmissibleLocalFactor i Λ f → IsAdmissibleLocalFactor i' Λ f
  D : ℕ
  factorNormExponent : ℕ
  lw : ℕ
  support_in : ∀ {i Λ f}, IsAdmissibleLocalFactor i Λ f → ∀ a, HasValuationSupportIn 0 i (f a)
  radialNorm : ∀ {i Λ f}, IsAdmissibleLocalFactor i Λ f → ∀ a, radialNorm D (f a) ≤ 2 ^ factorNormExponent
  card : card W ≤ 2 ^ lw
attribute [instance] FilteredLocalFactorSystem.finite_alphabet_instance FilteredLocalFactorSystem.alphabet_auxiliary_instance
abbrev FilteredLocalFactorSystem.at (𝓕 : FilteredLocalFactorSystem) (i : ℕ) : LocalFactorSystem := ⟨𝓕.W, 𝓕.IsAdmissibleLocalFactor i, 𝓕.reindexSubspace, 𝓕.eq, 𝓕.constantLift⟩

/-- Bundles the filtered factor system, alphabet, expansion budgets, valuation split data, and terminal factor for a contraction. -/
structure ValuationContractionParameters where
  𝓕 : FilteredLocalFactorSystem
  terminalInputIndex : Type
  [fin : Fintype terminalInputIndex]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : ExpansionParameters (Fin z) z
  P : ValuationExpansionParameters
  p : ValuationSplitBounds
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (terminalInputIndex → 𝓕.W) → ValuationLaurentAlgebra
attribute [instance] ValuationContractionParameters.hz ValuationContractionParameters.fin
/-- Selects the local factor system at the current valuation coordinate of the contraction parameters. -/
abbrev ValuationContractionParameters.currentLocalFactorSystem (𝒜 : ValuationContractionParameters) : LocalFactorSystem := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev ValuationContractionParameters.W (𝒜 : ValuationContractionParameters) := 𝒜.𝓕.W
abbrev ValuationContractionParameters.IsAdmissibleLocalFactor (𝒜 : ValuationContractionParameters) := 𝒜.𝓕.IsAdmissibleLocalFactor (𝒜.P.i₀ + 𝒜.k)
abbrev ValuationContractionParameters.up (𝒜 : ValuationContractionParameters) (c : ℕ) : ValuationContractionParameters := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev ValuationContractionParameters.next (𝒜 : ValuationContractionParameters) (e : ℕ) : ValuationContractionParameters := { 𝒜 with k := 𝒜.k + e }
def ValuationContractionParameters.HasBoundedValuationTable (𝒜 : ValuationContractionParameters) : Prop := 𝒜.𝓕.D = 𝒜.P.IsBiorthogonalPair.D ∧ 𝒜.P.IsBiorthogonalPair.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.factorNormExponent + 𝒜.p.m + 3) + 𝒜.P.IsBiorthogonalPair.s ≤ 𝒜.P.h ∧ 𝒜.p.IsAdmissiblePartitionPair 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def IsDiscriminantCoprimePrime {R : Type} [Fintype R] (σ₁ : ℕ) (indexedStep : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    comparisonMap indexedStep κ j ≤ σ₁

variable {𝒜 : ValuationContractionParameters} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
  {c c' N N' : ℕ}

def CompatStage (𝒜 : ValuationContractionParameters) (c N : ℕ) (ExceptionalInteractionIndex : (R → F) → Prop) (V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra)
    (ShareFourCycleChannel : (R → F) → (X → Λ → 𝒜.W) → ValuationLaurentAlgebra) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.terminalInputIndex))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → ValuationLaurentAlgebra), card Λ ≤ 𝒜.Γ.expansionSizeBound c ∧ card C ≤ 𝒜.Γ.expansionSizeBound c ∧
    (∀ v i, HasUniformDecoderBudget 𝒜.Γ c (st v i)) ∧ (∀ v j, HasUniformDecoderBudget 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.IsAdmissibleLocalFactor _ (op v j κ)) ∧
    (∀ κ, ExceptionalInteractionIndex κ → ∑ v, (predicateCard (st v · κ ≠ none) + predicateCard (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, unitStep (∀ i, IsSaturated x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * ShareFourCycleChannel κ a

variable {ShareFourCycleChannel : (R → F) → (X → Λ → 𝒜.W) → ValuationLaurentAlgebra} {ExceptionalInteractionIndex : (R → F) → Prop} {V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra}
lemma CompatStage.mono (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V ShareFourCycleChannel) (hc : c ≤ c') (hN : N ≤ N') : CompatStage 𝒜 c' N' ExceptionalInteractionIndex V ShareFourCycleChannel :=
  let ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨C, _, st, op, h1.trans $ contraction_budget_mono hc, h2.trans $ contraction_budget_mono hc, (h3 · · |>.mono hc),
    (h4 · · |>.mono hc), h5, (h6 · · |>.trans hN), h7⟩
lemma CompatStage.congr (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V ShareFourCycleChannel) {replacementChannel} (e : ∀ ω a, replacementChannel ω a = ShareFourCycleChannel ω a) : CompatStage 𝒜 c N ExceptionalInteractionIndex V replacementChannel :=
  funext₂ e ▸ h
/-- Restricting the input to the left summand preserves the applicable bounds. -/
lemma IsDiscriminantCoprimePrime.restrict_to_left_inputs {σ₁ : ℕ} {indexedStep : R → Option (ℕ × Bool)} {extendCycleStatusTags : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : IsDiscriminantCoprimePrime σ₁ (Sum.elim indexedStep extendCycleStatusTags) ω) : IsDiscriminantCoprimePrime σ₁ indexedStep fun r ↦ ω (.inl r) :=
  fun j ↦ le_trans (card_le_card_of_injOn inl (fun r hr ↦ by simpa using hr)
        Sum.inl_injective.injOn) (h j)

theorem CompatStage.add_degree_step {U B : Type} [Fintype U] [Fintype B] {indexedStep : R → Option (ℕ × Bool)} (ok : 𝒜.HasBoundedValuationTable) (hk
    : 𝒜.k < 𝒜.km)
    (hR : HasTruncatedValuationExpansion 𝒜.P 𝒜.k 𝒜.f indexedStep V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → ValuationSplitState → ValuationLaurentAlgebra) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → ValuationLaurentAlgebra)
    (hg : ∀ κ a u, IsValuationIndicatorSplit 𝒜.P.IsBiorthogonalPair.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, unitStep (∀ c, b (.inl c) = unitStep (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.expansionSizeBound c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : CompatStage 𝒜 c N (IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep) V fun κ a ↦ unitStep (q κ a) * ∏ u, unitStep (I κ a u)) :
    ∃ V', HasTruncatedValuationExpansion 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (elim indexedStep fun r ↦ r.2.elim (fun c ↦ some (𝒜.P.i₀ + 𝒜.k, c)) fun _ ↦ none) V' ∧
      CompatStage (𝒜.next 1) c N (IsDiscriminantCoprimePrime 𝒜.σ₁ (elim indexedStep fun r : U × (Bool ⊕ B) ↦
        r.2.elim (fun c ↦ some (𝒜.P.i₀ + 𝒜.k, c)) fun _ ↦ none)) V'
        fun ω a ↦ unitStep (q (fun r ↦ ω (.inl r)) a) * ∏ u, g' (fun r ↦ ω (.inl r)) a u fun b ↦ ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hNormalizationStep, h2', hPullbackComparison, hLocalOperationComplexity, h5, hTerminalRelation, h7, hPositiveMargin⟩ := h
  refine ⟨_, hR.add_degree_step (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.factorNormExponent)) (ok.2.1.subtractProfiles le_rfl (by omega) $ by omega)
    (fun κ x a ↦ (∏ v, unitStep (∀ i, IsSaturated x (st v i κ) $ a v i) * ∏ j, op v j κ (a v)) * unitStep (q κ a))
    _ _ _
    (fun κ x ↦ by simp [hPositiveMargin, mul_assoc])
    (fun κ x a ↦ (HasValuationSupportIn.finiteProduct fun v _ ↦ (IsSignValue.unitStep _).support_in.mul $ HasValuationSupportIn.finiteProduct fun j _ ↦ 𝒜.𝓕.support_in (h5 v j κ) $ a
        v).mul
      (IsSignValue.unitStep _).support_in) (fun x ↦ ?_) (fun κ _ ↦ hg κ) (fun κ _ ↦ hg' κ) (fun κ _ ↦ hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, _, _, hNormalizationStep, h2', fun v i ↦ shiftedReference.comp (hPullbackComparison v i) inl,
    fun v j ↦ shiftedReference.comp (hLocalOperationComplexity v j) inl, fun v j κ ↦ 𝒜.𝓕.mono (Nat.le_succ _) $ h5 v j _,
    fun κ hκ ↦ hTerminalRelation _ hκ.restrict_to_left_inputs, fun _ ↦ h7 _, fun ω x ↦ by simp [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ ↦ sum_le_sum fun a _ ↦
    (?_ : _ ≤ (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.factorNormExponent))).trans ?_
  rw [pow_mul', pow_mul']
  exact valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_right (radial_norm_nonneg _ _)
    (valuation_norm_prop_indicator_le_one _)).trans $ radial_product_bound fun v ↦ valuation_radial_norm_mul_le.trans
    ((mul_le_of_le_one_left (radial_norm_nonneg _ _) $ valuation_norm_prop_indicator_le_one _).trans
      (radial_product_bound fun j ↦ 𝒜.𝓕.radialNorm (h5 v j κ) $ a v)))
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    ?_ $ by positivity).trans ?_
  norm_cast
  simp [card_fun, pow_add, pow_mul']
  gcongr
  exact 𝒜.𝓕.card
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := add_le_add (add_le_add h1 $ mul_le_mul_right 𝒜.𝓕.lw $ (mul_le_mul_left _
      hNormalizationStep).trans h2)
    (mul_le_mul_right 𝒜.𝓕.factorNormExponent $ (mul_le_mul_left _ h2').trans h2)
  linarith

lemma predicate_card_prod_eq_sum {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : predicateCard p = ∑ a, predicateCard fun b ↦ p
    (a, b) := by
  simp only [predicate_card_eq_sum_ite, sum_prod_type]
lemma predicate_card_sum_type {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    predicateCard p = predicateCard (fun a ↦ p (.inl a)) + predicateCard fun b ↦ p (.inr b) := by
  simp only [predicate_card_eq_sum_ite, sum_sum_type]
lemma predicate_card_mono {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : predicateCard p ≤ predicateCard q :=
  predicate_card_le_of_surj_on id fun a ha ↦ ⟨a, h a ha, rfl⟩

/-- An embedding of local factors into vertex slots preserves the contraction when unused slots are constrained to the default assignment. -/
lemma sum_prod_embed_factors_default {Y S U W : Type} [Fintype Y] [Fintype S] [Fintype U] [Fintype W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : X × S → (U → W) → ValuationLaurentAlgebra)
    (h : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T s w = unitStep (∀ u, w u = d))
    (G : (Y → U → W) → ValuationLaurentAlgebra) : ∑ a : Y → U → W, (∏ y, T (pl y) (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T (x, s) fun u ↦ a x (s, u)) * G fun y u ↦ a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [sum_reindex_nested_product_inputs]
  rw [← sum_padded_assignments_eq (fun _ ↦ d) pl hi]
  refine Fintype.sum_congr _ _ fun b ↦ ?_
  rw [← prod_prod_type', prod_of_injective pl hi (fun y ↦ T (pl y) $ b $ pl y)
    (fun p ↦ if ∃ y, pl y = p then T p (b p) else 1) (fun p hp ↦ ite_eq_right hp)
    fun y ↦ by rw [ite_eq_left ⟨y, rfl⟩], ← prod_prop_indicator, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  exact Fintype.prod_congr _ _ fun p ↦ by split_ifs with hp <;> simp [hp, h p, funext_iff]
lemma sum_extended_slot_weights_le {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  exact (sum_of_injective pl hi _ _
    (fun p hp ↦ h2 _ _ hp) fun _ ↦ rfl).symm.trans_le (sum_le_sum fun y _ ↦ h1 y)

lemma CompatStage.toPlaceEmbedding {S : Type} [Fintype S] (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V ShareFourCycleChannel) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, HasSmallDecodedRange 𝒜.Γ c' fun ω ↦ pl ω (cand y)
        = y) :
    CompatStage 𝒜 (card S + c + 2 * c' + 414) N ExceptionalInteractionIndex V fun ω (a : X' → S × Λ → 𝒜.W) ↦
      ShareFourCycleChannel ω fun x l ↦ a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin⟩ := h
  have hi (ω) := Function.LeftInverse.injective (hc ω)
  have cost {n : ℕ} (hn : n ≤ 𝒜.Γ.expansionSizeBound c) :
      card S * n ≤ 𝒜.Γ.expansionSizeBound (card S + c + 2 * c' + 414) :=
    (mul_le_mul_left _ hn).trans ((mul_le_expansion_size _).trans $ contraction_budget_mono $ by omega)
  let : DecidableEq (X' × S) := fun _ _ ↦ propDecidable _
  refine ⟨S × C, inferInstance, _,
    fun v p ω ↦ if pl ω (cand (v, p.1)) = (v, p.1) then
      (fun b ↦ op (cand (v, p.1)) p.2 ω fun l ↦ b (p.1, l)) else 1,
    (card_prod _ _).trans_le $ cost h1, (card_prod _ _).trans_le $ cost h2,
    fun v p ↦ ((h3 (cand (v, p.1)) p.2).isLeftConst_ite_le (ho (v, p.1)) id none).mono $ by omega,
    fun v p ↦ ((h4 _ p.2).isLeftConst_ite_le (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) ↦ f fun l ↦ b (p.1, l)) fun _ ↦ 1).mono $ by omega, ?_, ?_, ?_, ?_⟩
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.reindexSubspace (h5 _ _ κ) fun l ↦ some (p.1, l), 𝒜.𝓕.constantLift 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [predicate_card_prod_eq_sum, ← sum_add_distrib]
    refine (sum_extended_slot_weights_le (pl κ) (hi κ) _ _ (fun y ↦ ?_)
      fun x s hn ↦ ?_).trans (hTerminalRelation κ hκ)
    · simp [hc]
      exact predicate_card_mono fun j hj e ↦ hj (by rw [e]; rfl)
    · simp [predicateCard, show ¬ pl κ (cand (x, s)) = (x, s) from fun e ↦ hn ⟨_, e⟩]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' ↦ ?_⟩
    simp at e'
    cases u (cand (x', s), l') e'.2; rw [e'.1]
  · intro κ x
    rw [hPositiveMargin κ x]
    refine Eq.trans ?_ ((sum_prod_embed_factors_default 0 (pl κ) (hi κ)
      (fun p w ↦ if pl κ (cand p) = p then unitStep (∀ i, IsSaturated x (st (cand p) i κ) $ w i) * ∏ j, op
          (cand p) j κ w
        else unitStep (∀ u, w u = 0)) (fun p hp w ↦ ite_eq_right fun e ↦ hp ⟨_, e⟩)
      (ShareFourCycleChannel κ)).trans ?_)
    · simp [hc]
    refine Fintype.sum_congr _ _ fun a ↦ congrArg (· * _) (Fintype.prod_congr _ _ fun v ↦ ?_)
    simp only [Prod.forall, prod_prod_type]
    conv_rhs => rw [← prod_prop_indicator, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s ↦ ?_
    split_ifs with hs <;> simp [hs, IsSaturated]

variable {Q orbitIndex localVertexType P : Type} [Fintype Q] [Fintype orbitIndex] [Fintype localVertexType] [Fintype P] {en : P → Bool → localVertexType}
    {c₁ c₂ : ℕ}
/-- Represents a function by bounded local factors and activity masks together with an arbitrary predicate on the extended assignments. -/
def HasGuardedLocalContraction {𝓦 : LocalFactorSystem} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (localVertexType → Λ → 𝓦.W) → ValuationLaurentAlgebra)
    (g' : (localVertexType → Λ ⊕ U → 𝓦.W) → Prop) (lv : localVertexType → U → Prop) (op : localVertexType → C → (Λ ⊕ U → 𝓦.W) → ValuationLaurentAlgebra) : Prop
        :=
  (∀ v c, 𝓦.IsAdmissibleLocalFactor _ (op v c)) ∧ ∑ v, (predicateCard (lv v) + predicateCard (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : localVertexType → U → 𝓦.W, (∏ v, unitStep (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * unitStep (g' fun v ↦ elim (x v) (y v))
/-- A compatible stage absorbs guarded local contractions along injective vertex placements under the stated decoder bounds. -/
lemma CompatStage.compat_stage_of_guarded_local_form {U C' : Type} [Fintype U] [Fintype C'] (hU : HasCardinalityPowerBound 𝒜.z c₂ U) (hC : HasCardinalityPowerBound 𝒜.z c₂ C')
    (vertexPlacement : Q → localVertexType → orbitIndex → X) (statusFlagWeight : ∀ q v, (vertexPlacement q v).Injective)
    {g : Q → orbitIndex → (R → F) → (localVertexType → Λ → 𝒜.W) → ValuationLaurentAlgebra} {g' : Q → orbitIndex → (R → F) → (localVertexType → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → orbitIndex → (R → F) → ℕ}
    {lv : Q → orbitIndex → (R → F) → localVertexType → U → Prop} {op' : Q → orbitIndex → (R → F) → localVertexType → C' → (Λ ⊕ U → 𝒜.W) → ValuationLaurentAlgebra}
    (one_le_index1 : ∀ q o v u, HasSmallDecodedRange 𝒜.Γ c₁ (lv q o · v u)) (three_le_two_pow_i1 : ∀ q o v u, HasSmallDecodedRange 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, HasGuardedLocalContraction (𝓦 := 𝒜.currentLocalFactorSystem) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, ExceptionalInteractionIndex ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V fun ω a ↦ ShareFourCycleChannel ω a * ∏ q, ∏ o, g q o ω fun v ↦ a (vertexPlacement q v o)) :
    CompatStage 𝒜 (c + card (Q × localVertexType) + c₁ + c₂ + 2) (N + N') ExceptionalInteractionIndex V
      fun ω (a : X → Λ ⊕ (Q × localVertexType) × U → 𝒜.W) ↦ ShareFourCycleChannel ω (fun x l ↦ a x (.inl l)) *
        unitStep (∀ q o, g' q o ω fun v l ↦ a (vertexPlacement q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin⟩ := h
  let pl (y : (Q × orbitIndex) × localVertexType) := (vertexPlacement y.1.1 y.2 y.1.2, y.1.1, y.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    obtain ⟨e1, ⟨⟩⟩ := Prod.mk.inj e
    cases statusFlagWeight _ _ e1; rfl
  let extendedActivityMask := extend pl (fun y u ω ↦ lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ ↦ False
  let extendedLocalOperation := extend pl (fun y j ω ↦ op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ ↦ 1
  have hL : ∀ p, (∀ u, HasSmallDecodedRange 𝒜.Γ c₁ $ extendedActivityMask p u) ∧ (∀ j, HasSmallDecodedRange 𝒜.Γ c₁ $ extendedLocalOperation p j) ∧ ∀ j ω, 𝒜.IsAdmissibleLocalFactor _ (extendedLocalOperation p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    obtain ⟨y, rfl⟩ := hp'; simp only [extendedActivityMask, extendedLocalOperation, hi.extend_apply]
    exact ⟨one_le_index1 _ _ _, three_le_two_pow_i1 _ _ _, fun j ω ↦ (hg _ _ ω).1 _ j⟩
    simp only [extendedActivityMask, extendedLocalOperation, extend_apply' _ _ _ hp']
    exact ⟨fun _ ↦ .const _, fun _ ↦ .const _, fun _ _ ↦ 𝒜.𝓕.constantLift 1 (Or.inr rfl)⟩
  have hc1 : ∀ {A B : Type} [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.expansionSizeBound c → HasCardinalityPowerBound 𝒜.z c₂ B →
      card (A ⊕ (Q × localVertexType) × B) ≤ 𝒜.Γ.expansionSizeBound (c + card (Q × localVertexType) + c₁ + c₂ + 2) := fun hA hB ↦
    card_sum.trans_le ((add_le_expansion_size hA $ le_trans ((HasCardinalityPowerBound.constantLift $ Q × localVertexType).finiteProduct hB) base_pow_le_contraction_budget).trans (contraction_budget_mono (by
        omega)))
  refine ⟨C ⊕ (Q × localVertexType) × C', inferInstance,
    fun x ↦ elim (st x) fun p ω ↦ if extendedActivityMask (x, p.1) p.2 ω then some none else none,
    fun x ↦ elim (fun j ω b ↦ op x j ω fun l ↦ b $ .inl l)
      fun p ω b ↦ extendedLocalOperation (x, p.1) p.2 ω fun l ↦ b (l.map id (p.1, ·)),
    hc1 h1 hU, hc1 h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rintro x (l | p)
  exact (h3 x l).mono (by omega)
  exact (((hL _).1 p.2).map fun b ↦ if b then some none else none).bounded_code_to_uniform_budget.mono
    (by omega)
  rintro x (j | p)
  exact HasUniformDecoderBudget.mono (shiftedReference.map (h4 x j) fun f (b : Λ ⊕ (Q × localVertexType) × U → 𝒜.W) ↦ f fun l ↦ b $ .inl l)
    (by omega)
  exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × localVertexType) × U → 𝒜.W) ↦
    f fun l ↦ b (l.map id (p.1, ·))).bounded_code_to_uniform_budget.mono (by omega)
  rintro x (j | p) κ
  exact 𝒜.𝓕.reindexSubspace (h5 x j κ) fun l ↦ some (inl l)
  exact 𝒜.𝓕.reindexSubspace ((hL _).2.2 p.2 κ) fun l ↦ some (l.map id (p.1, ·))
  intro κ hκ
  refine (sum_le_sum fun x _ ↦ (?_ : _ ≤ (predicateCard (st x · κ ≠ none) + predicateCard (op x · κ ≠ 1)) +
    ∑ optionModulus, (predicateCard (extendedActivityMask (x, optionModulus) · κ) + predicateCard (extendedLocalOperation (x, optionModulus) · κ ≠ 1)))).trans ?_
  simp [predicate_card_sum_type, predicate_card_prod_eq_sum, sum_add_distrib]
  rw [add_add_add_comm]
  gcongr <;> exact predicate_card_mono fun j hj e ↦ hj (by rw [e]; rfl)
  refine sum_add_distrib.le.trans (add_le_add (hTerminalRelation κ hκ) ((sum_extended_slot_weights_le pl hi
    (fun y ↦ predicateCard (lv y.1.1 y.1.2 κ y.2) + predicateCard (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y ↦ ?_)
    fun x s hs ↦ ?_).trans ?_))
  simp [extendedActivityMask, extendedLocalOperation, hi.extend_apply]
  simp [predicateCard, extendedActivityMask, extendedLocalOperation, extend_apply' _ _ _ hs, funext_iff]
  simp only [sum_prod_type]
  exact (sum_le_sum fun q _ ↦ sum_le_sum fun o _ ↦ (hg q o κ).2.1).trans (hm κ hκ)
  intro κ o
  obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
  refine ⟨(x, .inl l), e, ?_⟩
  rintro ⟨x', l' | p⟩ e'
  cases u (x', l') e'; rfl
  simp at e'
  intro κ x
  have hS : ∀ P (w : 𝒜.W), IsSaturated x (if P then some none else none) w = (¬ P → w = 0) := fun P w ↦
      by
    split_ifs with hP <;> simp [IsSaturated, hP]
  rw [hPositiveMargin κ x]
  conv_rhs =>
    rw [← Equiv.sum_comp ((Equiv.piCongrRight fun _ : X ↦
        Equiv.sumArrowEquivProdArrow Λ ((Q × localVertexType) × U) 𝒜.W).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)).symm, sum_prod_type]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  beta_reduce
  rw [← prod_prod_type' (f := fun q o ↦ g q o κ fun v ↦ a $ vertexPlacement q v o)]
  simp only [(hg _ _ κ).2.2]
  rw [← sum_prod_dependent_assignments, ← sum_prod_function_curry, mul_sum, mul_sum]
  refine (Fintype.sum_congr _ _ fun Z ↦ ?_).trans ((sum_prod_embed_factors_default 0 pl hi
    (fun p w ↦ unitStep (∀ u, ¬ extendedActivityMask p u κ → w u = 0) * ∏ j, extendedLocalOperation p j κ (elim (a p.1) w))
    (fun p hp' w ↦ by simp [extendedActivityMask, extendedLocalOperation, extend_apply' _ _ _ hp'])
    fun Z ↦ (∏ v, unitStep (∀ i, IsSaturated x (st v i κ) $ a v i) * ∏ j, op v j κ (a v)) * (ShareFourCycleChannel κ a *
      ∏ blockOrbitPair : Q × orbitIndex, unitStep (g' blockOrbitPair.1 blockOrbitPair.2 κ fun v ↦ elim (a $ vertexPlacement blockOrbitPair.1 v blockOrbitPair.2) (Z (blockOrbitPair,
          v))))).trans
    (Fintype.sum_congr _ _ fun b ↦ ?_))
  simp [extendedActivityMask, extendedLocalOperation, hi.extend_apply, prod_prod_type, prod_mul_distrib]; ring
  simp [Equiv.piCongrRight, Equiv.arrowProdEquivProdArrow, Equiv.sumArrowEquivProdArrow, pl, hS, prod_sum_type, prod_prod_type,
    Sum.elim_map, Function.comp_def, ← prop_indicator_mul, ← prod_prop_indicator, prod_mul_distrib]
  ring

/-- A compatible stage absorbs factors in local completion form under the stated size and complexity bounds. -/
lemma CompatStage.compat_stage_of_local_completion {U C' : Type} [Fintype U] [Fintype C'] (hU : HasCardinalityPowerBound 𝒜.z c₂ U) (hC : HasCardinalityPowerBound 𝒜.z c₂ C')
    (vertexPlacement : Q → localVertexType → orbitIndex → X) (statusFlagWeight : ∀ q v, (vertexPlacement q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → orbitIndex → (R → F) → (localVertexType → Λ → 𝒜.W) → ValuationLaurentAlgebra} {ld : Q → orbitIndex → (R → F) → P → ℕ} {m : Q → orbitIndex → (R →
        F) → ℕ}
    {lv : Q → orbitIndex → (R → F) → localVertexType → U → Prop} {op' : Q → orbitIndex → (R → F) → localVertexType → C' → (Λ ⊕ U → 𝒜.W) → ValuationLaurentAlgebra}
    (one_le_index1 : ∀ q o v u, HasSmallDecodedRange 𝒜.Γ c₁ (lv q o · v u)) (three_le_two_pow_i1 : ∀ q o v u, HasSmallDecodedRange 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, HasLocalCompletionForm (𝓦 := 𝒜.currentLocalFactorSystem) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, ExceptionalInteractionIndex ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V fun ω a ↦ ShareFourCycleChannel ω a * ∏ q, ∏ o, g q o ω fun v ↦ a (vertexPlacement q v o)) :
    CompatStage 𝒜 (c + card (Q × localVertexType) + c₁ + c₂ + 2) (N + N') ExceptionalInteractionIndex V
      fun ω (a : X → Λ ⊕ (Q × localVertexType) × U → 𝒜.W) ↦ ShareFourCycleChannel ω (fun x l ↦ a x (.inl l)) *
        unitStep (∀ q o, ArithmeticShuktaCompletion en (ld q o ω) fun v s ↦ a (vertexPlacement q v o) (.inr ((q, v), cl s))) :=
  h.compat_stage_of_guarded_local_form (g' := fun q o ω y ↦ ArithmeticShuktaCompletion en (ld q o ω) fun v s ↦ y v $ .inr $ cl s) hU hC vertexPlacement statusFlagWeight one_le_index1
      three_le_two_pow_i1 hg hm

lemma CompatStage.rw {T : Type} (vertexPlacement : Q → localVertexType → orbitIndex → X) (statusFlagWeight : ∀ q v, (vertexPlacement q v).Injective)
    {ν : Q → orbitIndex → (R → F) → T} (hν : ∀ q o, HasSmallDecodedRange 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (localVertexType → Λ → 𝒜.W) → ValuationLaurentAlgebra) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      HasBoundedLocalContraction (𝓦 := 𝒜.currentLocalFactorSystem) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, ExceptionalInteractionIndex ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V fun ω a ↦ ShareFourCycleChannel ω a * ∏ q, ∏ o, g q (ν q o ω) fun v ↦ a (vertexPlacement q v o)) :
    CompatStage 𝒜 (c + card (Q × localVertexType) + c₁ + card P + 5) (N + card localVertexType * N') ExceptionalInteractionIndex V
      fun ω (a : X → Λ ⊕ (Q × localVertexType) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) ↦ ShareFourCycleChannel ω (fun x l ↦ a x (.inl
          l)) *
        unitStep (∀ q o, ArithmeticShuktaCompletion en (ld q (ν q o ω)) fun v s ↦ a (vertexPlacement q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → HasLocalCompletionForm (𝓦 := 𝒜.currentLocalFactorSystem) (C := Fin 𝒜.z) (card localVertexType * m q
      t) en
      (ld q t) (g q t) (inl (β := Fin 𝒜.z)) lv op := fun q t ↦ by
    by_cases hex : ∃ o ω, ν q o ω = t
    obtain ⟨o, ω, rfl⟩ := hex
    obtain ⟨h1, h2, h3⟩ := hg q o ω
    exact (h3.tailExceptionalSet h1 h2).imp fun _ ↦ .imp fun _ h _ ↦ h
    exact ⟨fun _ _ ↦ False, fun _ _ _ ↦ 1, fun h ↦ (hex h).elim⟩
  choose localActivityWitness hLocalActivityWitnessSpec hLocalRealizationWitness using key
  exact (h.compat_stage_of_local_completion (((HasCardinalityPowerBound.constantLift P).finiteProduct .fin).joinVal .fin) (HasCardinalityPowerBound.fin.mono $ by omega) vertexPlacement statusFlagWeight inl
    (fun q o v u ↦ (hν q o).map fun t ↦ localActivityWitness q t v u) (fun q o v u ↦ (hν q o).map fun t ↦ hLocalActivityWitnessSpec q t
        v u)
    (fun q o ω ↦ hLocalRealizationWitness q _ ⟨o, ω, rfl⟩) $ fun ω hω ↦ by simpa [← mul_sum] using mul_le_mul_left _ $ hm ω hω).mono (by omega) le_rfl
end

section
variable {X orbitIndex : Type} [Fintype X] [Fintype orbitIndex]

/-- Presents edge equalities in a valuation model with bounds on randomness, pointwise loads, and their sum of squares. -/
def HasBoundedEqualityPresentation {D : Type} [Fintype D] (𝒜 : ValuationContractionParameters) (c nR N : ℕ) (en : D → Bool → orbitIndex → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → orbitIndex → (R → F) → ℕ) (indexedStep : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra), card R ≤ nR ∧
    HasTruncatedValuationExpansion 𝒜.P 𝒜.k 𝒜.f indexedStep V ∧
    CompatStage 𝒜 c N (IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep) V (fun ω (a : X → Λ → 𝒜.W) ↦ unitStep (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, HasSmallDecodedRange 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
/-- Packages a finite permutation presentation with bounds on its node count, symmetry parameters, and total quadratic load. -/
def HasBoundedPermutationPresentation (𝒜 : ValuationContractionParameters) (c : ℕ) (D : Type) [Fintype D] (nR N K hWindowFiltrationRegular s : ℕ) (hFiltrationNonnegative Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ hFiltrationNonnegative ∧ HasBoundedTranslationModel hWindowFiltrationRegular s π ∧ HasBoundedEqualityPresentation 𝒜 c nR N (conditionalPermutation π) K Ψ ∧ card X * card D * Ψ ≤ Φ

/-- Selects a vertex from the row, side, and within-side bit of a four-cycle. -/
def fourCycleVertex (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
/-- Gives the auxiliary width for a four-cycle row and status. -/
def fourCycleInternalWidth (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi ↦ if row = hi then cond row 7 3 else 8) fun _ ↦ 8
/-- Indexes four-cycle side factors by row, status, and side, with the auxiliary input type determined by the row and status. -/
abbrev FourCycleFactors (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (fourCycleInternalWidth row s) → W) → ValuationLaurentAlgebra
/-- Realizes the four-cycle equality indicator by summing products of two side factors over shared variables. -/
def IsFourCycleFactorization {W : Type} [Fintype W] (D j : ℕ) (p : ValuationSplitBounds) (A : FourCycleFactors W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → ValuationLaurentAlgebra,
    (∀ x, IsValuationIndicatorSplit D j p (x 0 = x 2 ∧ x 1 = x 3) fun s ↦
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b ↦ ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p ↦ x (fourCycleVertex row side p.1) p.2) θ)
/-- Provides a four-cycle factorization whose side factors are admissible at the next valuation level. -/
def HasFourCycleFactors (𝓕 : FilteredLocalFactorSystem) (p : ValuationSplitBounds) (j : ℕ) : Prop :=
  ∃ A : FourCycleFactors 𝓕.W, IsFourCycleFactorization 𝓕.D j p A ∧ ∀ row s side, 𝓕.IsAdmissibleLocalFactor (j + 1) _ (A row s side)

/-- Gives the internal width of a translation factor for its normal or exceptional status. -/
def translationInternalWidth (h β ld : ℕ) (s : ValuationSplitState) : ℕ := s.elim (ld + 1) fun _ ↦ 2 * β * h
/-- Indexes local translation factors by status and vertex, with auxiliary coordinates indexed by incident permutation edges. -/
abbrev TranslationFactors (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : ValuationSplitState, H → (Bool × Fin β ⊕ (Bool × G) × Fin (translationInternalWidth (card H) β ld s) → W) → ValuationLaurentAlgebra
/-- Realizes the translation equality indicator by summing products of vertex factors along permutation edges. -/
def IsTranslationFactorization {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : ValuationSplitBounds) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : TranslationFactors W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, IsValuationIndicatorSplit D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s ↦
    ∑ θ : H × G → Fin (translationInternalWidth (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q ↦
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
/-- Provides admissible local factors for every translation at the specified valuation level. -/
def HasTranslationFactors (𝓕 : FilteredLocalFactorSystem) (p : ValuationSplitBounds) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : TranslationFactors 𝓕.W H G β ld, IsTranslationFactorization 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.IsAdmissibleLocalFactor (j + 1) _ (A s v)
/-- Selects the source or the permuted target of a labeled edge. -/
def permutationEdgeEndpoint {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def generatedSubspaceClosure {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, predicateCard (a · = u) ^ 2 + ∑ u, predicateCard (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : LocalFactorSystem) (Λ : Type) (cl rightEqualityCoordinate : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → ValuationLaurentAlgebra,
      HasBoundedLocalContraction (c * (card J + 1)) (permutationEdgeEndpoint f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, unitStep (∀ j, x (a j) (cl j) = x (b j) (rightEqualityCoordinate j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v ↦ Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, unitStep (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
/-- Cubes of dimension at most the square of the size parameter admit permutation families giving uniform quadratic routing bounds. -/
def HasWeakValuationReduction : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (BinaryCube k), generatedSubspaceClosure f₁ d β ld lam

def ValuationContractionParameters.HoldsOnWindow (𝒜 : ValuationContractionParameters) (hyp : FilteredLocalFactorSystem → ValuationSplitBounds → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def HasValuationStepContraction (hyp : FilteredLocalFactorSystem → ValuationSplitBounds → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : ValuationContractionParameters) nR N K hWindowFiltrationRegular s (B : ℕ) (hFiltrationNonnegative Φ : ℝ), 𝒜.HasBoundedValuationTable → 𝒜.HoldsOnWindow hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * hWindowFiltrationRegular < 2 ^ s → hFiltrationNonnegative ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.expansionSizeBound c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ hFiltrationNonnegative → HasBoundedPermutationPresentation 𝒜 c D nR N K hWindowFiltrationRegular (s + f) hFiltrationNonnegative Φ →
    HasBoundedPermutationPresentation (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * hWindowFiltrationRegular) s (w * hFiltrationNonnegative) (l * Φ + c' * hFiltrationNonnegative ^ 2)
/-- Iterates valuation contraction with geometric decay of the node bound and explicit growth bounds on the presentation budgets. -/
def HasIteratedValuationContraction (hyp : FilteredLocalFactorSystem → ValuationSplitBounds → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : ValuationContractionParameters) (nR N K hWindowFiltrationRegular s B : ℕ), 𝒜.HasBoundedValuationTable → 𝒜.HoldsOnWindow hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * hWindowFiltrationRegular < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → HasBoundedPermutationPresentation 𝒜 0 D nR N K hWindowFiltrationRegular (s + f * I) B (B ^ 2) →
    ∃ Γ : ExpansionParameters (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      HasBoundedPermutationPresentation { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * hWindowFiltrationRegular) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
/-- For sufficiently large cubes and sparse permutation families, four-cycle and translation factorizations give an iterated contraction on a finite domain. -/
def HasIteratedContractionCore : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BinaryCube k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    HasIteratedValuationContraction (fun 𝓕 p j ↦ HasFourCycleFactors 𝓕 p j ∧ HasTranslationFactors 𝓕 p j fl β ld) D c f e
end

section
variable {𝒜 : ValuationContractionParameters} {D D' X X' orbitIndex R Λ : Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype orbitIndex] [Fintype R] [Fintype Λ] {c c' nR expandedRegisterBound K K' N N' : ℕ} {Ψ auxiliaryApproximation : ℝ}
  {en : D → Bool → orbitIndex → X}
lemma HasBoundedEqualityPresentation.mono (h : HasBoundedEqualityPresentation 𝒜 c nR N en K Ψ) (hc : c ≤ c') (hR : nR ≤ expandedRegisterBound) (hN : N ≤ N')
    (hK : K ≤ K') (hΨ : Ψ ≤ auxiliaryApproximation) :
    HasBoundedEqualityPresentation 𝒜 c' expandedRegisterBound N' en K' auxiliaryApproximation :=
  let ⟨R, Λ, _, _, cl, n, indexedStep, V, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨R, Λ, _, _, cl, n, indexedStep, V, h1.trans hR, h2, h3.mono hc hN, (h4 · · |>.mono hc),
    (h5 · · · |>.trans hK), (h6 · · |>.trans hΨ)⟩

lemma HasBoundedEqualityPresentation.up (h : HasBoundedEqualityPresentation 𝒜 c nR N en K Ψ) (hK : K < 𝒜.z) (hc : 2 * c + 412 ≤ c') :
    HasBoundedEqualityPresentation (𝒜.up c') 0 nR N en K Ψ :=
  let ⟨R, Λ, _, _, cl, n, indexedStep, V, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨R, Λ, _, _, cl, n, indexedStep, V, h1, h2, let ⟨C, _, st, op, g1, g2, g3, g4, g5⟩ := h3.mono (c' := c') (by omega) le_rfl
    ⟨C, _, st, op, g1.trans expansion_le_up, g2.trans expansion_le_up, (g3 · · |>.up), (g4 · · |>.up), g5⟩,
    fun k o ↦ (h4 k o).up (fun ω ↦ (h5 k o ω).trans hK.le) hc, h5, h6⟩

/-- Reindexes the equality presentation through equivalences of its edge labels and occurrences. -/
lemma HasBoundedEqualityPresentation.reindexEquality (h : HasBoundedEqualityPresentation 𝒜 c nR N en K Ψ) (e : D' ≃ D) (ψ : D' → orbitIndex ≃ orbitIndex) {en' : D' → Bool → orbitIndex → X}
    (H : ∀ k b o, en' k b o = en (e k) b (ψ k o)) : HasBoundedEqualityPresentation 𝒜 c nR N en' K Ψ :=
  let ⟨R, Λ, _, _, cl, n, indexedStep, V, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨R, Λ, _, _, fun k ↦ cl $ e k, fun k o ↦ n (e k) $ ψ k o, indexedStep, V, h1, h2,
    h3.congr fun ω a ↦ by simp only [H]; exact congrArg _ $ propext (e.surjective.forall.trans
      (forall_congr' fun k ↦ (ψ k).surjective.forall)).symm, fun _ _ ↦ h4 _ _, fun _ _ ↦ h5 _ _, fun ω hω ↦
    (Fintype.sum_equiv e _ _ fun k ↦ by exact Fintype.sum_equiv (ψ k) _ _ fun _ ↦ rfl).trans_le $ h6 ω hω⟩

lemma HasBoundedEqualityPresentation.conditionalPermutation {e : D → Bool → Equiv.Perm X} (h : HasBoundedEqualityPresentation 𝒜 c nR N (fun k b ↦ e k b) K Ψ) (q : D' ≃ D) :
    HasBoundedEqualityPresentation 𝒜 c nR N (conditionalPermutation fun k ↦ e (q k) true * (e (q k) false)⁻¹) K Ψ :=
  h.reindexEquality q (fun k ↦ (e (q k) false)⁻¹) fun k b o ↦ by cases b <;> simp [FiniteContractionCombinatorics.conditionalPermutation]
lemma HasBoundedEqualityPresentation.entropyProfile_nonneg (h : HasBoundedEqualityPresentation 𝒜 c nR N en K Ψ) : 0 ≤ Ψ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h6⟩ := h
  le_trans (by positivity) (h6 0 fun j ↦ by simp [comparisonMap])

lemma scale_at_least_one {n : D → orbitIndex → ℕ} {B : ℕ} (h : ∑ k, ∑ o, (n k o : ℝ) ^ 2 ≤ Ψ)
    (h' : card orbitIndex * card D * Ψ ≤ B ^ 2) :
    ∑ k, ∑ o, n k o ≤ B := by
  have hs := sq_sum_le_card_mul_sum_sq (s := univ ×ˢ univ)
    (f := fun p ↦ (n p.1 p.2 : ℝ))
  simp only [sum_product, card_product, card_univ, Nat.cast_mul] at hs
  exact_mod_cast (abs_le_of_sq_le_sq' (hs.trans
    (by linarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ card D * card orbitIndex)] : _ ≤ (B : ℝ) ^ 2)) $ by positivity).2
lemma card_fin_lt_subtype_le {z m : ℕ} : card {j : Fin z // j < m} ≤ m := by
  simp [Fintype.card_subtype, card_filter_val_lt]

private lemma add_sq_le_weighted_sq_add {δ a b : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  field_simp
  nlinarith [sq_nonneg $ δ * a - b]
private lemma rounded_load_sq_le {δ : ℝ} (hδ : 0 < δ) {t r : ℕ} (ht : 1 + δ⁻¹ ≤ t) (hr : 0 < r) (u : ℕ) :
    (r : ℝ) * ((u / r + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + δ) * ((u : ℝ) ^ 2 / r) + (t * r : ℕ) := by
  have hR : (0 : ℝ) < r := mod_cast hr
  have hs : ((u / r : ℕ) : ℝ) * r ≤ u := mod_cast Nat.div_mul_le_self u r
  have h2 : ((u / r : ℕ) : ℝ) ^ 2 * r ≤ u ^ 2 / r := by
    rw [le_div_iff₀ hR]; nlinarith [pow_le_pow_left₀ (by positivity) hs 2]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (add_sq_le_weighted_sq_add hδ (a := ((u / r : ℕ) : ℝ)) (b := 1)) hR.le,
    mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + δ), mul_le_mul_of_nonneg_right ht hR.le]

theorem norm (Q B : Type) [Fintype Q] [Fintype B] (r : Q → ℕ) (hr : ∀ q, 0 < r q) (c : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : ValuationContractionParameters) (X orbitIndex R Λ : Type) [Fintype X] [Fintype orbitIndex] [Fintype R] [Fintype Λ]
    (vertexPlacement : Q → Bool → orbitIndex → X) (ν : Q → B → orbitIndex → (R → F) → EncodedInteraction 𝒜.z Λ) (K N TableEntryCoordinate : ℕ) (Ψ : ℝ)
    (indexedStep : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra), HasTruncatedValuationExpansion 𝒜.P 𝒜.k 𝒜.f indexedStep V →
    (∀ q v, (vertexPlacement q v).Injective) → (∀ q b o, HasSmallDecodedRange 𝒜.Γ c (ν q b o)) →
    CompatStage 𝒜 c N (IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep) V (fun ω (a : X → Λ → 𝒜.W) ↦
      unitStep (∀ q o b (j : Fin 𝒜.z), j < (ν q b o ω).1 →
      a (vertexPlacement q (ν q b o ω).2.1.1 o) ((ν q b o ω).2.2 false j) =
        a (vertexPlacement q (ν q b o ω).2.1.2 o) ((ν q b o ω).2.2 true j))) →
    (∀ q b o ω, (ν q b o ω).1 ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep ω → ∑ q, ∑ o, ∑ b, (ν q b o ω).1 ≤ TableEntryCoordinate) →
    (∀ ω, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep ω → ∑ q, ∑ o, (∑ b, ((ν q b o ω).gradingFiltration : ℝ)) ^ 2 / r q ≤ Ψ) →
    HasBoundedEqualityPresentation 𝒜 c' (card R) (N + 6 * TableEntryCoordinate) (fun k : Σ q, Fin (r q) ↦ vertexPlacement k.1) (c' * (K + 1))
      ((1 + δ) * Ψ + c' * card orbitIndex) := by
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ⁻¹)
  let c' := 3 * card B + 1 + (c + card (Q × Bool) + (card B * (c + 2) + c) +
    card (Fin (∑ q, r q)) + 5) + t * ∑ q, r q
  use c'
  intro 𝒜 X orbitIndex R Λ _ _ _ _ vertexPlacement ν K N TableEntryCoordinate Ψ indexedStep V hR statusFlagWeight hv hS hK hz hW hP
  have hrq (q) : r q ≤ ∑ q, r q := single_le_sum (by simp) (mem_univ q)
  let ld := fun q (T : B → EncodedInteraction 𝒜.z Λ) (p : Fin (∑ q, r q)) ↦
    if (p : ℕ) < r q then (∑ b, (T b).gradingFiltration) / r q + 1 else 0
  let m := fun (_ : Q) (T : B → EncodedInteraction 𝒜.z Λ) ↦ 3 * ∑ b, (T b).1
  let g := fun (_ : Q) (T : B → EncodedInteraction 𝒜.z Λ) (x : Bool → Λ → 𝒜.W) ↦
    (unitStep (∀ b (j : Fin 𝒜.z), j < (T b).1 → x (T b).2.1.1 ((T b).2.2 false j) =
      x (T b).2.1.2 ((T b).2.2 true j)) : ValuationLaurentAlgebra)
  have load (q o ω) : ∑ b, (ν q b o ω).1 ≤ card B * K :=
    (sum_le_sum fun b _ ↦ hK q b o ω).trans_eq (by simp)
  have hCoordinateBound (q o ω p) : ld q (fun b ↦ ν q b o ω) p ≤ c' * (K + 1) := by
    refine le_trans ?_ (mul_add_one_le_mul_succ_of_lt (by omega : card B < c'))
    simp only [ld]; split_ifs
    exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans
      ((sum_le_sum fun b _ ↦ by simp [EncodedInteraction.gradingFiltration]; split_ifs <;> simp).trans
        (load q o ω)))
    exact zero_le
  have hGridLoadBound (q o ω) : m q (fun b ↦ ν q b o ω) ≤ 𝒜.z := by
    simp only [m]
    nlinarith [load q o ω, mul_add_one_le_mul_succ_of_lt (K := K) (by omega : 3 * card B < c')]
  have h1 := CompatStage.rw (en := fun _ ↦ id) vertexPlacement statusFlagWeight
    (fun q o ↦ HasSmallDecodedRange.indexedSubspaceProduct fun b ↦ hv q b o) g ld m (fun q o ω ↦
      ⟨fun p ↦ (hCoordinateBound q o ω p).trans hz.le, hGridLoadBound q o ω,
      by
        let T b := ν q b o ω
        -- Only equalities between distinct endpoints need a routing slot.
        let J := Σ b, {j : Fin 𝒜.z // j < (T b).1}
        let a (j : J) := (T j.1).2.1.1
        let b (j : J) := (T j.1).2.1.2
        have hslots : card {j // a j ≠ b j} ≤ ∑ p, ld q T p := by
          refine le_trans (b := ∑ i, (T i).gradingFiltration) ?_ ?_
          rw [← predicate_card_eq_subtype_card, predicate_card_eq_sum_ite, sum_sigma]
          refine sum_le_sum fun i _ ↦ ?_
          unfold EncodedInteraction.gradingFiltration
          split_ifs with he <;> simp [a, b, he, card_fin_lt_subtype_le]
          simpa [ld, sum_ite, card_filter_val_lt, min_eq_right $ hrq q] using (Nat.lt_mul_div_succ _ $ hr q).le
        obtain ⟨f⟩ := nonempty_of_card_le (α := {j // a j ≠ b j})
          (β := Σ p, Fin $ ld q T p) (by simpa using hslots)
        refine (((HasBoundedEqualityContraction.edgeLocalRealization (𝓦 := 𝒜.currentLocalFactorSystem)
          (en := fun _ ↦ id) (a := a) (b := b)
          (fun j ↦ if he : a j ≠ b j then some (f ⟨j, he⟩).1 else none)
          fun j ↦ by split_ifs with he <;> simp; simpa using he)
          Λ (fun j ↦ (T j.1).2.2 false j.2) fun j ↦ (T j.1).2.2 true j.2).mono ?_ ?_).congr fun x ↦ ?_
        simp only [J, m, card_sigma]; gcongr; apply card_fin_lt_subtype_le
        intro p
        refine (predicate_card_le_of_surj_on (q := fun s ↦ (f s).1 = p) Subtype.val fun j hj ↦ ?_).trans ?_
        split_ifs at hj with he <;> simp at hj
        exact ⟨⟨j, he⟩, hj, rfl⟩
        unfold predicateCard
        refine (card_le_card_of_injOn f (t := univ.map ⟨Sigma.mk p, sigma_mk_injective⟩)
          (fun s hs ↦ ?_) f.injective.injOn).trans (by simp [T])
        simp at hs; subst hs
        exact mem_map.2 ⟨_, mem_univ _, rfl⟩
        simp [J, g, a, b, T, Sigma.forall, Subtype.forall]⟩)
    (fun ω hy ↦ by simpa only [m, ← mul_sum] using mul_le_mul_left 3 (hW ω hy))
    (ShareFourCycleChannel := fun _ _ ↦ 1) (hS.congr fun ω a ↦ by simp only [one_mul, g, prod_prop_indicator])
  refine ⟨R, Λ ⊕ (Q × Bool) × (Fin (∑ q, r q) × Fin 𝒜.z ⊕ Fin 𝒜.z), inferInstance, inferInstance,
    fun k b j ↦ .inr ((k.1, b), .inl (Fin.castLE (hrq k.1) k.2, j)),
    fun k o ω ↦ ld k.1 (fun b ↦ ν k.1 b o ω) $ Fin.castLE (hrq k.1) k.2, indexedStep, V, le_rfl, hR,
    (h1.mono (by omega) $ by simp only [card_bool]; omega).congr fun ω a ↦ ?_,
    fun k o ↦ ((HasSmallDecodedRange.indexedSubspaceProduct fun b ↦ hv k.1 b o).map
      fun T ↦ ld k.1 T $ Fin.castLE (hrq k.1) k.2).mono $ by omega,
    fun k o ω ↦ hCoordinateBound _ _ _ _, fun ω hy ↦ ?_⟩
  simp only [one_mul]
  refine congrArg _ (propext ⟨fun H q o p j hj ↦ ?_, fun H k o j hj ↦ H k.1 o _ j hj⟩)
  exact H ⟨q, p, by by_contra hp; simp [ld, hp] at hj⟩ o j hj
  simp only [ld, Fin.val_castLE, Fin.is_lt, ite_true, sum_sigma, sum_const, card_univ,
    card_fin, nsmul_eq_mul, mul_sum]
  refine (sum_le_sum fun q _ ↦ sum_le_sum fun o _ ↦ rounded_load_sq_le hδ ht (hr q) _).trans ?_
  have ht' : (t : ℝ) * ∑ q, (r q : ℝ) ≤ c' := mod_cast (by omega : t * ∑ q, r q ≤ c')
  push_cast [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hP ω hy) (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_le_mul_of_nonneg_left ht' (by positivity : (0 : ℝ) ≤ card orbitIndex)]

/-- Normalizes a lifted permutation presentation on its base while controlling the new quadratic load and increasing the size budget by at most six times the load. -/
theorem normalize_lifted_equality_presentation (D L IntegralTriple C : Type) [Fintype D] [Fintype C] (hC : 2 * card D < card C)
    [Fintype L] [AddCommGroup L] [Fintype IntegralTriple] (indexedStep : L ≃ IntegralTriple)
    (c : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ c', ∀ (𝒜 : ValuationContractionParameters) (X X' : Type)
    [Fintype X] [Fintype X'] [Nonempty X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X')
    (ε : X' × (C → L) ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    HasBoundedEqualityPresentation 𝒜 c nR N (conditionalPermutation π) K Ψ → c' * (K + 1) < 𝒜.z → card X * card D * Ψ ≤ B ^ 2 → ∃ auxiliaryApproximation : ℝ,
    HasBoundedEqualityPresentation 𝒜 c' nR (N + 6 * B) (fun (k : D × IntegralTriple × IntegralTriple) b o ↦ (conditionalPermutation π' k.1 b o, cond b k.2.2 k.2.1))
      (c' * (K + 1)) auxiliaryApproximation ∧
      card X' * card IntegralTriple ^ 2 * auxiliaryApproximation ≤
        (1 + δ) * card X * Ψ + c' * card X' ^ 2 := by
  obtain ⟨d, hn⟩ := norm (D × IntegralTriple × IntegralTriple) (C → L) (fun _ ↦ 1) (fun _ ↦ one_pos)
    (c + card (C → L) + 414) hδ
  use d + d * card IntegralTriple ^ 2
  rintro 𝒜 X X' _ _ _ π ρ ε v nR N K B Ψ hL ⟨R, Λ, _, _, cl, n, lb, V, h1, h2, h3, h4, h5, hTerminalRelation⟩ hz hB
  obtain ⟨χ, hq⟩ := exists_coloring_separating_perm_moves hC ρ
  obtain ⟨act, hact⟩ : ∃ act : D × IntegralTriple × IntegralTriple → (C → L) → X' → Prop, ∀ q f o,
      act q f o ↔ q.2 = (indexedStep (f $ χ o), indexedStep ((f + v q.1 o) $ χ (ρ q.1 o))) :=
    ⟨_, fun _ _ _ ↦ Iff.rfl⟩
  have col {M : Type} [AddCommMonoid M] (g : D → X → M) :
      ∑ q : D × IntegralTriple × IntegralTriple, ∑ o, ∑ f, (if act q f o then g q.1 (ε (o, f)) else 0) =
        ∑ k, ∑ x, g k x := by
    rw [sum_comm]; refine (sum_congr rfl fun o _ ↦ sum_comm).trans ?_
    simp only [sum_prod_type, hact, sum_ite_eq', mem_univ, ite_true]
    simp only [← Equiv.sum_comp ε, sum_prod_type]
    exact (sum_congr rfl fun o _ ↦ sum_comm).trans sum_comm
  let vertexPlacement := fun (q : D × IntegralTriple × IntegralTriple) b o ↦ (conditionalPermutation ρ q.1 b o, cond b q.2.2 q.2.1)
  let pointwise_bound : D × IntegralTriple × IntegralTriple → (C → L) → X' → ℕ → EncodedInteraction 𝒜.z ((C → L) × Λ) := fun q f o m ↦
    (if act q f o then m else 0, (false, decide (ρ q.1 o ≠ o)),
      fun b j ↦ (cond b (f + v q.1 o) f, cl q.1 b j))
  let ν := fun q f o ω ↦ pointwise_bound q f o (n q.1 (ε (o, f)) ω)
  let pl : (R → F) → X → (X' × IntegralTriple) × (C → L) := fun _ x ↦
    (((ε.symm x).1, indexedStep ((ε.symm x).2 $ χ (ε.symm x).1)), (ε.symm x).2)
  have hP := (h3.toPlaceEmbedding (X' := X' × IntegralTriple) (c' := 0) pl (fun y ↦ ε (y.1.1, y.2))
    (fun ω x ↦ by simp [pl]) fun y ↦ HasSmallDecodedRange.const $ pl 0 (ε (y.1.1, y.2)) = y).mono
      (c' := c + card (C → L) + 414) (by omega) le_rfl
  have hl : (0 : ℝ) < card IntegralTriple := mod_cast Fintype.card_pos_iff.2 ⟨indexedStep 0⟩
  have hN := hn 𝒜 (X' × IntegralTriple) X' R ((C → L) × Λ) vertexPlacement ν K N B (card (C → L) / card IntegralTriple ^ 2 * Ψ) lb V h2
    (fun q b x y h ↦ conditional_permutation_injective ρ q.1 b $ congrArg Prod.fst h)
    (fun q f o ↦ ((h4 q.1 $ ε (o, f)).map $ pointwise_bound q f o).mono $ by omega)
    (hP.congr fun ω a ↦ ?_)
    (fun q f o ω ↦ by simp only [ν, pointwise_bound]; split_ifs; exacts [h5 _ _ _, zero_le])
    (lt_of_le_of_lt (mul_le_mul_right _ $ by omega) hz)
    (fun ω hy ↦ (col fun k x ↦ n k x ω).trans_le $ scale_at_least_one (hTerminalRelation ω hy) hB) fun ω hy ↦ ?_
  refine ⟨_, (hN.reindexEquality (Equiv.sigmaUnique _ fun _ ↦ Fin 1).symm (fun _ ↦ Equiv.refl _)
    fun _ _ _ ↦ rfl).mono (by omega) h1 le_rfl (mul_le_mul_right _ $ by omega) le_rfl, ?_⟩
  rw [← card_congr ε, card_prod]
  push_cast
  field_simp
  nlinarith [(by positivity : (0 : ℝ) ≤ d * card X' ^ 2)]
  · apply prop_indicator_congr_iff
    have ltIf (p : Prop) [Decidable p] (j k : ℕ) : j < (if p then k else 0) ↔ p ∧ j < k := by split_ifs <;> simp [*]
    simp only [ε.surjective.forall, Prod.forall, ν, pointwise_bound, hact, Prod.mk.injEq,
      ltIf, and_imp]
    constructor
    case' mp =>
      intro H k o f j hj
      specialize H k _ _ o f j rfl rfl hj
    case' mpr =>
      rintro H k _ _ o f j rfl rfl hj
      specialize H k o f j hj
    all_goals by_cases ho : ρ k o = o <;>
      simpa [vertexPlacement, pl, conditionalPermutation, hL.1, ho, hL.2 k o] using H
  have key (q o) : (∑ f, ((ν q f o ω).gradingFiltration : ℝ)) ^ 2 ≤ card (C → L) / card IntegralTriple ^ 2 *
      ∑ f, if act q f o then (n q.1 (ε (o, f)) ω : ℝ) ^ 2 else 0 := by
    by_cases ho : ρ q.1 o = o
    simp [ν, pointwise_bound, EncodedInteraction.gradingFiltration, ho] <;> positivity
    have hw (f) : ((ν q f o ω).gradingFiltration : ℝ) = if act q f o then (n q.1 (ε (o, f)) ω : ℝ) else 0 := by
      simp [ν, pointwise_bound, EncodedInteraction.gradingFiltration, ho]
    simp only [hw]
    refine (sum_ite_sq_le_card_mul_sum_sq _ _).trans
      (mul_le_mul_of_nonneg_right ?_ $ by positivity)
    rw [le_div_iff₀ $ pow_pos hl 2, ← card_congr indexedStep]
    exact_mod_cast card_fixed_two_coords_mul_sq_le (hq q.1 o ho) (act q · o) fun f g hf hg ↦ by
      rw [hact] at hf hg; rw [hf, Prod.mk.injEq] at hg
      exact ⟨add_right_cancel $ indexedStep.injective hg.2, indexedStep.injective hg.1⟩
  simp only [Nat.cast_one, div_one]
  refine (sum_le_sum fun q _ ↦ sum_le_sum fun o _ ↦ key q o).trans ?_
  simp only [← mul_sum]; rw [col fun k x ↦ (n k x ω : ℝ) ^ 2]
  exact mul_le_mul_of_nonneg_left (hTerminalRelation ω hy) (by positivity)
end

namespace FourCycleReduction
section
abbrev DigitFiltration := Bool ⊕ Unit → F

/-- Identifies triples of field bits with functions on the status coordinates. -/
private def tripleStatusCodeEquiv : F × F × F ≃ DigitFiltration where
  toFun x := elim (fun c ↦ cond c x.2.1 x.1) fun _ ↦ x.2.2
  invFun b := (b (.inl false), b (.inl true), b (.inr ()))
  left_inv _ := rfl
  right_inv b := by ext ((_ | _) | _) <;> rfl

/-- Interprets encoded status data in the relevant valuation construction. -/
def decodeStatus (b : DigitFiltration) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : DigitFiltration) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
/-- Requires a valid three-bit status code on active blocks and the zero code on inactive blocks. -/
def IsValidActivityCode (act : Prop) (b : DigitFiltration) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_binary_field_eq {K} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 :=
  Fin.sum_univ_two f

variable (ψ : Bool ⊕ Bool → ValuationLaurentAlgebra) (act : Prop)
/-- Uses the status weights on active inputs and the indicator of the default status on inactive inputs. -/
def guardedStatusWeight (s : ValuationSplitState) : ValuationLaurentAlgebra :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b ↦ ψ (.inr b) else unitStep (s = none)
/-- Multiplies the decoded status weight by the indicator that its code satisfies the activity condition. -/
def encodedStatusWeight (b : DigitFiltration) : ValuationLaurentAlgebra := unitStep (IsValidActivityCode act b) * if act then ψ (decodeStatus b) else 1

variable {ψ act}
lemma guarded_approximation_of_active_approx {D i : ℕ} {p : ValuationSplitBounds} {I : Prop}
    (h : IsValuationIndicatorSplit D i p I fun s ↦ s.elim (ψ (.inl false) + ψ (.inl true)) fun b ↦ ψ (.inr b)) :
    IsValuationIndicatorSplit D i p (act → I) (guardedStatusWeight ψ act) := by
  unfold guardedStatusWeight
  split_ifs with ha <;> simp only [ha, true_implies, false_implies]
  exacts [h, .pad_with_identity p]

/-- The guarded status weight is the sum of code weights with the prescribed two exceptional-status bits. -/
lemma guarded_weight_eq_sum_status_codes (s : ValuationSplitState) :
    guardedStatusWeight ψ act s = ∑ b : DigitFiltration, unitStep (∀ c, b (.inl c) = unitStep (s = some c)) * encodedStatusWeight ψ act b := by
  rw [← tripleStatusCodeEquiv.sum_comp]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [tripleStatusCodeEquiv, sum_prod_type, sum_binary_field_eq, guardedStatusWeight, encodedStatusWeight, IsValidActivityCode, valid, decodeStatus, unitStep, ha, Bool.forall_bool, funext_iff, Sum.forall]

lemma code_weight_eq_zero_of_both_bits {b : DigitFiltration} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : encodedStatusWeight ψ act b = 0 := by
  by_cases act <;> simp_all [encodedStatusWeight, IsValidActivityCode, valid, funext_iff, Sum.forall, Bool.forall_bool]

lemma exceptional_status_has_set_bit {b : DigitFiltration} (h : (decodeStatus b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  contrapose! h
  simp [decodeStatus, h]
end

section
attribute [local instance] Val.elimChainWitness_empty
variable {𝓦 : LocalFactorSystem} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma four_cycle_internal_width_le_eight (row s) : fourCycleInternalWidth row s ≤ 8 := by
  revert row s; decide

/-- Selects pairs whose block is active and whose auxiliary slot is within that block's internal width. -/
def IsActiveFourCyclePair (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < fourCycleInternalWidth row (st t.1)
/-- Reads a vertex input at a position in the specified block of four coordinates. -/
def fourCycleBlockInput {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
/-- Multiplies the four-cycle weights over active blocks and gates the product by a validity condition. -/
def fourCycleBlockProduct (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → ValuationLaurentAlgebra) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : ValuationLaurentAlgebra :=
  unitStep ok * ∏ j : Fin z, if j < c then ψ (st j) (fourCycleBlockInput cl j x) else 1
/-- Evaluates the selected side factor at an active vertex and block, and returns one elsewhere. -/
def fourCycleVertexFactor (A : FourCycleFactors 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : ValuationLaurentAlgebra :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t ↦ w (t.elim
      (fun p ↦ cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i ↦ .inr (true, .ofNat z (ρ (i.castLE (four_cycle_internal_width_le_eight ..)))))
  else 1
/-- Selects the copied and shared auxiliary slots that can be nonzero at vertices zero and two. -/
def IsActiveFourCycleSlot (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
/-- Requires the copied input coordinates to agree across their paired vertices and the shared coordinates to agree at vertices zero and two. -/
def HasFourCycleWiring {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (fourCycleVertex row s true) (.inr (false, p)) = w (fourCycleVertex row s false) (.inl (cl (fourCycleVertex row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma active_four_cycle_count_eq_sum : predicateCard (IsActiveFourCyclePair row c st) = ∑ j : Fin z, if j < c then fourCycleInternalWidth row (st j) else 0 := by
  rw [predicate_card_prod_eq_sum]
  exact sum_congr rfl fun j _ ↦ by
    split_ifs <;> simp_all [IsActiveFourCyclePair, predicate_card_eq_filter_card, card_filter_val_lt, four_cycle_internal_width_le_eight]
lemma sum_guarded_const_eq_mul (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  simp [← sum_filter, card_filter_val_lt, hc, mul_comm]
lemma active_four_cycle_count_le (hc : c ≤ z) : predicateCard (IsActiveFourCyclePair row c st) ≤ 8 * c := by
  rw [active_four_cycle_count_eq_sum, ← sum_guarded_const_eq_mul hc]
  exact sum_le_sum fun j _ ↦ by split_ifs <;> simp [four_cycle_internal_width_le_eight]
/-- Relates the two active slot counts to the number of blocks, a row deficit, and the exceptional-status count. -/
lemma four_cycle_row_counts_eq (hc : c ≤ z) :
    ∃ J, J ≤ c ∧ predicateCard (IsActiveFourCyclePair true c st) + J = 8 * c ∧
    predicateCard (IsActiveFourCyclePair false c st) = 3 * c + 5 * J + 5 * predicateCard fun j : Fin z ↦ j < c ∧ (st j).isRight := by
  refine ⟨predicateCard fun j : Fin z ↦ j < c ∧ st j = .inl true,
    (predicate_card_mono fun j h ↦ h.1).trans $ by simp [predicate_card_eq_filter_card, card_filter_val_lt], ?_, ?_⟩ <;>
  rw [active_four_cycle_count_eq_sum] <;> simp only [predicate_card_eq_sum_ite, mul_sum, ← sum_guarded_const_eq_mul hc 8, ← sum_guarded_const_eq_mul hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ ↦ by
    rcases st j with (_ | _) | _ <;> split_ifs <;> simp_all [fourCycleInternalWidth]

variable (row c st) in
abbrev ActiveSlots := Σ j : {j : Fin z // j < c}, Fin (fourCycleInternalWidth row (st j))
/-- Places a natural number or an enumerated active slot in a finite index type using modular indexing. -/
def wrappedSlotIndex (t : ActiveSlots row c st) : Fin z := .ofNat z (endomorphismRank (IsActiveFourCyclePair row c st) (t.1, t.2.castLE (four_cycle_internal_width_le_eight ..)))
lemma wrapped_slot_index_val_of_bound (hc : 8 * c ≤ z) (t : ActiveSlots row c st) :
    wrappedSlotIndex t = endomorphismRank (IsActiveFourCyclePair row c st) (t.1, t.2.castLE (four_cycle_internal_width_le_eight ..)) ∧ wrappedSlotIndex t < predicateCard (IsActiveFourCyclePair row c st) := by
  have h := (selected_rank_lt_card ⟨t.1.2, t.2.2⟩ : endomorphismRank (IsActiveFourCyclePair row c st) (t.1, t.2.castLE $ four_cycle_internal_width_le_eight ..) < _)
  have e := Nat.mod_eq_of_lt (h.trans_le $ (active_four_cycle_count_le $ by omega).trans hc)
  exact ⟨e, e.trans_lt h⟩
lemma wrapped_slot_index_injective (hc : 8 * c ≤ z) : (wrappedSlotIndex : ActiveSlots row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (eq_of_selected_rank_eq ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((wrapped_slot_index_val_of_bound hc _).1.symm.trans $ (Fin.val_eq_of_eq e).trans (wrapped_slot_index_val_of_bound hc _).1))
  cases Fin.castLE_injective _ h
  rfl
lemma exists_wrapped_slot (hc : 8 * c ≤ z) (p : Fin z) (h : p < predicateCard (IsActiveFourCyclePair row c st)) :
    ∃ t : ActiveSlots row c st, wrappedSlotIndex t = p := by
  obtain ⟨⟨j, i⟩, hs, e⟩ := exists_selected_index_of_rank_lt_card h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext $ (wrapped_slot_index_val_of_bound hc _).1.trans e⟩

def extendSlots (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : ActiveSlots row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if IsActiveFourCycleSlot c (predicateCard (IsActiveFourCyclePair row c st)) v u then
    cond u.1 (extend wrappedSlotIndex θ 0 u.2)
      (x (fourCycleVertex row (v = 2) false) (cl (fourCycleVertex row (v = 2) false) u.2))
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma four_cycle_extension_has_wiring (θ : ActiveSlots row c st → 𝓦.W) :
    HasFourCycleWiring row c (predicateCard (IsActiveFourCyclePair row c st)) cl fun v ↦ elim (x v) (extendSlots cl x θ v) :=
  ⟨fun s p hp ↦ by cases s <;> simp [extendSlots, IsActiveFourCycleSlot, fourCycleVertex, hp], fun p hp ↦ by simp [extendSlots, IsActiveFourCycleSlot, hp]⟩
variable {A : FourCycleFactors 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → ValuationLaurentAlgebra}
lemma prod_vertex_factors_eq_prod_side_factors (hc : 8 * c ≤ z) (θ : ActiveSlots row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, fourCycleVertexFactor A row c cl v j (st j) (fun i ↦ endomorphismRank (IsActiveFourCyclePair row c st) (j, i))
      (elim (x v) (extendSlots cl x θ v)) =
      ∏ side, A row (st j) side
        (elim (fun p ↦ fourCycleBlockInput cl j x (fourCycleVertex row side p.1) p.2) fun i ↦ θ ⟨j, i⟩) := by
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q ↦ by have := q.2; have := j.2; omega
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q ↦ Nat.mod_eq_of_lt (by have := e' q; omega)
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp +decide only [fourCycleVertexFactor, j.2, and_true, ↓reduceIte, mul_one]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp +decide only [elim_inl, elim_inr, Bool.cond_true, Bool.cond_false,
      extendSlots, IsActiveFourCycleSlot, true_and, fourCycleBlockInput, fourCycleVertex, e, e', ↓reduceIte, decide_true, decide_false] <;>
    exact (ite_eq_left (wrapped_slot_index_val_of_bound hc ⟨j, i⟩).2).trans
      ((wrapped_slot_index_injective hc).extend_apply θ 0 ⟨j, i⟩)

/-- Selects the validity indicator or the corresponding four-cycle block factor. -/
def fourCycleGuardedFactor (A : FourCycleFactors 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → ValuationLaurentAlgebra :=
  j.elim (fun _ ↦ unitStep ok) fun j ↦ fourCycleVertexFactor A row c cl v j (st j) fun i ↦ endomorphismRank (IsActiveFourCyclePair row c st) (j, i)

lemma four_cycle_product_has_local_factors (hA : ∀ s side, 𝓦.IsAdmissibleLocalFactor _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (elim (fun p ↦ x (fourCycleVertex row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok) :
    HasGuardedLocalContraction (U := Bool × Fin z) (52 * c + 4) (fourCycleBlockProduct ψ c cl st ok) (HasFourCycleWiring row c (predicateCard (IsActiveFourCyclePair row c st)) cl)
      (IsActiveFourCycleSlot c (predicateCard (IsActiveFourCyclePair row c st))) (fourCycleGuardedFactor A row c cl st ok) := by
  refine ⟨fun v j ↦ ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ ↦ ?_).trans $ by simp; omega,
    fun x ↦ ?_⟩
  · rcases j with _ | j
    · exact 𝓦.constantLift _ (if h : ok then .inr (prop_indicator_eq_one_of h) else .inl $ prop_indicator_eq_zero_of_not h)
    · unfold fourCycleGuardedFactor fourCycleVertexFactor
      simp only [Option.elim_some]
      split_ifs
      exacts [LocalFactorSystem.comp (hA _ _) _, 𝓦.constantLift 1 (.inr rfl)]
  · refine (add_le_add (b := 12 * c) (d := c + 1) ?_ ?_).trans (by omega)
    · rw [predicate_card_prod_eq_sum, sum_bool]
      refine (add_le_add (predicate_card_mono fun p h ↦ h.2) $ predicate_card_mono fun p h ↦ h.2).trans ?_
      have := active_four_cycle_count_le (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, predicate_card_eq_filter_card, card_filter_val_lt] at this ⊢
      omega
    rw [predicate_card_eq_sum_ite, sum_option]
    refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) $ (sum_le_sum fun j _ ↦ ?_).trans
      (sum_guarded_const_eq_mul (by omega : c ≤ z) 1).le).trans (by omega)
    split_ifs with h1 h2 <;> simp
    exact h1 (funext fun w ↦ ite_eq_right fun hq ↦ h2 hq.2)
  · by_cases hSuccessEvent : ok
    · rw [fourCycleBlockProduct, prop_indicator_eq_one_of hSuccessEvent, one_mul, ← prod_filter,
        prod_subtype (p := fun j : Fin z ↦ j < c) _ fun _ ↦ by simp]
      simp only [h, ← sum_prod_sigma_assignments]
      refine sum_of_injective (extendSlots cl x) ?_ _ _ (fun y hy ↦ ?_) fun θ ↦ ?_
      · intro θ θ' e
        funext t
        simpa [extendSlots, IsActiveFourCycleSlot, (wrapped_slot_index_val_of_bound hc t).2, (wrapped_slot_index_injective hc).extend_apply] using
          congr_fun₂ e 0 (true, wrappedSlotIndex t)
      · by_contra hSideCondition
        have hw := prop_of_indicator_ne_zero (right_ne_zero_of_mul hSideCondition)
        have hoff v := prop_of_indicator_ne_zero (left_ne_zero_of_mul
          (prod_ne_zero_iff.1 (left_ne_zero_of_mul hSideCondition) v $ mem_univ v))
        refine hy ⟨fun t ↦ y 0 (true, wrappedSlotIndex t), funext₂ fun v u ↦ ?_⟩
        unfold extendSlots
        split_ifs with hl
        · obtain ⟨_ | _, p⟩ := u
          · obtain ⟨rfl | rfl, hp⟩ := hl
            · simpa [fourCycleVertex] using (hw.1 false p hp).symm
            · simpa [fourCycleVertex] using (hw.1 true p hp).symm
          · obtain ⟨rfl | rfl, hp⟩ := hl <;>
              obtain ⟨t, rfl⟩ := exists_wrapped_slot hc p hp
            · simp [(wrapped_slot_index_injective hc).extend_apply]
            · simpa [(wrapped_slot_index_injective hc).extend_apply] using hw.2 _ hp
        · exact (hoff v u hl).symm
      · have hoff v u (hu : ¬ IsActiveFourCycleSlot c _ v u) :
            extendSlots cl x θ v u = 0 := ite_eq_right hu
        simp only [prop_indicator_eq_one_of $ four_cycle_extension_has_wiring θ, prop_indicator_eq_one_of $ hoff _,
          mul_one, one_mul, fourCycleGuardedFactor, prod_option,
          Option.elim_none, Option.elim_some, prop_indicator_eq_one_of hSuccessEvent]
        simp only [← prod_vertex_factors_eq_prod_side_factors hc θ]
        rw [prod_comm]
        exact prod_congr rfl fun v _ ↦ prod_of_injective _ Subtype.val_injective _ _
          (fun j hj ↦ ite_eq_right fun hq ↦ hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ ↦ rfl
    · simp [fourCycleBlockProduct, fourCycleGuardedFactor, prod_option, prop_indicator_eq_zero_of_not hSuccessEvent]
end

section
variable {D exteriorLabel : Type} [Fintype D] [Fintype exteriorLabel]
local notation "CycleIndex" => ExceptionalInteractionIndex D exteriorLabel
local notation "EdgeTriple" => OrdinaryInteractionTriple D exteriorLabel
local notation "FiberLabel" => InteractionLabel D exteriorLabel

def sourceDirectSum (b : Bool) (p : Fin 5) (g : CycleIndex) : CycleIndex :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma four_cycle_reindex_involutive (b p) : Function.Involutive (sourceDirectSum (D := D) (exteriorLabel := exteriorLabel) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
/-- Stores two original edge lengths and the internal widths of the two four-cycle rows. -/
abbrev FourCycleLoadProfile := (ℕ × ℕ) × (Bool → ℕ)
def baseChangeSubmodule (s : ℕ × ℕ) := min s.1 s.2 / 4
/-- Assigns lengths to the five parts of a selected four-cycle reduction. -/
def reductionBlockLength (b : Bool) (s : FourCycleLoadProfile) : Fin 5 → ℕ :=
  ![baseChangeSubmodule s.1 * 4, baseChangeSubmodule s.1 * 4, s.2 (!b), s.1.1 - baseChangeSubmodule s.1 * 4, s.1.2 - baseChangeSubmodule s.1 * 4]
/-- Computes the load at a fiber from its contributing active coordinates. -/
def fiberLoad (μ : CycleIndex → FourCycleLoadProfile) (b : Bool) (g : CycleIndex) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else reductionBlockLength b (μ (sourceDirectSum b p g)) p : ℕ) : ℝ)
/-- Sums the squares of the fiber loads for the selected configuration. -/
def quadraticLoad (μ : CycleIndex → FourCycleLoadProfile) (b : Bool) : ℝ := ∑ g, fiberLoad μ b g ^ 2
def opt (μ : CycleIndex → FourCycleLoadProfile) : Bool := decide (quadraticLoad μ true < quadraticLoad μ false)
lemma common_block_width_le_min (s : ℕ × ℕ) : baseChangeSubmodule s * 4 ≤ min s.1 s.2 :=
  Nat.div_mul_le_self _ _
lemma optimal_row_energy_le (μ : CycleIndex → FourCycleLoadProfile) (b) : quadraticLoad μ (opt μ) ≤ quadraticLoad μ b := by
  cases h : opt μ <;> cases b <;> simp_all [opt] <;> linarith
lemma four_cycle_quadratic_inequality {c J w s : ℝ} (hJ : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg hJ $ sub_nonneg.2 hc, mul_nonneg hJ hw, mul_nonneg hJ hs,
    mul_nonneg (hJ.trans hc) hJ, mul_nonneg (hJ.trans hc) hw, mul_nonneg (hJ.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg $ w - 8,
    sq_nonneg $ s - 8]
lemma four_cycle_true_energy_bound (μ : CycleIndex → FourCycleLoadProfile) :
    4 * quadraticLoad μ true ≤ ∑ g, 17 / 2 * ((reductionBlockLength true (μ g) 1 : ℝ) ^ 2 +
      ((reductionBlockLength true (μ g) 2 : ℝ) ^ 2 + 16 * (reductionBlockLength true (μ g) 3 : ℝ) ^ 2) +
      16 * (reductionBlockLength true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg $ a - b, sq_nonneg $ a - 16 * c, sq_nonneg $ a - 16 * d,
      sq_nonneg $ b - 16 * c, sq_nonneg $ b - 16 * d, sq_nonneg $ c - d]
  rw [quadraticLoad, mul_sum]
  refine (sum_le_sum fun g _ ↦ cs (reductionBlockLength true (μ g) 1) (reductionBlockLength true (μ (sourceDirectSum true 2 g)) 2)
    (reductionBlockLength true (μ (sourceDirectSum true 3 g)) 3) (reductionBlockLength true (μ (sourceDirectSum true 4 g)) 4) _ ?_).trans_eq ?_
  simp [fiberLoad, Fin.sum_univ_five, sd, sourceDirectSum]
  simp only [mul_add, sum_add_distrib, ← mul_sum, add_assoc,
    fun p ↦ (four_cycle_reindex_involutive true p).bijective.sum_comp
      fun g ↦ (reductionBlockLength true (μ g) p : ℝ) ^ 2]
/-- Bounds the optimal normalized energy by the original squared lengths and a weighted sum of squared row errors. -/
lemma optimal_energy_le_with_row_error {δ : ℝ} (hδ : 0 < δ) (μ : CycleIndex → FourCycleLoadProfile) (f : CycleIndex → ℕ)
    (h : ∀ g, ∃ J, J ≤ baseChangeSubmodule (μ g).1 ∧ (μ g).2 true + J = 8 * baseChangeSubmodule (μ g).1 ∧
      (μ g).2 false = 3 * baseChangeSubmodule (μ g).1 + 5 * J + 5 * f g) : quadraticLoad μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card CycleIndex) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  -- Apply the weighted square bound to the row with the extra load 5 * f g.
  have hEstimate : 316 * quadraticLoad μ false + 4 * quadraticLoad μ true ≤
      ∑ g, ((1 + δ) * (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) +
        425 / 2 * (1 + δ⁻¹) * (f g : ℝ) ^ 2) := by
    refine (add_le_add le_rfl $ four_cycle_true_energy_bound μ).trans ?_
    rw [quadraticLoad, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    obtain ⟨J, hJ, h1, h2⟩ := h g
    let c : ℝ := baseChangeSubmodule (μ g).1
    let w : ℝ := ((μ g).1.1 - baseChangeSubmodule (μ g).1 * 4 : ℕ)
    let s : ℝ := ((μ g).1.2 - baseChangeSubmodule (μ g).1 * 4 : ℕ)
    have bound := four_cycle_quadratic_inequality (c := c) (J := J) (w := w) (s := s)
      (by positivity) (by unfold c; exact_mod_cast hJ) (by positivity)
      (by positivity) (by unfold s w baseChangeSubmodule; norm_cast; omega)
    have slack := mul_nonneg hδ.le
      (show 0 ≤ 316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + 16 * (w ^ 2 + s ^ 2)) by positivity)
    have err := add_sq_le_weighted_sq_add (a := 3 * c + 5 * J) (b := 5 * f g) hδ
    have scale := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 1 + δ)
    simp [c, w, s, fiberLoad, Fin.sum_univ_five, sd, reductionBlockLength, sourceDirectSum, h2, show (μ g).2 true = 8 * baseChangeSubmodule (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * baseChangeSubmodule (μ g).1),
      Nat.cast_sub $ (common_block_width_le_min (μ g).1).trans $ min_le_left _ _,
      Nat.cast_sub $ (common_block_width_le_min (μ g).1).trans $ min_le_right _ _] at slack err scale ⊢
    linarith
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hEstimate
  linarith [hEstimate, optimal_row_energy_le μ true, optimal_row_energy_le μ false,
    (by positivity : (0 : ℝ) ≤ (1 + δ) * card CycleIndex),
    (by positivity : (0 : ℝ) ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2)]

section
variable {X Λ W : Type} [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev gadgetIndex (D exteriorLabel : Type) := D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel

section cells
variable (cl : gadgetIndex D exteriorLabel → Bool → Fin z → Λ) (g : ExceptionalInteractionIndex D exteriorLabel)
/-- Arranges the endpoint labels of two distinguished edges at the four vertices. -/
def fourCycleCellLabels : Fin 4 → Fin z → Λ := ![cl (basePlaceIndicator g) false, cl (secondExceptionalTriple g) false, cl (basePlaceIndicator g) true, cl (secondExceptionalTriple g) true]
/-- Reads the cell label after shifting past the unpaired prefix. -/
def shiftedCellLabel (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ :=
  fourCycleCellLabels cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - baseChangeSubmodule s * 4)))
/-- Selects the vertex associated with a reduction part and an endpoint bit. -/
def reductionPartVertex (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![fourCycleVertex (!b) false false, fourCycleVertex (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
/-- Extends the original label type with auxiliary slots indexed by a cycle, vertex, and bit. -/
abbrev FourCycleExtendedLabel (D exteriorLabel Λ : Type) (z : ℕ) := Λ ⊕ (ExceptionalInteractionIndex D exteriorLabel × Fin 4) × Bool × Fin z
/-- Labels a coordinate in one of the five reduction parts using an original or an auxiliary slot. -/
def fourCyclePartLabel (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : FourCycleExtendedLabel D exteriorLabel Λ z :=
  let v := reductionPartVertex b p t
  let u := cond t (.inl (shiftedCellLabel cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (fourCycleCellLabels cl g v j), .inl (fourCycleCellLabels cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : gadgetIndex D exteriorLabel → Bool → Fin z → Λ) (n : gadgetIndex D exteriorLabel → X → ℕ)
/-- Pairs the permuted base vertex with its fiber index at a four-cycle vertex. -/
def fourCycleVertexAt (g : CycleIndex) (v : Fin 4) (o : X) : X × FiberLabel := (exceptionalLegPermutations π g v o, basisPermutationAction g v)
/-- Reads the lengths of the two distinguished edges of a four-cycle. -/
def cycleEdgeLengths (o : X) (g : CycleIndex) : ℕ × ℕ := (n (basePlaceIndicator g) o, n (secondExceptionalTriple g) o)
def cellGradeComplement (a : X × FiberLabel → Λ → W) : Prop :=
  (∀ (k : EdgeTriple) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (basePlaceIndicator g) o - baseChangeSubmodule (cycleEdgeLengths n o g) * 4 →
      a (fourCycleVertexAt π g 0 o) (fourCycleCellLabels cl g 0 j) = a (fourCycleVertexAt π g 2 o) (fourCycleCellLabels cl g 2 j)) ∧
    ∀ j : Fin z, j < n (secondExceptionalTriple g) o - baseChangeSubmodule (cycleEdgeLengths n o g) * 4 →
      a (fourCycleVertexAt π g 1 o) (fourCycleCellLabels cl g 1 j) = a (fourCycleVertexAt π g 3 o) (fourCycleCellLabels cl g 3 j)
def supportSubspaceClass (a : X × FiberLabel → Λ → W) (g : CycleIndex) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  fourCycleBlockInput (shiftedCellLabel cl g (cycleEdgeLengths n o g)) j fun v ↦ a (fourCycleVertexAt π g v o)

variable {π cl n}
lemma split_four_blocks {a c : ℕ} (h : c * 4 ≤ a) (hz' : a ≤ z) (P : Fin z → Prop) :
    (∀ j : Fin z, j < a → P j) ↔ (∀ j : Fin z, j < a - c * 4 → P j) ∧
    ∀ j : Fin z, j < c → ∀ r : Fin 4, P (.ofNat z (r + 4 * j + (a - c * 4))) := by
  refine ⟨fun H ↦ ⟨fun j hj ↦ H j $ by omega,
    fun j hj r ↦ H _ $ (Nat.mod_le _ _).trans_lt $ by omega⟩,
    fun ⟨H, blocks⟩ j hj ↦ if h : j < a - c * 4 then H j h else ?_⟩
  let p := j - (a - c * 4)
  convert blocks ⟨p / 4, by omega⟩ (show p / 4 < c by omega) ⟨p % 4, by omega⟩
  ext
  simp only [Fin.val_ofNat, Nat.mod_add_div]
  rw [Nat.mod_eq_of_lt] <;> omega
/-- Splits the original equalities into retained constraints and paired equalities on the four-coordinate blocks. -/
lemma equalities_iff_residual_and_four_cycles (hn : ∀ k o, n k o ≤ z) (a : X × FiberLabel → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (conditionalPermutation π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (conditionalPermutation π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    cellGradeComplement π cl n a ∧ ∀ u : (CycleIndex × X) × Fin z, u.2 < baseChangeSubmodule (cycleEdgeLengths n u.1.2 u.1.1) →
      supportSubspaceClass π cl n a u.1.1 u.1.2 u.2 0 = supportSubspaceClass π cl n a u.1.1 u.1.2 u.2 2 ∧
      supportSubspaceClass π cl n a u.1.1 u.1.2 u.2 1 = supportSubspaceClass π cl n a u.1.1 u.1.2 u.2 3 := by
  simp only [ordinary_exceptional_triple_bijective.surjective.forall, Sum.forall, elim_inl, elim_inr, cellGradeComplement, and_assoc,
    Prod.forall (β := Fin z), Prod.forall (β := X)]
  refine and_congr Iff.rfl (forall_and.symm.trans $ Iff.trans (forall_congr' fun g ↦
    forall_and.symm.trans $ Iff.trans (forall_congr' fun o ↦ ?_) forall_and) forall_and)
  obtain ⟨h0, h1⟩ := le_min_iff.mp (common_block_width_le_min $ cycleEdgeLengths n o g)
  erw [split_four_blocks h0 $ hn _ _, split_four_blocks h1 $ hn _ _, and_and_and_comm]
  simp only [funext_iff, imp_and, forall_and]
  rfl

/-- Combines a pair of fiber indices with an original or auxiliary four-cycle label. -/
abbrev FourCycleReductionLabel (D exteriorLabel Λ : Type) (z : ℕ) := (InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) × FourCycleExtendedLabel D exteriorLabel Λ z
variable (cl) in
/-- Forms the block equality data for an ordinary edge, with positive length possible only in the first part. -/
def ordinaryEdgeReduction (m : EdgeTriple → ℕ) (b b' : Bool) (k : EdgeTriple) (p : Fin 5) : EncodedInteraction z (FourCycleReductionLabel D exteriorLabel Λ z) :=
  (if p = 0 then m (swapInteractionLabels b b' k) else 0, (false, true), fun t j ↦
    (cond t (swapInteriorLabel b' k.1.2.2, k.1.2.2) (swapInteriorLabel b k.1.2.1, k.1.2.1), .inl (cl (swapInteractionLabels b b' k) t j)))
variable (cl) in
/-- Builds the length, endpoint bits, and labels for a selected part of a four-cycle. -/
def cycleEdgeReduction (μ : CycleIndex → FourCycleLoadProfile) (b : Bool) (g : CycleIndex) (p : Fin 5) : EncodedInteraction z (FourCycleReductionLabel D exteriorLabel Λ z) :=
  (reductionBlockLength b (μ (sourceDirectSum b p g)) p, sd b p, fun t j ↦
    ((basisPermutationAction (sourceDirectSum b p g) (reductionPartVertex b p t), swapInteriorLabel b (basisPermutationAction (sourceDirectSum b p g) (reductionPartVertex b p t))),
      fourCyclePartLabel cl (sourceDirectSum b p g) b (μ (sourceDirectSum b p g)).1 p t j))
variable (π cl n) in
def pointwise_bound (μ : X → CycleIndex → FourCycleLoadProfile) (op : X → Bool) (q : EdgeTriple ⊕ CycleIndex) (p : Fin 5) (o : X) :
    EncodedInteraction z (FourCycleReductionLabel D exteriorLabel Λ z) :=
  q.elim (fun k ↦ ordinaryEdgeReduction cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g ↦ cycleEdgeReduction cl (μ o) (op o) g p
variable (π) in
/-- Records the switched base vertex together with the original and switched fiber indices. -/
def liftSwitchVertex (b : Bool) (x : X × FiberLabel) : X × FiberLabel × FiberLabel :=
  (labelPermutation π (swapInteriorLabel b x.2) x.1, x.2, swapInteriorLabel b x.2)
variable (π cl n) in
/-- Combines the retained original equalities with the wiring equalities for the selected row in each cycle. -/
def HasReducedFourCycleWiring (μ : X → CycleIndex → FourCycleLoadProfile) (op : X → Bool) (a : X × FiberLabel → FourCycleExtendedLabel D exteriorLabel Λ z → W) : Prop :=
  cellGradeComplement π cl n (fun x l ↦ a x (.inl l)) ∧
    ∀ g o, HasFourCycleWiring (!op o) (baseChangeSubmodule (μ o g).1) ((μ o g).2 !op o) (shiftedCellLabel cl g (μ o g).1)
    fun v l ↦ a (fourCycleVertexAt π g v o) (l.map id ((g, v), ·))

variable {μ : X → ExceptionalInteractionIndex D exteriorLabel → FourCycleLoadProfile} {op : X → Bool}
/-- The normalized block equalities are equivalent to the combined wiring conditions after the prescribed reindexing. -/
lemma reduced_equalities_iff_wiring (hμ : ∀ o g, (μ o g).1 = cycleEdgeLengths n o g) (a : X → FourCycleReductionLabel D exteriorLabel Λ z → W) :
    (∀ q o p (j : Fin z), j < (pointwise_bound π cl n μ op q p o).1 →
      a (interactionEndpointPermutation π q (pointwise_bound π cl n μ op q p o).2.1.1 o) ((pointwise_bound π cl n μ op q p o).2.2 false j) =
        a (interactionEndpointPermutation π q (pointwise_bound π cl n μ op q p o).2.1.2 o) ((pointwise_bound π cl n μ op q p o).2.2 true j)) ↔
    HasReducedFourCycleWiring π cl n μ op fun x l ↦ a (liftSwitchVertex π (op x.1) x).1 ((liftSwitchVertex π (op x.1) x).2, l) := by
  rw [Sum.forall, HasReducedFourCycleWiring, cellGradeComplement, and_assoc]
  refine and_congr ?_ ?_
  refine forall_comm.trans (Iff.trans (forall_congr' fun o ↦ ?_) forall_comm)
  refine Iff.trans ?_ (swap_interaction_labels_involutive (op o) fun d ↦ op $ π d o).surjective.forall.symm
  simp [Fin.forall_fin_succ, swapInteractionLabels, interactionEndpointPermutation, pointwise_bound, ordinaryEdgeReduction, liftSwitchVertex]
  refine Iff.trans ?_ ((forall_congr' fun g ↦ forall_and).trans forall_and)
  refine forall_comm.trans (Iff.trans (forall_congr' fun o ↦ ?_) forall_comm)
  rw [forall_comm, forall_congr' fun p ↦ (four_cycle_reindex_involutive (op o) p).surjective.forall, forall_comm]
  refine forall_congr' fun g ↦ ?_
  simp only [pointwise_bound, cycleEdgeReduction, elim_inr, four_cycle_reindex_involutive _ _ g, HasFourCycleWiring]
  cases hb : op o <;>
    simp [hb, hμ, Fin.forall_fin_succ, sourceDirectSum, sd, reductionPartVertex, basisPermutationAction, exceptionalLegPermutations, interactionEndpointPermutation, labelPermutation, basePlaceIndicator, secondExceptionalTriple, fourCyclePartLabel, fourCycleVertex, reductionBlockLength, liftSwitchVertex,
      fourCycleVertexAt, cycleEdgeLengths] <;> simp [swapInteriorLabel] <;> tauto

lemma sum_edges_eq_ordinary_add_cycles {M} [AddCommMonoid M] (f : gadgetIndex D exteriorLabel → M) :
    ∑ k, f k = ∑ k : EdgeTriple, f k + (∑ g, f (basePlaceIndicator g) + ∑ g, f (secondExceptionalTriple g)) := by
  simp [← ordinary_exceptional_triple_bijective.sum_comp f]

lemma reduced_equality_length_le {K : ℕ} (hμ : ∀ o g, (μ o g).1 = cycleEdgeLengths n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * baseChangeSubmodule (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (pointwise_bound π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · simp only [pointwise_bound, elim_inl, ordinaryEdgeReduction]
    split_ifs
    exacts [(hn _ o).trans $ by omega, zero_le]
  · simp only [pointwise_bound, elim_inr, cycleEdgeReduction]
    generalize sourceDirectSum (op o) p g = g'
    have h1 := hr o g' (!op o); have h2 := common_block_width_le_min (μ o g').1
    have := hn (basePlaceIndicator g') o; have := hn (secondExceptionalTriple g') o
    fin_cases p <;> simp [reductionBlockLength, hμ, cycleEdgeLengths] at h1 h2 ⊢ <;> omega

lemma sum_reduced_lengths_le (hμ : ∀ o g, (μ o g).1 = cycleEdgeLengths n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * baseChangeSubmodule (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (pointwise_bound π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ ↦ ?_
  have := sum_le_sum fun g (_ : g ∈ univ) ↦
    show ∑ p, reductionBlockLength (op o) (μ o g) p ≤ 3 * (n (basePlaceIndicator g) o + n (secondExceptionalTriple g) o) by
      have h1 := hr o g (!op o); have h2 := common_block_width_le_min (μ o g).1
      simp [Fin.sum_univ_five, reductionBlockLength, hμ, cycleEdgeLengths] at h1 h2 ⊢; omega
  rw [sum_comm, ← sum_congr rfl fun p _ ↦
    (four_cycle_reindex_involutive (op o) p).bijective.sum_comp _, sum_comm,
    ← mul_sum, sum_add_distrib] at this
  rw [sum_sum_type, sum_edges_eq_ordinary_add_cycles,
    ← (swap_interaction_labels_involutive (op o) fun d ↦ op $ π d o).bijective.sum_comp fun k : EdgeTriple ↦ n k o]
  simp [pointwise_bound, ordinaryEdgeReduction, cycleEdgeReduction]; omega

abbrev invariantPart (q : EdgeTriple ⊕ CycleIndex) : ℕ := q.elim (fun _ ↦ 640) fun _ ↦ 1279

lemma normalized_block_energy_eq (o) : ∑ q, (∑ p, ((pointwise_bound π cl n μ op q p o).gradingFiltration : ℝ)) ^ 2 / invariantPart q =
    (∑ k : EdgeTriple, (n k o : ℝ) ^ 2) / 640 + quadraticLoad (μ o) (op o) / 1279 := by
  rw [sum_sum_type, quadraticLoad, sum_div, sum_div]
  congr 1
  simp [pointwise_bound, ordinaryEdgeReduction, EncodedInteraction.gradingFiltration]
  exact (swap_interaction_labels_involutive (op o) fun d ↦ op $ π d o).bijective.sum_comp
    fun k : EdgeTriple ↦ (n k o : ℝ) ^ 2 / 640
end

section
variable {𝒜 : ValuationContractionParameters} {X Λ R : Type} [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : gadgetIndex D exteriorLabel → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : gadgetIndex D exteriorLabel → X → (R → F) → ℕ} {V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra}

private lemma fin_prod_eight_has_bounded_index {z : ℕ} [Fact (2 ≤ z)] : HasCardinalityPowerBound z (1 + 8) (Fin z × Fin 8) :=
  HasCardinalityPowerBound.fin.finiteProduct ((HasCardinalityPowerBound.constantLift $ Fin 8).mono (card_fin 8).le)

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (ExceptionalInteractionIndex D exteriorLabel × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : ExceptionalInteractionIndex D exteriorLabel)
def bitSupport (j : Fin z) : DigitFiltration := fun b ↦ ω (bit ((g, o), j) b)
/-- Calculates the old edge lengths and both row widths from the sampled four-cycle status bits. -/
def decodedCycleLoadProfile : FourCycleLoadProfile :=
  (cycleEdgeLengths (n · · ω) o g, fun row ↦
    predicateCard (IsActiveFourCyclePair row (baseChangeSubmodule (cycleEdgeLengths (n · · ω) o g)) fun j ↦ decodeStatus (bitSupport bit o ω g j)))
/-- Tracks exceptional-status contributions in the local factors, counts, and budget conditions. -/
def exceptional_load : ℕ :=
  predicateCard fun j : Fin z ↦ j < baseChangeSubmodule (cycleEdgeLengths (n · · ω) o g) ∧ (decodeStatus (bitSupport bit o ω g j)).isRight
end data

/-- Multiplies the residual equality indicator by the encoded four-cycle block factors. -/
def encodedFourCycleKernel (π : D → Equiv.Perm X) (cl : gadgetIndex D exteriorLabel → Bool → Fin 𝒜.z → Λ)
    (n : gadgetIndex D exteriorLabel → X → (R → F) → ℕ) (bit : (CycleIndex × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ValuationLaurentAlgebra)
    (ω : R → F) (a : X × FiberLabel → Λ → 𝒜.W) : ValuationLaurentAlgebra :=
  unitStep (cellGradeComplement π cl (n · · ω) a) * ∏ g, ∏ o, fourCycleBlockProduct (𝓦 := 𝒜.currentLocalFactorSystem) ψ (baseChangeSubmodule (cycleEdgeLengths (n · · ω) o g))
    (shiftedCellLabel cl g (cycleEdgeLengths (n · · ω) o g)) (fun j ↦ decodeStatus (bitSupport bit o ω g j))
    (∀ j : Fin 𝒜.z, IsValidActivityCode (j < baseChangeSubmodule (cycleEdgeLengths (n · · ω) o g)) (bitSupport bit o ω g j))
    fun v ↦ a (fourCycleVertexAt π g v o)

variable {bit : (ExceptionalInteractionIndex D exteriorLabel × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma common_width_of_decoded_profile {z} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : CycleIndex) :
    baseChangeSubmodule (decodedCycleLoadProfile (z := z) n bit o ω g).1 * 4 ≤ n (basePlaceIndicator g) o ω :=
  (common_block_width_le_min _).trans (min_le_left _ _)

/-- Uses a sum of products of local factors to represent the relevant kernel. -/
lemma endpointFactorization {A : FourCycleFactors 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → ValuationLaurentAlgebra}
    (hA : ∀ row s side, 𝒜.IsAdmissibleLocalFactor _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (elim (fun p ↦ x (fourCycleVertex row side p.1) p.2) θ))
    (hμ : ∀ o, HasSmallDecodedRange 𝒜.Γ c₁ (decodedCycleLoadProfile n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : CompatStage 𝒜 c N G V (encodedFourCycleKernel π cl n bit ψ)) :
    CompatStage 𝒜 (c + card (CycleIndex × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card CycleIndex * card X)) G V
      fun ω a ↦ unitStep (HasReducedFourCycleWiring π cl (n · · ω) (decodedCycleLoadProfile n bit · ω) (fun o ↦ opt (decodedCycleLoadProfile n bit o ω)) a) := by
  have hC : HasCardinalityPowerBound 𝒜.z (2 + 1) (Option $ Fin 𝒜.z) := by
    unfold HasCardinalityPowerBound
    rw [card_option, card_fin, pow_succ, sq]
    have hz : 2 ≤ 𝒜.z := Fact.out
    nlinarith [mul_le_mul (Nat.mul_le_mul hz hz) $ le_refl 𝒜.z]
  refine (CompatStage.compat_stage_of_guarded_local_form (((HasCardinalityPowerBound.constantLift Bool).mono card_bool.le).finiteProduct HasCardinalityPowerBound.fin) hC (fourCycleVertexAt π)
    (fun g v x y h ↦ (exceptionalLegPermutations π g v).injective $ congrArg Prod.fst h) (fun g o v u ↦
      ((hμ o).map fun μ ↦ IsActiveFourCycleSlot (baseChangeSubmodule (μ g).1) ((μ g).2 $ !opt μ) v u).mono $ by omega)
    (fun g o v j ↦ ?_)
    (fun g o ω ↦ four_cycle_product_has_local_factors (hA _) (hψ _) (by
      show 8 * baseChangeSubmodule (decodedCycleLoadProfile n bit o ω g).1 ≤ _; have := common_width_of_decoded_profile n bit ω o g; have := hn (basePlaceIndicator g) o ω; omega)
      _)
    (fun ω hω ↦ ?_) h).congr fun ω a ↦ (prop_indicator_mul _ _).symm
  specialize hμ o
  rcases j with _ | j
  refine ((hμ.bounded_description_count (fun j ↦ bit ((g, o), j))
    (fun j μ b ↦ ¬ IsValidActivityCode (j < baseChangeSubmodule (μ g).1) b) HasCardinalityPowerBound.fin).map
      fun m _ ↦ (unitStep (m = 0) : ValuationLaurentAlgebra)).mono ?_ |>.congr
    fun ω ↦ funext fun w ↦ ?_
  simp; omega
  exact prop_indicator_congr_iff (by simp [eq_empty_iff_forall_notMem]; rfl)
  refine (((HasSmallDecodedRange.indexedSubspaceProduct fun i : Fin 8 ↦ hμ.bounded_description_count (fun t ↦ bit ((g, o), t.1))
    (fun t μ b ↦ (t.1 < baseChangeSubmodule (μ g).1 ∧ t.2 < fourCycleInternalWidth (!opt μ) (decodeStatus b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    fin_prod_eight_has_bounded_index).commonRefinement hμ).commonRefinement
    (HasSmallDecodedRange.indexedSubspaceProduct fun b ↦ HasSmallDecodedRange.truncateToFinset $ bit ((g, o), j) b)).map (fun x ↦
      fourCycleVertexFactor (𝓦 := 𝒜.currentLocalFactorSystem) A (!opt x.1.2) (baseChangeSubmodule (x.1.2 g).1) (shiftedCellLabel cl g (x.1.2 g).1) v j (decodeStatus x.2)
        x.1.1) |>.mono ?_ |>.congr fun ω ↦ ?_
  simp; omega
  simp only [fourCycleGuardedFactor, Option.elim, endomorphismRank]
  congr!
  calc _ ≤ ∑ g, ∑ o, (13 * n (basePlaceIndicator g) o ω + 4) :=
        sum_le_sum fun g _ ↦ sum_le_sum fun o _ ↦ by
          have := common_width_of_decoded_profile n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [sum_edges_eq_ordinary_add_cycles] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

/-- Bounds the normalized quadratic load of the selected reduction by the old load and the exceptional-status budget. -/
lemma normalized_reduction_energy_le {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, predicateCard (fun u ↦ ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((pointwise_bound π cl (n · · ω) (decodedCycleLoadProfile n bit · ω) (fun o ↦ opt (decodedCycleLoadProfile n bit o ω)) q p o).gradingFiltration : ℝ))
      ^ 2 / invariantPart q ≤
      (1 + δ) * (Ψ / 640 + card CycleIndex * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (exceptional_load n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by
    norm_cast
    have hf : ∀ b, ∑ o, ∑ g, predicateCard (fun j ↦ ω (bit ((g, o), j) $ .inl b) = 1) ≤ σ := fun b ↦ by
      have := h b; rwa [predicate_card_prod_eq_sum, sum_prod_type (α₁ := CycleIndex), sum_comm] at this
    calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, predicateCard fun j ↦ ω (bit ((g, o), j) $ .inl b) = 1 :=
          sum_le_sum fun o _ ↦ sum_le_sum fun g _ ↦ by
            rw [sq]
            refine Nat.mul_le_mul ((predicate_card_mono (q := fun _ ↦ True) fun _ _ ↦ trivial).trans_eq
              (by simp [predicateCard]))
              ((predicate_card_le_of_surj_on (q := fun t : Bool × Fin 𝒜.z ↦ ω (bit ((g, o), t.2) $ .inl t.1) = 1)
                Prod.snd fun j hj ↦ ?_).trans_eq $ predicate_card_prod_eq_sum _)
            exact (exceptional_status_has_set_bit hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
      _ ≤ 2 * (𝒜.z * σ) := by
          simp only [sum_bool, mul_add, sum_add_distrib, ← mul_sum]
          nlinarith [hf true, hf false]
  rw [sum_comm] at hΨ ⊢
  simp only [normalized_block_energy_eq]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card CycleIndex) +
          (1 + δ⁻¹) * ∑ g, (exceptional_load n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ ↦ by
        have := optimal_energy_le_with_row_error hδ (decodedCycleLoadProfile n bit o ω) (exceptional_load n bit o ω) fun g ↦
          four_cycle_row_counts_eq (by have := common_width_of_decoded_profile n bit ω o g; have := hn (basePlaceIndicator g) o; omega)
        rw [sum_edges_eq_ordinary_add_cycles]
        simp only [decodedCycleLoadProfile, cycleEdgeLengths] at this ⊢
        nlinarith [mul_nonneg hδ.le $ sum_nonneg fun (k : EdgeTriple) (_ : k ∈ univ) ↦
          sq_nonneg (n k o ω : ℝ)]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]
end
end
end FourCycleReduction

/-- The contracted valuation assigns values to the subspaces in the contraction. -/
abbrev contractLocalValuation (D exteriorLabel : Type) :=
  Σ q : OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel, Fin (q.elim (fun _ ↦ 640) fun _ ↦ 1279)

open FourCycleReduction in
theorem star (D exteriorLabel : Type) [Fintype D] [Fintype exteriorLabel] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : ValuationContractionParameters) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.HasBoundedValuationTable → 𝒜.k < 𝒜.km →
    HasFourCycleFactors 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    HasBoundedEqualityPresentation 𝒜 c nR N (fun (k : D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) b o ↦ (conditionalPermutation π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.expansionSizeBound c' ≤ 𝒜.nb →
    HasBoundedEqualityPresentation (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : contractLocalValuation D exteriorLabel) b ↦ interactionEndpointPermutation π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  let E := ExceptionalInteractionIndex D exteriorLabel
  let O := OrdinaryInteractionTriple D exteriorLabel
  let c1 := card E * (14 * c + 1400 + 2) + (14 * c + 1400)
  obtain ⟨ε, he0, hSlackSquareEq⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c2, hc2⟩ := norm (O ⊕ E) (Fin 5) invariantPart (by rintro (_ | _) <;> simp)
    (card O * (c1 + 2) + card (InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) + card (ExceptionalInteractionIndex D exteriorLabel × Fin 4) + 22 * c1 + 7000)
    he0
  let c' := 2 * c2 + 40 + t * card E + 4 * card E + t +
    card (InteractionLabel D exteriorLabel) + c
  use c'
  rintro 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hp, hSideFactorization⟩, hA⟩ ⟨R, Λ, _, _, cl, n, indexedStep, V, hR, hV, hS, hO, hK, hP⟩ hz hB hnR hnb
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := mul_le_mul_right _ (by omega)
  have hLoadLtSlots : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.expansionSizeBound c' := (Nat.le_self_pow (by omega) _).trans base_pow_le_contraction_budget
  obtain ⟨V', hV', hStep⟩ := CompatStage.add_degree_step (U := (E × X) × Fin 𝒜.z) ok hk hV
    (fun κ ↦ cellGradeComplement π cl (n · · κ)) _
    (fun κ a u ↦ guardedStatusWeight (fun s ↦ ψ s (supportSubspaceClass π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < baseChangeSubmodule (cycleEdgeLengths (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u ↦ by rw [← ok.1]; exact guarded_approximation_of_active_approx $ hp _) (fun _ _ _ ↦ guarded_weight_eq_sum_status_codes)
    (fun _ _ _ _ ↦ code_weight_eq_zero_of_both_bits)
    (hR.trans hnR)
    (le_trans (by
      rw [card_prod, mul_comm $ card X]
      exact Nat.mul_le_mul (mul_le_mul_right _ $ by omega) $ contraction_budget_mono $ by omega) hnb)
    (le_trans (by
      simp only [card_prod, card_fin]
      exact Nat.mul_le_mul (mul_le_mul_right _ $ by omega) hzs) hnb) (hS.congr fun ω a ↦ by
      rw [prod_prop_indicator, prop_indicator_mul]; exact (prop_indicator_congr_iff $ equalities_iff_residual_and_four_cycles (fun k o ↦ (hK k o ω).trans hLoadLtSlots.le) a).symm)
  let U := (E × X) × Fin 𝒜.z
  let bit := fun u b ↦ (.inr (u, b) : R ⊕ U × (Bool ⊕ Unit))
  let n' := fun k o (ω : R ⊕ U × (Bool ⊕ Unit) → F) ↦ n k o fun r ↦ ω (.inl r)
  -- Regroup the status bits by cycle and orbit before factoring the local kernel.
  have hS' := hStep.congr (replacementChannel := encodedFourCycleKernel π cl n' bit ψ) fun ω a ↦ by
    simp only [encodedFourCycleKernel, prod_prod_type (α₁ := E × X),
      prod_prod_type (α₁ := E),
      encodedStatusWeight, fourCycleBlockProduct, prod_mul_distrib, prod_prop_indicator]
    rfl
  have hSmall (k o) := (hO k o).comp (inl (β := U × (Bool ⊕ Unit)))
  have hm (o : X) : HasSmallDecodedRange 𝒜.Γ c1 (decodedCycleLoadProfile n' bit o) := by
    refine HasSmallDecodedRange.indexedSubspaceProduct fun g ↦ ?_
    have hl := (hSmall (basePlaceIndicator g) o).commonRefinement (hSmall (secondExceptionalTriple g) o)
    refine ((hl.commonRefinement (HasSmallDecodedRange.indexedSubspaceProduct fun row : Bool ↦ hl.bounded_description_count (fun t ↦ bit ((g, o), t.1))
      (fun t s b ↦ t.1 < baseChangeSubmodule s ∧ t.2 < fourCycleInternalWidth row (decodeStatus b))
      fin_prod_eight_has_bounded_index)).mono ?_)
    simp; omega
  have ho (o) := (hm o).map opt
  have hUniformLoadBound (k o ω) : n' k o ω ≤ K := hK ..
  have hr (ω o g row) : (decodedCycleLoadProfile n' bit o ω g).2 row ≤ 8 * baseChangeSubmodule (decodedCycleLoadProfile n' bit o ω g).1 :=
    active_four_cycle_count_le ((Nat.div_le_self _ _).trans $ (min_le_left _ _).trans $ (hUniformLoadBound _ o ω).trans hLoadLtSlots.le)
  have hReducedLoadConstantLe : c2 * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [mul_le_mul_right (K + 1) $ show 2 * c2 ≤ c' by omega]
  have hFactors := endpointFactorization (𝒜 := 𝒜.next 1) hA hSideFactorization hm hUniformLoadBound
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h ↦ scale_at_least_one (hP _ h.restrict_to_left_inputs) hB) hS'
  have hExtendedConstraint := CompatStage.toPlaceEmbedding hFactors
    (fun ω x ↦ liftSwitchVertex π (opt $ decodedCycleLoadProfile n' bit x.1 ω) x)
    (fun y ↦ ((labelPermutation π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x ↦ by simp [liftSwitchVertex]) fun y ↦ (ho _).map fun b ↦ liftSwitchVertex π b _ = y
  refine (hc2 (𝒜.next 1) X X _ _ (interactionEndpointPermutation π · ·)
    (fun q p o ω ↦ pointwise_bound π cl (n' · · ω) (decodedCycleLoadProfile n' bit · ω) (fun o ↦ opt $ decodedCycleLoadProfile n' bit o ω) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ ↦ Equiv.injective _)
    (fun q p o ↦ by
      rcases q with k | g
      refine ((((HasSmallDecodedRange.indexedSubspaceProduct fun k' : O ↦
        (hSmall k' o).mono $ show c ≤ c1 by omega).commonRefinement $ ho o).commonRefinement $ ho (π k.1.1 o)).map
        fun x ↦ ordinaryEdgeReduction cl x.1.1 x.1.2 x.2 k p).mono ?_
      omega
      exact (((hm o).commonRefinement $ ho o).map fun x ↦ cycleEdgeReduction cl x.1 x.2 g p).mono (by omega))
    ((hExtendedConstraint.mono (by omega) le_rfl).congr fun ω a ↦
      prop_indicator_congr_iff $ reduced_equalities_iff_wiring (by intros; rfl) a)
    (fun q p o ω ↦ reduced_equality_length_le (by intros; rfl) (hr ω) (hUniformLoadBound · · ω) q p o)
    (hReducedLoadConstantLe.trans_lt hz)
    (fun ω h ↦ (sum_reduced_lengths_le (by intros; rfl) $ hr ω).trans
      (mul_le_mul_left 3 (scale_at_least_one (hP _ h.restrict_to_left_inputs) hB)))
    (fun ω h ↦ normalized_reduction_energy_le (bit := bit) he0 (fun k o ↦ (hUniformLoadBound k o ω).trans hLoadLtSlots.le)
      (fun b ↦ le_trans (card_le_card_of_injOn (fun u ↦ inr (u, .inl b)) (fun u hu ↦ by simpa using hu)
        fun u _ v _ e ↦ by simpa using e) $ h (𝒜.P.i₀ + 𝒜.k, b)) $ hP _ h.restrict_to_left_inputs)).mono (by omega) ?_ ?_ hReducedLoadConstantLe ?_
  rw [card_sum (α := R), card_prod _ $ Bool ⊕ Unit, card_prod _ $ Fin _,
    card_prod E X, card_fin, card_sum, card_bool,
    card_unit]
  nlinarith [mul_le_mul_right (card X * 𝒜.z) $ show 3 * card E ≤ c' by omega]
  nlinarith [mul_le_mul_right B $ show 31 ≤ c' by omega,
    mul_le_mul_right (card X) $ show 4 * card E ≤ c' by omega]
  have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
  nlinarith [congrArg (· * (Ψ / 640 + card E * card X)) hSlackSquareEq,
    mul_le_mul_of_nonneg_right
      (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
      (by positivity : (0 : ℝ) ≤ card E * card X),
    mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
    mul_le_mul_of_nonneg_right (show (c2 : ℝ) + t * card E ≤ c' by
      exact_mod_cast (by omega : c2 + t * card E ≤ c')) $ Nat.cast_nonneg $ card X,
    mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]

/-- Gives the multiplicity of an edge class according to which of the two permutation families it uses. -/
def routingReplicationCount (G₁ G : Type) [Fintype G₁] [Fintype G] (q : Option (G₁ ⊕ G)) : ℕ :=
  q.elim (card G₁ * card G) (Sum.elim (fun _ ↦ card G) fun _ ↦ card G₁)
/-- Indexes an optional routing edge class together with one of its copies. -/
abbrev ReplicatedRoutingEdge (G₁ G : Type) [Fintype G₁] [Fintype G] := Σ q, Fin (routingReplicationCount G₁ G q)

namespace TranslationReduction
variable {H D G₁ G : Type} [Fintype H] [Fintype D] [Fintype G₁] [Fintype G]

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H)
    (c : ℕ) :
    ∃ c', ∀ (𝒜 : ValuationContractionParameters) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (indexedStep : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (edgeSlotLabel : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N TableEntryCoordinate : ℕ) (Ψ : ℝ), HasTruncatedValuationExpansion 𝒜.P 𝒜.k 𝒜.f indexedStep V →
    (∀ k o, HasSmallDecodedRange 𝒜.Γ c (ne k o)) → (∀ o p, HasSmallDecodedRange 𝒜.Γ c (be o · p)) →
    CompatStage 𝒜 c N (IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep) V (fun ω (a : X → Λ → 𝒜.W) ↦ unitStep ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, ArithmeticShuktaCompletion (permutationEdgeEndpoint g) (be o ω) fun v s ↦ a (ε (o, v)) (edgeSlotLabel v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ TableEntryCoordinate) →
    (∀ ω, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep ω → ((∑ k, ∑ o, ne k o ω ^ 2 +
      ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : ReplicatedRoutingEdge G₁ G → H → Equiv.Perm X') (edgeFiberIndexPermutation : ReplicatedRoutingEdge G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      HasBoundedEqualityPresentation 𝒜 c' (card R) (N + 6 * TableEntryCoordinate) (conditionalPermutation fun k ↦ fiberPermutation ε (pm k) (edgeFiberIndexPermutation k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hc'⟩ := norm _ Unit (routingReplicationCount G₁ G)
    (by rintro (_ | _ | _) <;> simp [routingReplicationCount, card_pos]) c one_pos
  use c'
  intro 𝒜 X X' R Λ _ _ _ _ ρ ε indexedStep V ne ce be edgeSlotLabel K N TableEntryCoordinate Ψ hV hSideCondition hbe h hK hK' hz hW hP
  have hf : Function.Injective fun k : D ↦ port (k, false) :=
    fun _ _ e ↦ congrArg Prod.fst (port.injective e)
  have cs (u) : (∃ k, port (k, false) = u) ∨ ∀ {γ : Type} (s : D → γ) d,
      extend (fun k ↦ port (k, false)) s d u = d u :=
    (Classical.em _).imp id fun hu _ s d ↦ extend_apply' s d u hu
  let fl :=
    Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl D) $ Equiv.swap false true) port
  have hfl (k) : fl (port (k, false)) = port (k, true) := by
    simp [fl, Equiv.Perm.viaEmbedding_apply]
  let pm := extend (fun k ↦ port (k, false)) ρ 1
  let vertexPlacement :=
    conditionalPermutation fun q : Option (G₁ ⊕ G) ↦ fiberPermutation ε (q.elim pm fun _ ↦ 1) (q.elim fl g)
  let μ : Option (G₁ ⊕ G) → X' × H → (R → F) → EncodedInteraction 𝒜.z Λ := fun q p ω ↦
    (q.elim (extend (fun k ↦ port (k, false)) (ne · p.1 ω) 0 p.2) (be p.1 ω ⟨p.2, ·⟩),
      (false, true), q.elim (extend (fun k ↦ port (k, false)) ce
        (fun u _ j ↦ edgeSlotLabel u ((u, .inl $ Classical.arbitrary G₁), j)) p.2)
        fun i b j ↦ edgeSlotLabel (permutationEdgeEndpoint g (p.2, i) b) ((p.2, i), j))
  have hs (q p ω) : (μ q p ω).2.1 = (false, true) := rfl
  have bounds (q) (p : X' × H) : HasSmallDecodedRange 𝒜.Γ c (fun ω ↦ (μ q p ω).1) ∧
      ∀ ω, (μ q p ω).1 ≤ K := by
    obtain ⟨x,u⟩ := p
    rcases q with _ | i
    · rcases cs u with ⟨k, rfl⟩ | hu
      · simpa [μ, hf.extend_apply] using And.intro (hSideCondition k x) (hK k x)
      · simp only [μ, Option.elim, hu]
        exact ⟨HasSmallDecodedRange.const _, fun _ ↦ zero_le⟩
    · exact ⟨hbe x (u, i), fun ω ↦ hK' x ω _⟩
  have hsum {M : Type} [AddCommMonoid M] (φ : Option (G₁ ⊕ G) → ℕ → M) (h0 : ∀ q, φ q 0 = 0)
      (ω) : ∑ q, ∑ o, φ q (μ q (ε.symm o) ω).1 =
        ∑ k, ∑ x, φ none (ne k x ω) + ∑ x, ∑ p, φ (some p.2) (be x ω p) := by
    simp only [sum_option, ← ε.sum_comp, Equiv.symm_apply_apply, sum_prod_type, μ,
      Option.elim]
    congr 1
    · exact (sum_congr rfl fun x _ ↦ (sum_of_injective _ hf _ _
        (fun u hu ↦ by simp [extend_apply' _ _ _ hu, h0])
        fun k ↦ by rw [hf.extend_apply]).symm).trans sum_comm
    · exact sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)
  refine ⟨fun k ↦ k.1.elim pm fun _ ↦ 1, fun k ↦ k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸
    hc' 𝒜 X X R Λ vertexPlacement (fun q _ o ↦ μ q $ ε.symm o) K N TableEntryCoordinate (Ψ / (card G₁ * card G)) indexedStep V hV
      (conditional_permutation_injective _)
      (fun q _ o ↦ (bounds q $ ε.symm o).1.map fun n ↦ (n, (μ q (ε.symm o) 0).2))
      ?_ (fun q _ o ↦ (bounds q $ ε.symm o).2) hz ?_ ?_⟩
  · rintro ⟨_ | i, -⟩ u
    · rcases cs u with ⟨k, rfl⟩ | hu
      exacts [.inr ⟨k, hf.extend_apply _ _ _⟩, .inl $ hu _ _]
    · exact .inl rfl
  · refine h.congr fun ω a ↦ prop_indicator_congr_iff ?_
    simp only [ε.surjective.forall, Prod.forall, Option.forall, forall_const, μ, Option.elim,
      Equiv.symm_apply_apply, vertexPlacement, conditionalPermutation, pm, ArithmeticShuktaCompletion,
      permutationEdgeEndpoint]
    refine and_congr ⟨fun H k x j ↦ ?_, fun H x u j ↦ ?_⟩ ?_
    · simpa [hf.extend_apply, hfl] using H x (port (k, false)) j
    · rcases cs u with ⟨k, rfl⟩ | hu
      · simpa [hf.extend_apply, hfl] using H k x j
      · simp [hu]
    · exact ⟨fun H x v i ↦ by simpa using H i x v, fun H i x v ↦ by simpa using H x v i⟩
  · intro ω hy
    simpa only [sum_unique, hsum (fun _ n ↦ n) fun _ ↦ rfl, sum_prod_type] using hW ω hy
  · intro ω hy
    simp only [sum_unique, EncodedInteraction.gradingFiltration, hs, Bool.false_eq_true, ↓reduceIte]
    rw [hsum (fun q n ↦ (n : ℝ) ^ 2 / routingReplicationCount G₁ G q) fun q ↦ by simp]
    refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (hP ω hy) $ by positivity)
    push_cast [routingReplicationCount, Option.elim, sum_prod_type, sum_sum_type, elim_inl,
      elim_inr, sum_add_distrib, ← mul_sum, ← sum_div]
    field_simp

end TranslationReduction
end ValuationContraction

end
end Shukta.ValuationConstructions
end
end
end
