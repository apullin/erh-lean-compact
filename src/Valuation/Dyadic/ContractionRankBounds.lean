module

public import Valuation.Dyadic.LocalPresentations

/-! Bounds ranks of restricted valuation kernels using finite exponent quotients, controls split truncation errors, and develops transfer-chain norm estimates. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions.DyadicEvaluationBounds
open Finset Classical
open Fintype (card)
noncomputable section

def reducedSubspaceHom (i k : ℕ) : ValuationExponentVector →+ (Fin i → ZMod k) where
  toFun e j := (e j : ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def box (i d : ℕ) : Set ValuationExponentVector := {e | (∀ j ∈ e.support, j < i) ∧ presentationRank e ≤ d}

lemma abs_exponent_le_presentation_rank (e : ValuationExponentVector) (j : ℕ) : (e j).natAbs ≤ presentationRank e := by
  unfold presentationRank
  by_cases h : j ∈ e.support
  · exact Finset.single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.mp h]

lemma reduce_exponent_inj_on_rank_box (i d : ℕ) : Set.InjOn (reducedSubspaceHom i (2 * d + 1)) (box i d) := by
  intro e he e' hBasisEmbeddingOrPos h
  ext j
  by_cases hj : j < i
  · have h1 := congrFun h ⟨j, hj⟩
    simp only [reducedSubspaceHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have a1 : |e j| ≤ d := by rw [Int.abs_eq_natAbs]; exact_mod_cast (abs_exponent_le_presentation_rank e j).trans he.2
    have a2 : |e' j| ≤ d := by rw [Int.abs_eq_natAbs]; exact_mod_cast (abs_exponent_le_presentation_rank e' j).trans hBasisEmbeddingOrPos.2
    have := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]; push_cast; constructor <;> linarith [abs_le.mp a1, abs_le.mp a2])
    linarith
  · have h0 : ∀ f ∈ box i d, f j = 0 := fun f hf => by
      by_contra hSideCondition; exact hj (hf.1 j (Finsupp.mem_support_iff.mpr hSideCondition))
    rw [h0 e he, h0 e' hBasisEmbeddingOrPos]

/-- Restricted evaluation on a bounded exponent box factors through the finite quotient of the exponent coordinates. -/
lemma exists_eval_factor_mod_exponent_box (i d : ℕ) (P : ValuationExponentVector → Prop) :
    ∃ φ : AddMonoidAlgebra ℤ (Fin i → ZMod (2 * d + 1)) →+ ℚ, ∀ w : ValuationLaurentAlgebra, (∀ e ∈ w.coeff.support, e ∈ box i d) →
      evalRestrictedValuation P w = φ (AddMonoidAlgebra.mapDomainRingHom ℤ (reducedSubspaceHom i (2 * d + 1)) w) := by
  classical
  set s := Function.invFunOn (reducedSubspaceHom i (2 * d + 1)) (box i d)
  have hinv : ∀ e ∈ box i d, s (reducedSubspaceHom i (2 * d + 1) e) = e := fun e he => (reduce_exponent_inj_on_rank_box i d).leftInvOn_invFunOn he
  refine ⟨{ toFun := fun v => evalRestrictedValuation P (AddMonoidAlgebra.mapDomain s v), map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · simp [evalRestrictedValuation]
  · intro v v'
    simp only [AddMonoidAlgebra.mapDomain_add, evalRestrictedValuation, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (by intros; split_ifs <;> push_cast <;> ring)
  · intro w hw
    show evalRestrictedValuation P w = evalRestrictedValuation P (AddMonoidAlgebra.mapDomain s (AddMonoidAlgebra.mapDomain (reducedSubspaceHom i (2 * d + 1)) w))
    congr 1
    simp only [AddMonoidAlgebra.mapDomain]
    rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (f := s ∘ reducedSubspaceHom i (2 * d + 1)) (g := id)
      (fun e he => hinv e (hw e he)), Finsupp.mapDomain_id]

lemma add_hom_mul_eq_coeff_sum {G : Type} [Fintype G] [AddMonoid G] (φ : AddMonoidAlgebra ℤ G →+ ℚ)
    (a b : AddMonoidAlgebra ℤ G) : φ (a * b) = ∑ g, a.coeff g * φ (.single g 1 * b) := by
  conv_lhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum_fintype _ _ (fun _ => AddMonoidAlgebra.single_zero _), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show (AddMonoidAlgebra.single g (a.coeff g) : AddMonoidAlgebra ℤ G) = a.coeff g • .single g 1 by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc, map_zsmul, zsmul_eq_mul]

/-- Restricted evaluation of a separated kernel supported in an exponent box has rank bounded by the box quotient size times the separation count. -/
theorem eval_matrix_rank_le_separation_bound {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M] {i d : ℕ} (P : ValuationExponentVector → Prop) (T : X → Y → ValuationLaurentAlgebra)
    (A : M → X → ValuationLaurentAlgebra) (B : M → Y → ValuationLaurentAlgebra) (hT : ∀ x y, T x y = ∑ m, A m x * B m y)
    (hConvolutionClosed : ∀ x y, ∀ e ∈ (T x y).coeff.support, e ∈ box i d) :
    (Matrix.of fun x y => evalRestrictedValuation P (T x y)).rank ≤ (2 * d + 1) ^ i * card M := by
  obtain ⟨φ, hφ⟩ := exists_eval_factor_mod_exponent_box i d P
  have hRestrictionMatrixFormula : (Matrix.of fun x y => evalRestrictedValuation P (T x y)) =
      (Matrix.of fun x (hMeasurableWitness : (Fin i → ZMod (2 * d + 1)) × M) =>
        (((AddMonoidAlgebra.mapDomainRingHom ℤ (reducedSubspaceHom i (2 * d + 1)) (A hMeasurableWitness.2 x)).coeff hMeasurableWitness.1 : ℤ) : ℚ)) *
      Matrix.of fun (hMeasurableWitness : (Fin i → ZMod (2 * d + 1)) × M) y =>
        φ (.single hMeasurableWitness.1 1 * AddMonoidAlgebra.mapDomainRingHom ℤ (reducedSubspaceHom i (2 * d + 1)) (B hMeasurableWitness.2 y)) := by
    ext x y
    rw [Matrix.of_apply, hφ _ (hConvolutionClosed x y), hT, map_sum, map_sum]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, add_hom_mul_eq_coeff_sum]
  rw [hRestrictionMatrixFormula]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
  simp [Fintype.card_prod, ZMod.card]

variable {X : Type} [Fintype X]

lemma abs_det_le_factorial_mul_row_bounds (A : Matrix X X ℚ) (r : X → ℚ) (h : ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (card X).factorial * ∏ x, r x := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ∏ x, r x) fun σ _ => ?_).trans_eq ?_)
  · have hs : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hs, one_mul, Finset.abs_prod, ← Equiv.prod_comp σ r]
    gcongr with i
    exact h _ _
  · simp [Fintype.card_perm, nsmul_eq_mul]

def spliceConfig (S : Finset X) (A E : Matrix X X ℚ) : Matrix X X ℚ := Matrix.of fun x y => if x ∈ S then A x y else E x y

lemma card_spliced_rows_le_rank (A E : Matrix X X ℚ) (S : Finset X) (h : (spliceConfig S A E).det ≠ 0) :
    #S ≤ A.rank := by
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp ((↑) : S → X) Subtype.val_injective
  have hCoordinateFormula : ((fun i => spliceConfig S A E i) ∘ ((↑) : S → X)) = fun x : S => A.row x := by
    funext x; ext y; simp [spliceConfig, x.2, Matrix.row]
  rw [hCoordinateFormula] at hli
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- The determinant after a bounded perturbation is controlled by the rank of the original matrix and the two entry bounds. -/
lemma abs_det_add_le_of_entry_bounds (A E : Matrix X X ℚ) {a ε : ℚ} (hε : 0 < ε) (hPerturbationLeEntryBound : ε ≤ a) (hA : ∀ x y, |A x y| ≤ a)
    (hE : ∀ x y, |E x y| ≤ ε) :
    |(A + E).det| ≤ 2 ^ card X * ((card X).factorial * (ε ^ card X * (a / ε) ^ A.rank)) := by
  have hsum : (A + E).det = ∑ S : Finset X, (spliceConfig S A E).det := by
    have := (Matrix.detRowAlternating (R := ℚ) (n := X)).toMultilinearMap.map_add_univ A E
    simp only [AlternatingMap.coe_multilinearMap] at this
    refine this.trans (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
    ext x y
    simp only [spliceConfig, Matrix.of_apply, Finset.piecewise]
    split_ifs <;> rfl
  have h1 : 1 ≤ a / ε := by rw [le_div_iff₀ hε]; linarith
  have key : ∀ S : Finset X, |(spliceConfig S A E).det| ≤ (card X).factorial * (ε ^ card X * (a / ε) ^ A.rank) := by
    intro S
    by_cases hd : (spliceConfig S A E).det = 0
    · rw [hd, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg (by linarith) _))
    refine (abs_det_le_factorial_mul_row_bounds _ (fun x => if x ∈ S then a else ε) fun x y => ?_).trans ?_
    · simp only [spliceConfig, Matrix.of_apply]
      split_ifs
      exacts [hA x y, hE x y]
    · gcongr
      calc (∏ x, if x ∈ S then a else ε) = ∏ x, ε * (if x ∈ S then a / ε else 1) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            split_ifs
            · field_simp
            · ring
        _ = ε ^ card X * (a / ε) ^ #S := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem, Finset.univ_inter,
              Finset.prod_const]
        _ ≤ _ := by
            gcongr
            exact card_spliced_rows_le_rank A E S hd
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ => key S).trans_eq ?_)
  simp [Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]

lemma one_le_abs_det_one_sub_two_smul (Z : Matrix X X ℤ) : 1 ≤ |(1 - 2 • Z).det| := by
  refine Int.one_le_abs fun h => ?_
  have := congrArg (Int.castRingHom (ZMod 2)) h
  rw [RingHom.map_det, map_zero] at this
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix (1 - 2 • Z) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub, eq_intCast,
      Matrix.one_apply]
    split_ifs <;> simp <;> left <;> decide
  rw [h2, Matrix.det_one] at this
  exact one_ne_zero this

/-- A matrix close modulo integers to half the identity gives an exponential cardinality bound in terms of its rank and entry bound. -/
lemma four_pow_card_le_pow_rank (A : Matrix X X ℚ) {h : ℕ} (hN : 0 < card X) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, IsCloseModuloIntegers (1 / (16 * card X)) (unitStep (x = y) / 2) (A x y)) :
    (4 : ℚ) ^ card X ≤ (2 ^ h * (16 * card X)) ^ A.rank := by
  simp only [IsCloseModuloIntegers] at hc
  choose z hz using hc
  have hE : ∀ x y, |(Matrix.of fun x y => unitStep (x = y) / 2 - A x y - z x y : Matrix X X ℚ) x y| ≤ 1 / (16 * card X) :=
    fun x y => hz x y
  have hAuxiliaryIndep : A + Matrix.of (fun x y => unitStep (x = y) / 2 - A x y - z x y) =
      (1 / 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (1 - 2 • Matrix.of z) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.one_apply, unitStep, smul_eq_mul, eq_intCast]
    split_ifs <;> simp only [nsmul_eq_mul] <;> push_cast <;> ring
  have hMatrixDetNeZero : (A + Matrix.of (fun x y => unitStep (x = y) / 2 - A x y - z x y)).det =
      (1 / 2) ^ card X * (((1 - 2 • Matrix.of z).det : ℤ) : ℚ) := by
    rw [hAuxiliaryIndep, Matrix.det_smul, ← RingHom.map_det]
    rfl
  have hN' : (1 : ℚ) ≤ card X := by exact_mod_cast hN
  have hε : (0 : ℚ) < 1 / (16 * card X) := by positivity
  have hPerturbationLeEntryBound : 1 / (16 * (card X : ℚ)) ≤ 2 ^ h :=
    calc 1 / (16 * (card X : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      _ ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have up := abs_det_add_le_of_entry_bounds A _ hε hPerturbationLeEntryBound hA hE
  have low : (1 / 2 : ℚ) ^ card X ≤ |(A + Matrix.of (fun x y => unitStep (x = y) / 2 - A x y - z x y)).det| := by
    rw [hMatrixDetNeZero, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
    have : (1 : ℚ) ≤ |(((1 - 2 • Matrix.of z).det : ℤ) : ℚ)| := by exact_mod_cast one_le_abs_det_one_sub_two_smul (Matrix.of z)
    nlinarith [pow_pos (by norm_num : (0 : ℚ) < 1 / 2) (card X)]
  have hfac : (((card X).factorial : ℕ) : ℚ) ≤ (card X : ℚ) ^ card X := by exact_mod_cast Nat.factorial_le_pow _
  have hLocalDivisibility : (2 : ℚ) ^ h / (1 / (16 * card X)) = 2 ^ h * (16 * card X) := by field_simp
  rw [hLocalDivisibility] at up
  have hPositiveMargin : (2 : ℚ) * card X * (1 / (16 * card X)) = 1 / 8 := by field_simp; norm_num
  have : (1 / 2 : ℚ) ^ card X ≤ (1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank :=
    calc (1 / 2 : ℚ) ^ card X
        ≤ 2 ^ card X * ((card X).factorial * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) :=
          low.trans up
      _ ≤ 2 ^ card X * ((card X) ^ card X * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) := by
          gcongr
      _ = _ := by
          rw [← hPositiveMargin, mul_pow (2 * (card X : ℚ)) (1 / (16 * card X)), mul_pow (2 : ℚ) (card X : ℚ)]
          ring
  calc (4 : ℚ) ^ card X = 8 ^ card X * (1 / 2) ^ card X := by rw [← mul_pow]; norm_num
    _ ≤ 8 ^ card X * ((1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- A rational matrix close modulo integers to half the identity has rank bounded below by its cardinality divided by the stated logarithmic factor. -/
theorem card_le_rank_mul_of_half_diagonal (A : Matrix X X ℚ) {h : ℕ} (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, IsCloseModuloIntegers (1 / (16 * card X)) (unitStep (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := by
  rcases Nat.eq_zero_or_pos (card X) with hN | hN
  · rw [hN]
    exact Nat.zero_le _
  have h4 := four_pow_card_le_pow_rank A hN hA hc
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (card X)
  have key : (4 : ℕ) ^ card X ≤ (2 ^ (h + Nat.log 2 (card X) + 5)) ^ A.rank := by
    have : ((4 : ℕ) ^ card X : ℚ) ≤ ((2 ^ (h + Nat.log 2 (card X) + 5) : ℕ) : ℚ) ^ A.rank := by
      push_cast
      refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (card X : ℚ) ≤ 2 ^ (Nat.log 2 (card X) + 1) := by exact_mod_cast hlt.le
      calc (2 : ℚ) ^ h * (16 * card X) ≤ 2 ^ h * (16 * 2 ^ (Nat.log 2 (card X) + 1)) := by gcongr
        _ = 2 ^ (h + Nat.log 2 (card X) + 5) := by ring
    exact_mod_cast this
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at key
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key
  nlinarith

end
end Shukta.ValuationConstructions.DyadicEvaluationBounds
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical DyadicEvaluationBounds
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

/-- Bounds the number of occurrences of each nonneutral split state separately. -/
def HasBoundedSplitStateCounts {U : Type} [Fintype U] (σ : ℕ) (st : U → ValuationSplitState) : Prop := ∀ b, #{u | st u = some b} ≤ σ

/-- Truncating the split states in an evaluated indicator product changes the weighted value by at most the prescribed error modulo integers. -/
theorem split_truncation_close_mod_integers {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : ValuationSplitBounds) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → ValuationSplitState → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (hCoefficientDyadic : ∀ y, IsDyadicMultiple (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = unitStep (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      IsDyadicMultiple (-p.b) (g y u (some false)) ∧ IsDyadicMultiple p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.IsAdmissiblePartitionPair h (card U) σ) :
    IsCloseModuloIntegers (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, unitStep (I y u))
      (∑ y, ℓ y * ∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → ValuationSplitState, unitStep (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → ValuationSplitState,
    unitStep (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (unitStep (I y u) : ℚ) =
      ∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (unitStep (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (indicator_split_count_cases (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_sum_excess_false_states_le (g y) (fun u => by
        rw [(hg y u).1, prop_indicator_apply]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have integerNodeProjectiveConv : IsDyadicMultiple 0 (∑ y, ℓ y * Z y) := by
    refine dyadic_multiple_finset_sum fun y _ => dyadic_multiple_of_exponent_le (dyadic_multiple_mul (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (hCoefficientDyadic y) (dyadic_multiple_finset_sum fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [prop_indicator_eq_one_of hs, one_mul]
        exact dyadic_multiple_prod_of_true_count (g y) (fun u => by rw [(hg y u).1]; exact dyadic_multiple_indicator_at_zero _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [prop_indicator_eq_zero_of_not hs, zero_mul]; exact dyadic_multiple_zero
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := integerNodeProjectiveConv
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma truncated_split_sum_norm_le {U : Type} [Fintype U] {m u σ : ℕ} (g : U → ValuationSplitState → ValuationLaurentAlgebra)
    (hg : ∀ v t, radialNorm D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    radialNorm D (∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → ValuationSplitState, ∏ v, radialNorm D (g v (st v)) := (valuation_radial_norm_sum_le _ _).trans (sum_le_sum
        fun st _ => valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_left (radial_norm_nonneg _ _)
          (valuation_norm_prop_indicator_le_one _)).trans (valuation_radial_norm_prod_le _ _)))
    _ = ∏ v, ∑ t, radialNorm D (g v t) := sum_prod_dependent_assignments fun v t => radialNorm D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        radial_norm_nonneg _ _) fun v _ => by
        rw [sum_valuation_split_states, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

/-- Replacing indicators by truncated splits at the next valuation coordinate preserves the prefix evaluation up to the stated error modulo integers. -/
theorem prefix_eval_close_of_split_truncation {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : ValuationSplitBounds} (L : Y → ValuationLaurentAlgebra)
    (I : Y → U → Prop)
    (g : Y → U → ValuationSplitState → ValuationLaurentAlgebra) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, HasValuationSupportIn 0 i (L y))
    (hn : ∑ y, radialNorm D (L y) ≤ 2 ^ c) (hg : ∀ y u, IsValuationIndicatorSplit D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.IsAdmissiblePartitionPair h u σ) :
    IsCloseModuloIntegers (2 / 2 ^ s) (pairCompatibility H i (∑ y, L y * ∏ u, unitStep (I y u)))
      (pairCompatibility H (i + 1) (∑ y, L y * ∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g y u (st u))) := by
  have hTruncatedSplitSupport : ∀ y, HasValuationSupportIn i (i + 1) (∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g y u (st u)) := fun y =>
    HasValuationSupportIn.joinVal fun st _ => (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun u _ => (hg y u).support_in _)
  have hP : ∀ e k, HasBoundedPositivePrefixSums H i (e + Finsupp.single i k) ↔ HasBoundedPositivePrefixSums H i e := bounded_prefix_sums_add_late_coord le_rfl
  have hEvaluationFinsetSum : ∀ {ι : Type} (s : Finset ι) (f : ι → ValuationLaurentAlgebra), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => eval_restricted_valuation_sum s f
  have ex : ∀ b : Y → ValuationLaurentAlgebra, (∀ y, HasValuationSupportIn i (i + 1) (b y)) →
      pairCompatibility H i (∑ y, L y * b y) = ∑ y, pairCompatibility H i (L y) * ev (b y) := fun b hb => by
    simp only [pairCompatibility, eval_restricted_valuation_sum]; exact sum_congr rfl fun y _ => eval_restricted_mul_at_coordinate hP (hb y)
  have hl : ∑ y, |pairCompatibility H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => abs_prefix_eval_le_valuation_norm hi (hL y)).trans hn
  have hPointwiseFormula := split_truncation_close_mod_integers (s := s) p (fun y => pairCompatibility H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => dyadic_multiple_of_exponent_le (prefix_eval_dyadic_of_support hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : radialNorm D (∑ y, L y * ∑ st : U → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, radialNorm D (L y) * 2 ^ (u * (p.m + 2)) := (valuation_radial_norm_sum_le _ _).trans (sum_le_sum
          fun y _ => valuation_radial_norm_mul_le.trans (mul_le_mul_of_nonneg_left
            (truncated_split_sum_norm_le _ (fun v t => (hg y v).norm t) hU) (radial_norm_nonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (HasValuationSupportIn.joinVal fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((hTruncatedSplitSupport y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => HasValuationSupportIn.finiteProduct fun u _ => (IsSignValue.unitStep _).support_in]
  rw [ex _ hTruncatedSplitSupport] at ht
  simp only [hEvaluationFinsetSum, eval_valuation_mul, eval_valuation_prop_indicator, eval_valuation_finset_prod] at ht ⊢
  exact (hPointwiseFormula.trans ht).mono (le_of_eq (by ring))

/-- Extends a construction by a neutral step while preserving the existing evaluated data. -/
lemma IsValuationIndicatorSplit.pad_with_identity (p : ValuationSplitBounds) : IsValuationIndicatorSplit D i p True fun s => unitStep (s = none) :=
  ⟨fun _ => (IsSignValue.unitStep _).support_in, by simp only [sum_valuation_split_states, eval_valuation_prop_indicator]; simp,
    by rw [eval_valuation_prop_indicator]; simp, by rw [eval_valuation_prop_indicator]; simp [dyadic_multiple_zero], by rw [eval_valuation_prop_indicator]; simp [dyadic_multiple_zero],
    fun _ => (valuation_norm_prop_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩

lemma IsValuationIndicatorSplit.mono {p p' : ValuationSplitBounds} {I : Prop} {g : ValuationSplitState → ValuationLaurentAlgebra} (h : IsValuationIndicatorSplit D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : IsValuationIndicatorSplit D i p' I g :=
  ⟨h.support_in, h.sum, h.small.trans (by gcongr; norm_num), dyadic_multiple_of_exponent_le h.pole (by omega),
    dyadic_multiple_of_exponent_le h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

/-- A separated valuation kernel with bounded support and presentation rank satisfies the associated finite quotient rank bound after restricted evaluation. -/
theorem rank_le_of_bounded_valuation_support {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : ValuationExponentVector → Prop)
    (T : X → Y → ValuationLaurentAlgebra)
    (hT : HasSeparationRankBound n T) (he : ∀ x y, HasValuationSupportIn 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, presentationRank e ≤ d) :
    ((Matrix.of fun x y => evalRestrictedValuation P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast eval_matrix_rank_le_separation_bound (i := i) P T A B hAB fun x y e hBasisEmbeddingOrPos =>
          ⟨fun j hj => (he x y e hBasisEmbeddingOrPos j hj).2, hd x y e hBasisEmbeddingOrPos⟩
    _ ≤ _ := by push_cast; gcongr

/-- Entry bounded matrices approximating half the identity modulo integers obey the logarithmic rank lower bound. -/
theorem rank_lower_bound_mod_half_diagonal {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, IsCloseModuloIntegers (1 / (16 * card X)) (unitStep (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  card_le_rank_mul_of_half_diagonal A hA hc

namespace HasSeparationRankBound
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → ValuationLaurentAlgebra}
lemma mono (h : HasSeparationRankBound n T) (e : n ≤ n') : HasSeparationRankBound n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : HasSeparationRankBound n T) (e : ∀ x y, T' x y = T x y) : HasSeparationRankBound n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : HasSeparationRankBound n T) (f : X' → X) (g : Y' → Y) : HasSeparationRankBound n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : HasSeparationRankBound n T) : HasSeparationRankBound n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → ValuationLaurentAlgebra) : HasSeparationRankBound 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → ValuationLaurentAlgebra) : HasSeparationRankBound 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → ValuationLaurentAlgebra) : HasSeparationRankBound (card X) T :=
  ⟨X, inferInstance, fun m x => unitStep (m = x), fun m y => T m y, le_rfl,
    fun x y => (sum_indicator_eq_right_apply x fun m => T m y).symm⟩
lemma mul (h : HasSeparationRankBound n T) (h' : HasSeparationRankBound n' T') : HasSeparationRankBound (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', hNormalizationStep, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 hNormalizationStep (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma shiftedFiltrationWindow [Fintype J] {T : J → X → Y → ValuationLaurentAlgebra} (h : ∀ j, HasSeparationRankBound n (T j)) :
    HasSeparationRankBound (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma joinVal [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) :
    HasSeparationRankBound n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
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
  HasSeparationRankBound.congr h fun _ _ => e _
lemma inducedConstruction : HasSplitLogRankBound sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma subtractProfiles {reindexedSide : Λ' → Bool} (h : HasSplitLogRankBound sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, reindexedSide j = sd i → x j = y j) → g x i = g y i) :
    HasSplitLogRankBound reindexedSide b fun x => T (g x) :=
  (HasSeparationRankBound.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma reindexSubspace {reindexedSide : Λ' → Bool} (h : HasSplitLogRankBound sd b T) (r : Λ → Λ') (e : ∀ i, reindexedSide (r i) = sd i) :
    HasSplitLogRankBound reindexedSide b fun x => T fun i => x (r i) :=
  h.subtractProfiles (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma localExpansion (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : HasSplitLogRankBound sd 0 T := by
  unfold HasSplitLogRankBound; rw [Real.rpow_zero]
  cases p
  · exact (HasSeparationRankBound.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (HasSeparationRankBound.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : HasSplitLogRankBound sd b T) (h' : HasSplitLogRankBound sd b' T') : HasSplitLogRankBound sd (b + b') fun x => T x * T' x := by
  unfold HasSplitLogRankBound; rw [Real.rpow_add two_pos]; exact HasSeparationRankBound.mul h h'
lemma finiteProduct [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → ValuationLaurentAlgebra} (h : ∀ j, HasSplitLogRankBound sd (b j) (T j)) :
    HasSplitLogRankBound sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using localExpansion (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma joinVal [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → ValuationLaurentAlgebra} (p : Λ' → Bool) (h : HasSplitLogRankBound (Sum.elim sd p) b T) :
    HasSplitLogRankBound sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (HasSeparationRankBound.joinVal (HasSeparationRankBound.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma diagonalLift (i j : Λ) : HasSplitLogRankBound sd (if sd i = sd j then 0 else 1) fun x => unitStep (x i = x j) := by
  split_ifs with hs
  · exact localExpansion (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : HasSeparationRankBound (2 ^ (1 : ℝ)) fun a b : F => (unitStep (a = b) : ValuationLaurentAlgebra) := (HasSeparationRankBound.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact prop_indicator_congr_iff eq_comm
lemma shiftedFiltrationWindow [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → ValuationLaurentAlgebra}
    (h : ∀ j, HasSplitLogRankBound sd b (T j)) : HasSplitLogRankBound sd (b + n) fun x => ∑ j, T j x := by
  unfold HasSplitLogRankBound at h ⊢
  refine (HasSeparationRankBound.shiftedFiltrationWindow h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end HasSplitLogRankBound

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
/-- Sums the valuation algebra weights of all elements mapping to the specified target. -/
def pushforwardValuationWeights (w : Y → ValuationLaurentAlgebra) (r : Y → X) (x : X) : ValuationLaurentAlgebra := ∑ y, unitStep (x = r y) * w y

lemma valuation_support_pushforward {w : Y → ValuationLaurentAlgebra} (h : ∀ y, HasValuationSupportIn lo hi (w y)) (r : Y → X) (x : X) : HasValuationSupportIn lo hi (pushforwardValuationWeights w r x) := by
  exact HasValuationSupportIn.joinVal fun y _ => (IsSignValue.unitStep _).support_in.mul (h y)

variable [Fintype X]
lemma sum_pushforward_mul_eq (w : Y → ValuationLaurentAlgebra) (r : Y → X) (G : X → ValuationLaurentAlgebra) : ∑ x, pushforwardValuationWeights w r x * G x = ∑ y, w y * G (r y) := by
  simp only [pushforwardValuationWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  exact sum_indicator_eq_right_apply (r y) fun x => w y * G x

lemma sum_norm_pushforward_le (w : Y → ValuationLaurentAlgebra) (r : Y → X) : ∑ x, radialNorm D (pushforwardValuationWeights w r x) ≤ ∑ y, radialNorm D (w y) := by
  refine (Finset.sum_le_sum fun x _ => valuation_radial_norm_sum_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (r y) (fun x _ hx => by rw [prop_indicator_eq_zero_of_not hx, zero_mul, radial_norm_zero]) (by simp),
    prop_indicator_eq_one_of rfl, one_mul]
end

lemma sum_sum_norm_mul_le_of_bounds {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → ValuationLaurentAlgebra} {M : A → B → ValuationLaurentAlgebra}
    (hL : ∑ a, radialNorm D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, radialNorm D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, radialNorm D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, radialNorm D (L a * M a b) ≤ ∑ a, radialNorm D (L a) * ∑ b, radialNorm D (M a b) := by
        simp_rw [Finset.mul_sum]; gcongr; exact valuation_radial_norm_mul_le
    _ ≤ ∑ a, radialNorm D (L a) * 2 ^ m := by gcongr with a; exacts [radial_norm_nonneg _ _, hM a]
    _ = (∑ a, radialNorm D (L a)) * 2 ^ m := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * 2 ^ m := by gcongr
    _ = 2 ^ (c + m) := (pow_add _ _ _).symm

lemma sum_norm_le_pow_of_card_le {A : Type} [Fintype A] {g m : ℕ} {f : A → ValuationLaurentAlgebra} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, radialNorm D (f a) ≤ 2 ^ m) : ∑ a, radialNorm D (f a) ≤ 2 ^ (g + m) := by
  calc ∑ a, radialNorm D (f a) ≤ ∑ _a : A, (2 : ℝ) ^ m := Finset.sum_le_sum fun a _ => hf a
    _ = card A * 2 ^ m := by simp
    _ ≤ 2 ^ g * 2 ^ m := by gcongr; exact_mod_cast hA
    _ = 2 ^ (g + m) := (pow_add _ _ _).symm

lemma valuation_norm_mul_le_two_pow_add {a b : ValuationLaurentAlgebra} {c m : ℕ} (ha : radialNorm D a ≤ 2 ^ c) (hb : radialNorm D b ≤ 2 ^ m) :
    radialNorm D (a * b) ≤ 2 ^ (c + m) := by
  exact valuation_radial_norm_mul_le.trans (by rw [pow_add]; exact mul_le_mul ha hb (radial_norm_nonneg _ _) (by positivity))

/-- Uniform bounds on local norm sums give an exponential bound on the sum of products over all paired assignments. -/
lemma sum_prod_norm_le_pow_card_bound {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → ValuationLaurentAlgebra}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, radialNorm D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, radialNorm D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  rw [Fintype.sum_prod_type]
  have e1 (a : Q → A) : ∑ b : Q → B, ∏ q, radialNorm D (M q (a q) (b q)) = ∏ q, ∑ b, radialNorm D (M q (a q) b) :=
    (Fintype.prod_sum fun q b => radialNorm D (M q (a q) b)).symm
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Fintype.prod_sum fun q a => ∑ b, radialNorm D (M q a b)]
  calc ∏ q, ∑ a, ∑ b, radialNorm D (M q a b) ≤ ∏ _q : Q, (2 : ℝ) ^ m :=
        Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => radial_norm_nonneg _ _)
          fun q _ => hM q
    _ = 2 ^ (m * card Q) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ 2 ^ (n * m) := pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right m hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_three_indices_rotate (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma sum_reindex_nested_state_pairs (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2))
      invFun := fun y => ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
end

namespace HasSeparationRankBound
variable {X Y Y' J : Type} {n : ℝ}
lemma entropyProfile_nonneg {T : X → Y → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) : 0 ≤ n := by
  obtain ⟨M, _, A, B, hc, -⟩ := h
  exact (Nat.cast_nonneg _).trans hc

lemma separation_bound_sum_right [Fintype Y'] {T : X → Y × Y' → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) : HasSeparationRankBound n fun x y => ∑ b, T x (y, b) := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  refine ⟨M, inferInstance, A, fun m y => ∑ b, B m (y, b), hc, fun x y => ?_⟩
  simp only [hT, Finset.mul_sum]
  exact Finset.sum_comm

lemma mul_right_preserves_separation_bound {T : X → Y → ValuationLaurentAlgebra} (h : HasSeparationRankBound n T) (f : Y → ValuationLaurentAlgebra) : HasSeparationRankBound n fun x y => T x y * f y := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  exact ⟨M, inferInstance, A, fun m y => B m y * f y, hc, fun x y => by simp only [hT, Finset.sum_mul, mul_assoc]⟩

lemma index [Fintype J] (A : J → X → ValuationLaurentAlgebra) (B : Y → ValuationLaurentAlgebra) (j : Y → J) : HasSeparationRankBound (card J) fun x y => A (j y) x * B y := by
  refine ⟨J, inferInstance, A, fun m y => unitStep (m = j y) * B y, le_rfl, fun x y => ?_⟩
  exact (sum_indicator_eq_right_apply (j y) fun m => A m x * B y).symm.trans (Finset.sum_congr rfl fun m _ => by ring)
end HasSeparationRankBound

lemma rational_matrix_rank_add_le {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.middle_regime_residual {IsBiorthogonalPair : Frame} {i i' j h : ℕ} (hF : IsBiorthogonalPair.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ IsBiorthogonalPair.H (j - 1) ≤ h ∧ h ≤ IsBiorthogonalPair.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.subtractProfiles e e'.le le_rfl
  exact ⟨h1, h2, (h3 j le_rfl e').ge⟩

lemma prefix_eval_eq_across_flat_frame {IsBiorthogonalPair : Frame} {i k h : ℕ} {w : ValuationLaurentAlgebra} (hF : IsBiorthogonalPair.Flat i (i + k) h) (he : HasValuationSupportIn 0 i w) :
    pairCompatibility IsBiorthogonalPair.H (i + k) w = pairCompatibility IsBiorthogonalPair.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.middle_regime_residual (j := i + k) (by omega) (by omega)
    rw [← add_assoc, prefix_eval_succ_eq_of_height_mono h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.subtractProfiles le_rfl (by omega) (by omega))]

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

/-- Applies a sequence of valuation algebra transition matrices to a terminal vector. -/
def applyTransferChain : {B : ℕ} → (Fin B → S → S → ValuationLaurentAlgebra) → (S → ValuationLaurentAlgebra) → S → ValuationLaurentAlgebra
  | 0, _, v => v
  | _ + 1, transitionKernel, v => fun s => ∑ s', transitionKernel 0 s s' * applyTransferChain (fun c => transitionKernel c.succ) v s'

lemma apply_transfer_chain_succ {B : ℕ} (transitionKernel : Fin (B + 1) → S → S → ValuationLaurentAlgebra) (v : S → ValuationLaurentAlgebra) (s : S) :
    applyTransferChain transitionKernel v s = ∑ s', transitionKernel 0 s s' * applyTransferChain (fun c => transitionKernel c.succ) v s' := rfl

lemma pair_transfer_chain_succ {B : ℕ} (u : S → ValuationLaurentAlgebra) (transitionKernel : Fin (B + 1) → S → S → ValuationLaurentAlgebra) (v : S → ValuationLaurentAlgebra) :
    ∑ s, u s * applyTransferChain transitionKernel v s = ∑ s', (∑ s, u s * transitionKernel 0 s s') * applyTransferChain (fun c => transitionKernel c.succ) v s' := by
  simp only [apply_transfer_chain_succ, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma sum_fin_succ_split_head {n : ℕ} (G : (Fin (n + 1) → S) → ValuationLaurentAlgebra) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

/-- Contracting over all state paths equals pairing the initial weights with the transferred terminal vector. -/
lemma path_product_sum_eq_transfer {B : ℕ} (u : S → ValuationLaurentAlgebra) (transitionKernel : Fin B → S → S → ValuationLaurentAlgebra) (v : S → ValuationLaurentAlgebra) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, transitionKernel c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * applyTransferChain transitionKernel v s := by
  induction B generalizing u with
  | zero => rw [sum_fin_succ_split_head]; simp [applyTransferChain]
  | succ B ih =>
    rw [pair_transfer_chain_succ, ← ih, sum_fin_succ_split_head, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
      ← Fin.succ_castSucc]
    ring

lemma valuation_support_transfer_chain {B : ℕ} {transitionKernel : Fin B → S → S → ValuationLaurentAlgebra} {v : S → ValuationLaurentAlgebra} (h : ∀ c s s', HasValuationSupportIn lo hi (transitionKernel c s s'))
    (statusFlagWeight : ∀ s, HasValuationSupportIn lo hi (v s)) (s : S) : HasValuationSupportIn lo hi (applyTransferChain transitionKernel v s) := by
  induction B generalizing s with
  | zero => exact statusFlagWeight s
  | succ B ih => exact HasValuationSupportIn.joinVal fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

/-- A transfer chain has a norm bound exponential in its length, the state cardinality exponent, and the local norm exponent. -/
lemma transfer_chain_valuation_norm_le {B g m : ℕ} {transitionKernel : Fin B → S → S → ValuationLaurentAlgebra} {v : S → ValuationLaurentAlgebra} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', radialNorm D (transitionKernel c s s') ≤ 2 ^ m) (statusFlagWeight : ∀ s, radialNorm D (v s) ≤ 2 ^ m) (s : S) :
    radialNorm D (applyTransferChain transitionKernel v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [applyTransferChain] using statusFlagWeight s
  | succ B ih =>
    calc radialNorm D (applyTransferChain transitionKernel v s)
        ≤ ∑ s', radialNorm D (transitionKernel 0 s s' * applyTransferChain (fun c => transitionKernel c.succ) v s') := valuation_radial_norm_sum_le _ _
      _ ≤ 2 ^ (g + (m + (B * (g + m) + m))) :=
        sum_norm_le_pow_of_card_le hS fun s' => valuation_norm_mul_le_two_pow_add (h 0 s s') (ih (fun c => h c.succ) s')
      _ = 2 ^ ((B + 1) * (g + m) + m) := by congr 1; ring

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section
open W (F)

lemma split_indicator_eq_one_iff (p : Prop) : (unitStep p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [unitStep, hp]

lemma exists_unique_split_state_of_exclusive (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : ValuationSplitState, ∀ c, a c = unitStep (s = some c) := by
  simp only [prop_indicator_apply, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

/-- Exclusive pairs of bits encode unique split state assignments and turn the state count bound into a bit count bound. -/
lemma sum_split_state_indicators_eq_count (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → ValuationSplitState, (unitStep (HasBoundedSplitStateCounts σ st) * unitStep (∀ v c, a v c = unitStep (st v = some c)) : ValuationLaurentAlgebra) =
      unitStep (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exists_unique_split_state_of_exclusive (a v) (h v)
  have key : ∀ st : V → ValuationSplitState, (∀ v c, a v c = unitStep (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [prop_indicator_congr_iff (key _), mul_comm (unitStep (HasBoundedSplitStateCounts σ _) : ValuationLaurentAlgebra), sum_indicator_eq_right_apply]
  refine prop_indicator_congr_iff (forall_congr' fun c => ?_)
  simp_rw [hs, split_indicator_eq_one_iff]

/-- Under mutual exclusion of the active bits, the truncated split sum equals a sum over bit assignments with the corresponding count bounds. -/
lemma truncated_split_sum_eq_bit_sum [Fintype B] (σ : ℕ) (g : V → ValuationSplitState → ValuationLaurentAlgebra) (g' : V → (Bool ⊕ B → F) → ValuationLaurentAlgebra)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, unitStep (∀ c, b (.inl c) = unitStep (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, unitStep (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ v, g v (st v)
      = ∑ st : V → ValuationSplitState, ∑ β : V → Bool ⊕ B → F,
          unitStep (HasBoundedSplitStateCounts σ st) * unitStep (∀ v c, β v (.inl c) = unitStep (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_prop_indicator, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → ValuationSplitState,
          unitStep (HasBoundedSplitStateCounts σ st) * unitStep (∀ v c, β v (.inl c) = unitStep (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (sum_split_state_indicators_eq_count σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma sum_split_register_assignments {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → ValuationLaurentAlgebra) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (IsBiorthogonalPair : Frame) (h i : ℕ) : ℝ := 2 * (2 * (IsBiorthogonalPair.D * h) + 1) ^ i

section
variable {Z T extendedSamples rightSampleType : Type} [Fintype Z] [Fintype T]
/-- Records valuation support, a total norm bound, and separation rank bounds for the two groupings of a contraction kernel. -/
structure HasContractionKernelBounds (D i c : ℕ) (n : ℝ) (L : extendedSamples → rightSampleType → Z → T → T → ValuationLaurentAlgebra) : Prop where
  support_in : ∀ xl rightSample z hTailDecay tr, HasValuationSupportIn 0 i (L xl rightSample z hTailDecay tr)
  norm : ∀ xl rightSample, ∑ z, ∑ hTailDecay, ∑ tr, radialNorm D (L xl rightSample z hTailDecay tr) ≤ 2 ^ c
  left : HasSeparationRankBound n fun (p : extendedSamples × T) (q : rightSampleType × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : HasSeparationRankBound n fun (p : extendedSamples × Z × T) (q : rightSampleType × T) => L p.1 q.1 p.2.1 p.2.2 q.2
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

lemma comparison_of_pointwise_eq (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : IsReductionCompatible s h k r A B :=
  low_rank_comparison_of_close hr fun x y => H x y ▸ .reductionChain_refl (by positivity) _

lemma congr {A' B' : extendedSamples → rightSampleType → ℚ} (H : IsReductionCompatible s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    IsReductionCompatible s h k r A' B' :=
  funext₂ e ▸ funext₂ e' ▸ H

lemma trans (H : IsReductionCompatible s h k r A B) (H' : IsReductionCompatible s h k' r' B C) : IsReductionCompatible s h (k + k') (r + r') A C := by
  rcases H, H' with ⟨⟨D, d, u, a⟩, E, e, v, b⟩
  refine ⟨D + E, ?_, fun x y => ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.2 (rational_matrix_rank_add_le ..)).trans (by push_cast; gcongr)
  · simpa [add_mul] using (abs_add_le ..).trans (add_le_add (u x y) (v x y))
  · simpa [mul_add, add_div, add_right_comm, add_assoc] using
      (a x y).trans ((b x y).add_common_term (D x y))

end IsReductionCompatible

lemma Frame.frame_rank_factor_mono_level (IsBiorthogonalPair : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : IsBiorthogonalPair.ρ h i ≤ IsBiorthogonalPair.ρ h j := by
  unfold Frame.ρ
  gcongr
  simp
  positivity

section
variable {Z T extendedSamples rightSampleType : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : extendedSamples → rightSampleType → Z → T
    → T → ValuationLaurentAlgebra}
  {Φ : Z → T → T → ValuationLaurentAlgebra}
lemma HasContractionKernelBounds.mono (H : HasContractionKernelBounds D i c n L) (e : i ≤ i') (e' : c ≤ c') : HasContractionKernelBounds D i' c' n L :=
  ⟨fun _ _ _ _ _ => (H.support_in _ _ _ _ _).mono le_rfl e,
   fun _ _ => (H.norm ..).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩

lemma HasContractionKernelBounds.entropyProfile_nonneg (H : HasContractionKernelBounds D i c n L) : 0 ≤ n :=
  H.left.entropyProfile_nonneg

lemma HasContractionKernelBounds.valuation_support_contraction (H : HasContractionKernelBounds D i c n L) (e : i ≤ i') (he : ∀ z a b, HasValuationSupportIn 0 i' (Φ z a b)) (xl rightSample) :
    HasValuationSupportIn 0 i' (contractValuationKernel L Φ xl rightSample) := by
  iterate 3 refine .joinVal fun _ _ => ?_
  exact ((H.support_in _ _ _ _ _).mono le_rfl e).mul (he _ _ _)

lemma HasContractionKernelBounds.contract_valuation_norm_le (H : HasContractionKernelBounds D i c n L) (hn : ∀ z a b, radialNorm D (Φ z a b) ≤ 2 ^ m) (xl rightSample) :
    radialNorm D (contractValuationKernel L Φ xl rightSample) ≤ 2 ^ (c + m) := by
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (H.norm xl rightSample) (by positivity))
  simp only [sum_mul, contractValuationKernel]
  iterate 3 refine (valuation_radial_norm_sum_le ..).trans (sum_le_sum fun _ _ => ?_)
  exact valuation_radial_norm_mul_le.trans (mul_le_mul_of_nonneg_left (hn ..) (radial_norm_nonneg ..))

end

section
variable {Z Z' T T' A extendedSamples rightSampleType : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A]

/-- Multiplies by a local transition and sums over all assignments realizing the requested output label. -/
private def pushforwardContractionKernel (L : extendedSamples → rightSampleType → Z' → T' × T → T' × T → ValuationLaurentAlgebra) (M : Z' → T' → T' → A → ValuationLaurentAlgebra)
    (r : Z' → T' → T' → A → Z) (xl : extendedSamples) (rightSample : rightSampleType) (z : Z) (a b : T) : ValuationLaurentAlgebra :=
  pushforwardValuationWeights (fun q : (Z' × T' × T') × A => L xl rightSample q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1
      q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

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
  exact .comparison_of_pointwise_eq (by simp) fun _ _ => rfl

lemma mono (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (e : c' ≤ c) : HasValuationStepComparison IsBiorthogonalPair h i k c' Φ Φ' :=
  fun _ _ _ _ _ _ l => H _ _ _ _ (l.mono le_rfl e)

lemma congr {Ψ auxiliaryApproximation} (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, auxiliaryApproximation z a b
    = Φ' z a b) :
    HasValuationStepComparison IsBiorthogonalPair h i k c Ψ auxiliaryApproximation :=
  funext₃ e ▸ funext₃ e' ▸ H

lemma trans (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (H' : HasValuationStepComparison IsBiorthogonalPair h (i + k) k' c Φ' finalComparisonKernel) : HasValuationStepComparison IsBiorthogonalPair h i (k + k') c Φ finalComparisonKernel
    := by
  intro _ _ _ _ n L l
  rw [← add_assoc]
  refine ((H _ _ _ _ l).trans (H' _ _ _ _ (l.mono le_self_add le_rfl))).mono ?_
  have := l.entropyProfile_nonneg
  simp [add_mul, add_div]
  gcongr
  exact IsBiorthogonalPair.frame_rank_factor_mono_level _ le_self_add

lemma pad_with_identity {h'} (hF : IsBiorthogonalPair.Flat i (i + k) h') (he : ∀ z a b, HasValuationSupportIn 0 i (Φ z a b)) : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ := by
  intro _ _ _ _ _ _ l
  have := l.entropyProfile_nonneg
  exact .comparison_of_pointwise_eq (by unfold Frame.ρ; positivity) fun x y =>
    (prefix_eval_eq_across_flat_frame hF (l.valuation_support_contraction le_rfl he x y)).symm

/-- Coordinate evaluation equivalence with bounded support and norm gives a one step comparison on a flat frame. -/
lemma step_comparison_of_coordinate_eval_eq {m h'} (hF : IsBiorthogonalPair.Flat i (i + 1) h') (hE : ∀ z a b, IsEvaluationEquivalentAtCoordinate i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, HasValuationSupportIn 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, radialNorm IsBiorthogonalPair.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + IsBiorthogonalPair.s ≤ h') :
    HasValuationStepComparison IsBiorthogonalPair h i 1 c Φ Φ' := by
  intro _ _ _ _ _ _ l
  have := l.entropyProfile_nonneg
  refine .low_rank_comparison_of_close (by unfold Frame.ρ; positivity) fun x y => ?_
  refine .mono (ε := 1 / 2 ^ IsBiorthogonalPair.s) ?_ (by gcongr; norm_num)
  convert trunc (l.valuation_support_contraction le_self_add he x y) (l.contract_valuation_norm_le hn x y)
    (hc.trans (hF.2.2 i le_rfl (by omega)).ge) using 1
  simp only [contractValuationKernel, pairCompatibility, eval_restricted_valuation_sum]
  iterate 3 refine sum_congr rfl fun _ _ => ?_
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
  refine .low_rank_comparison_of_close (by unfold Frame.ρ; positivity) fun x y => ?_
  obtain ⟨a, b, d⟩ := hF.middle_regime_residual le_rfl (by omega)
  simp only [contractValuationKernel, ← Fintype.sum_prod_type']
  simp [mul_sum _ _ (E ..), ← Fintype.sum_prod_type', ← mul_assoc]
  refine prefix_eval_close_of_split_truncation _ _ _ a b d
    (fun _ => (l.support_in _ _ _ _ _).mul (hL _ _ _ _)) ?_ (fun _ _ => hg ..) hU hc hp
  rw [Fintype.sum_prod_type]
  dsimp only
  refine sum_sum_norm_mul_le_of_bounds ?_ (fun _ => hn ..)
  simpa [Fintype.sum_prod_type] using l.norm x y

lemma drop {m : ℕ} {leftRankCorrection rightRankCorrection : Z → T → T → ValuationLaurentAlgebra} (hF : IsBiorthogonalPair.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + leftRankCorrection z a b + rightRankCorrection z a b)
    (he : ∀ z a b, HasValuationSupportIn 0 i (Φ' z a b) ∧ HasValuationSupportIn 0 i (leftRankCorrection z a b) ∧ HasValuationSupportIn 0 i (rightRankCorrection z a b))
    (hn : ∀ z a b, radialNorm IsBiorthogonalPair.D (leftRankCorrection z a b) ≤ 2 ^ m ∧ radialNorm IsBiorthogonalPair.D (rightRankCorrection z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : HasSeparationRankBound (card T / 2 ^ IsBiorthogonalPair.Δ) fun a (q : Z × T) => leftRankCorrection q.1 a q.2)
    (hr : HasSeparationRankBound (card T / 2 ^ IsBiorthogonalPair.Δ) fun (q : Z × T) b => rightRankCorrection q.1 q.2 b) : HasValuationStepComparison IsBiorthogonalPair h i 1 c Φ Φ' := by
  intro _ _ _ _ n L l
  have B {K r} (w : HasSeparationRankBound r (contractValuationKernel L K))
      (s : ∀ z a b, HasValuationSupportIn 0 i (K z a b))
      (v : ∀ z a b, radialNorm IsBiorthogonalPair.D (K z a b) ≤ 2 ^ m) :=
    let S := l.valuation_support_contraction le_rfl s
    let N x y := (l.contract_valuation_norm_le v x y).trans (pow_le_pow_right₀ one_le_two hc)
    And.intro (rank_le_of_bounded_valuation_support (HasBoundedPositivePrefixSums IsBiorthogonalPair.H i) _ w S
      fun x y _ => presentation_rank_le_of_norm_bound IsBiorthogonalPair.valuation_scale_pos (N x y))
      fun x y => (abs_prefix_eval_le_valuation_norm (H := IsBiorthogonalPair.H) hF.1 (S x y)).trans (N x y)
  obtain ⟨a, u⟩ := B
    ((l.left.mul (hl.comp Prod.snd Prod.snd)).joinVal.congr fun x y => by
      simp [contractValuationKernel, Fintype.sum_prod_type]; exact sum_comm)
    (fun z a b => (he z a b).2.1) (fun _ _ _ => (hn ..).1)
  obtain ⟨b, v⟩ := B
    ((l.right.mul (hr.comp Prod.snd Prod.snd)).joinVal.congr fun x y => by
      simp [contractValuationKernel, Fintype.sum_prod_type])
    (fun z a b => (he z a b).2.2) (fun _ _ _ => (hn ..).2)
  let A K := Matrix.of fun x y => pairCompatibility IsBiorthogonalPair.H i (contractValuationKernel L K x y)
  refine ⟨A leftRankCorrection + A rightRankCorrection, ?_, fun x y => ?_, fun x y => ?_⟩
  · have := l.entropyProfile_nonneg
    refine (Nat.cast_le.2 (rational_matrix_rank_add_le ..)).trans ?_
    push_cast at a b ⊢
    refine (add_le_add a b).trans ?_
    rw [← two_mul, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (IsBiorthogonalPair.frame_rank_factor_mono_level h (Nat.le_succ i))
      (by positivity)).trans_eq ?_
    ring
  · refine (abs_add_le ..).trans ?_
    simp [pow_succ, mul_two]
    exact_mod_cast add_le_add (u x y) (v x y)
  · simp [↓prefix_eval_eq_across_flat_frame hF
        (l.valuation_support_contraction le_rfl (fun _ _ _ => (he ..).1) x y),
      A, contractValuationKernel, e, mul_add, sum_add_distrib, pairCompatibility,
      eval_restricted_valuation_add, add_assoc]
    exact .reductionChain_refl (by positivity) _

lemma densitySubgraph {A : Type} [Fintype A] {m : ℕ} (H : HasValuationStepComparison IsBiorthogonalPair h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    ValuationLaurentAlgebra)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, HasValuationSupportIn 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, radialNorm IsBiorthogonalPair.D (M z a b y) ≤ 2 ^ m) :
    HasValuationStepComparison IsBiorthogonalPair h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L l
  let f {V} : (V × Z × T) × Z' × T' × A → _ :=
    fun ⟨⟨y, _, b⟩, w, u, _⟩ => (y, w, u, b)
  refine ((H _ _ (card T' * n) (pushforwardContractionKernel L M r)
    ⟨fun _ _ _ _ _ => valuation_support_pushforward (fun q => (l.support_in _ _ _ _ _).mul (he _ _ _ _)) _ _,
     fun x y => ?_, ?_, ?_⟩).mono ?rank).congr ?original ?replacement
  · rw [sum_three_indices_rotate]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_norm_pushforward_le ..).trans ?_
    have G := sum_reindex_nested_state_pairs (fun ⟨⟨z, a, b⟩, u⟩ =>
      radialNorm IsBiorthogonalPair.D (L x y z a b * M z a.1 b.1 u))
    rw [← G, Fintype.sum_prod_type]
    dsimp only
    refine sum_sum_norm_mul_le_of_bounds ?_ fun _ => hn ..
    simpa [Fintype.sum_prod_type] using l.norm x y
  refine .congr (.shiftedFiltrationWindow fun t =>
      .separation_bound_sum_right (.mul_right_preserves_separation_bound
        (l.left.comp (.map id (t, ·)) f)
        fun ⟨⟨y, z, b⟩, w, u, v⟩ => unitStep (z = r w t u v) * M w t u v)) ?_
  swap
  refine .congr (.swap (.shiftedFiltrationWindow fun t =>
      .separation_bound_sum_right (.mul_right_preserves_separation_bound
        (l.right.swap.comp (.map id (t, ·)) f)
        fun ⟨⟨x, z, a⟩, w, u, v⟩ => unitStep (z = r w u t v) * M w u t v))) ?_
  case rank => simp [Fintype.card_prod, mul_assoc, mul_comm, mul_left_comm]
  case original | replacement =>
    intro x y
    congr 1
    conv_lhs =>
      simp only [contractValuationKernel, ← Fintype.sum_prod_type']
      simp [mul_sum, ← Fintype.sum_prod_type', ← mul_assoc]
      rw [sum_reindex_nested_state_pairs]
    conv_rhs => rw [contractValuationKernel, sum_three_indices_rotate]
    simp [pushforwardContractionKernel, sum_pushforward_mul_eq]
  all_goals
    intro x y
    simp only [f, pushforwardContractionKernel, pushforwardValuationWeights, Fintype.sum_prod_type,
      mul_left_comm _ (L ..)]
  · exact (sum_three_indices_rotate _).symm
  exact sum_comm

lemma step_comparison_reindex_equiv (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (e : T' ≃ T) :
    HasValuationStepComparison IsBiorthogonalPair h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro X Y _ _ n L l
  rw [Fintype.card_congr e]
  refine (H X Y n (fun x y z a b => L x y z (e.symm a) (e.symm b))
    ⟨fun _ _ _ _ _ => l.support_in _ _ _ _ _, fun x y => ?_,
      l.left.comp (.map id e.symm) (.map id (.map id e.symm)),
      l.right.comp (.map id (.map id e.symm)) (.map id e.symm)⟩).congr
    ?_ ?_
  · simpa [← e.symm.sum_comp] using l.norm x y
  all_goals simp [contractValuationKernel, ← e.sum_comp]

end HasValuationStepComparison

def projectiveLineSubspace {Γ BucketPayloadArray O T extendedSamples rightSampleType : Type} [Fintype Γ] [Fintype BucketPayloadArray] {B : ℕ} (e : Fin B → (BucketPayloadArray ≃ O × T))
    (Ll : Γ → extendedSamples → BucketPayloadArray → ValuationLaurentAlgebra) (Lr : Γ → rightSampleType → BucketPayloadArray → ValuationLaurentAlgebra) (FourCycleExtendedLabel : Fin B → Γ × O × O → T → T → ValuationLaurentAlgebra) (xl : extendedSamples)
        (rightSample : rightSampleType) : ValuationLaurentAlgebra :=
  ∑ γ, ∑ sg : Fin (B + 1) → BucketPayloadArray, Ll γ xl (sg 0) * Lr γ rightSample (sg (.last B)) *
    ∏ c, FourCycleExtendedLabel c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

section
variable {Γ BucketPayloadArray O T extendedSamples rightSampleType : Type} [Fintype Γ] [Fintype BucketPayloadArray] [Fintype O] [Fintype T]
private def shiftedMeet (e : BucketPayloadArray ≃ O × T) (C : Γ × O × O → T → T → ValuationLaurentAlgebra) (γ : Γ) (s s' : BucketPayloadArray) : ValuationLaurentAlgebra :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
/-- Multiplies the left and right endpoint weights at the states encoded by the outer labels and fiber indices. -/
private def endpointWeightKernel (e : BucketPayloadArray ≃ O × T) (Ll : Γ → extendedSamples → BucketPayloadArray → ValuationLaurentAlgebra) (R : Γ → rightSampleType → BucketPayloadArray → ValuationLaurentAlgebra) (xl : extendedSamples) (rightSample :
    rightSampleType)
    (z : Γ × O × O) (a b : T) : ValuationLaurentAlgebra := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 rightSample (e.symm (z.2.2, b))

end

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
    sum_congr (s₁ := univ) rfl fun γ _ => path_product_sum_eq_transfer (Ll γ x) (fun j => shiftedMeet (e j) (K j) γ) (Lr γ y)
  unfold shiftedMeet at f
  simp [projectiveLineSubspace, f]
  generalize hl : m = l at n1
  replace hc : l + 2 * g + B * (g + m) ≤ c := by nlinarith
  clear f hl
  induction B generalizing i l Ll with
  | zero => exact .comparison_of_pointwise_eq (by simp) fun _ _ => by simp [applyTransferChain]
  | succ B ih =>
    rw [add_one_mul] at hc
    let R γ x := applyTransferChain (fun j => shiftedMeet (e j.succ) (FourCycleExtendedLabel j.succ) γ) (Lr γ x)
    let d := (e 0).symm
    have H0 := H 0
    have s := hSecondDerivedBound 0
    simp at H0 s
    have A := H0 _ _ (card (Γ × O)) (endpointWeightKernel (e 0) Ll R)
      ⟨fun _ _ _ _ _ => (e1 _ _ _).mul
        (valuation_support_transfer_chain (fun j _ _ => hFirstDerivedBound _ _ _ _) (e2 _ _) _),
       fun x y => by
        simp [← Fintype.sum_prod_type']
        refine (sum_norm_le_pow_of_card_le (g := g + g + g) ?_ fun q =>
          valuation_norm_mul_le_two_pow_add (n1 ..) (transfer_chain_valuation_norm_le hS
            (fun j _ _ => standardTripleLabels ..) (hIntermediateEstimate _ _) _)).trans (pow_le_pow_right₀ one_le_two (by omega))
        simp [Fintype.card_congr (e 0), Fintype.card_prod] at hS ⊢
        convert Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS) using 1 <;> ring,
       .congr (.index (fun ⟨γ, o⟩ ⟨x, t⟩ => Ll γ x (d (o, t))) (fun ⟨y, ⟨γ, _, o⟩, t⟩ => R γ y (d (o, t)))
         fun ⟨_, ⟨γ, o, _⟩, _⟩ => (γ, o)) fun _ _ => rfl,
       .congr (.swap (.index (fun ⟨γ, o⟩ ⟨x, t⟩ => R γ x (d (o, t)))
         (fun ⟨x, ⟨γ, o, _⟩, t⟩ => Ll γ x (d (o, t))) fun ⟨_, ⟨γ, _, o⟩, _⟩ => (γ, o))) fun _ _ => mul_comm ..⟩
    have step j : i + (j + 1) * k = i + k + j * k := by ring
    have J := @ih (i + k) (Fin.tail e)
      (fun γ x t => ∑ u, Ll γ x u * shiftedMeet (e 0) (replacementTransitionKernel 0) γ u t)
      (Fin.tail FourCycleExtendedLabel) (Fin.tail replacementTransitionKernel)
      (fun j => by simpa [step] using! H j.succ)
      (fun γ x t => .joinVal fun u _ => ((e1 γ x u).mono le_rfl le_self_add).mul (s _ _ _ _ _))
      (fun γ x t => (e2 γ x t).mono le_rfl le_self_add)
      (fun _ _ _ _ => (hFirstDerivedBound _ _ _ _).mono le_rfl le_self_add)
      (fun j => by simpa only [Fin.val_succ, step] using! hSecondDerivedBound j.succ)
      (Fin.tail standardTripleLabels) (Fin.tail hReplacementTransitionNorm) _
      (fun γ x t => (valuation_radial_norm_sum_le ..).trans (sum_norm_le_pow_of_card_le hS
        fun u => valuation_norm_mul_le_two_pow_add (n1 γ x u) (hReplacementTransitionNorm 0 _ _ _)))
      (by omega)
    rw [step, add_one_mul, add_comm (B * k)]
    simp only [pair_transfer_chain_succ]
    refine ((A.congr ?_ ?_).trans J).mono ?rank
    case rank =>
      rw [Fintype.card_congr (e 0), add_comm]
      simp [Fintype.card_prod, add_mul, add_div, mul_assoc]
      gcongr
      exact IsBiorthogonalPair.frame_rank_factor_mono_level _ le_self_add
    all_goals
      intro x y
      congr 1
      simp [R, contractValuationKernel, endpointWeightKernel, shiftedMeet, d, ← d.sum_comp,
        Fintype.sum_prod_type, sum_mul, mul_right_comm _ (applyTransferChain ..)]
      refine sum_congr rfl fun _ _ => ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_three_indices_rotate _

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

lemma reductionChain_refl (f : X → ValuationLaurentAlgebra) : HasTruncatedValuationExpansion p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  simp [comparisonMap]
  exact .reductionChain_refl le_rfl _

lemma pad_with_identity (H : HasTruncatedValuationExpansion p k f indexedStep V) (hF : p.IsBiorthogonalPair.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, HasValuationSupportIn 0 (p.i₀ +
    k) (V κ x)) :
    HasTruncatedValuationExpansion p (k + 1) f indexedStep V := by
  refine ⟨fun r j hr => (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn => ?_⟩
  rw [← add_assoc, prefix_eval_eq_across_flat_frame (hF.subtractProfiles le_self_add le_self_add le_rfl) ?_]
  · exact (H.2 Q hQ L hL hn).mono (by gcongr; omega)
  exact .joinVal fun x _ => ((hL x).mono le_rfl le_self_add).mul
    (.joinVal fun κ _ => (IsSignValue.unitStep _).support_in.mul (.finiteProduct fun q _ => he _ _))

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
  refine ⟨?_, fun Q _ hQ L hL hN => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e <;> simp at e
    · exact (H.1 r j e).imp_right Nat.lt_succ_of_lt
    subst j; simp
  obtain ⟨a, b, d⟩ := hF.middle_regime_residual le_self_add (Nat.lt_succ_self _)
  refine ((H.2 Q hQ L hL hN).trans (ε' := 2 / 2 ^ p.IsBiorthogonalPair.s) ?_).mono (le_of_eq (by push_cast; ring))
  have S (x κ α : _ → _) :=
    truncated_split_sum_eq_bit_sum p.σ _ _
      (fun v : Q × U => hg' (κ v.1) (x v.1) (α v.1) v.2) fun v => hz _ _ _ _
  convert prefix_eval_close_of_split_truncation
    (Y := (Q → _) × (Q → _) × (Q → _))
    (fun ⟨x, κ, α⟩ => L x * (unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ p.σ) *
        ∏ q, M (κ q) (x q) (α q))) _ _ a b d
    (fun y => ((hL y.1).mono le_rfl le_self_add).mul
      ((IsSignValue.unitStep _).support_in.mul (.finiteProduct fun q _ => hM _ _ _)))
    (by
      rw [Fintype.sum_prod_type]
      refine sum_sum_norm_mul_le_of_bounds hN fun x => ?_
      refine (sum_le_sum fun z _ => ?_).trans (sum_prod_norm_le_pow_card_bound
        hQ fun q => hn (x q))
      exact valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_left (radial_norm_nonneg ..)
        (valuation_norm_prop_indicator_le_one _)).trans (valuation_radial_norm_prod_le ..)))
    (fun y (v : Q × U) => hg (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (by rw [Fintype.card_prod]; gcongr) hc ht using 2
  all_goals simp only [hV, ↓S, Fintype.prod_sum, prod_mul_distrib, mul_sum, Fintype.sum_prod_type, Fintype.prod_prod_type]
  · simp only [mul_assoc]
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun κ _ => sum_comm, ← sum_split_register_assignments]
    refine sum_congr rfl fun ω _ => ?_
    refine sum_congr rfl fun α _ => ?_
    rw [mul_assoc (L x), mul_mul_mul_comm, prop_indicator_mul]
    congr 3
    have z r b : indexedStep r ≠ some (p.i₀ + k, b) := fun h => (H.1 r _ h).2.false
    simp [comparisonMap, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib,
      ite_and, -sum_boole]
    constructor
    · intro h
      exact ⟨fun a => (h a).imp (le_self_add.trans ·) (le_self_add.trans ·), by simpa [z] using h (p.i₀ + k)⟩
    rintro ⟨h, t⟩ a
    by_cases ha : p.i₀ + k = a
    · subst a; simpa [z] using! t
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
  refine .low_rank_comparison_of_close (by unfold Frame.ρ; positivity) fun x y => ?_
  simpa only [↓sum_pushforward_mul_eq, Fintype.sum_prod_type, contractValuationKernel, mul_sum, mul_assoc] using
    H.2 Q hQ (pushforwardValuationWeights (Y := (_ × _ × _) × _)
    (fun ⟨⟨z, a, b⟩, w⟩ => E x y z a b * M z a b w)
    fun ⟨⟨z, a, b⟩, w⟩ => r z a b w)
    (valuation_support_pushforward (fun q => (l.support_in _ _ _ _ _).mul (he _ _ _ _)) _) (by
      refine (sum_norm_pushforward_le ..).trans (le_trans ?_ (pow_le_pow_right₀ one_le_two hc))
      rw [Fintype.sum_prod_type]
      dsimp only
      refine sum_sum_norm_mul_le_of_bounds ?_ fun _ => hn ..
      simpa [Fintype.sum_prod_type] using l.norm x y)

end HasTruncatedValuationExpansion

end

end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical DyadicEvaluationBounds
open Fintype (card)
noncomputable section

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

private lemma int_abs_le_of_scaled_abs_le {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

/-- Produces a signed digit decomposition of an indicator approximation with the required main terms and a bounded low-digit remainder. -/
theorem exists_signed_digit_approximation {I : X → Prop} {_ : DecidablePred I} {IsDiscriminantCoprimePrime : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : HasDyadicValuationApproximation (fun x => if I x then 1 else 0) IsDiscriminantCoprimePrime J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : DigitBlock X J z, (∀ j, IsDiscriminantCoprimePrime (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose lowerDigitExpansion hLowerDigitsReconstruct using fun x => exists_uniform_digit_model (int_abs_le_of_scaled_abs_le (h2 x).2.1 hz)
  choose hContextDependsOn hUpperDigitRepresentation using fun x => exists_uniform_digit_model (h2 x).2.2
  have extendedLocalWeight : ∀ x, ∑ k : Fin (z + 1), ((lowerDigitExpansion x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [hLowerDigitsReconstruct x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((hContextDependsOn x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [hUpperDigitRepresentation x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (hContextDependsOn x k) (lowerDigitExpansion x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, extendedLocalWeight, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [unitStep, hx]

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
private lemma eval_low_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [DigitBlock.term, DigitBlock.clippedFractionalDigit, evaluation_images_monotone]
private lemma eval_high_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [DigitBlock.term, DigitBlock.clippedFractionalDigit, evaluation_images_monotone, ← zpow_natCast]
private lemma eval_negated_low_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [DigitBlock.term, DigitBlock.clippedFractionalDigit, evaluation_images_monotone]

private lemma sum_indicator_terms_eq (f : IndicatorTermIndex J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_low_tail_terms_eq (x : X) (v : Bool) :
    ∑ s, unitStep (v = decide (IsIndicatorDigitClass 0 s)) * (unitStep (IsLowDigitTailTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.lowerDigitContribution lo x) (unitStep (I x) - B.lowerDigitContribution lo x) := by
  rw [sum_indicator_terms_eq]
  simp only [eval_main_approximation_term, eval_original_indicator_term, eval_low_digit_term, eval_high_digit_term, eval_negated_low_digit_term]
  cases v <;> simp [IsIndicatorDigitClass, IsLowDigitTailTerm, DigitBlock.lowerDigitContribution, unitStep]
  ring

private lemma sum_main_expansion_terms_eq (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, unitStep (v = decide (IsIndicatorDigitClass 0 s)) * (unitStep (IsMainExpansionTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.lowerDigitContribution lo x) (unitStep (I x) - B.lowerDigitContribution lo x) := by
  rw [sum_indicator_terms_eq]
  simp only [eval_main_approximation_term, eval_original_indicator_term, eval_low_digit_term, eval_high_digit_term, eval_negated_low_digit_term]
  cases v
  · have e := (h.2 x).1
    simp only [unitStep] at e
    simp at e
    simp [IsIndicatorDigitClass, IsMainExpansionTerm, DigitBlock.lowerDigitContribution, unitStep]
    linarith
  · simp [IsIndicatorDigitClass, IsMainExpansionTerm, DigitBlock.lowerDigitContribution, unitStep]

private lemma high_digit_term_valuation (x : X) {s : IndicatorTermIndex J z} (hs : IsIndicatorDigitClass 1 s) : IsDyadicMultiple hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [eval_high_digit_term]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma indicator_term_lower_valuation (h : B.Spec lo hi acc I) (x : X) (s : IndicatorTermIndex J z) :
    IsDyadicMultiple (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), IsDyadicMultiple (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [eval_main_approximation_term]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [eval_original_indicator_term]; exact dyadic_multiple_of_exponent_le (dyadic_multiple_indicator_at_zero _) (by simp)
  · fin_cases c
    · show IsDyadicMultiple _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (eval_low_digit_term x k).symm ▸ hE k
    · show IsDyadicMultiple _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact dyadic_multiple_of_exponent_le (high_digit_term_valuation x ⟨k, rfl⟩) (by omega)
    · show IsDyadicMultiple _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [eval_negated_low_digit_term]
      have := dyadic_multiple_sub dyadic_multiple_zero (hE k)
      rwa [zero_sub] at this

private lemma indicator_term_supported_at_level (x : X) (s : IndicatorTermIndex J z) : HasValuationSupportIn i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (HasValuationSupportIn.valuation_support_int_cast _).mul (valuation_support_signed_single _ le_rfl (Nat.lt_succ_self i))
  · exact (IsSignValue.unitStep _).support_in
  · exact valuation_support_signed_single _ le_rfl (Nat.lt_succ_self i)

variable [Fintype BatchIndex] {κ : ℕ}

private lemma eval_batch_sum_eq (x : BatchIndex → X) (s : ValuationSplitState) : ev (B.mapGeneratedSubspace lo hi i κ I x s) =
    ∑ st : BatchIndex → IndicatorTermIndex J z, unitStep (IsAdmissibleRowAddition κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [DigitBlock.mapGeneratedSubspace, ev, eval_restricted_valuation_sum]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [eval_valuation_mul, eval_valuation_prop_indicator, eval_valuation_finset_prod]

private lemma count_term_class_eq_filter_card (st : BatchIndex → IndicatorTermIndex J z) (c : Fin 3) : countTermClass st c = #{b | IsIndicatorDigitClass c (st b)} := by
  unfold countTermClass IsIndicatorDigitClass; convert rfl

/-- Regroups the product expansion by the Boolean mask indicating which factors choose a low-digit term. -/
private lemma sum_by_low_digit_support (w : ℕ → Prop) (L : IndicatorTermIndex J z → Prop) (g : BatchIndex → IndicatorTermIndex J z → ℚ) :
    ∑ st : BatchIndex → IndicatorTermIndex J z, unitStep ((∀ b, L (st b)) ∧ w (countTermClass st 0)) * ∏ b, g b (st b) =
      ∑ S : BatchIndex → Bool, unitStep (w #{b | S b = true}) *
        ∏ b, ∑ s, unitStep (S b = decide (IsIndicatorDigitClass 0 s)) * (unitStep (L s) * g b s) := by
  simp_rw [← sum_prod_dependent_assignments, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, prod_prop_indicator]
  have e : ∀ S : BatchIndex → Bool, (∀ b, S b = decide (IsIndicatorDigitClass 0 (st b))) ↔ S = fun b => decide (IsIndicatorDigitClass 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [prop_indicator_congr_iff (e _), mul_left_comm _ (unitStep (_ = _)), sum_indicator_eq_right_apply, ← mul_assoc, prop_indicator_mul, count_term_class_eq_filter_card]
  simp [and_comm]

private lemma count_term_class_eq_zero_iff {st : BatchIndex → IndicatorTermIndex J z} {c : Fin 3} : countTermClass st c = 0 ↔ ∀ b, ¬ IsIndicatorDigitClass c (st b) := by
  rw [count_term_class_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma eval_low_tail_eq_large_support_sum (x : BatchIndex → X) : ev (B.mapGeneratedSubspace lo hi i κ I x (some false)) =
    ∑ S : BatchIndex → Bool, unitStep (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.lowerDigitContribution lo (x b)) (unitStep (I (x b)) - B.lowerDigitContribution lo (x b)) := by
  rw [eval_batch_sum_eq]
  have e : ∀ st : BatchIndex → IndicatorTermIndex J z, IsAdmissibleRowAddition κ (some false) st ↔ (∀ b, IsLowDigitTailTerm (st b)) ∧ κ < countTermClass st 0 := by
    intro st
    simp only [IsAdmissibleRowAddition, Option.elim_some, Bool.cond_false, IsLowDigitTailTerm, count_term_class_eq_zero_iff, forall_and, and_assoc]
  simp_rw [prop_indicator_congr_iff (e _)]
  rw [sum_by_low_digit_support (κ < ·) IsLowDigitTailTerm fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_low_tail_terms_eq]

private lemma eval_main_statuses_eq_small_support_sum (h : B.Spec lo hi acc I) (x : BatchIndex → X) :
    ev (B.mapGeneratedSubspace lo hi i κ I x none) + ev (B.mapGeneratedSubspace lo hi i κ I x (some true)) =
    ∑ S : BatchIndex → Bool, unitStep (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.lowerDigitContribution lo (x b)) (unitStep (I (x b)) - B.lowerDigitContribution lo (x b)) := by
  rw [eval_batch_sum_eq, eval_batch_sum_eq, ← Finset.sum_add_distrib]
  have e : ∀ st : BatchIndex → IndicatorTermIndex J z, (unitStep (IsAdmissibleRowAddition κ none st) : ℚ) + unitStep (IsAdmissibleRowAddition κ (some true) st) =
      unitStep ((∀ b, IsMainExpansionTerm (st b)) ∧ countTermClass st 0 ≤ κ) := by
    intro st
    by_cases hc : countTermClass st 1 ≤ κ
    · rw [prop_indicator_eq_zero_of_not (p := IsAdmissibleRowAddition κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact prop_indicator_congr_iff (by simp [IsAdmissibleRowAddition, IsMainExpansionTerm, hc, count_term_class_eq_zero_iff, forall_and, and_assoc])
    · rw [prop_indicator_eq_zero_of_not (p := IsAdmissibleRowAddition κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact prop_indicator_congr_iff (by simp [IsAdmissibleRowAddition, IsMainExpansionTerm, not_le.mp hc, count_term_class_eq_zero_iff, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [sum_by_low_digit_support (· ≤ κ) IsMainExpansionTerm fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_main_expansion_terms_eq h]

/-- The sum over the evaluated statuses equals the indicator that every input satisfies the predicate. -/
private lemma sum_evaluated_statuses_eq_indicator (h : B.Spec lo hi acc I) (x : BatchIndex → X) :
    ∑ s, ev (B.mapGeneratedSubspace lo hi i κ I x s) = unitStep (∀ b, I (x b)) := by
  rw [sum_valuation_split_states, ← add_assoc, eval_main_statuses_eq_small_support_sum h, eval_low_tail_eq_large_support_sum, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (unitStep (n ≤ κ) : ℚ) + unitStep (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [unitStep, hn, hn.not_gt]
    · simp [unitStep, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [sum_prod_dependent_assignments (fun b v => cond v (B.lowerDigitContribution lo (x b)) (unitStep (I (x b)) - B.lowerDigitContribution lo (x b)))]
  simp [prod_prop_indicator]

private lemma abs_eval_low_tail_le (h : B.Spec lo hi acc I) (x : BatchIndex → X) :
    |ev (B.mapGeneratedSubspace lo hi i κ I x (some false))| ≤ 2 ^ (2 * card BatchIndex) / 2 ^ (acc * κ) := by
  set g : BatchIndex → ValuationSplitState → ℚ := fun b t => t.elim (unitStep (I (x b)) - B.lowerDigitContribution lo (x b)) fun c => cond c 0 (B.lowerDigitContribution lo (x b))
  have hs : ∀ b, ∑ t, g b t = unitStep (I (x b)) := fun b => by simp [g]
  have e := sum_split_states_grouped_by_false (fun S : BatchIndex → Bool => (unitStep (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [eval_low_tail_eq_large_support_sum]
  refine (congrArg abs e).symm.le.trans (abs_sum_excess_false_states_le g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold unitStep; split_ifs <;> simp

/-- Gives a lower valuation bound for a batch sum when every contributing assignment has enough high-digit terms. -/
private lemma batch_term_valuation_of_high_digit_count (h : B.Spec lo hi acc I) (x : BatchIndex → X) (s : ValuationSplitState) {n : ℕ}
    (hn : ∀ st : BatchIndex → IndicatorTermIndex J z, IsAdmissibleRowAddition κ s st → n ≤ countTermClass st 1) :
    IsDyadicMultiple (hi * n - lo * card BatchIndex) (ev (B.mapGeneratedSubspace lo hi i κ I x s)) := by
  rw [eval_batch_sum_eq]
  refine dyadic_multiple_finset_sum fun st _ => ?_
  by_cases ha : IsAdmissibleRowAddition κ s st
  · rw [prop_indicator_eq_one_of ha, one_mul]
    have hk : ∀ b, IsDyadicMultiple ((if IsIndicatorDigitClass 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact dyadic_multiple_of_exponent_le (high_digit_term_valuation _ hb) (by omega)
      · rw [zero_sub]; exact indicator_term_lower_valuation h _ _
    refine dyadic_multiple_of_exponent_le (dyadic_multiple_finset_prod _ hk) ?_
    have hn' := hn st ha
    rw [count_term_class_eq_filter_card] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | IsIndicatorDigitClass 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [prop_indicator_eq_zero_of_not ha, zero_mul]; exact dyadic_multiple_zero
end values

/-- Sufficient digit accuracy, valuation range, and size bounds yield a valuation approximation to the batch conjunction. -/
theorem batch_indicator_has_valuation_approx [Fintype BatchIndex] {B : DigitBlock X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : ValuationSplitBounds} (h1 : p.e + 2 * card BatchIndex ≤ acc * κ) (h2 : lo * card BatchIndex ≤ p.b) (h3 : p.ζ + lo * card BatchIndex ≤ hi * κ)
    (x : BatchIndex → X) (h4 : ∀ s, radialNorm D (B.mapGeneratedSubspace lo hi i κ I x s) ≤ 2 ^ p.m) :
    IsValuationIndicatorSplit D i p (∀ b, I (x b)) (B.mapGeneratedSubspace lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card BatchIndex ≤ p.b := by exact_mod_cast h2
  have hPullbackComparison : (p.ζ : ℤ) + lo * card BatchIndex ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => HasValuationSupportIn.joinVal fun st _ => (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun b _ => indicator_term_supported_at_level _ _),
    by rw [sum_evaluated_statuses_eq_indicator h x]; rfl, (abs_eval_low_tail_le h x).trans ?_,
    dyadic_multiple_of_exponent_le (batch_term_valuation_of_high_digit_count h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    dyadic_multiple_of_exponent_le (batch_term_valuation_of_high_digit_count h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section

lemma valuation_norm_antitone_in_denom {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : ValuationLaurentAlgebra) : radialNorm D' w ≤ radialNorm D w := by
  unfold radialNorm
  refine Finset.sum_le_sum fun e _ => ?_
  have hD : (0 : ℝ) < D := by exact_mod_cast h0
  have hCastBound : (D : ℝ) ≤ D' := by exact_mod_cast h
  dsimp only
  gcongr
  · norm_num
lemma IsValuationIndicatorSplit.complement_le_of_element_le {D D' i : ℕ} {p : ValuationSplitBounds} {I : Prop} {g : ValuationSplitState → ValuationLaurentAlgebra} (H : IsValuationIndicatorSplit D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    IsValuationIndicatorSplit D' i p I g :=
  ⟨H.support_in, H.sum, H.small, H.pole, H.div, fun s => (valuation_norm_antitone_in_denom h0 h _).trans (H.norm s)⟩

end
end Shukta.ValuationConstructions
end
end
