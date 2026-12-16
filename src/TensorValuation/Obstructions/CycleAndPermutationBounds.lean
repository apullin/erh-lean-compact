module

public import Valuation.Dyadic.LaurentEncoding
public import TensorValuation.Graph.IntegralRestrictions
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import TensorValuation.Obstructions.ApproximationDuality
import TensorRestriction.Combinatorics.SortingNetworks
public import TensorValuation.Spectral.LogarithmicValuation

/-! Derives dyadic four-cycle decompositions and permutation tensor approximations from four-point inequalities and expansion of binary cube translations. -/

section
@[expose] public section

open Finset

namespace Shukta.FourPointObstruction.FourCycleContraction
open ValuationConstructions

private theorem sum_pi_fin_four_eq {β : Fin 4 → Type} [∀ e, Fintype (β e)]
    (f : β 0 → β 1 → β 2 → β 3 → ℤ) :
    ∑ y : ∀ e, β e, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  iterate 4
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-- A four-cycle sign contraction admits the graph representation with the corresponding pair of edge bit widths. -/
theorem cycle_contract_has_graph_form {X : Type} {p q : ℕ}
    (T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ q) → SignType) :
    HasGraphSignContraction (CellLeg := fun _ => X) cycleIncidence ![p, p, q, q] (contractTensorWithCovector T) := by
  refine ⟨fun v x y => T v x (![y 0, y 0, y 1, y 1] v) (![y 2, y 3, y 3, y 2] v),
    fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · simp [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · simp [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · simp [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · simp [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp only [contractTensorWithCovector, Fin.prod_univ_four]
    exact (sum_pi_fin_four_eq (β := fun e => Fin (2 ^ ![p, p, q, q] e)) fun a b c d =>
      (T 0 (x 0) a c : ℤ) * T 1 (x 1) a d * T 2 (x 2) b d * T 3 (x 3) b c).symm

end Shukta.FourPointObstruction.FourCycleContraction
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

private theorem exp_neg_le_inv_pow_two {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 2 ^ k := by
  have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
  rw [one_div, ← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open FourPointObstruction.FourCycleContraction in
/-- Without a realizing four-point violation, cycle approximations exist with subexponential term count and arbitrarily small exponential error. -/
theorem cycle_approx_of_no_four_point_violation {O : ThresholdClass} (h : ¬ HasFourPointViolation O) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ Real.exp (η * n) ∧ HasFourCycleTensorApproximation n J θ (Real.exp (-C * n)) := by
  obtain ⟨L, hFirstWitness, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (3 * Real.log 2 / η)
    rw [div_le_iff₀ hη] at hL
    exact ⟨L + 1, by omega, by push_cast; linarith⟩
  haveI : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  have hRateThirdPos : 0 < η / 3 := by positivity
  have H := (ThresholdClass.HasLiftThreshold.scaleFiltration (approx_crossing_of_no_violation (Q := Fin (2 ^ L)) h (η / 3) hRateThirdPos) (K := 2 * L)
    (by norm_cast; omega)).exceptional_bound_of_comparison (ThresholdClass.eventually_ge_constant_threshold O (4 ^ L / (η / 3)))
  show O.HasLiftThreshold fun C n => ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ HasFourCycleTensorApproximation n J θ (Real.exp (-C * n))
  refine H.mono fun C hC n hp θ => ?_
  obtain ⟨⟨hScaledComparison, hl⟩, hn⟩ := hp
  have hLatBound : L ≤ n := by
    have : (L : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    exact_mod_cast this
  have hr := Nat.mod_lt n (by omega : 0 < L)
  have hdm := Nat.div_add_mod n L
  have hLogCardSupportLe : 1 ≤ n / L := (Nat.one_le_div_iff (by omega)).2 hLatBound
  generalize n / L = l at hdm hLogCardSupportLe
  generalize n % L = r at hdm hr
  have hBlockBitsLe : L * l ≤ n := by rw [← hdm]; exact Nat.le_add_right _ _
  have hnl : n ≤ 2 * L * l := by nlinarith
  obtain ⟨J, shift_scale_tendsto_atTop, hA⟩ := hl l (by exact_mod_cast hnl) θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, hdm])
  obtain ⟨J', hJ', hI⟩ := ((cycle_approx_of_dyadic_approx (Fintype.card_fin _) hA).zeroPadBits e).exists_standard_cycle_approx hBlockBitsLe
  have hBlockBitsRealLe : (L : ℝ) * l ≤ n := by exact_mod_cast hBlockBitsLe
  have hln : (l : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
    (by exact_mod_cast hFirstWitness : (1 : ℝ) ≤ L)]
  rw [div_le_iff₀ hRateThirdPos, mul_comm] at hn
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 ?_)⟩
  · have hE : Real.exp (η * n) =
        Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hE, Fintype.card_fin]
    push_cast
    gcongr
    · exact shift_scale_tendsto_atTop.trans (Real.exp_le_exp.2 (by gcongr))
    · rw [← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, pow_mul']; norm_num
        _ ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
        _ ≤ _ := by linarith [Real.add_one_le_exp (η / 3 * n)]
  · have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnl : (n : ℝ) ≤ 2 * L * l)
      (by linarith : (0 : ℝ) ≤ C)
    linarith

/-- A tensor approximation obstruction yields a four-point violation for unrestricted thresholds. -/
theorem HasTensorApproximationObstruction.implies_four_point_violation (h : HasTensorApproximationObstruction) : HasFourPointViolation ThresholdClass.allThresholds := by
  by_contra hT
  obtain ⟨δ, C, hδ, hf⟩ := h
  obtain ⟨n₀, -, H⟩ := cycle_approx_of_no_four_point_violation hT (η := δ * Real.log 2) (mul_pos hδ (Real.log_pos one_lt_two))
  obtain ⟨N, hN, hN'⟩ :=
    (hf.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, shift_scale_tendsto_atTop, hI⟩ := H (2 * C + 1) (by linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]) N
    ((Nat.le_ceil _).trans (by exact_mod_cast hN')) (1 / 2 ^ (C * N))
  refine hN J (shift_scale_tendsto_atTop.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; ring_nf
  · rw [neg_mul]
    exact exp_neg_le_inv_pow_two (by push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])

namespace FourPointObstruction
open ValuationConstructions

/-- The threshold class with growth bounded above by a constant multiple of the cube. -/
abbrev cubicThresholds : ThresholdClass := ThresholdClass.polynomialThresholds 3 (by norm_num)

open FourCycleContraction in
/-- A sufficiently accurate cycle approximation yields a bounded dyadic decomposition of the crossing indicator into cycle terms. -/
private theorem dyadic_window_of_cycle_approx {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (shift_scale_tendsto_atTop : J ≤ J')
    (hJ' : J' ≤ 2 ^ n) (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z)
    (h : HasFourCycleTensorApproximation n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    HasDyadicValuationApproximation (fourCycleDiagonalIndicator n)
      (fun t => ∃ p ≤ n, HasGraphSignContraction (CellLeg := fun _ => Fin (2 ^ n)) cycleIncidence ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, integerNodeProjectiveConv⟩ := h
  refine dyadic_window_of_real_approx (b := 3 * n)
    ⟨0, n.zero_le, by
      convert cycle_contract_has_graph_form (X := Fin (2 ^ n)) (p := 0) (q := n - 0) fun _ _ _ _ => 0
      funext x; simp [contractTensorWithCovector]⟩
    hhi (fun j => contractTensorWithCovector (t j).table) (fun j => ⟨_, (t j).hp, cycle_contract_has_graph_form _⟩)
    (fun j => (t j).h) Z (fun x => ⟨?_, ?_⟩) hlo hz shift_scale_tendsto_atTop
    (fun x => by simpa only [term_eq_contraction_sum] using integerNodeProjectiveConv x)
  · unfold fourCycleDiagonalIndicator; split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |contractTensorWithCovector (t j).table x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (2 * n) := by
          refine sum_le_sum fun j _ => (abs_cycle_contract_le _ _).trans_eq ?_
          simp only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp]
          push_cast; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ n * 2 ^ (2 * n) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast shift_scale_tendsto_atTop.trans hJ'
      _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf

/-- Absence of a four-point violation for cubic thresholds yields the required uniform cycle decomposition bound. -/
theorem cycle_bound_of_no_cubic_violation (h : ¬ HasFourPointViolation cubicThresholds) : HasFourCycleDyadicApproximation := by
  intro ρ hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := cycle_approx_of_no_four_point_violation h (η := Real.log 2 / (2 * ρ))
    (div_pos (Real.log_pos one_lt_two) (by positivity))
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have hBlockScaleLeN : ρ ≤ n := le_trans (by nlinarith [Nat.one_le_pow 3 (C + C') (by omega)]) hn
  have hq := Nat.div_pos hBlockScaleLeN hρ
  have hnq : n ≤ 2 * ρ * (n / ρ) := by nlinarith [Nat.lt_mul_div_succ n hρ]
  have hMajorantConstantLower : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hRealCprimeGeOne : (1 : ℝ) ≤ C' := by exact_mod_cast hC'
  have hn' : ((8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hf : f (C + C' + 1) ≤ n := by
    calc f _ ≤ a * (C + C' + 1) ^ 3 := ha _ (by linarith)
      _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; exacts [Nat.le_ceil a, by linarith]
      _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by
          nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ), pow_pos (by linarith : (0 : ℝ) < C + C') 3]
      _ ≤ n := hn'
  obtain ⟨J, shift_scale_tendsto_atTop, hI⟩ := H _ (by linarith) n hf (1 / 2 ^ (C' * n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine dyadic_window_of_cycle_approx (Nat.mul_pos (by omega) (by omega)) ?_
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self n ρ)) (by nlinarith) (by omega) (hI.mono ?_)
  · have : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ (2 : ℝ) ^ (n / ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp,
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq : (n : ℝ) ≤ 2 * ρ * ↑(n / ρ))
        (Real.log_pos one_lt_two).le
      nlinarith
    exact_mod_cast shift_scale_tendsto_atTop.trans this
  · rw [neg_mul]; exact exp_neg_le_inv_pow_two (by push_cast; nlinarith)

end FourPointObstruction

end Shukta
end
end

section
@[expose] public section

open Finset

namespace Shukta.FourPointObstruction.TranslationReduction

open TensorRestrictionTheory ValuationConstructions

variable {k D : ℕ}

/-- The size of a translated symmetric difference is determined by the squared Fourier coefficients of the set indicator. -/
private theorem translated_cut_eq_fourier_sum (S : BinaryCube k → Prop) [DecidablePred S] {c : BinaryCube k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * walshCharacterMatrix ℝ k ξ u) (g : BinaryCube k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * walshCharacterMatrix ℝ k ξ g) := by
  obtain ⟨f, hf⟩ : ∃ f : BinaryCube k → ℝ, ∀ u, f u = if S u then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key u : (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      f u + f (u + g) - 2 * (f u * f (u + g)) := by
    simp only [hf]; by_cases S u <;> by_cases S (u + g) <;> simp [*] <;> norm_num
  rw [sum_congr rfl fun u _ => key u, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    show ∑ u, f (u + g) = ∑ u, f u from Equiv.sum_comp (Equiv.addRight g) f, ← conv c g]
  simp only [hf, sum_boole]; simp only [hc]; ring

/-- A character sum bound controls the product of a set's size and its complement by the total translated cut size. -/
private theorem cut_variance_le_of_spectral_gap (g : Fin D → BinaryCube k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, walshCharacterMatrix ℝ k ξ (g p) ≤ D)
    (S : BinaryCube k → Prop) [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, hc0, hc⟩ := fourierExpansion fun u => if S u then (1 : ℝ) else 0
  have hs0 : c 0 * 2 ^ k = (#{u | S u} : ℝ) := by simpa using hc0
  have hP : (2 : ℝ) ^ k * ∑ ξ, c ξ ^ 2 = #{u | S u} := by
    have h := translated_cut_eq_fourier_sum S hc 0
    simp [cube_character_comm _ (0 : BinaryCube k), cube_character_zero_left] at h
    linarith
  have hb : 2 * ∑ p, ∑ ξ, c ξ ^ 2 * walshCharacterMatrix ℝ k ξ (g p) ≤ D * ∑ ξ, c ξ ^ 2 + D * c 0 ^ 2 := by
    rw [sum_comm, mul_sum]
    calc _ ≤ ∑ ξ, (D * c ξ ^ 2 + if ξ = 0 then D * c 0 ^ 2 else 0) := sum_le_sum fun ξ _ => ?_
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
    by_cases h : ξ = 0
    · subst h; simp [cube_character_zero_left]; nlinarith
    · have := mul_le_mul_of_nonneg_left (hg ξ h) (sq_nonneg (c ξ))
      simp only [h, if_false, add_zero, ← mul_sum]; linarith
  rw [sum_congr rfl fun p _ => translated_cut_eq_fourier_sum S hc (g p), sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  linear_combination (2 ^ k : ℝ) ^ 2 * hb + (D * 2 ^ k : ℝ) * hP +
    (D * (#{u | S u} + c 0 * 2 ^ k) : ℝ) * hs0

/-- A uniform nontrivial character bound gives a lower bound on the number of translated edges crossing each cut. -/
private theorem edge_expansion_of_character_bound (g : Fin D → BinaryCube k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, walshCharacterMatrix ℝ k ξ (g p) ≤ D)
    (S : BinaryCube k → Prop) [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : BinaryCube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := cut_variance_le_of_spectral_gap g hg S
  have hN : (2 : ℝ) ^ k = #{u | S u} + #{u | ¬ S u} := by
    norm_cast; rw [card_filter_add_card_filter_not]; simp
  have hC : (#{p : BinaryCube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} : ℝ) =
      ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
    rw [← sum_boole, Fintype.sum_prod_type_right]; simp only [ite_not]
  rw [hN, add_sub_cancel_left] at h
  rw [← Nat.cast_le (α := ℝ)]; push_cast; rw [hC]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ k)
  rw [hN]
  linear_combination 2 * h + (D * #{u | S u} : ℝ) * min_le_right (#{u | S u} : ℝ) #{u | ¬ S u} +
    (D * #{u | ¬ S u} : ℝ) * min_le_left (#{u | S u} : ℝ) #{u | ¬ S u}

/-- A nonempty set invariant under every translation of a positive-degree expanding family contains every point. -/
theorem invariant_of_expanding_translations (hD : 0 < D) {g : Fin D → Fin k → BinaryResidueField}
    (hg : ∀ (S : (Fin k → BinaryResidueField) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → BinaryResidueField) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → BinaryResidueField) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → BinaryResidueField) (hu : S u) :
    S v := by
  classical
  by_contra statusFlagWeight
  have h := hg S
  have h0 : #{p : (Fin k → BinaryResidueField) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} = 0 := by simpa using hS
  rw [h0] at h
  exact (Nat.mul_pos hD (lt_min (card_pos.2 ⟨u, by simpa⟩) (card_pos.2 ⟨v, by simpa⟩))).not_ge h

/-- There is a spanning family of binary cube translations with the prescribed cardinality and uniform edge expansion. -/
theorem exists_spanning_cube_expander (a : ℕ) :
    ∃ g : Fin (4 ^ a) → Fin (a * a) → BinaryResidueField, Submodule.span BinaryResidueField (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → BinaryResidueField) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → BinaryResidueField) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := small_bias_family a le_rfl
  have e := @edge_expansion_of_character_bound _ _ g (by exact_mod_cast hg)
  refine ⟨g, Submodule.eq_top_iff'.2 fun v => ?_, e⟩
  let M := Submodule.span BinaryResidueField (Set.range g)
  exact invariant_of_expanding_translations (by positivity) e (· ∈ M)
    (fun u p => (M.add_mem_iff_left (Submodule.subset_span ⟨p, rfl⟩)).symm) 0 v M.zero_mem

end Shukta.FourPointObstruction.TranslationReduction
end
end

section
@[expose] public section


open Finset

namespace Shukta.FourPointObstruction.TranslationReduction

theorem cat0_quadrilateral_inequality {O : ThresholdClass} (h : ¬ HasFourPointViolation O) {V : Type} {F : TensorValuation V} (hF : F.dist_bound_of_difference_entropy O)
    (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hc
  exact h ⟨F.pullbackTensorValuation ![a, b, c, e], hF.pullbackTensorValuation _, by simpa using not_le.1 hc⟩

/-- The linear functional subtracting one weighted sum of edge distances from another. -/
def edgeWeightDifference {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V)
    (a : E → ℝ) (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sum_weighted_cut_eq_filter {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop)
    [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

/-- Without four-point violations, domination on every cut implies domination of weighted distance sums for realizing tensor valuations. -/
theorem weighted_dist_le_of_cut_domination {O : ThresholdClass} (h : ¬ HasFourPointViolation O) {V E E' : Type} [Fintype V] [Fintype E]
    [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : TensorValuation V) (hF : F.dist_bound_of_difference_entropy O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.false (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.false (en' e false)⟩
    simp
  have : Inhabited V := ⟨o⟩
  set G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2 with hG
  have key := TensorRestrictionTheory.nonneg_of_cut_nonneg_of_similarity (edgeWeightDifference en en' a a') (fun S => by
      simp only [edgeWeightDifference, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_weighted_cut_eq_filter, sum_weighted_cut_eq_filter]
      exact sub_nonneg.2 (hc S)) _ G rfl
    (fun u v => by have := F.valuation_dist_triangle u o v; rw [F.tensor_distance_comm o v] at this; simp only [hG]; linarith)
    (fun u v => by simp only [hG, F.tensor_distance_comm u v]; ring)
    (fun u v w => by
      rcases le_max_iff.1 (cat0_quadrilateral_inequality h hF u v w o) with h1 | h1
      · exact (min_le_left _ _).trans (by simp only [hG]; linarith)
      · exact (min_le_right _ _).trans (by simp only [hG]; linarith))
  have hd : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [hG, TensorValuation.tensor_distance_self]
    ring
  rw [hd] at key
  simpa [edgeWeightDifference, sub_nonneg] using key

end Shukta.FourPointObstruction.TranslationReduction
end
end

section
@[expose] public section

open Finset

namespace Shukta.FourPointObstruction.TranslationReduction

open ValuationConstructions

variable {V P Y Y' : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [Fintype Y'] {CellLeg : V → Type} {en : P → Bool → V}

/-- An integer tensor is a sum over edge assignments of products of sign factors depending only on incident edge labels. -/
def HasLocalSignRepresentation (en : P → Bool → V) (Y : Type) [Fintype Y] (t : (∀ v, CellLeg v) → ℤ) : Prop :=
  ∃ A : ∀ v, CellLeg v → (P → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : P → Y, ∏ v, (A v (x v) y : ℤ)

omit [DecidableEq V] in
theorem HasLocalSignRepresentation.change_alphabet_of_card_eq {t : (∀ v, CellLeg v) → ℤ} (h : HasLocalSignRepresentation en Y t)
    (hY : Fintype.card Y' = Fintype.card Y) : HasLocalSignRepresentation en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  let e : Y' ≃ Y := Fintype.equivOfCardEq hY
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp =>
    congrArg e (hy p hp), fun x =>
    (ht x).trans (Fintype.sum_equiv ((Equiv.refl P).arrowCongr e) _ _ fun _ => rfl).symm⟩

theorem uniform_bits_iff_local_sign {l : ℕ} {t : (∀ v, CellLeg v) → ℤ} :
    HasGraphSignContraction en (fun _ => l) t ↔ HasLocalSignRepresentation en (Fin (2 ^ l)) t :=
  Iff.rfl

omit [DecidableEq V] in
theorem zero_has_local_sign_form [Nonempty V] : HasLocalSignRepresentation (CellLeg := CellLeg) en Y 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩

omit [DecidableEq V] in
theorem HasLocalSignRepresentation.abs_le_card_pow_edges {t : (∀ v, CellLeg v) → ℤ} (h : HasLocalSignRepresentation en Y t) (x : ∀ v, CellLeg v) :
    |t x| ≤ Fintype.card Y ^ Fintype.card P := by
  obtain ⟨A, -, ht⟩ := h
  rw [ht x]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans (by simp))
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp

omit [DecidableEq V] in
/-- On a connected graph, a sum of local sign representations is represented by adjoining the summand index to every edge alphabet. -/
theorem sum_local_sign_of_connected {N : Type} [Fintype N] [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t : N → (∀ v, CellLeg v) → ℤ} (ht : ∀ c, HasLocalSignRepresentation en Y (t c)) : HasLocalSignRepresentation en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  obtain ⟨p₀⟩ := ‹Nonempty P›
  choose q b hq using fun v => hc (fun u => ∃ p b, en p b = u)
    (fun p => ⟨fun _ => ⟨p, true, rfl⟩, fun _ => ⟨p, false, rfl⟩⟩) _ v ⟨p₀, false, rfl⟩
  let B : ∀ v, CellLeg v → (P → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (q v)).2 then A (y (q v)).2 v x (Prod.fst ∘ y) else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · simp only [B, hy _ ⟨_, hq v⟩]
    exact if_congr (forall_congr' fun p => imp_congr_right fun hp => by rw [hy p hp])
      (hA _ v x _ _ fun p hp => congrArg Prod.fst (hy p hp)) rfl
  simp only [Finset.sum_apply, ht, ← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun a p => (a.2 p, a.1)) (fun a a' h => Prod.ext
    (congrArg Prod.snd (congrFun h p₀)) (funext fun p => congrArg Prod.fst (congrFun h p))) _ _
    (fun z hz => ?_) fun a => prod_congr rfl fun v _ => by simp [B, Function.comp_def]
  by_contra h0
  have statusFlagWeight : ∀ v p, (∃ b, en p b = v) → (z p).2 = (z (q v)).2 := fun v => by_contra fun hn =>
    prod_ne_zero_iff.1 h0 v (mem_univ _) (by simp only [B, if_neg hn, SignType.coe_zero])
  have key : ∀ u, (z (q u)).2 = (z p₀).2 := fun u => hc (fun u => (z (q u)).2 = (z p₀).2)
    (fun p => by rw [← statusFlagWeight _ p ⟨false, rfl⟩, ← statusFlagWeight _ p ⟨true, rfl⟩]) _ u (statusFlagWeight _ p₀ ⟨false, rfl⟩).symm
  exact hz ⟨((z p₀).2, Prod.fst ∘ z), funext fun p =>
    Prod.ext rfl ((key (en p false)).symm.trans (statusFlagWeight _ p ⟨false, rfl⟩).symm)⟩

/-- Connectedness permits summing bounded graph representations by increasing each edge width by the bit bound on the summand count. -/
theorem sum_bit_cost_le_of_connected [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {l w J : ℕ} (shift_scale_tendsto_atTop : J ≤ 2 ^ w) (t : Fin J → (∀ v, CellLeg v) → ℤ) (s : Finset (Fin J))
    (ht : ∀ j, HasGraphSignContraction en (fun _ => l) (t j)) :
    HasGraphSignContraction en (fun _ => l + w) (∑ j ∈ s, t j) := by
  classical
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let u : Fin (2 ^ w) → (∀ v, CellLeg v) → ℤ := fun k =>
    if h : (k : ℕ) < J then (if ⟨k, h⟩ ∈ s then t ⟨k, h⟩ else 0) else 0
  rw [uniform_bits_iff_local_sign, ← Fintype.sum_ite_mem, Fintype.sum_of_injective (Fin.castLE shift_scale_tendsto_atTop)
    (Fin.castLE_injective shift_scale_tendsto_atTop) _ u (fun k hk => dif_neg fun h => hk ⟨⟨k, h⟩, rfl⟩)
    fun j => by simp [u]]
  exact (sum_local_sign_of_connected hc fun k => by simp only [u]; split_ifs; exacts [ht _, zero_has_local_sign_form, zero_has_local_sign_form]
    ).change_alphabet_of_card_eq (by simp [pow_add])

/-- The type of edge endpoints incident to a given vertex. -/
abbrev IncidentHalfEdge (en : P → Bool → V) (v : V) : Type := {q : P × Bool // en q.1 q.2 = v}

/-- The tensor requiring the two incident half-edge labels of every edge to agree. -/
def incidenceTensor (en : P → Bool → V) (Y : Type) [DecidableEq Y] (z : ∀ v, IncidentHalfEdge en v → Y) : ℚ :=
  if ∀ p, z (en p false) ⟨(p, false), rfl⟩ = z (en p true) ⟨(p, true), rfl⟩ then 1 else 0

variable [DecidableEq Y]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem incidence_tensor_integral : Integral (incidenceTensor en Y) := fun z => by
  unfold incidenceTensor
  split_ifs
  exacts [⟨1, Int.cast_one.symm⟩, ⟨0, Int.cast_zero.symm⟩]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem incidence_tensor_ne_zero [Nonempty Y] : incidenceTensor en Y ≠ 0 := fun h => by
  simpa [incidenceTensor] using congrFun h fun _ _ => Classical.arbitrary Y

theorem graph_tensor_restricts_incidence : IsIntegralRestriction (graphTensor en fun _ => Y) (incidenceTensor en Y) :=
  IsIntegralRestriction.sub' (fun _ a q => a q.1.1) fun _ => rfl

/-- A sign transformation of an incidence tensor power gives a local sign representation over the corresponding word alphabet. -/
theorem exists_local_sign_of_incidence_pow {X : V → Type} {n : ℕ}
    (A : ∀ v, X v → (Fin n → IncidentHalfEdge en v → Y) → SignType) (r : ∀ v, CellLeg v → X v) :
    ∃ t : (∀ v, CellLeg v) → ℤ, HasLocalSignRepresentation en (Fin n → Y) t ∧
      ∀ x, applySignMatrices A (approx_tensor_pow n (incidenceTensor en Y)) (fun v => r v (x v)) = t x := by
  classical
  let e : (P → Fin n → Y) → ∀ v, Fin n → IncidentHalfEdge en v → Y := fun y _ i q => y q.1.1 i
  refine ⟨fun x => ∑ y, ∏ v, (A v (r v (x v)) (e y v) : ℤ), ⟨fun v x y => A v (r v x) (e y v),
    fun v x y y' hy => congrArg (A v (r v x)) (funext fun i => funext fun q =>
      congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i), fun _ => rfl⟩, fun x => ?_⟩
  unfold applySignMatrices applyLocalMatrices
  push_cast
  refine (Fintype.sum_of_injective e (fun y y' h => funext fun p => funext fun i =>
    congrFun (congrFun (congrFun h (en p false)) i) ⟨(p, false), rfl⟩) _ _ (fun z hz => ?_)
    fun y => ?_).symm
  · by_contra h0
    have hz' : ∀ i p, z (en p false) i ⟨(p, false), rfl⟩ = z (en p true) i ⟨(p, true), rfl⟩ :=
      fun i p => by_contra fun hn =>
        prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) i (mem_univ _) (if_neg fun h => hn (h p))
    exact hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, funext fun v => funext fun i =>
      funext fun ⟨⟨p, b⟩, hq⟩ => by subst hq; cases b; exacts [rfl, hz' i p]⟩
  · simp [approx_tensor_pow, incidenceTensor, e]

end Shukta.FourPointObstruction.TranslationReduction
end
end

section
@[expose] public section

open Finset

namespace Shukta.FourPointObstruction.TranslationReduction

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def transportByMap (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem permutation_restricts_graph_tensor (π : Equiv.Perm V) :
    IsIntegralRestriction (transportByMap π Y) (graphTensor (fun v b => cond b (π v) v) fun _ => Y) := by
  refine IsIntegralRestriction.subtractProfiles (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [transportByMap, graphTensor, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem permutation_tensor_pow_apply (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    approx_tensor_pow n (transportByMap π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = transportByMap π W x := by
  simp only [approx_tensor_pow, transportByMap, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem permutation_cut_le_twice_min (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v statusFlagWeight => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at statusFlagWeight ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

/-- Without four-point violations, a graph satisfying the cut expansion bound approximately realizes every permutation tensor of the prescribed width. -/
theorem approx_permutation_of_expansion {O : ThresholdClass} (h : ¬ HasFourPointViolation O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (hPointwiseFormula : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    IsAsymptoticApproxRestriction O (transportByMap π (Fin (2 ^ β))) (incidenceTensor en (Fin (2 ^ 4))) := by
  refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds incidence_tensor_integral incidence_tensor_ne_zero fun F hF => ?_
  have hc := weighted_dist_le_of_cut_domination h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.transportData (permutation_restricts_graph_tensor (Y := Fin (2 ^ β)) π).transportData id
    have h2 := F.transportData (graph_tensor_restricts_incidence (en := en) (Y := Fin (2 ^ 4))).transportData id
    rw [F.graphTensor] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [permutation_cut_le_twice_min π S, hPointwiseFormula S]

end Shukta.FourPointObstruction.TranslationReduction
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace FourPointObstruction
open ValuationConstructions

private theorem exp_neg_twice_le_inv_two_pow_succ {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (by positivity),
    show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

open TranslationReduction in
/-- A dyadic sign approximation on a connected graph yields an exponent-window decomposition of the permutation tensor. -/
private theorem permutation_window_of_sign_approx
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (shift_scale_tendsto_atTop : J ≤ 2 ^ n)
    (h : HasDyadicSignApprox (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J
      (approx_tensor_pow n (transportByMap π (Fin (2 ^ β)))) (approx_tensor_pow n (incidenceTensor en (Fin (2 ^ l))))) :
    HasDyadicValuationApproximation (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (HasGraphSignContraction en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, hh, Z, hA⟩ := h
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => exists_local_sign_of_incidence_pow (en := en) (A j) r
  have key : ∀ x, approx_tensor_pow n (transportByMap π (Fin (2 ^ β))) (fun v => r v (x v)) = transportByMap π _ x :=
    fun x => permutation_tensor_pow_apply π e x
  have hComparisonUpperBound : ∀ x j, |t j x| ≤ 2 ^ (l * n * Fintype.card P) := fun x j => by
    simpa [Fintype.card_fun, ← pow_mul] using (ht j).abs_le_card_pow_edges x
  have hTermBitBound : ∀ j, HasGraphSignContraction en (fun _ => l * n) (t j) := fun j =>
    uniform_bits_iff_local_sign.2 ((ht j).change_alphabet_of_card_eq (by simp only [Fintype.card_fin, Fintype.card_fun]; ring))
  rw [show (C + C' + (l * Fintype.card P + 3)) * n
    = (C + (l * Fintype.card P + 3)) * n + C' * n by ring]
  refine HasDyadicValuationApproximation.regroup_by_exponent (IsDiscriminantCoprimePrime := HasGraphSignContraction en fun _ => l * n) (fun t s ht => ?_)
    (dyadic_window_of_real_approx (b := l * n * Fintype.card P + n)
      (uniform_bits_iff_local_sign.2 zero_has_local_sign_form) (by positivity) t
      hTermBitBound
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) shift_scale_tendsto_atTop
      fun x => ?_)
  · simpa [add_one_mul] using TranslationReduction.sum_bit_cost_le_of_connected hc le_rfl t s ht
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * Fintype.card P) :=
          sum_le_sum fun j _ => hComparisonUpperBound x j
      _ ≤ 2 ^ n * 2 ^ (l * n * Fintype.card P) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast shift_scale_tendsto_atTop) (by positivity)
      _ = _ := by ring
  · have hx := hA fun v => r v (x v)
    rw [key] at hx
    simp only [ht', transportByMap] at hx
    split_ifs at hx ⊢ <;> simpa using hx

open TranslationReduction in
/-- Approximation with cubic thresholds yields uniform exponent-window decompositions of permutation tensors for sufficiently large powers. -/
private theorem permutation_window_of_cubic_approx
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : IsAsymptoticApproxRestriction cubicThresholds (transportByMap π (Fin (2 ^ β))) (incidenceTensor en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      HasDyadicValuationApproximation (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (HasGraphSignContraction en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n)
        (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hCardNatPos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have : (0 : ℝ) ≤ C' := by positivity
    linarith
  have hCompatibleFiltrationPair : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h1 := Nat.le_ceil c
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3 := by positivity
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right h1 h3]
  obtain ⟨J, shift_scale_tendsto_atTop, A, hh, Z, hA⟩ := H _ hK n hCompatibleFiltrationPair (1 / 2 ^ (C' * n))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at shift_scale_tendsto_atTop
  refine permutation_window_of_sign_approx hc π hC' hCardNatPos (by exact_mod_cast shift_scale_tendsto_atTop) ⟨A, hh, Z, fun x => (hA x).trans ?_⟩
  calc _ = Real.exp (-(2 * (((C + C') * n : ℕ) : ℝ))) := by congr 1; push_cast; ring
    _ ≤ _ := exp_neg_twice_le_inv_two_pow_succ (by positivity)
    _ = _ := by rw [show (C + C') * n + 1 = C' * n + C * n + 1 by ring]

end

/-- Absence of a four-point violation for cubic thresholds implies the required expander-based permutation decomposition bound. -/
theorem expander_bound_of_no_cubic_violation (h : ¬ HasFourPointViolation cubicThresholds) : HasPermutationTensorApproximation := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, hSpanningFamily, hg⟩ := TranslationReduction.exists_spanning_cube_expander a
  have hD : 0 < 4 ^ a := by positivity
  haveI : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → BinaryResidueField) × Fin (4 ^ a) → Bool → Fin (a * a) → BinaryResidueField :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => permutation_window_of_cubic_approx (en := en)
    (fun S hS => TranslationReduction.invariant_of_expanding_translations hD hg S fun u p => hS (u, p)) π
    (TranslationReduction.approx_permutation_of_expansion h en (fun S _ => hg S) π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hSpanningFamily, le_rfl, univ.sup n₀,
    4 * Fintype.card ((Fin (a * a) → BinaryResidueField) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end FourPointObstruction

end Shukta
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

/-- Every polynomial degeneration yields a linear-size sum of local matrix transforms for each tensor power, preserving constant matrices away from one vertex. -/
theorem IsTensorDegeneration.exists_power_sum_local_actions (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, IsTensorDegeneration A e S T → approx_tensor_pow n S = ∑ j, applyLocalMatrices (B j) (approx_tensor_pow n T) := by
  refine ⟨TensorDegeneration.degreeObjective A, fun n => ⟨fun j v a b => (if v = o then (TensorDegeneration.rationalLagrangeBasis j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (TensorDegeneration.chartTransformedFamily j), fun j v statusFlagWeight a ha x y => by simp [statusFlagWeight, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, TensorDegeneration.tensor_power_interpolation_formula h n x]
  exact Finset.sum_congr rfl fun j _ => (TensorDegeneration.scale_local_matrix_at_vertex o _ _ _ x).symm

theorem TensorValuation.inducedRankedMorphism {P : Type} (F : TensorValuation P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsTensorDegeneration A e S T) (y : V → P) : F.val (placeTensor S y) ≤ F.val (placeTensor T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.val_eq_zero_of_constant_placement S y fun u => isEmptyElim u).le.trans (F.entropyProfile_nonneg _)
  obtain ⟨D, hD⟩ := IsTensorDegeneration.exists_power_sum_local_actions A e o
  refine TensorDegeneration.le_of_nat_mul_le_add_log D (F.triple_valuation_exponent_nonneg y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, applyLocalMatrices (B j) (approx_tensor_pow n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.entropyProfile_nonneg _) (mul_nonneg (F.triple_valuation_exponent_nonneg y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.comparison_bound_of_compatibility (fun j => applyLocalMatrices (B j) (approx_tensor_pow n T)) y (fun j _ => F.transportData ⟨B j, fun _ => rfl⟩ y) h0

/-- Copies the selected common label to another vertex while enforcing equality of the auxiliary labels on the original set. -/
def copyLabelWithEquality {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

/-- A polynomial degeneration implements common-label copying with an equality constraint using an enlarged equality alphabet. -/
theorem exists_copy_label_degeneration [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        IsTensorDegeneration A e (copyLabelWithEquality S q c T)
          (tensorProductLocalFactorization T (equalityTensor (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨TensorDegeneration.localizedPolynomialMatrix (insert q S) (TensorDegeneration.valuationEntryRealization _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v statusFlagWeight a b => by simp [TensorDegeneration.localizedPolynomialMatrix, statusFlagWeight],
    fun T hT x i hi => ?_⟩
  rw [TensorDegeneration.sum_action_with_equality_factor (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [copyLabelWithEquality, h0]
  rw [TensorDegeneration.coeff_sum_tag_transfer_eq_indicator hq hs c x (hT _ h0) rfl hi]
  simp only [copyLabelWithEquality]
  split_ifs <;> simp_all

/-- Retains the tensor entry when the additional vertex records the common selected label and returns zero otherwise. -/
private def copyCommonLabel {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

/-- The valuation of a copied-label tensor satisfies a bound using the enlarged equality alphabet from polynomial interpolation. -/
private theorem val_copy_label_le_with_overhead {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : copyCommonLabel S q c T ≠ 0) :
    F.val (placeTensor (copyCommonLabel S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (placeTensor T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := exists_copy_label_degeneration (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.inducedRankedMorphism (hA T fun x hx u hu v statusFlagWeight => congrArg e (hc x hx u hu v statusFlagWeight)) y
  have hu : equalityTensor (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [equalityTensor] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : SpectralResolution (tensorProductLocalFactorization (copyCommonLabel S q c T) (equalityTensor (A := Fin (Fintype.card M)) S))
      (copyLabelWithEquality S q (fun v x => e (c v x)) T) :=
    SpectralResolution.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [tensorProductLocalFactorization, copyCommonLabel, copyLabelWithEquality, equalityTensor, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.val_tensor_mul_le_add T (equalityTensor (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.val_equality_tensor_finset, Fintype.card_fin] at h1 h2
  linarith [F.transportData hr y]

private theorem log_two_mul_pow_add_one_le {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

/-- Copying a common label to an additional vertex increases valuation by at most the placement weight increment times logarithmic alphabet size. -/
private theorem val_copy_label_add_log_card_le {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : copyCommonLabel S q c T ≠ 0) :
    F.val (placeTensor (copyCommonLabel S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (placeTensor T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine TensorDegeneration.le_of_nat_mul_le_add_const
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : approx_tensor_pow n (copyCommonLabel S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : SpectralResolution (approx_tensor_pow n (copyCommonLabel S q c T))
      (copyCommonLabel S q (fun v (x : Fin n → X v) i => c v (x i)) (approx_tensor_pow n T)) :=
    SpectralResolution.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [approx_tensor_pow, copyCommonLabel, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := val_copy_label_le_with_overhead F (approx_tensor_pow n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v statusFlagWeight => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v statusFlagWeight)
    hq (hr.target_ne_zero hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.transportData hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (log_two_mul_pow_add_one_le (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.triple_valuation_exponent_nonneg fun v : (insert q S : Finset V) => y v)
  linarith

/-- The valuation cost of copying a common label is bounded by the increase in placement weight times logarithmic alphabet size. -/
theorem TensorValuation.val_copy_label_le_increment {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (placeTensor (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (placeTensor T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (placeTensor (copyCommonLabel S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.g_le_of_range_subset fun _ ⟨v, statusFlagWeight⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, statusFlagWeight⟩
  by_cases h0 : copyCommonLabel S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.entropyProfile_nonneg (placeTensor T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.transportData (SpectralResolution.subtractProfiles (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [copyCommonLabel, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [copyCommonLabel, e]
  · linarith [val_copy_label_add_log_card_le F T y hS hc hq h0]

end Shukta
end
end

section
@[expose] public section

open Finset

namespace Shukta.ShiftedLatticeFiltration

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : TensorValuation P)

/-- Evaluates the placement weight on the vertices belonging to a specified finite subset. -/
noncomputable def placementWeightOn (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem placement_weight_on_univ (y : V → P) : placementWeightOn F y univ = F.g y :=
  F.g_eq_of_range_eq (Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩)

/-- Sums tensor entries over a common tag required only at the specified vertices. -/
def partiallyTaggedSum (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem tagged_sum_eq_of_matching {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : partiallyTaggedSum S T z = T m fun v => (z v).1 := by
  obtain ⟨u₀, hWitnessMembership⟩ := hS
  have e : ∀ m', (∀ u ∈ S, (z u).2 = m') ↔ m = m' := fun m' =>
    ⟨fun h' => (h u₀ hWitnessMembership).symm.trans (h' u₀ hWitnessMembership), fun e u hu => e ▸ h u hu⟩
  simp [partiallyTaggedSum, e]

theorem tagged_sum_eq_zero_of_mismatch {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (statusFlagWeight : v ∈ S) (h : (z u).2 ≠ (z v).2) : partiallyTaggedSum S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v statusFlagWeight).symm)

/-- Adding one tagged vertex costs at most the placement weight increment multiplied by the logarithmic tag cardinality. -/
theorem val_tagged_sum_insert_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (placeTensor (partiallyTaggedSum (insert q S) T) y) ≤
      F.val (placeTensor (partiallyTaggedSum S T) y) +
        (placementWeightOn F y (insert q S) - placementWeightOn F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ x, partiallyTaggedSum S T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 :=
    fun x hx u hu v statusFlagWeight => by_contra fun h => hx (tagged_sum_eq_zero_of_mismatch T hu statusFlagWeight h)
  refine le_trans ?_ (F.val_copy_label_le_increment (partiallyTaggedSum S T) y S hS (fun _ a => a.2) hc q)
  refine F.transportData (SpectralResolution.sub' (fun _ a => (a, a.2)) fun x => ?_) y
  dsimp only
  split_ifs with hq
  · unfold partiallyTaggedSum
    refine sum_congr rfl fun m _ => if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu),
      fun h u hu => ?_⟩ rfl rfl
    obtain rfl | hu := mem_insert.1 hu
    · obtain ⟨u₀, h₀⟩ := hS
      exact (hq u₀ h₀).symm.trans (h u₀ h₀)
    · exact h u hu
  · exact sum_eq_zero fun _ _ => if_neg fun h => hq fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (h q (mem_insert_self q S)).symm

/-- Extending the tagged vertex set increases the valuation by at most the placement weight increment times logarithmic tag cardinality. -/
theorem val_tagged_sum_union_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (placeTensor (partiallyTaggedSum (B ∪ S) T) y) ≤
      F.val (placeTensor (partiallyTaggedSum S T) y) +
        (placementWeightOn F y (B ∪ S) - placementWeightOn F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    have := val_tagged_sum_insert_le F T y (S := B ∪ S) (hS.mono subset_union_right) q
    linarith

/-- A product indexed by permutations can be recovered by restriction from a power of the universally tagged sum. -/
theorem permutation_terms_restrict_tagged_pow [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    SpectralResolution (tensorProductLocalFactorization (equalityTensor (A := Equiv.Perm M) univ) (tensorFamilyProd (X := fun _ : M => X) T))
      (tensorFamilyProd (X := fun (_ : M) v => X v × M) fun _ => partiallyTaggedSum univ T) := by
  refine SpectralResolution.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [tensorProductLocalFactorization, tensorFamilyProd, equalityTensor]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [tagged_sum_eq_of_matching univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by rw [h u (mem_univ _) v₀ (mem_univ _)]]
    exact congrArg _ (funext fun v => by dsimp only; rw [h v (mem_univ _) v₀ (mem_univ _)])
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    refine Eq.symm (prod_eq_zero (mem_univ i) (tagged_sum_eq_zero_of_mismatch T (mem_univ u) (mem_univ v) ?_))
    exact hi

theorem mul_log_sub_le_log_factorial (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.log_le_log (div_pos hp hf) (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

/-- The universal tagged sum satisfies the component lower bound with a logarithmic cardinality correction reduced by one. -/
theorem le_val_tagged_sum_log_card_sub_one [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (placeTensor (partiallyTaggedSum univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT m)
  have hs : partiallyTaggedSum univ T ≠ 0 := fun h0 => hx (by
    simpa [h0] using (tagged_sum_eq_of_matching univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)
  have key := F.transportData (permutation_terms_restrict_tagged_pow T) y
  rw [F.mul _ _ y (equality_tensor_ne_zero _) (tensor_family_prod_ne_zero hT), F.val_equality_tensor_finset, F.tensorFamilyProd _ hT,
    F.tensorFamilyProd _ fun _ => hs, Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul,
    show (F.g fun v : (univ : Finset V) => y v) = F.g y from placement_weight_on_univ F y] at key
  have hsum : (Fintype.card M : ℝ) * s ≤ ∑ m, F.val (placeTensor (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (placeTensor (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (mul_log_sub_le_log_factorial (Fintype.card M)) (F.triple_valuation_exponent_nonneg y)]

/-- A universally tagged product indexed by words restricts from the corresponding power of the tagged sum. -/
theorem tagged_prod_restricts_pow [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    SpectralResolution (partiallyTaggedSum univ fun w : Fin n → M => tensorFamilyProd (X := fun _ : Fin n => X) fun i => T (w i))
      (approx_tensor_pow n (partiallyTaggedSum univ T)) := by
  refine SpectralResolution.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [tagged_sum_eq_of_matching univ_nonempty _ fun u _ => h u]
    dsimp only [tensorFamilyProd, approx_tensor_pow]
    exact prod_congr rfl fun i _ =>
      (tagged_sum_eq_of_matching univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) (m := (z v₀).2 i)
        fun u _ => congrFun (h u) i).symm
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [tagged_sum_eq_zero_of_mismatch _ (mem_univ u) (mem_univ v₀) hu]
    dsimp only [approx_tensor_pow]
    refine Eq.symm (prod_eq_zero (mem_univ i) (tagged_sum_eq_zero_of_mismatch T (mem_univ u) (mem_univ v₀) ?_))
    exact hi

/-- The universal tagged sum has valuation at least the common component bound plus the placement weight times logarithmic tag cardinality. -/
theorem le_val_tagged_sum_univ [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (placeTensor (partiallyTaggedSum univ T) y) := by
  refine TensorDegeneration.le_of_nat_mul_le_add_const (c := F.g y) fun n => ?_
  have hw : ∀ w : Fin n → M, tensorFamilyProd (X := fun _ : Fin n => X) (fun i => T (w i)) ≠ 0 ∧
      n * s ≤ F.val (placeTensor (tensorFamilyProd (X := fun _ : Fin n => X) fun i => T (w i)) y) := fun w => by
    refine ⟨tensor_family_prod_ne_zero fun i => (h (w i)).1, ?_⟩
    rw [F.tensorFamilyProd _ fun i => (h (w i)).1]
    simpa using card_nsmul_le_sum univ (fun i => F.val (placeTensor (T (w i)) y)) s fun i _ => (h (w i)).2
  have h1 := le_val_tagged_sum_log_card_sub_one F _ y hw
  have h2 := F.transportData (tagged_prod_restricts_pow T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

/-- A common lower bound on component valuations increases by the selected placement weight times logarithmic tag cardinality in the tagged sum. -/
theorem le_val_partially_tagged_sum [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y)) :
    s + placementWeightOn F y S * Real.log (Fintype.card M) ≤ F.val (placeTensor (partiallyTaggedSum S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := val_tagged_sum_union_le F T y hS univ
  rw [union_eq_left.2 (subset_univ S), placement_weight_on_univ] at h1
  linarith [le_val_tagged_sum_univ F T y h]

end Shukta.ShiftedLatticeFiltration
end
end

section
@[expose] public section

open Finset

namespace Shukta.ShiftedLatticeFiltration

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {P : Type}
  (F : TensorValuation P)

/-- Restricting a tensor to the lowest allowed total vertex weight cannot increase its valuation. -/
theorem val_min_weight_slice_le (φ : ∀ v, X v → ℕ) (e : ℕ) (T : (∀ v, X v) → ℚ)
    (h : ∀ x, T x ≠ 0 → e ≤ ∑ v, φ v (x v)) (y : V → P) :
    F.val (placeTensor (fun x => if ∑ v, φ v (x v) = e then T x else 0) y) ≤ F.val (placeTensor T y) := by
  classical
  refine F.inducedRankedMorphism (A := fun v a b => if b = a then Polynomial.X ^ φ v a else 0) (e := e)
    (fun x i hi => ?_) y
  rw [sum_eq_single x (fun z _ hz => ?_) (by simp)]
  · simp only [↓reduceIte, prod_pow_eq_pow_sum, Polynomial.X_pow_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hT : T x = 0
    · simp [hT]
    · have := h x hT
      split_ifs <;> first | rfl | omega
  · obtain ⟨v, statusFlagWeight⟩ := Function.ne_iff.mp hz
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (if_neg statusFlagWeight)) _

/-- Returns the initial or terminal vertex of a cyclically oriented triangle edge. -/
def triangleEndpoint (e : Fin 3) (b : Bool) : Fin 3 := if b then e + 1 else e

def upperTriangularBound (m : ℕ) : (Fin 3 → Fin 3 → Fin (m + 1)) → ℚ := graphTensor triangleEndpoint fun _ => Fin (m + 1)

/-- Assigns a quadratic weight to the two incident labels at a triangle vertex. -/
def triangleVertexWeight (m : ℕ) (v : Fin 3) (a : Fin 3 → Fin (m + 1)) : ℕ :=
  (m - a v) ^ 2 + 2 * a v * a (v + 2)

theorem triangle_tensor_apply (m : ℕ) (z : Fin 3 → Fin 3 → Fin (m + 1)) :
    upperTriangularBound m z = if z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2 then 1 else 0 := by
  unfold upperTriangularBound graphTensor
  congr 1
  exact propext ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h e => by fin_cases e; exacts [h.1, h.2.1, h.2.2]⟩

/-- On the triangle tensor support, the total vertex weight equals a constant plus the squared deviation of the label sum. -/
theorem triangle_weight_sum_eq_sq {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ((∑ v, triangleVertexWeight m v (z v) : ℕ) : ℤ) =
      2 * m ^ 2 + ((z 0 0 : ℕ) + (z 1 1 : ℕ) + (z 2 2 : ℕ) - m) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := h
  have a0 := Nat.le_of_lt_succ (z 0 0).isLt
  have a1 := Nat.le_of_lt_succ (z 1 1).isLt
  have a2 := Nat.le_of_lt_succ (z 2 2).isLt
  simp only [Fin.sum_univ_three, triangleVertexWeight, show (0 : Fin 3) + 2 = 2 by decide,
    show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide, ← h0, ← h1, ← h2]
  push_cast [Nat.cast_sub a0, Nat.cast_sub a1, Nat.cast_sub a2]
  ring

theorem triangle_weight_min_iff {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ∑ v, triangleVertexWeight m v (z v) = 2 * m ^ 2 ↔ (z 0 0 : ℕ) + z 1 1 + z 2 2 = m := by
  have key := triangle_weight_sum_eq_sq h
  constructor
  · intro he
    rw [he] at key
    push_cast at key
    have hs := pow_eq_zero_iff two_ne_zero |>.mp (by linarith : (((z 0 0 : ℕ) : ℤ) + (z 1 1 : ℕ)
      + (z 2 2 : ℕ) - m) ^ 2 = 0)
    omega
  · intro hs
    have hz : (((z 0 0 : ℕ) : ℤ) + (z 1 1 : ℕ) + (z 2 2 : ℕ)) = m := by exact_mod_cast hs
    have : ((∑ v, triangleVertexWeight m v (z v) : ℕ) : ℤ) = ((2 * m ^ 2 : ℕ) : ℤ) := by
      rw [key, hz]; push_cast; ring
    exact_mod_cast this

/-- Encodes two bounded indices as a triple of nonnegative indices summing to twice their common bound. -/
def triangleTriple (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : Fin 3 → Fin (2 * k + 1) :=
  ![⟨p.1, by omega⟩, ⟨p.2, by omega⟩, ⟨2 * k - p.1 - p.2, by omega⟩]

/-- The equality tensor on pairs of indices restricts from the prescribed minimum-weight slice of the triangle tensor. -/
theorem equality_restricts_triangle_slice (k : ℕ) : SpectralResolution (equalityTensor (A := Fin (k + 1) × Fin (k + 1)) (univ : Finset (Fin 3)))
    fun z => if ∑ v, triangleVertexWeight (2 * k) v (z v) = 2 * (2 * k) ^ 2 then upperTriangularBound (2 * k) z else 0 := by
  refine SpectralResolution.sub' (fun _ => triangleTriple k) fun p => ?_
  have t0 : ∀ q, (triangleTriple k q 0 : ℕ) = q.1 := fun _ => rfl
  have t1 : ∀ q, (triangleTriple k q 1 : ℕ) = q.2 := fun _ => rfl
  have t2 : ∀ q : Fin (k + 1) × Fin (k + 1), (triangleTriple k q 2 : ℕ) = 2 * k - q.1 - q.2 := fun _ => rfl
  simp only [triangle_tensor_apply, equalityTensor]
  by_cases hc : triangleTriple k (p 0) 0 = triangleTriple k (p 1) 0 ∧ triangleTriple k (p 1) 1 = triangleTriple k (p 2) 1 ∧
      triangleTriple k (p 2) 2 = triangleTriple k (p 0) 2
  · rw [if_pos hc]
    simp only [triangle_weight_min_iff (z := fun v => triangleTriple k (p v)) hc]
    congr 1
    refine propext ?_
    simp only [Fin.ext_iff, t0, t1, t2] at hc ⊢
    obtain ⟨c0, c1, c2⟩ := hc
    have b := fun v => And.intro (Nat.le_of_lt_succ (p v).1.isLt) (Nat.le_of_lt_succ (p v).2.isLt)
    obtain ⟨boundWitness, hVertexZeroSecond⟩ := b 0
    obtain ⟨two_mul_denom_lt_pow, hVertexTwoBound⟩ := b 2
    constructor
    · intro h
      rw [h 1 (mem_univ _) 0 (mem_univ _), h 2 (mem_univ _) 0 (mem_univ _)]
      omega
    · intro hs
      have e1 : p 1 = p 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have e2 : p 2 = p 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hPointwiseSquaredBound : ∀ u, p u = p 0 := fun u => by fin_cases u; exacts [rfl, e1, e2]
      intro u _ v _
      rw [hPointwiseSquaredBound u, hPointwiseSquaredBound v]
  · rw [if_neg hc, ite_self, if_neg]
    intro h
    apply hc
    rw [h 1 (mem_univ _) 0 (mem_univ _), h 2 (mem_univ _) 0 (mem_univ _)]
    exact ⟨rfl, rfl, rfl⟩

/-- A finite triangle tensor estimate bounds twice the placement weight by the perimeter with an explicit logarithmic factor. -/
theorem two_log_mul_g_le_perimeter_log (y : Fin 3 → P) (k : ℕ) : F.g y * (2 * Real.log (k + 1)) ≤
    (F.d (y 0) (y 1) + F.d (y 1) (y 2) + F.d (y 2) (y 0)) * Real.log (2 * k + 1) := by
  have hs : ∀ x, upperTriangularBound (2 * k) x ≠ 0 → 2 * (2 * k) ^ 2 ≤ ∑ v, triangleVertexWeight (2 * k) v (x v) := by
    intro x hx
    rw [triangle_tensor_apply] at hx
    split_ifs at hx with hc
    · have h : ((2 * (2 * k) ^ 2 : ℕ) : ℤ) ≤ ((∑ v, triangleVertexWeight (2 * k) v (x v) : ℕ) : ℤ) := by
        rw [triangle_weight_sum_eq_sq hc]; push_cast; exact le_add_of_nonneg_right (sq_nonneg _)
      exact_mod_cast h
    · exact absurd rfl hx
  calc F.g y * (2 * Real.log (k + 1))
      = F.val (placeTensor (equalityTensor (A := Fin (k + 1) × Fin (k + 1)) univ) y) := by
        rw [F.toActionUnit, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow, Real.log_pow]
        push_cast; ring
    _ ≤ F.val (placeTensor (fun x => if ∑ v, triangleVertexWeight (2 * k) v (x v) = 2 * (2 * k) ^ 2
          then upperTriangularBound (2 * k) x else 0) y) := F.mono _ _ y (equality_restricts_triangle_slice k) (equality_tensor_ne_zero _)
    _ ≤ F.val (placeTensor (upperTriangularBound (2 * k)) y) := val_min_weight_slice_le F (fun v => triangleVertexWeight (2 * k) v) _ _ hs y
    _ = _ := by
        rw [show F.val (placeTensor (upperTriangularBound (2 * k)) y) = _ from
          F.graphTensor triangleEndpoint (fun _ => Fin (2 * k + 1)) y]
        simp [Fin.sum_univ_three, triangleEndpoint]
        ring

end Shukta.ShiftedLatticeFiltration
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta.WeightedValuationExtension

theorem exists_le_weighted_average {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (f : Ω → ℝ) :
    ∃ ω, f ω ≤ ∑ ω, w ω * f ω := by
  obtain ⟨ω, hω⟩ := @Finite.exists_min _ _ _ (by by_contra!; simp at hw1) _ f
  refine ⟨ω, ?_⟩
  simpa [← sum_mul, hw1] using
    sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hω i) (hw i)

theorem le_floor_twice_pow_of_le_pow {k n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (h : (k : ℝ) ≤ x ^ n) :
    k ≤ ⌊2 * x⌋₊ ^ n := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · simp [Nat.cast_lt_one.1 (h.trans_lt (pow_lt_one₀ hx hx1 hn.ne'))]
  · exact_mod_cast h.trans
      (pow_le_pow_left₀ hx (by linarith [Nat.lt_floor_add_one (2 * x)] : x ≤ ⌊2 * x⌋₊) n)

theorem le_of_mul_le_add_const_log {x y a d : ℝ} (h : ∀ L : ℕ, L * x ≤ L * y + a + d * Real.log (L + 1)) :
    x ≤ y := by
  have hlim : Tendsto (fun L : ℕ => y + a / L + d * (Real.log (L + 1) / L)) atTop (𝓝 y) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat a).const_add y).add
      (((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul d)
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun L hL => ?_⟩)
  have : (0 : ℝ) < L := by exact_mod_cast hL
  field_simp
  linarith [h L]

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω]
  {F : TensorValuation P} {O : ThresholdClass} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Y : P ⊕ Z → Type} [∀ v, Fintype (Y v)]

omit [Nonempty P] in
/-- Some placement of a profile tensor has valuation bounded by the multiplicity-weighted average of its component valuations. -/
theorem exists_profile_val_le_weighted_sum (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, S j ≠ 0)
    {L : ℕ} (b : ι → Fin (L + 1)) : ∃ ω, F.val (placeTensor (push (Sum.elim id (σ ω)) (initialIndicatorProfile S b)) id) ≤
      ∑ j, ((b j : ℕ) + 1) * ∑ ω, w ω * F.val (placeTensor (S j) (Sum.elim id (σ ω))) := by
  obtain ⟨ω, hω⟩ := exists_le_weighted_average hw hw1
    fun ω => ∑ j, ((b j : ℕ) + 1) * F.val (placeTensor (S j) (Sum.elim id (σ ω)))
  refine ⟨ω, le_of_eq_of_le ?_ (hω.trans_eq ?_)⟩
  · rw [F.push', Function.id_comp, initialIndicatorProfile, mapGeneratedSubspace,
      F.tensorFamilyProd (fun k : (Σ j, Fin (b j + 1)) => S k.1) fun k => hS k.1, Fintype.sum_sigma]
    simp
  simp only [mul_sum, mul_left_comm (w _)]
  exact sum_comm

omit [DecidableEq ι] in
/-- A bound on the profile component valuation controls its product with an equality tensor through the placement weight. -/
theorem val_diagonal_mul_le_profile_bound {D : P → Type} [∀ p, Fintype (D p)] {U : (∀ p, D p) → ℚ} {m : ι → ℝ}
    (hm : ∀ j, 0 ≤ m j)
    {G Λ : ℝ} (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) (hΛ : 1 ≤ Λ) {L : ℕ} {b : ι → ℕ}
    (hU : F.val (placeTensor U id) ≤ ∑ j, (b j + 1) * m j) :
    F.val (placeTensor (tensorProductLocalFactorization (equalityTensor (A := Fin ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊) univ) U) id) ≤
      L * (G * Real.log Λ) + (G * Real.log 2 + ∑ j, m j) := by
  have hq : 0 < Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j := by
    have := zero_lt_one.trans_le hΛ
    positivity
  have hle := Nat.floor_le (mul_pos two_pos hq).le
  generalize ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊ = N at hle ⊢
  have := mul_nonneg h0.le (Real.log_nonneg one_le_two)
  have := Real.log_nonneg hΛ
  rcases N with _ | N
  · rw [show tensorProductLocalFactorization (equalityTensor (A := Fin 0) (univ : Finset P)) U = 0 from
      funext fun z => isEmptyElim (z (Classical.arbitrary P)).1, F.zero]
    linarith [sum_nonneg fun j (_ : j ∈ univ) => hm j,
      mul_nonneg L.cast_nonneg (mul_nonneg h0.le this)]
  have log_node_abs_le_sq : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 2 + L * Real.log Λ - ∑ j, b j * (m j / G) := by
    refine (Real.log_le_log (by positivity) hle).trans_eq ?_
    rw [Real.log_mul two_ne_zero hq.ne', Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_prod fun j _ => by positivity]
    simp [Real.log_exp, add_sub_assoc]
  have hDiagonalProductValLe := F.val_tensor_mul_le_add (equalityTensor (A := Fin (N + 1)) (univ : Finset P)) U id
  rw [F.toActionUnit, Fintype.card_fin] at hDiagonalProductValLe
  have := mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)))
  have := mul_le_mul_of_nonneg_left log_node_abs_le_sq h0.le
  simp only [mul_sub, mul_add, mul_sum, mul_div_cancel₀ _ h0.ne', mul_left_comm G] at this
  simp only [add_mul, sum_add_distrib, one_mul] at hU
  linarith

/-- A realizing valuation bounds its normalized exponential by the sum of exponentials of weighted pullback values of the approximating summands. -/
theorem exp_val_le_sum_exp_weighted_vals (hF : F.dist_bound_of_difference_entropy O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {B : (∀ p, X p) → ℚ}
    (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j) ∧ S j ≠ 0)
    (h : IsAsymptoticApproxRestriction O (push Sum.inl B) (∑ j, S j)) {G : ℝ}
    (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) : Real.exp (F.val (placeTensor B id) / G) ≤
      ∑ j, Real.exp ((∑ ω, w ω * F.val (placeTensor (S j) (Sum.elim id (σ ω)))) / G) := by
  set m : ι → ℝ := fun j => ∑ ω, w ω * F.val (placeTensor (S j) (Sum.elim id (σ ω)))
  have hm j : 0 ≤ m j := sum_nonneg fun ω _ => mul_nonneg (hw ω) (F.entropyProfile_nonneg _)
  have hι : Nonempty ι := by
    by_contra!
    rw [univ_eq_empty, sum_empty] at h
    exact hB (funext fun x => by simpa [push] using congrFun (eq_zero_of_approx_zero h) fun _ => x)
  set Λ := ∑ j, Real.exp (m j / G)
  have hc j : 1 ≤ Real.exp (m j / G) := Real.one_le_exp (div_nonneg (hm j) h0.le)
  have hΛ : 1 ≤ Λ :=
    (hc (Classical.arbitrary ι)).trans
      (single_le_sum (fun j _ => zero_le_one.trans (hc j)) (mem_univ _))
  refine (Real.exp_le_exp.2 ((div_le_iff₀ h0).2 ?_)).trans_eq
    (Real.exp_log (zero_lt_one.trans_le hΛ))
  refine le_of_mul_le_add_const_log (a := G * Real.log 2 + ∑ j, m j) (d := F.g id * Fintype.card ι)
    fun L => ?_
  choose ω hω using exists_profile_val_le_weighted_sum (F := F) (σ := σ) (L := L) hw hw1 fun j => (hS j).2
  let N (b : ι → Fin (L + 1)) := ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ (b j : ℕ))⌋₊
  have hScalarNeZero : 0 < N 0 := Nat.floor_pos.2 (by simp; nlinarith [one_le_pow₀ (n := L) hΛ])
  have : Nonempty (Fin (N 0)) := ⟨⟨0, hScalarNeZero⟩⟩
  have statusFlagWeight b := val_diagonal_mul_le_profile_bound (L := L) hm hG h0 hΛ (hω b)
  have := (hF.le' (profile_direct_sum_integral (fun j => (hS j).1) N fun b => σ (ω b))
    ((IsIntegralRestriction.component_restricts_direct_sum _ 0).transportData.target_ne_zero (tensor_mul_ne_zero (equality_tensor_ne_zero _) (push_tensor_ne_zero (tensor_family_prod_ne_zero
      fun k : (Σ j, Fin ((0 : ι → Fin (L + 1)) j + 1)) => (hS k.1).2) _)))
    (approx_power_by_profile_direct_sum hB hS h L (fun n hn b => le_floor_twice_pow_of_le_pow hn (by positivity) (card_profile_fiber_le hc n L b))
      fun b => σ (ω b)) id).trans
    (F.elim_defect_add_score_le_entropy _ id ((F.entropyProfile_nonneg _).trans (statusFlagWeight 0)) statusFlagWeight)
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  linarith

end Shukta.WeightedValuationExtension
end
end

section
@[expose] public section

open Finset

namespace Shukta.WeightedValuationExtension
open TensorValuationExtension

theorem sum_eq_sum_subtype_of_support {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure MirrorKernelPackage (P Z Ω : Type) [Fintype Ω] where
  O : ThresholdClass
  F : TensorValuation P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.dist_bound_of_difference_entropy O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace MirrorKernelPackage
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : MirrorKernelPackage P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (placeTensor B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (slopeMoment D.F D.w D.σ (placeTensor T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem mirror_scale_pos : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.triple_valuation_exponent_nonneg _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem base_exp_val_pos (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem base_exp_val_tensor_mul {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensorProductLocalFactorization B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem lower_root_zero_eq_one : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem mirror_size_eq_exp_of_ne_zero {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (slopeMoment D.F D.w D.σ (placeTensor T id) / D.G) :=
  if_neg h

theorem mirror_size_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem mirror_size_le_of_resolution {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : SpectralResolution S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.lower_root_zero_eq_one.trans_le (D.mirror_size_nonneg T)
  rw [D.mirror_size_eq_exp_of_ne_zero hS, D.mirror_size_eq_exp_of_ne_zero (h.target_ne_zero hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.mirror_scale_pos]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.pullbackTensorValuation _).transportData h id) (D.nonneg ω)

theorem mirror_size_tensor_mul (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensorProductLocalFactorization S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show tensorProductLocalFactorization (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, lower_root_zero_eq_one]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show tensorProductLocalFactorization S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, lower_root_zero_eq_one]
  rw [D.mirror_size_eq_exp_of_ne_zero (tensor_mul_ne_zero hS hT), D.mirror_size_eq_exp_of_ne_zero hS, D.mirror_size_eq_exp_of_ne_zero hT, weighted_pullback_tensor_mul _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem average_val_inl_eq (x : HasInjectiveSlotPlacement P) : slopeMoment D.F D.w D.σ (placeTensor x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem mirror_size_push_inl_eq {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.mirror_size_eq_exp_of_ne_zero (push_tensor_ne_zero h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((weighted_pullback_push D.F D.σ (placeTensor B Sum.inl)).trans (D.average_val_inl_eq (placeTensor B id)))

/-- The tensor is a finite sum of integral tensors whose mirror sizes total at most the budget. -/
def HasIntegralSumBudget (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem HasIntegralSumBudget.self (h : Integral T) : D.HasIntegralSumBudget T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem HasIntegralSumBudget.mono (h : D.HasIntegralSumBudget T r) (hr : r ≤ r') : D.HasIntegralSumBudget T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem HasIntegralSumBudget.entropyProfile_nonneg (h : D.HasIntegralSumBudget T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.mirror_size_nonneg _).trans hs

theorem HasIntegralSumBudget.preserves_integrality (h : D.HasIntegralSumBudget T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem HasIntegralSumBudget.add (h : D.HasIntegralSumBudget T r) (h' : D.HasIntegralSumBudget T' r') : D.HasIntegralSumBudget (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem HasIntegralSumBudget.of_coordinate_restriction (h : D.HasIntegralSumBudget T r) (hW : IsIntegralRestriction W T) : D.HasIntegralSumBudget W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => applyLocalMatrices (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => IsIntegralRestriction.preserves_integrality ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.mirror_size_le_of_resolution ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, apply_local_matrices_sum]

protected theorem HasIntegralSumBudget.tensorProductLocalFactorization (h : D.HasIntegralSumBudget T r) (hW : Integral W) :
    D.HasIntegralSumBudget (tensorProductLocalFactorization T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => tensorProductLocalFactorization (S j) W, funext fun z => ?_, fun j => (hi j).tensorProductLocalFactorization hW, ?_⟩
  · simp [tensorProductLocalFactorization, sum_mul]
  · simpa [mirror_size_tensor_mul, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.mirror_size_nonneg W)

variable [Nonempty P]

theorem HasIntegralSumBudget.le {B : (∀ p, X p) → ℚ} (h : D.HasIntegralSumBudget T r) (hB : B ≠ 0)
    (hle : IsAsymptoticApproxRestriction D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [sum_eq_sum_subtype_of_support _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [sum_eq_sum_subtype_of_support (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.lower_root_zero_eq_one)] at hs
  refine (exp_val_le_sum_exp_weighted_vals (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.mirror_scale_pos).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.mirror_size_eq_exp_of_ne_zero j.2).symm

theorem HasIntegralSumBudget.add_approx_restrictions {S S' : (∀ v, Y'' v) → ℚ} (h : D.HasIntegralSumBudget T r) (h' : D.HasIntegralSumBudget W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : IsAsymptoticApproxRestriction D.O S T) (hS' : IsAsymptoticApproxRestriction D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, IsAsymptoticApproxRestriction D.O (S + S') U ∧ D.HasIntegralSumBudget U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, hResolveTFromLift⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, IsIntegralRestriction T₁ T ∧ SpectralResolution T T₁ :=
    ⟨_, IsIntegralRestriction.subtractProfiles (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (IsIntegralRestriction.sub' (fun v y => (y, w₀ v)) fun y => by simp).transportData⟩
  obtain ⟨W₁, hW₁, hResolveWFromLift⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, IsIntegralRestriction W₁ W ∧ SpectralResolution W W₁ :=
    ⟨_, IsIntegralRestriction.subtractProfiles (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (IsIntegralRestriction.sub' (fun v y => (t₀ v, y)) fun y => by simp).transportData⟩
  have hSummandIntegrality := hT₁.preserves_integrality h.preserves_integrality
  have hSuccessorLiftShearMatched := hW₁.preserves_integrality h'.preserves_integrality
  obtain ⟨R, hR, hBlockRestrictions⟩ := exists_direct_sum_decomposition fun b => cond b T₁ W₁
  refine ⟨coordinateProduct fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using IsAsymptoticApproxRestriction.sum_restricts_direct_sum (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨hSuccessorLiftShearMatched, hResolveWFromLift.target_ne_zero hW⟩, hSummandIntegrality, hResolveTFromLift.target_ne_zero hT⟩)
      (Bool.forall_bool.2 ⟨hS'.of_restriction_right hSuccessorLiftShearMatched hResolveWFromLift, hS.of_restriction_right hSummandIntegrality hResolveTFromLift⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.of_coordinate_restriction ((hBlockRestrictions true).trans hT₁)).add (h'.of_coordinate_restriction ((hBlockRestrictions false).trans hW₁))

end MirrorKernelPackage

end Shukta.WeightedValuationExtension
end
end

section
@[expose] public section

open Finset

namespace Shukta.WeightedValuationExtension.MirrorKernelPackage
open TensorValuationExtension

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : MirrorKernelPackage P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

/-- The tensor satisfies an integral sum budget after reduction with a nonzero integral base tensor and rescaling by its mirror size. -/
def HasStabilizedSumBudget (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ IsAsymptoticApproxRestriction D.O (tensorProductLocalFactorization (push Sum.inl B) U) T ∧ D.HasIntegralSumBudget T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem HasStabilizedSumBudget.mono (h : D.HasStabilizedSumBudget U r) (hr : r ≤ r') : D.HasStabilizedSumBudget U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.base_exp_val_pos B])⟩

omit [∀ v, Fintype (Y v)] in
theorem HasStabilizedSumBudget.entropyProfile_nonneg (h : D.HasStabilizedSumBudget U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.base_exp_val_pos B)).1 hP.entropyProfile_nonneg

variable [Nonempty P]

theorem HasStabilizedSumBudget.transportData {W : (∀ v, Y' v) → ℚ} (h : D.HasStabilizedSumBudget U r) (hW : SpectralResolution W U) : D.HasStabilizedSumBudget W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    IsAsymptoticApproxRestriction.of_restriction_left hP.preserves_integrality ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization hW) hT, hP⟩

/-- Every rational tensor is mutually reducible with an integral tensor by spectral resolutions. -/
theorem exists_integral_resolution_equiv {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ SpectralResolution T T' ∧ SpectralResolution T' T := by
  obtain ⟨q, hq, hT⟩ := exists_pos_nat_smul_integral T
  refine ⟨_, hT, ?_, SpectralResolution.smul _ T⟩
  simpa [hq.ne'] using SpectralResolution.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem HasStabilizedSumBudget.self (U : (∀ v, Y v) → ℚ) : D.HasStabilizedSumBudget U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := exists_integral_resolution_equiv U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).tensorProductLocalFactorization hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    IsAsymptoticApproxRestriction.of_tensor_restriction hI ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization h),
    (HasIntegralSumBudget.self hI).mono (le_of_eq ?_)⟩
  rw [D.mirror_size_tensor_mul, D.mirror_size_push_inl_eq one_ne_zero, (D.mirror_size_le_of_resolution h').antisymm (D.mirror_size_le_of_resolution h), mul_comm]

theorem HasStabilizedSumBudget.add (h : D.HasStabilizedSumBudget U r) (h' : D.HasStabilizedSumBudget U' r') : D.HasStabilizedSumBudget (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.entropyProfile_nonneg)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.entropyProfile_nonneg)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', hReindexedWeightCondition, hT', hP'⟩ := h'
  have hTargetNonzero : T ≠ 0 := fun e => tensor_mul_ne_zero (push_tensor_ne_zero h0 _) hU (eq_zero_of_approx_zero (e ▸ hT))
  have hTransformedNeZero : T' ≠ 0 := fun e => tensor_mul_ne_zero (push_tensor_ne_zero hReindexedWeightCondition _) hU' (eq_zero_of_approx_zero (e ▸ hT'))
  obtain ⟨V, hV, hSumResultsCompatible⟩ := (hP.tensorProductLocalFactorization (hB'.push Sum.inl)).add_approx_restrictions (hP'.tensorProductLocalFactorization (hB.push Sum.inl))
    (tensor_mul_ne_zero hTargetNonzero (push_tensor_ne_zero hReindexedWeightCondition _)) (tensor_mul_ne_zero hTransformedNeZero (push_tensor_ne_zero h0 _))
    (S := tensorProductLocalFactorization (push Sum.inl (tensorProductLocalFactorization B B')) U) (S' := tensorProductLocalFactorization (push Sum.inl (tensorProductLocalFactorization B B')) U')
    (IsAsymptoticApproxRestriction.of_restriction_left (hP.preserves_integrality.tensorProductLocalFactorization (hB'.push _)) (SpectralResolution.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.tensorProductLocalFactorization _ (hB'.push Sum.inl)))
    (IsAsymptoticApproxRestriction.of_restriction_left (hP'.preserves_integrality.tensorProductLocalFactorization (hB.push _)) (SpectralResolution.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.tensorProductLocalFactorization _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, tensorProductLocalFactorization B B', _, inferInstance, V, hB.tensorProductLocalFactorization hB',
    tensor_mul_ne_zero h0 hReindexedWeightCondition, ?_, hSumResultsCompatible.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [tensorProductLocalFactorization, mul_add]
  · rw [D.mirror_size_push_inl_eq h0, D.mirror_size_push_inl_eq hReindexedWeightCondition, D.base_exp_val_tensor_mul h0 hReindexedWeightCondition]; ring

theorem HasStabilizedSumBudget.tensor_mul_left_budget (h : D.HasStabilizedSumBudget U r) (W : (∀ v, Y' v) → ℚ) :
    D.HasStabilizedSumBudget (tensorProductLocalFactorization W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', hResolveIntegralW⟩ := exists_integral_resolution_equiv W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    IsAsymptoticApproxRestriction.of_restriction_left (hP.preserves_integrality.tensorProductLocalFactorization hW') ((SpectralResolution.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold tensorProductLocalFactorization; ring).trans
    ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization hWW')) (hT.tensorProductLocalFactorization _ hW'), (hP.tensorProductLocalFactorization hW').mono (le_of_eq ?_)⟩
  rw [(D.mirror_size_le_of_resolution hResolveIntegralW).antisymm (D.mirror_size_le_of_resolution hWW')]; ring

/-- Cancelling a nonzero base tensor divides the stabilized budget by its exponential valuation. -/
theorem HasStabilizedSumBudget.cancel_base_tensor_budget {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.HasStabilizedSumBudget (tensorProductLocalFactorization (push Sum.inl T) U) r) : D.HasStabilizedSumBudget U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', hResolveIntegralT⟩ := exists_integral_resolution_equiv T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have hReindexedWeightCondition : T' ≠ 0 := hTT'.target_ne_zero h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.mirror_size_push_inl_eq hReindexedWeightCondition, ← D.mirror_size_push_inl_eq h0,
      (D.mirror_size_le_of_resolution (hResolveIntegralT.push _)).antisymm (D.mirror_size_le_of_resolution (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, tensorProductLocalFactorization B T', _, inferInstance, S, hB.tensorProductLocalFactorization hT',
    tensor_mul_ne_zero hB0 hReindexedWeightCondition, IsAsymptoticApproxRestriction.of_restriction_left hP.preserves_integrality
    ((SpectralResolution.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization ((hResolveIntegralT.push _).tensorProductLocalFactorization (SpectralResolution.reductionChain_refl _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.base_exp_val_tensor_mul hB0 hReindexedWeightCondition, hφ]; field_simp [(D.base_exp_val_pos T).ne']

theorem HasStabilizedSumBudget.tensor_budget_of_reduction {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : IsAsymptoticApproxRestriction D.O S T)
    (h : D.HasStabilizedSumBudget (tensorProductLocalFactorization T U) r) : D.HasStabilizedSumBudget (tensorProductLocalFactorization S U) r := by
  obtain ⟨U₁, hU₁, hResolveUFromIntegral, hResolveIntegralU⟩ := exists_integral_resolution_equiv U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := IsAsymptoticApproxRestriction.of_restriction_left hP.preserves_integrality (((SpectralResolution.reductionChain_refl T).tensorProductLocalFactorization ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization hResolveIntegralU)).trans
    (SpectralResolution.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, IsAsymptoticApproxRestriction.of_restriction_left hP.preserves_integrality ((SpectralResolution.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((SpectralResolution.reductionChain_refl S).tensorProductLocalFactorization ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization hResolveUFromIntegral)))
    ((hST.tensorProductLocalFactorization _ ((hB.push Sum.inl).tensorProductLocalFactorization hU₁)).trans hP.preserves_integrality h2), hP⟩

theorem HasStabilizedSumBudget.one_le_of_nonzero_evaluation (h : D.HasStabilizedSumBudget (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.base_exp_val_pos B)).1 (hP.le h0 (IsAsymptoticApproxRestriction.of_restriction_left hP.preserves_integrality
    (SpectralResolution.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : TensorRestrictionTheory.FiniteAlphabetTensor ℚ (P ⊕ Z)) : ℝ := sInf {r | D.HasStabilizedSumBudget U.f r}

variable {D} {A A' : TensorRestrictionTheory.FiniteAlphabetTensor ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem nu_le_of_approx (h : D.HasStabilizedSumBudget A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => HasStabilizedSumBudget.entropyProfile_nonneg hr⟩ h

theorem le_mirror_gauge (h : ∀ r', D.HasStabilizedSumBudget A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, HasStabilizedSumBudget.self A.f⟩ h

theorem gauge_le_mul_of_budget_transfer {c : ℝ} (hc : 0 < c) (h : ∀ r, D.HasStabilizedSumBudget A.f r → D.HasStabilizedSumBudget A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (le_mirror_gauge fun r hr => (div_le_iff₀' hc).2 (nu_le_of_approx (h r hr)))

theorem nu_is_subadditive_monotone : TensorRestrictionTheory.IsTensorValuation D.ν where
  mono S T H := le_mirror_gauge fun r hr => nu_le_of_approx (hr.transportData H)
  add X _ F G := sub_le_iff_le_add.1 (le_mirror_gauge fun r hr =>
    sub_le_comm.1 (le_mirror_gauge fun r' hr' => sub_le_iff_le_add'.2 (nu_le_of_approx (hr.add hr'))))
  zero X _ := le_antisymm (nu_le_of_approx ((HasStabilizedSumBudget.self 0).mono D.lower_root_zero_eq_one.le)) (le_mirror_gauge fun _ hr => hr.entropyProfile_nonneg)

theorem mirror_gauge_one : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.mirror_size_eq_exp_of_ne_zero (by exact one_ne_zero), weighted_pullback_one]; simp
  exact le_antisymm (nu_le_of_approx (hu ▸ HasStabilizedSumBudget.self _)) (le_mirror_gauge fun _ hr => hr.one_le_of_nonzero_evaluation)

end Shukta.WeightedValuationExtension.MirrorKernelPackage
end
end

section
@[expose] public section

open Finset

namespace Shukta.WeightedValuationExtension.MirrorKernelPackage
open TensorValuationExtension TensorRestrictionTheory

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : MirrorKernelPackage P Z Ω)

private theorem tensor_push_ne_zero {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : Shukta.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [Shukta.push] using congrFun e fun _ => t)

theorem exists_constrained_spectral_point : ∃ ψ : FiniteAlphabetTensor ℚ (P ⊕ Z) → ℝ, CoordinateSubspace ψ ∧
    (∀ W : FiniteAlphabetTensor ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : HasInjectiveSlotPlacement P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (ofFiniteTensor (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : FiniteAlphabetTensor ℚ (P ⊕ Z), IsAsymptoticApproxRestriction D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (nu_is_subadditive_monotone (D := D)).finiteCoordinateSubmodule (mirror_gauge_one (D := D))
    ({r | ∃ W : FiniteAlphabetTensor ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : HasInjectiveSlotPlacement P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, ofFiniteTensor (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : FiniteAlphabetTensor ℚ (P ⊕ Z), IsAsymptoticApproxRestriction D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact gauge_le_mul_of_budget_transfer (by rw [MirrorKernelPackage.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.transportData (SpectralResolution.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).tensor_mul_left_budget W.f
    · rw [← le_inv_mul_iff₀ (D.base_exp_val_pos _)]
      exact gauge_le_mul_of_budget_transfer (inv_pos.2 (D.base_exp_val_pos _)) fun r h =>
        (HasStabilizedSumBudget.cancel_base_tensor_budget (tensor_push_ne_zero x.y hx) (h.transportData (SpectralResolution.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).transportData
            (SpectralResolution.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact gauge_le_mul_of_budget_transfer one_pos fun r h => by rw [one_mul]; exact h.tensor_budget_of_reduction hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, MirrorKernelPackage.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem exists_dominated_extension_finite : ∃ G : TensorValuation (P ⊕ Z), G.dist_bound_of_difference_entropy D.O ∧ G.pullbackTensorValuation Sum.inl = D.F ∧
    ∀ x, G.val x ≤ slopeMoment D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, hIndexedEstimate⟩ := D.exists_constrained_spectral_point
  obtain ⟨F, hCarrylessLineUniform⟩ := TensorValuation.exists_valuation_log_spectrum hψ
  have up : ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), D.G * F.val x ≤ slopeMoment D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (weighted_pullback_nonneg _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensor_push_ne_zero y hT)
    have h2 := hu (ofFiniteTensor (push y T)) (tensor_push_ne_zero y hT)
    rw [MirrorKernelPackage.u, if_neg (tensor_push_ne_zero y hT)] at h2
    rw [hCarrylessLineUniform, ← weighted_pullback_push]
    exact (le_div_iff₀' D.mirror_scale_pos).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.one_le_of_nonzero_evaluation _ t ht))).2 h2)
  refine ⟨F.scaleFiltration D.G D.mirror_scale_pos.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.mirror_scale_pos.le
    cases isEmpty_or_nonempty V
    · rw [F.val_eq_zero_of_constant_placement S y fun u => isEmptyElim u, F.val_eq_zero_of_constant_placement T y fun u => isEmptyElim u]
    rw [hCarrylessLineUniform, hCarrylessLineUniform]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensor_push_ne_zero y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.one_le_of_nonzero_evaluation _ t ht)) (hIndexedEstimate _ _ (h.push y))
  have ext : ∀ A B : TensorValuation P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.average_val_inl_eq x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.mirror_scale_pos.le (F.entropyProfile_nonneg _))
  have hExpValLeWitness := hF (placeTensor T y) hT
  show _ ≤ D.G * F.val (placeTensor T (Sum.inl ∘ y))
  rw [hCarrylessLineUniform, ← div_le_iff₀' D.mirror_scale_pos, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hExpValLeWitness)]
  exact hExpValLeWitness

end Shukta.WeightedValuationExtension.MirrorKernelPackage
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω] {F : TensorValuation P} {O : ThresholdClass} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type}
  [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

end

/-- A tensor valuation extends to added sites under the same admissibility condition and is bounded by the weighted average of the pullbacks. -/
theorem TensorValuation.exists_average_val_extension {P Z Ω : Type} [Fintype Ω] (F : TensorValuation P) (O : ThresholdClass)
    (hF : F.dist_bound_of_difference_entropy O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.dist_bound_of_difference_entropy O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h1, h2⟩ := TensorValuationExtension.exists_realizing_extension_empty_base F σ hw1
    exact ⟨G, hG O hF, h1, h2⟩
  · have h𝒞 : TensorValuationExtension.HasFiniteWeightedExtensions w fun H => H.dist_bound_of_difference_entropy O :=
      ⟨fun f h => h.pullbackTensorValuation f,
        fun F' σ' hF' => WeightedValuationExtension.MirrorKernelPackage.exists_dominated_extension_finite ⟨O, F', w, σ', hF', hw, hw1⟩⟩
    obtain ⟨G, hG, h1, h2⟩ := h𝒞.exists_extension_of_finite_extensions F σ hF
    exact ⟨G, hG O fun _ h => h, h1, h2⟩

end Shukta
end
end

section
@[expose] public section

open Finset

namespace Shukta.RoutedStatusCoordinate.GridCoordinateGeometry

theorem sum_div_nat_sub_telescope {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : TensorValuation P) {g m h : ℕ} {κ : ℝ} (ι : IsScaledIntegral m → P) (Φ : EuclideanPlane → P)

def HasCycleDecomposition : Prop :=
  ∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def IsReductionCompatible (κ : ℝ) : Prop :=
  ∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (gridPointPosition p)| ≤ κ

/-- Measures a grid distance-drop shortfall or a classwise gain from width and alphabet changes. -/
noncomputable def distanceDefect (s : GridCell (2 * m * h)) (l : CellLeg) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (cellCenter s)) (ι (target (shiftedMeet s) l)) -
      F.d (Φ (edgeMidpoint (cellEdge s l))) (ι (target (shiftedMeet s) l)))

variable {F Φ}

theorem HasCycleDecomposition.dist_center_side_image_le (hΦ : HasCycleDecomposition F Φ) (s : GridCell g) (l : CellLeg) :
    F.d (Φ (cellCenter s)) (Φ (edgeMidpoint (cellEdge s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_grid_center_coord_le_two s) (abs_grid_edge_coord_le_two _)).trans_eq ?_
  rw [grid_center_position_eq s i, grid_side_point_eq, l1_axis_point_dist_eq_abs_sub]
  cases b <;> simp [grid_mid_sub_left_boundary, grid_mid_sub_right_boundary]

theorem HasCycleDecomposition.defect_le_of_distance_drop (hΦ : HasCycleDecomposition F Φ) (s : GridCell (2 * m * h)) (i : Fin 2) (b : Bool) :
    distanceDefect F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (toRealCoordinates i (gridBoundaryCoord (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (shiftedMeet s) (i, b))) -
        F.d (Φ (toRealCoordinates i (gridBoundaryCoord (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (shiftedMeet s) (i, b)))) := by
  have k (b' : Bool) := (F.valuation_dist_triangle _ (Φ (cellCenter s)) (ι (target (shiftedMeet s) (i, b)))).trans
    (add_le_add ((F.tensor_distance_comm _ _).trans_le (hΦ.dist_center_side_image_le s (i, b'))) le_rfl)
  have hZeroIndexInstance := k false
  have hIntersectionComparison := k true
  unfold distanceDefect
  cases b <;> simp only [grid_side_point_eq, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at hZeroIndexInstance hIntersectionComparison ⊢ <;>
    linarith

variable {ι}

/-- The sum of directional defects along a grid row is controlled by the coarse mesh error and the distance approximation error. -/
theorem HasCycleDecomposition.sum_axis_defect_le (hΦ : HasCycleDecomposition F Φ) (hι : IsReductionCompatible F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, distanceDefect F ι Φ (evalTaggedShiftedGadget i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (toRealCoordinates i (gridBoundaryCoord (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (evalTaggedShiftedGadget i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : distanceDefect F ι Φ (evalTaggedShiftedGadget i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [grid_index_at_axis, grid_index_at_reverse_axis, coarse_grid_index_along_axis] using hΦ.defect_le_of_distance_drop ι (evalTaggedShiftedGadget i x r) i b
  have hCoarseBlockDistDrop (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := coarse_target_signed_dist_drop_ge hm i b a r
    have hLimitModelEquiv {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (abs_axis_point_coord_le_two i (abs_grid_boundary_le_two hn) (abs_grid_midpoint_le_two r)) (target (evalTaggedShiftedGadget i a r.divNat) (i, b))
    have n0 := hLimitModelEquiv (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := hLimitModelEquiv (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_div_nat_sub_telescope, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => hCoarseBlockDistDrop a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have hFirstDerivedBound : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

/-- The total grid defect is bounded by the sum of the row estimates over both axes and directions. -/
theorem HasCycleDecomposition.sum_grid_defect_le (hΦ : HasCycleDecomposition F Φ) (hι : IsReductionCompatible F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : GridCell (2 * m * h), ∑ l, distanceDefect F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sum_grid_eq_sum_along_axis i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.sum_axis_defect_le hι hm i b r).trans_eq (by simp)

theorem IsReductionCompatible.abs_image_target_dist_sub_one_le (hι : IsReductionCompatible F ι Φ κ) (s : GridCell (2 * m * h)) (l : CellLeg) :
    |F.d (Φ (cellCenter s)) (ι (target (shiftedMeet s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (abs_grid_center_coord_le_two s) _) (abs_center_target_dist_sub_one_le s l))

theorem IsReductionCompatible.dist_boundary_image_le (hι : IsReductionCompatible F ι Φ κ) (e : HeckeAnalyticTransfer (2 * m * h)) :
    F.d (Φ (edgeMidpoint (boundaryToEdge e))) (ι (routedSlotOf (coarsenBoundary e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (abs_grid_edge_coord_le_two (boundaryToEdge e)) (routedSlotOf (coarsenBoundary e)))).1
  linarith [dist_refined_coarse_boundary_le e]

end Shukta.RoutedStatusCoordinate.GridCoordinateGeometry
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

variable {P V V' : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (U v)]

def TensorValuation.IsReductionCompatible (F : TensorValuation P) (x : (∀ v, X v) → ℚ) (y : V → P) (θ δ h s : ℝ) : Prop :=
  ∃ (D : (∀ v, X v) → ℚ) (Z : (∀ v, X v) → ℤ),
    (∀ z, |θ * x z - D z - Z z| ≤ δ) ∧ (∀ z, |(D z : ℝ)| ≤ h) ∧ F.val (placeTensor D y) ≤ s

namespace TensorValuation.IsReductionCompatible

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem mono (H : F.IsReductionCompatible x y θ δ h s) {δ' h' s' : ℝ} (hδ : δ ≤ δ') (hh : h ≤ h')
    (hs : s ≤ s') : F.IsReductionCompatible x y θ δ' h' s' :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, fun z => (h1 z).trans hδ, fun z => (h2 z).trans hh, h3.trans hs⟩

theorem entropyProfile_nonneg (H : F.IsReductionCompatible x y θ δ h s) : 0 ≤ s :=
  let ⟨_, _, _, _, h3⟩ := H; (F.entropyProfile_nonneg _).trans h3

/-- Substitutes coordinates by compatible local maps, including the assembly of the extended tensor coordinates from their component tuples. -/
theorem coordinateSubstitution [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (f : V → V')
    {y : V' → P} (H : F.IsReductionCompatible x (y ∘ f) θ δ h s) {S : (∀ v, X' v) → ℚ} (r : ∀ v, X' (f v) → X v)
    (hS : ∀ z, S z = x fun v => r v (z (f v))) : F.IsReductionCompatible S y θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨fun z => D fun v => r v (z (f v)), fun z => Z fun v => r v (z (f v)),
    fun z => by rw [hS]; exact h1 _, fun z => h2 _, le_trans ?_ h3⟩
  exact F.val_le_of_weighted_reindex f _ D (fun _ _ => 1) r (fun z => by simp) y

theorem subtractProfiles (H : F.IsReductionCompatible x y θ δ h s) {S : (∀ v, Y v) → ℚ} (r : ∀ v, Y v → X v)
    (hS : ∀ z, S z = x fun v => r v (z v)) : F.IsReductionCompatible S y θ δ h s :=
  coordinateSubstitution (y := y) id H r hS

theorem approx_of_tensor_push [Fintype V'] [DecidableEq V'] (f : V → V') {y : V' → P} (t : ∀ v, X v)
    (H : F.IsReductionCompatible (Shukta.push f x) y θ δ h s) : F.IsReductionCompatible x (y ∘ f) θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  let fill : (∀ v, X v) → V' → ∀ v, X v := fun z v' v => if f v = v' then z v else t v
  refine ⟨fun z => D (fill z), fun z => Z (fill z),
    fun z => by simpa [Shukta.push, fill] using h1 (fill z), fun z => h2 _, ?_⟩
  rw [← F.push']
  refine (F.transportData (SpectralResolution.sub' (fun v' w => fill w v') fun w => ?_) y).trans h3
  simp only [Shukta.push, fill]
  congr 1; funext v' v
  by_cases statusFlagWeight : f v = v' <;> simp [statusFlagWeight]

theorem move (H : F.IsReductionCompatible x y θ δ h s) {N r : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N)
    (y' : V → P) (hr : 0 ≤ r) (hy : ∀ v, F.d (y v) (y' v) ≤ r) :
    F.IsReductionCompatible x y' θ δ h (s + r * N) :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, h1, h2, (F.val_le_of_placement_dist_le ((placeTensor D y).has_log_support_bound_ambient.mono hN) y' hr hy).trans (by linarith)⟩

theorem tensorProductLocalFactorization (H : F.IsReductionCompatible x y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.IsReductionCompatible (Shukta.tensorProductLocalFactorization x b) y θ (δ * β) (h * β) (s + F.val (placeTensor b y)) := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  choose n hn using hb
  obtain rfl := funext hn
  refine ⟨Shukta.tensorProductLocalFactorization D _, fun z => Z (fun v => (z v).1) * n (fun v => (z v).2), fun z => ?_,
    fun z => ?_, (F.val_tensor_mul_le_add D _ y).trans (by linarith)⟩
  · have e := h1 fun v => (z v).1
    simp only [Shukta.tensorProductLocalFactorization, Rat.cast_mul, Int.cast_mul, Rat.cast_intCast]
    rw [← mul_assoc, ← sub_mul, ← sub_mul, abs_mul]
    exact mul_le_mul e (by simpa using hβ fun v => (z v).2) (abs_nonneg _) ((abs_nonneg _).trans e)
  · simp only [Shukta.tensorProductLocalFactorization, Rat.cast_mul, abs_mul]
    exact mul_le_mul (h2 _) (hβ _) (abs_nonneg _) ((abs_nonneg _).trans (h2 fun v => (z v).1))

omit [∀ v, Fintype (U v)] in
private theorem abs_sign_transform_error_le (A : ∀ v, U v → X v → SignType) (u : ∀ v, U v)
    {E : (∀ v, X v) → ℝ} (hE : ∀ z, |E z| ≤ δ) :
    |∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * E z| ≤ Fintype.card (∀ v, X v) * δ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hz : ∀ z : ∀ v, X v, |(∏ v, (A v (u v) (z v) : ℝ)) * E z| ≤ δ := fun z => by
    rw [abs_mul, Finset.abs_prod]
    refine (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
      fun v _ => ?_)).trans (hE z)
    rcases A v (u v) (z v) with _ | _ | _ <;> simp
  simpa using sum_le_card_nsmul univ _ δ fun z _ => hz z

omit [∀ v, Fintype (U v)] in
private theorem cast_sign_transform_apply (A : ∀ v, U v → X v → SignType) (T : (∀ v, X v) → ℚ)
    (u : ∀ v, U v) :
    (applySignMatrices A T u : ℝ) = ∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * T z := by
  have hc : ∀ s : SignType, ((s : ℚ) : ℝ) = s := fun s => by cases s <;> simp
  push_cast [Shukta.applySignMatrices, Shukta.applyLocalMatrices, hc]
  rfl

theorem applySignMatrices (H : F.IsReductionCompatible x y θ δ h s) (A : ∀ v, U v → X v → SignType) :
    F.IsReductionCompatible (Shukta.applySignMatrices A x) y θ (Fintype.card (∀ v, X v) * δ) (Fintype.card (∀ v, X v) * h)
      s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨Shukta.applySignMatrices A D, fun u => ∑ z, (∏ v, (A v (u v) (z v) : ℤ)) * Z z, fun u => ?_,
    fun u => by rw [cast_sign_transform_apply]; exact abs_sign_transform_error_le A u h2,
    (F.transportData ⟨_, fun _ => rfl⟩ y).trans h3⟩
  refine (le_of_eq ?_).trans (abs_sign_transform_error_le A u h1)
  congr 1
  rw [cast_sign_transform_apply, cast_sign_transform_apply, mul_sum]
  push_cast [SignType.intCast_cast]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  congr 1; ext; ring

theorem joinVal {ι : Type} [Fintype ι] {T : ι → (∀ v, X v) → ℚ} {a : ι → ℝ}
    (H : ∀ j, F.IsReductionCompatible (T j) y (a j) δ h s) (hs : 0 ≤ s) {acc : ℝ} {Z₀ : (∀ v, X v) → ℤ}
    (hx : ∀ z, |θ * x z - ∑ j, a j * T j z - Z₀ z| ≤ acc) :
    F.IsReductionCompatible x y θ (acc + Fintype.card ι * δ) (Fintype.card ι * h)
      (s + F.g y * Real.log (Fintype.card ι)) := by
  choose D Z h1 h2 h3 using H
  refine ⟨∑ j, D j, Z₀ + ∑ j, Z j, fun z => ?_, fun z => ?_, ?_⟩
  · calc _ = |(θ * x z - ∑ j, a j * T j z - Z₀ z) + ∑ j, (a j * T j z - D j z - Z j z)| := by
          congr 1
          push_cast [Finset.sum_apply, Pi.add_apply, sum_sub_distrib]
          ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hx z) ((abs_sum_le_sum_abs _ _).trans
          (by simpa using sum_le_card_nsmul univ _ δ fun j _ => h1 j z)))
  · rw [Finset.sum_apply]
    push_cast
    exact (abs_sum_le_sum_abs _ _).trans
      (by simpa using sum_le_card_nsmul univ _ h fun j _ => h2 j z)
  · by_cases h0 : ∑ j, D j = 0
    · rw [h0, F.zero]
      exact add_nonneg hs (mul_nonneg (F.triple_valuation_exponent_nonneg y) (Real.log_natCast_nonneg _))
    · exact F.comparison_bound_of_compatibility D y (fun j _ => h3 j) h0

end TensorValuation.IsReductionCompatible

end Shukta
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace CongruenceApproximationBounds

/-- A rational with pairwise coprime denominator factors is a sum of bounded fractions with those denominators plus an integer. -/
theorem exists_coprime_fraction_decomp {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (hCoordIdentity : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (c : ℤ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      (c : ℚ) / ∏ i ∈ S, (q i : ℚ) = ∑ i ∈ S, (k i : ℚ) / q i + n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, c, by simp, by simp⟩
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime hS (s := fun i => (q i : ℤ))).2
    ((pairwise_subtype_iff_pairwise_finset' _ fun i => (q i : ℤ)).2
      (hCoordIdentity.mono' fun i j => Nat.isCoprime_iff_coprime.2))
  refine ⟨fun i => c * μ i % q i, ∑ i ∈ S, c * μ i / q i, fun i hi => ?_, ?_⟩
  · have := hq i hi
    rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.emod_lt_of_pos _ (by omega)).le
  rw [← mul_one (c : ℚ), ← show ∑ i ∈ S, (μ i : ℚ) * ∏ j ∈ S \ {i}, (q j : ℚ) = 1 by
    exact_mod_cast hμ, mul_sum, sum_div, Int.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem hi, ← mul_assoc, mul_div_mul_right _ _
    (prod_ne_zero_iff.2 fun j hj => by exact_mod_cast (hq j (mem_sdiff.1 hj).1).ne'),
    ← show ((c * μ i % q i : ℤ) : ℚ) + q i * ((c * μ i / q i : ℤ) : ℚ) = c * μ i by
      exact_mod_cast Int.emod_add_mul_ediv (c * μ i) (q i),
    add_div, mul_div_cancel_left₀ _ (by exact_mod_cast (hq i hi).ne')]

/-- Bounded fractions over pairwise coprime denominators approximate any real number modulo integers within the reciprocal of their product. -/
theorem exists_real_coprime_fraction_approx {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (hCoordIdentity : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (θ : ℝ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      |θ - ∑ i ∈ S, (k i : ℝ) / q i - n| * ∏ i ∈ S, (q i : ℝ) ≤ 1 := by
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => by exact_mod_cast hq i hi
  obtain ⟨k, n, hk, he⟩ := exists_coprime_fraction_decomp S q hq hCoordIdentity ⌊θ * ∏ i ∈ S, (q i : ℝ)⌋
  refine ⟨k, n, hk, ?_⟩
  have hBasisEmbeddingOrPos := congrArg (Rat.cast : ℚ → ℝ) he
  push_cast at hBasisEmbeddingOrPos
  rw [sub_sub, ← hBasisEmbeddingOrPos, ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, div_mul_cancel₀ _ hQ.ne',
    Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

end CongruenceApproximationBounds

variable {P V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {F : TensorValuation P}
  {x : (∀ v, X v) → ℚ} {y : V → P} {δ h s : ℝ}

/-- A residue tensor with bounded height and valuation yields an exact fractional approximation at any numerator bounded by the modulus. -/
theorem TensorValuation.IsReductionCompatible.approx_of_single_congruence {w : (∀ v, X v) → ℚ} {q : ℕ} (hq : 0 < q)
    (hw : ∀ z, ∃ n : ℤ, x z - w z = q * n) (hh : ∀ z, |(w z : ℝ)| ≤ h) (hs : F.val (placeTensor w y) ≤ s)
    {k : ℤ} (hk : |k| ≤ q) : F.IsReductionCompatible x y (k / q) 0 h s := by
  choose n hn using hw
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hMultiplierSignOrBound : |(k : ℝ) / q| ≤ 1 := by
    rw [abs_div, Nat.abs_cast, div_le_one hq']
    exact_mod_cast hk
  refine ⟨((k : ℚ) / q) • w, fun z => k * n z, fun z => ?_, fun z => ?_, ?_⟩
  · have e : ((x z : ℚ) : ℝ) - w z = q * n z := by exact_mod_cast hn z
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← mul_sub, e, show (k : ℝ) / q * (q * n z) = k * n z by field_simp, sub_self, abs_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hMultiplierSignOrBound).trans (hh z)
  · by_cases hIndexPos : k = 0
    · rw [hIndexPos, Int.cast_zero, zero_div, zero_smul, F.zero]
      exact (F.entropyProfile_nonneg _).trans hs
    · rwa [F.smul (div_ne_zero (by exact_mod_cast hIndexPos) (by exact_mod_cast hq.ne'))]

/-- Simultaneous bounded residues at pairwise coprime moduli give a fractional approximation for every real multiplier with explicit height and valuation budgets. -/
theorem TensorValuation.IsReductionCompatible.approx_of_coprime_residues {ι : Type} (S : Finset ι) {q : ι → ℕ} (hq : ∀ i ∈ S, 0 < q i)
    (hCoordIdentity : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) {w : ι → (∀ v, X v) → ℚ}
    (hx : Integral x) (hw : ∀ i ∈ S, ∀ z, ∃ n : ℤ, x z - w i z = q i * n)
    (hh : ∀ i ∈ S, ∀ z, |(w i z : ℝ)| ≤ h) (hs0 : 0 ≤ s) (hs : ∀ i ∈ S, F.val (placeTensor (w i) y) ≤ s)
    (hδ : ∀ z, |(x z : ℝ)| ≤ δ * ∏ i ∈ S, (q i : ℝ)) (θ : ℝ) :
    F.IsReductionCompatible x y θ δ (#S * h) (s + F.g y * Real.log #S) := by
  obtain ⟨k, n, hk, hθ⟩ := CongruenceApproximationBounds.exists_real_coprime_fraction_approx S q hq hCoordIdentity θ
  choose m hm using hx
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => by exact_mod_cast hq i hi
  have hacc : ∀ z, |θ * (x z : ℝ) - ∑ j : S, (k j : ℝ) / q j * x z - ((n * m z : ℤ) : ℝ)| ≤ δ := by
    intro z
    have total_error_nonneg : 0 ≤ δ :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans (hδ z)) hQ
    have e : ((x z : ℚ) : ℝ) = m z := by exact_mod_cast hm z
    rw [sum_coe_sort S fun i => (k i : ℝ) / q i * x z, ← sum_mul, Int.cast_mul, ← e, ← sub_mul,
      ← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hδ z) (abs_nonneg _)).trans (by nlinarith)
  have H := TensorValuation.IsReductionCompatible.joinVal (T := fun _ : S => x) (a := fun j => (k j : ℝ) / q j) (δ := 0)
    (fun j => TensorValuation.IsReductionCompatible.approx_of_single_congruence (hq j j.2) (hw j j.2) (hh j j.2) (hs j j.2) (hk j j.2)) hs0 hacc
  simpa using H

end Shukta
end
end

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace CongruenceApproximationBounds

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem abs_tensor_pow_coeff_le {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ)
    (z : ∀ v, Fin n → X v) :
    |(approx_tensor_pow n x z : ℝ)| ≤ M ^ n := by
  simp only [approx_tensor_pow, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exists_exp_coeff_bound (x : (∀ v, X v) → ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, by positivity, fun z => ?_⟩
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|),
    single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)]

omit [DecidableEq V] in
theorem prod_card_le_exp_of_sum_log_le {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  exact (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.le_exp_log _).trans
    ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.2 hX))

theorem card_product_words_le_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, show 2 * B * l = l * (B + B) by ring, Real.exp_nat_mul,
    Real.exp_add]
  gcongr
  exacts [prod_card_le_exp_of_sum_log_le hX, prod_card_le_exp_of_sum_log_le hY]

omit [DecidableEq V] in
theorem sum_log_card_words_le {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  gcongr

end CongruenceApproximationBounds

namespace TensorValuation.IsReductionCompatible

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem tensor_pow_product_equiv {l : ℕ} (H : F.IsReductionCompatible (approx_tensor_pow l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.IsReductionCompatible (approx_tensor_pow l (Shukta.tensorProductLocalFactorization x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (placeTensor b y)) := by
  have := (H.tensorProductLocalFactorization (hb.approx_tensor_pow l) (CongruenceApproximationBounds.abs_tensor_pow_coeff_le hβ l)).subtractProfiles (S := approx_tensor_pow l (Shukta.tensorProductLocalFactorization x b))
    (fun v w => (Prod.fst ∘ w, Prod.snd ∘ w)) fun z => by
      simp [approx_tensor_pow, Shukta.tensorProductLocalFactorization, prod_mul_distrib]
  rwa [F.pow] at this

theorem zeroPadBits {m r l ϱ : ℕ} (H : F.IsReductionCompatible (approx_tensor_pow m x) y θ δ h s) (hx : Integral x) {M : ℝ}
    (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) :
    F.IsReductionCompatible (approx_tensor_pow l (approx_tensor_pow ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (placeTensor x y)) := by
  have e := (finSumFinEquiv.trans (finCongr hm)).trans finProdFinEquiv.symm
  have := (H.tensorProductLocalFactorization (hx.approx_tensor_pow r) (CongruenceApproximationBounds.abs_tensor_pow_coeff_le hM r)).subtractProfiles (S := approx_tensor_pow l (approx_tensor_pow ϱ x))
    (fun v w => (Function.uncurry w ∘ e ∘ .inl, Function.uncurry w ∘ e ∘ .inr)) fun z => by
      simp only [approx_tensor_pow, Shukta.tensorProductLocalFactorization, Function.comp_apply, Function.uncurry_def]
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]
  rwa [F.pow] at this

/-- A signed tensor reduction transfers fractional approximation bounds with explicit dimension and summand overhead. -/
theorem approx_of_bounded_sign_reduction {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : HasDyadicSignApprox θ acc J S x)
    (H : ∀ θ', F.IsReductionCompatible x y θ' δ h s) :
    F.IsReductionCompatible S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, integerNodeProjectiveConv⟩ := hS
  simpa only [Fintype.card_fin] using IsReductionCompatible.joinVal (x := S) (fun j => (H (2 ^ k j)⁻¹).applySignMatrices (A j))
    (H θ).entropyProfile_nonneg fun z => by simpa only [inv_mul_eq_div] using integerNodeProjectiveConv z

end TensorValuation.IsReductionCompatible

end Shukta
end
end
