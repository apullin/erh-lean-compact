module

public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Galois.IndicatorLiftBootstrap
public import Amplification.Windows.ModulusBootstrap
public import DigitFiltration.Windows.AnalyticSetup
public import Amplification.Galois.ThreeNodeBudget
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import DigitFiltration.Profiles.LogarithmicPairings
public import Amplification.Windows.InterpolationScales
public import Amplification.Windows.TrimmedWeights

/-! Verifies the canonical shear matrices and uses the three-node degree estimate to turn flat-window entries into shifted bump entries. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas ShuktaAnalysis.Field

open Nat Fintype Set ShuktaAnalyticData in
set_option maxHeartbeats 800000 in
/-- Upgrades a flat-window valuation-table entry into a shifted bump profile entry via three-node projective convolution. -/
theorem ShuktaAnalyticData.exists_shifted_bump_valuation_entry L [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 2 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → (∀ P ∈ ω.S, Real.log P ≤ fixedEntryIndex) →
    fixedEntryIndex ^ c ≤ S → 100 * fixedEntryIndex ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ fixedEntryIndex → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Icc (l / 2) (2 * l), U μ = 1) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile U) β (fun _ ↦ q₁) (l * fixedEntryIndex ^ c₀) (200 / S) →
    ∃ f : Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedWindowTent η (μ / l)).toNNReal) ∧
      w.HasValuationTableEntry ω S 1 (fun P (_ : Unit) ↦ singleLevelDigitProfile (f P)) β (fun _ ↦ q₁) (l * fixedEntryIndex ^ c) (700 / S) :=
  open Real Finset NumberField RingHom ShuktaAnalysis.ThreeNodeBump ShuktaAnalysis.ThreeNodeBudget in by
  use c₀ + 41 + 1
  intro w ω β S G T l η q1 _ U hr hc hT hlog hPlog hpowT hsqrt hlS hlG2 hlG hcard hη hη5 _ hl hp hq1 hU hU1 hUI htable
  obtain ⟨⟨hS, hSG, -, hGL⟩, hsupport, -⟩ := id hr
  have hs : 0 < S := by linarith
  have hs1 : 1 ≤ S := by linarith
  have ht1 : 1 ≤ T := by linarith
  have hl0 : 0 < l := by linarith
  have := sqrt_le_self_iff.mpr (Or.inr hs1)
  have hsT : T ≤ S := by linarith
  have hSl := (le_self_pow₀ hs1 (by decide : 60 ≠ 0)).trans hlS
  have hPl (P) (hP : P ∈ ω.S) := (hPlog P hP).trans hsT
  obtain ⟨P₀, hP₀⟩ := nonempty_of_sum_ne_zero (ne_zero_of_eq_one ω.prime_weights_sum_one)
  have h40 : 0 < S ^ 40 := by positivity
  have h2 (P) (hP : P ∈ ω.S) : 4 * (P : ℝ) * S ^ 20 + 1 ≤ q1 / S ^ 40 := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast (hp P hP).1
    rw [le_div_iff₀ h40]
    nlinarith [hq1 P hP, pow_le_pow_right₀ hs1 (by norm_num : 40 ≤ 60)]
  obtain ⟨q2, _, hq, hq2⟩ : ∃ q2 : ℕ, NeZero q2 ∧ (q2 : ℝ) * S ^ 40 ≤ q1 ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ q2 :=
    ⟨⌊(q1 : ℝ) / S ^ 40⌋₊, ⟨(Nat.floor_pos.2 ((le_add_of_nonneg_left (by positivity)).trans (h2 P₀ hP₀))).ne'⟩,
      (le_div_iff₀ h40).1 (Nat.floor_le (by positivity)), fun P hP ↦ by linarith [h2 P hP, Nat.sub_one_lt_floor ((q1 : ℝ) / S ^ 40)]⟩
  obtain ⟨X, Y, hXY, -⟩ := exists_uniform_loc_coord_pair (D := w.D) q1 q2
  have hI := w.toRationalShuktaData.explicit_digit_interval_criteria.1
  choose! γ₁ γ₂ hγ using fun P hP ↦ w.toRationalShuktaData.exists_analytic_window_bump_split (hp P hP).1 (hI P) hη hη5 hl (hp P hP).2 hU hU1 hUI
  classical
  let F (γ : Primes → ℝ → ℝ≥0) P : ℝ → ℝ≥0 := if P ∈ ω.S then fun μ ↦ restrictToDigitInterval P (γ P) μ / l.toNNReal else 0
  have hF (γ : Primes → ℝ → ℝ≥0) (h : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ 3 * l) P :
      Measurable (F γ P) ∧ ∀ μ, (F γ P μ : ℝ) ≤ 3 := by
    by_cases hP : P ∈ ω.S
    · simp only [F, hP, if_true]
      refine ⟨(measurable_piecewise_fst_threshold (hI P) (h P hP).1).div_const _, fun μ ↦ ?_⟩
      rw [NNReal.coe_div, coe_toNNReal _ hl0.le, div_le_iff₀ hl0]
      exact (NNReal.coe_le_coe.2 (indicator_le_self _ _ μ)).trans ((h P hP).2 μ)
    · simp only [F, hP, if_false]
      exact ⟨measurable_const, fun _ ↦ by simp⟩
  have hf := hF γ₁ fun P hP ↦ ⟨(hγ P hP).1, (hγ P hP).2.2.1⟩
  have hg := hF γ₂ fun P hP ↦ ⟨(hγ P hP).2.1, (hγ P hP).2.2.2.1⟩
  have W {P : Primes} {γ : ℝ → ℝ≥0} (h1 : Measurable γ) (h3 : ∀ μ, (γ μ : ℝ) ≤ 3 * l) :
      IsDigitWeight P γ ∧ IsDigitWeight P (restrictToDigitInterval P γ) :=
    have hb μ := NNReal.le_toNNReal_of_coe_le (h3 μ)
    ⟨isDigitWeight_of_measurable_le h1 hb,
      isDigitWeight_of_measurable_le (measurable_piecewise_fst_threshold (hI P) h1) fun μ ↦ (indicator_le_self _ _ μ).trans (hb μ)⟩
  have hq2pos : (0 : ℝ) < q2 := by exact_mod_cast NeZero.pos q2
  have hqle := (le_mul_of_one_le_right hq2pos.le (one_le_pow₀ hs1)).trans hq
  have h20 : 0 < S ^ 20 := by positivity
  let δ := 12 * card w.D * (q2 : ℝ) / q1
  have hratio : δ * S ^ 20 ≤ 1 / 4 := by
    dsimp [δ]
    have hd : 48 * (card w.D : ℝ) ≤ S ^ 20 :=
      le_trans (by linarith [w.card_basis_index_le_field_constant]) (le_self_pow₀ hs1 (by decide))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast NeZero.pos q1)]
    nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg h20.le hq2pos.le), hq]
  have coupled (P) (hP : P ∈ ω.S) :=
    have hb2 : (P : ℕ) ^ 1 ≤ q2 := by
      rw [pow_one]
      exact_mod_cast (show (P : ℝ) ≤ q2 by
        nlinarith only [hq2 P hP, (by positivity : 0 ≤ (P : ℝ)), one_le_pow₀ hs1 (n := 20)])
    exists_coupled_mod_reduction_pair (w.binaryFormBasisPolynomial β) hXY (w.primePowerResidueHom P (hsupport hP) 1)
      (by simpa only [← w.prime_power_residue_eq_tower_hom (hsupport hP)] using w.exists_basis_residue_is_unit (hsupport hP) β 1)
      (hb2.trans (by exact_mod_cast hqle)) hb2
  choose! A B hUAB hInd hA hB using coupled
  simp only [pow_one] at hA hB
  have hE (P) (hP : P ∈ ω.S) :=
    (add_le_add_left (add_le_add ((hA P hP).trans
      (div_le_div_of_nonneg_left (by positivity) hq2pos hqle)) (hB P hP)) δ).trans
      (show _ ≤ matrixDefectLogSum S by
        rw [matrixDefectLogSum, inv_pow, ← one_div, le_div_iff₀ h20]
        have hp' : (P : ℝ) / q2 * S ^ 20 ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hq2pos]
          linarith only [hq2 P hP]
        linarith only [hp', hratio])
  have hn : ∀ v : Fin 3, standardTripleLabels v ≤ 6 := by decide
  have cv {σ : Type} [Fintype σ] [DecidableEq σ] {P} (hP : P ∈ ω.S) {τ τ' E V}
      (h : IsUniformResidueApproximation (σ := σ) (w.primePowerResidueHom P (hsupport hP) 1) τ E V) (hτ : τ ≤ τ') :
      w.IsApproximateUniformResidueFamily P 1 τ' E V :=
    ⟨h.1, fun α ↦ by simpa only [w.prime_power_residue_eq_tower_hom (hsupport hP)] using (h.2 α).trans hτ⟩
  have shear (v) (P) (hP : P ∈ ω.S) :=
    cv hP (mod_approx_linear_comb_shift _ hXY _ (hUAB P hP) (hE P hP) _ (hn v)) le_rfl
  have two (P) (hP : P ∈ ω.S) :=
    coupled_shift_approx_six_two _ hXY (hp P hP).1 _ (hUAB P hP) (hInd P hP) (hE P hP)
  simp only [Nat.cast_ofNat, Int.cast_ofNat] at two
  have hOne := ThreeNodeBump.admissible_prime_weight_family hs1 hs1 hPl fun _ _ ↦
      ⟨hU, fun μ ↦ by exact_mod_cast hU1 μ⟩
  have nodes (v) :=
    (htable _ (partition_norm_bound_of_entropy
      (uniform_shear_shift _ hXY ((standardTripleLabels v : ℤ) : 𝓞 L)))).truncateRange hr
      ⟨fun _ ↦ loc_lift_shear_shift _ hXY.1 _, hOne.2.1, fun P hP ↦ ⟨(hOne.1 P hP).1, (hOne.1 P hP).2, hOne.2.2 P hP, _, shear v P hP⟩⟩
      (by rw [div_le_iff₀ hs]; linarith) (one_le_sqrt.mpr ht1)
      ((sqrt_le_self_iff.mpr (Or.inr ht1)).trans (by nlinarith))
      fun P hP E hE' ↦ (w.toRationalShuktaData.radial_norm_digit_box_le P (hp P hP).1 (hOne.1 P hP).1 (ϱ := 1)
        (fun _ μ _ ↦ by simpa [singleLevelDigitProfile] using hU1 μ) hE').trans (by simpa using sqrt_le_sqrt (hPlog P hP))
  choose y d hy hd he hdist using nodes
  obtain ⟨hR0, hR⟩ := sqrt_log_degree_radius_le hT hs1 hlog
  set R := 20 * √T * √(1 + log (√T * S)) + 2
  let M (v) := negShearIntMatrix (standardTripleLabels v)
  obtain ⟨hdet, hsep, hhouse, hp', hoff, hheight⟩ := three_node_shear_matrix_props
  have hSG' : S ≤ G := by nlinarith only [hlG2, hSl, hl, hl0]
  have hsmall : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs1)
  have hsize : 3 * (l * R + 3) ≤ G := by
    nlinarith [show 2 * √S ≤ S by nlinarith [sq_sqrt hs.le]]
  have hpow := (pow_le_pow_right₀ ht1 (by omega : c₀ ≤ c₀ + 41 + 1)).trans (hpowT.trans hSl)
  have hBudget : ∑ _ : Fin 3, l * (l * T ^ c₀) ≤ G := by
    simp
    nlinarith [mul_nonneg (sq_nonneg l) (show 0 ≤ l * l - 3 * T ^ c₀ by nlinarith)]
  obtain ⟨z, hz, hM⟩ := exists_rational_projective_conv w ω (by linarith) hsupport
    ((hc.trans hsT).trans hSG') (by
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hs1 (by decide)).trans hSG)) hsmall
    (fun v ↦ (Int.castRingHom _).mapMatrix (M v))
    (fun v ↦ by rw [← map_det, hdet v, map_one])
    (fun v v' h ↦ by
      simp [mapMatrix_apply]
      exact_mod_cast hsep h)
    (fun v i j ↦ by
      change house ((M v i j : ℤ) : L) ≤ _
      rw [house_intCast, ← Nat.cast_natAbs, Nat.cast_le]
      exact (le_sup (Finset.mem_univ (i, j))).trans (hhouse v))
    hp' (fun v ↦ by
      simp only [mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
      exact_mod_cast hoff v) (by decide)
    ((log_le_self (by positivity)).trans (by push_cast; linarith)) hheight
    (fun v ↦ by simpa only [coe_toNNReal _ hl0.le] using IsRat.smul_with_scaled_bounds (hy v) l.toNNReal) hsize hBudget
    ((pow_le_pow_right₀ (by linarith) (by decide)).trans hGL)
  have hz' := IsRat.smul_with_scaled_bounds hz l⁻¹.toNNReal
  have hyz : w.IsRat _ _ (l * T ^ (c₀ + 41)) :=
    { hz' with ht := hz'.ht.trans (by
      have h := rescaled_three_node_budget_le (c₀ := c₀) hT hl
        ((log_le_log hl0 (by linarith [(hp P₀ hP₀).2])).trans (hPlog P₀ hP₀)) hR0 hR
      simp only [Nat.cast_ofNat, mul_assoc] at h ⊢
      set N := 3 * (l * R + 3)
      set X := N ^ 2 * log (2 * (6 * N))
      have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (log_nonneg (by dsimp [N]; nlinarith))
      set A := ∑ _v : Fin 3, l * (l * T ^ c₀)
      rw [pow_succ T (c₀ + 40)]
      nlinarith only [show 0 ≤ l⁻¹.toNNReal * A by positivity,
        show 0 ≤ l⁻¹.toNNReal * X by positivity, ht1, hc,
        mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ T)]) }
  have hAF := ThreeNodeBump.admissible_prime_weight_family hs1 (by linarith) hPl fun P _ ↦ hf P
  have hAG := ThreeNodeBump.admissible_prime_weight_family hs1 (by linarith) hPl fun P _ ↦ hg P
  have ha : HasBoundedPrimeDigitProfiles ω S 1 (fun P ↦ Sum.elim (fun (_ : Unit) ↦ singleLevelDigitProfile (F γ₁ P))
      fun (_ : Unit) ↦ singleLevelDigitProfile (F γ₂ P)) :=
    ⟨fun P hP ↦ ⟨fun α ↦ α.rec (hAF.1 P hP).1 (hAG.1 P hP).1, fun α ↦ α.rec (hAF.1 P hP).2 (hAG.1 P hP).2⟩,
      by simp; linarith, hAF.2.2⟩
  have herror : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have h58 : 7 ≤ S ^ 58 := (by linarith : 7 ≤ S).trans (le_self_pow₀ hs1 (by decide))
    rw [div_le_iff₀ hl0, inv_pow S 2, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hs)]
    nlinarith only [h58, hsmall, hlS, sq_nonneg S]
  have H := w.valuation_witness_of_approx_reductions hr
    ⟨fun α ↦ by cases α <;> exact loc_lift_shear_shift _ hXY.1 _, ha.2.1,
      fun P hP ↦ ⟨(ha.1 P hP).1, (ha.1 P hP).2, ha.2.2 P hP, _, cv hP (two P hP).1 le_rfl⟩⟩ hyz
    (rescaled_three_node_radius_le hS hsT (by linarith) hR) _
    (fun P hP ↦ cv hP (two P hP).1 (le_mul_of_one_le_left (pow_nonneg (inv_nonneg.mpr hs.le) _) (by norm_num)))
    (g := fun P ↦ ∑ v, d v P) (fun P ↦ sum_nonneg fun v _ ↦ hd v P) (e := 649 / S)
    (by rw [div_le_iff₀ hs]; nlinarith)
    (by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine (sum_le_sum fun v _ ↦ he v).trans ?_
      simp
      field_simp
      norm_num)
    (hM.mono ω le_rfl fun P hP hQ ↦ (ThreeNodeBudget.dist_three_node_bump_reduction w (hsupport hP) (hp P hP).1 hl hU hU1
      (hf P).1 (hg P).1 (hf P).2 (hg P).2 (fun e₁ e₂ hu ↦ by
        obtain ⟨h1, h2, h3, h4, -, h⟩ := hγ P hP
        simp only [F, hP, if_true]
        rw [smul_box_distrib, w.toRationalShuktaData.smul_special_fiber_div_eq_scaled (hp P hP).1 (hI P) hl0 (W h1 h3).1 (W h1 h3).2
            (uniform_add_const_mul hu 6),
          w.toRationalShuktaData.smul_special_fiber_div_eq_scaled (hp P hP).1 (hI P) hl0 (W h2 h4).1 (W h2 h4).2 (uniform_add_const_mul hu 2)]
        exact h e₁ e₂ hu) (hUAB P hP)
      (fun v ↦ hdist v P hP _ (shear v P hP)) (hQ (hsupport hP))).trans (add_le_add_right herror _))
  refine ⟨F γ₁, fun P ↦ (hf P).1, fun P ↦ (hf P).2, fun P hP μ ↦ ?_,
    (hasValuationTableEntry_of_indep_split hr (fun _ ↦ ⟨hcard, fun P hP ↦ ?_⟩)
      (uniform_shear_shift _ hXY 6) (loc_lift_shear_shift _ hXY.1 2)
      hAF ha (fun P hP ↦ ⟨_, _, cv hP (two P hP).1 le_rfl, (two P hP).2⟩) ?_ ?_ H).mono ?_ ?_⟩
  · simpa only [F, hP, if_true] using restricted_div_sub_threshold_eq (hI P) hη hη5 hl (hp P hP).2 (hγ P hP).2.2.2.2.1 μ
  · rw [pow_one]
    exact (hq2 P hP).trans hqle
  · exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ht1 (by omega)).trans (hpowT.trans hSl)) hl0.le).trans (by nlinarith)
  · rw [← add_div, div_le_one hs]
    nlinarith [sq_sqrt hs.le, sqrt_nonneg S]
  · rw [pow_succ T (c₀ + 41), ← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ l * T ^ (c₀ + 41)),
      le_mul_of_one_le_right hl0.le (one_le_pow₀ ht1 (n := c₀ + 41)), pow_le_pow_right₀ hs1 (by norm_num : 30 ≤ 60)]
  · rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hs.le

attribute [-instance] PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
