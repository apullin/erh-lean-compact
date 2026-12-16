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
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ThreeNodeBump
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem mod_reduction_eq_split_hom {w : ShuktaAnalyticData L} {P} hP n a :
    w.readIndexedCoordinate P n a = w.primePowerResidueHom P hP n a := by
  unfold ShuktaAnalyticData.readIndexedCoordinate
  rw [dif_pos hP]
  rfl



theorem projective_pair_uniform_and_equivalent {w : ShuktaAnalyticData L} {β : L ≃ₐ[ℚ] L} {q₁ modQ2 : ℕ} [NeZero q₁] [NeZero modQ2] {X : DigitSampleSpace → modularBasisCoordinates w.D q₁}
    {Y : DigitSampleSpace → modularBasisCoordinates w.D modQ2} (h : IsLocallyUniform (commonRefinement X Y)) (k : ℤ) :
    IsLocallyUniform (w.translateBasisVariable β X fun o ↦ (k : 𝓞 L) * w.liftBasisVariable β Y o) := uniform_shear_shift (w.binaryFormBasisPolynomial β) h (k : 𝓞 L)

theorem loc_linear_shift_lift {w : ShuktaAnalyticData L} {β} {q₁ modQ2} {X : DigitSampleSpace → modularBasisCoordinates w.D q₁} {Y : DigitSampleSpace → modularBasisCoordinates w.D modQ2}
    (h : Loc (commonRefinement X Y)) (k : ℤ) : Loc (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ (k : 𝓞 L) * w.liftBasisVariable β Y o)) := loc_lift_shear_shift (w.binaryFormBasisPolynomial β) h (k : 𝓞 L)

theorem shifted_system_of_shear_pair {w : ShuktaAnalyticData L} {β : L ≃ₐ[ℚ] L} {q₁ modQ2 : ℕ} [NeZero q₁] [NeZero modQ2] {X : DigitSampleSpace → modularBasisCoordinates w.D q₁}
    {Y : DigitSampleSpace → modularBasisCoordinates w.D modQ2} (hXY : IsLocallyUniform (commonRefinement X Y)) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform (commonRefinement E₆ E')) {τ : ℝ}
    (hτ : uniformEventProb (fun ω ↦ E₆ ω ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o) ω)) +
      uniformEventProb (fun ω ↦ E' ω ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β Y ω)) + 12 * Fintype.card w.D * (modQ2 : ℝ) / q₁ ≤ τ)
    (v : ℕ) (statusFlagWeight : v ≤ 6) :
    w.IsApproximateUniformResidueFamily P n τ (fun (_ : Unit) ω ↦ E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ ((v : ℤ) : 𝓞 L) * w.liftBasisVariable β Y o)) := by
  have hrd := mod_reduction_eq_split_hom hP n
  have h := mod_approx_linear_comb_shift (w.binaryFormBasisPolynomial β) hXY (w.primePowerResidueHom P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v statusFlagWeight
  unfold ShuktaAnalyticData.IsApproximateUniformResidueFamily
  simp only [hrd]
  exact h

theorem two_channel_bump_shift_and_indep {w : ShuktaAnalyticData L} {β : L ≃ₐ[ℚ] L} {q₁ modQ2 : ℕ} [NeZero q₁] [NeZero modQ2] {X : DigitSampleSpace → modularBasisCoordinates w.D q₁}
    {Y : DigitSampleSpace → modularBasisCoordinates w.D modQ2} (hXY : IsLocallyUniform (commonRefinement X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.CoordinateSubspace)
    {E₆ E' : DigitSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsLocallyUniform (commonRefinement E₆ E'))
    (hind : Indep E' (commonRefinement (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o)) E₆)) {τ : ℝ}
    (hτ : uniformEventProb (fun ω ↦ E₆ ω ≠ w.readIndexedCoordinate P 1 (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o) ω)) +
      uniformEventProb (fun ω ↦ E' ω ≠ w.readIndexedCoordinate P 1 (w.liftBasisVariable β Y ω)) + 12 * Fintype.card w.D * (modQ2 : ℝ) / q₁ ≤ τ) :
    w.IsApproximateUniformResidueFamily P 1 τ (Sum.elim (fun (_ : Unit) ↦ E₆) (fun (_ : Unit) ω ↦ E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o))
          (fun (_ : Unit) ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ (((2 : ℕ) : ℤ) : 𝓞 L) * w.liftBasisVariable β Y o))) ∧
      Indep (fun o (_ : Unit) ↦ E₆ o - 4 * E' o)
        (commonRefinement (fun o (_ : Unit) ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o) o)
          (fun o (_ : Unit) ↦ E₆ o)) := by
  have hrd := mod_reduction_eq_split_hom hSp 1
  have h := coupled_shift_approx_six_two (w.binaryFormBasisPolynomial β) hXY hP (w.primePowerResidueHom P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold ShuktaAnalyticData.IsApproximateUniformResidueFamily
  simp only [hrd]
  exact h.1


theorem regular_shifted_system_of_witnesses {σ} [Fintype σ] [DecidableEq σ] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a} (hst : HasBoundedPrimeDigitProfiles ω S n a) {V : σ → DigitSampleSpace → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V) : w.IsRegularShiftedSystem ω S n a V := ⟨hV, hst.2.1, fun P hP ↦ ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end ThreeNodeBump

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

attribute [-instance] PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes

set_option maxHeartbeats 800000


open Fintype in
theorem ShuktaAnalyticData.table_entry_three_node_bump (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex l η : ℝ) (q₁ modQ2 : ℕ)
    [NeZero q₁] [NeZero modQ2] (U : ℝ → ℝ≥0) (X : DigitSampleSpace → modularBasisCoordinates w.D q₁) (Y : DigitSampleSpace → modularBasisCoordinates w.D modQ2)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 2 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → (∀ P ∈ ω.S, Real.log P ≤ fixedEntryIndex) →
    fixedEntryIndex ^ c ≤ S → 100 * fixedEntryIndex ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ modQ2) →
    (modQ2 : ℝ) * S ^ 40 ≤ q₁ → IsLocallyUniform (commonRefinement X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : DigitSampleSpace → ZMod (P : ℕ), IsLocallyUniform (commonRefinement e₁ e₂) →
        integerNodeProjectiveConv (P : ℕ) (fun i ↦ ((standardTripleLabels i : ℕ) : ℤ))
                 (fun v ↦ l.toNNReal • w.toRationalShuktaData.specialFiberSingleDigitFiltration P U fun o ↦ e₁ o + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.toRationalShuktaData.specialFiberSingleDigitFiltration P (f P) (fun o ↦ e₁ o + 6 * e₂ o) ⊞₂
            w.toRationalShuktaData.specialFiberSingleDigitFiltration P (g P) (fun o ↦ e₁ o + 2 * e₂ o))) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Nat.Primes) (_ : Unit) ↦ singleLevelDigitProfile U) β (fun _ ↦ q₁) (l * fixedEntryIndex ^ c₀) (200 / S) →
    w.HasCubicRadiusDigitLift ω S 1 (fun P ↦ Sum.elim (fun (_ : Unit) ↦ singleLevelDigitProfile (f P)) (fun (_ : Unit) ↦ singleLevelDigitProfile (g P)))
      (Sum.elim (fun _ ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o))
        (fun _ ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 2 * w.liftBasisVariable β Y o)))
      (l * fixedEntryIndex ^ c) (650 / S) :=
  open Real Finset NumberField RingHom ShuktaAnalysis.ThreeNodeBump ThreeNodeBump ShuktaAnalysis.ThreeNodeBudget in
  by
    use c₀ + 41
    intro w ω β S G T l η q1 q2 _ _ U X Y f g hr hc hT hlog hPlog hpowT hsqrt hlS hlG2 hlG _ _ _ hl hp _ hq2 hq hXY hU hU1 hfg htable
    obtain ⟨⟨hS, hSG, -, hGL⟩, hsupport, -⟩ := id hr
    have hs : 0 < S := by linarith
    have hs1 : 1 ≤ S := by linarith
    have ht1 : 1 ≤ T := by linarith
    have hl0 : 0 < l := by linarith
    have := sqrt_le_self_iff.mpr (Or.inr hs1)
    have hsT : T ≤ S := by linarith
    have hSl := (le_self_pow₀ hs1 (by decide : 60 ≠ 0)).trans hlS
    have hPl (P) (hP : P ∈ ω.S) := (hPlog P hP).trans hsT
    have hllog : log l ≤ T := by
      obtain ⟨P, hP⟩ := nonempty_of_sum_ne_zero (ne_zero_of_eq_one ω.prime_weights_sum_one)
      exact (log_le_log hl0 (by linarith [(hp P hP).2])).trans (hPlog P hP)
    let V (k : 𝓞 L) :=
      w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ k * w.liftBasisVariable β Y o)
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
    simp only [pow_one, ← w.prime_power_residue_eq_tower_hom] at hA hB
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
    have shear (v) (P) (hP : P ∈ ω.S) :=
      shifted_system_of_shear_pair hXY (hsupport hP) (hUAB P hP) (hE P hP) _ (hn v)
    have hOne := ThreeNodeBump.admissible_prime_weight_family hs1 hs1 hPl fun _ _ ↦
        ⟨hU, fun μ ↦ by exact_mod_cast hU1 μ⟩
    have nodes (v) :=
      (htable _ (partition_norm_bound_of_entropy
        (ThreeNodeBump.projective_pair_uniform_and_equivalent hXY (standardTripleLabels v)))).truncateRange hr
        (regular_shifted_system_of_witnesses hOne
          (fun _ ↦ loc_linear_shift_lift hXY.1 _) fun P hP ↦ ⟨_, shear v P hP⟩)
        (by rw [div_le_iff₀ hs]; linarith) (one_le_sqrt.mpr ht1)
        ((sqrt_le_self_iff.mpr (Or.inr ht1)).trans (by nlinarith))
        fun P hP E hE' ↦ by
          have h := w.toRationalShuktaData.radial_norm_digit_box_le P (hp P hP).1
            (hOne.1 P hP).1 (ϱ := 1)
            (fun _ μ _ ↦ by simpa [singleLevelDigitProfile] using hU1 μ) hE'
          exact h.trans (by simpa using sqrt_le_sqrt (hPlog P hP))
    choose y d hy hd he hdist using nodes
    obtain ⟨hR0, hR⟩ := sqrt_log_degree_radius_le hT hs1 hlog
    set R := 20 * √T * √(1 + log (√T * S)) + 2
    let M (v) := negShearIntMatrix (standardTripleLabels v)
    obtain ⟨hdet, hsep, hhouse, hp', hoff, hheight⟩ := three_node_shear_matrix_props
    have hSG' : S ≤ G := by nlinarith only [hlG2, hSl, hl, hl0]
    have hsmall : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs1)
    have hsize : 3 * (l * R + 3) ≤ G := by
      nlinarith [show 2 * √S ≤ S by nlinarith [sq_sqrt hs.le]]
    have hpow := (pow_le_pow_right₀ ht1 (by omega : c₀ ≤ c₀ + 41)).trans (hpowT.trans hSl)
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
        exact (le_sup (mem_univ (i, j))).trans (hhouse v))
      hp' (fun v ↦ by
        simp only [mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
        exact_mod_cast hoff v) (by decide)
      ((log_le_self (by positivity)).trans (by push_cast; linarith)) hheight
      (fun v ↦ by simpa only [coe_toNNReal _ hl0.le] using IsRat.smul_with_scaled_bounds (hy v) l.toNNReal) hsize hBudget
      ((pow_le_pow_right₀ (by linarith) (by decide)).trans hGL)
    have hz' := IsRat.smul_with_scaled_bounds hz l⁻¹.toNNReal
    have hyz : w.IsRat _ _ (l * T ^ (c₀ + 41)) :=
      { hz' with ht := hz'.ht.trans (by
        have h := rescaled_three_node_budget_le (c₀ := c₀) hT hl hllog hR0 hR
        simp only [Nat.cast_ofNat, mul_assoc] at h ⊢
        set N := 3 * (l * R + 3)
        set X := N ^ 2 * log (2 * (6 * N))
        have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (log_nonneg (by dsimp [N]; nlinarith))
        set A := ∑ _v : Fin 3, l * (l * T ^ c₀)
        rw [pow_succ T (c₀ + 40)]
        nlinarith only [show 0 ≤ l⁻¹.toNNReal * A by positivity,
          show 0 ≤ l⁻¹.toNNReal * X by positivity, ht1, hc,
          mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ T)]) }
    have hC (P) (hP : P ∈ ω.S) {τ : ℝ} (hτ : matrixDefectLogSum S ≤ τ) :=
      (two_channel_bump_shift_and_indep hXY (hp P hP).1 (hsupport hP) (hUAB P hP) (hInd P hP) ((hE P hP).trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at hC
    have ha : HasBoundedPrimeDigitProfiles ω S 1 (fun P ↦ Sum.elim
        (fun (_ : Unit) ↦ singleLevelDigitProfile (f P)) (fun (_ : Unit) ↦ singleLevelDigitProfile (g P))) := by
      refine ⟨fun P hP ↦ ?_, by simp; linarith, hOne.2.2⟩
      obtain ⟨hf, hg, hf3, hg3, -⟩ := hfg P hP
      constructor
      · rintro (_ | _)
        all_goals refine is_bounded_decreasing_single_level (by assumption) ⟨3, fun μ ↦ ?_⟩
        · exact_mod_cast hf3 μ
        · exact_mod_cast hg3 μ
      · rintro (_ | _) m μ
        all_goals
          by_cases hz : m = 0
          all_goals simp [singleLevelDigitProfile, hz, hs.le]
          all_goals linarith [hf3 μ, hg3 μ]
    have hW (α : Unit ⊕ Unit) : Loc (Sum.elim (fun _ ↦ V 6) (fun _ ↦ V 2) α) := by
      have hk := loc_linear_shift_lift (β := β) hXY.1
      cases α
      · simpa [V] using hk 6
      · simpa [V] using hk 2
    have herror : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
      have h58 : 7 ≤ S ^ 58 := (by linarith : 7 ≤ S).trans (le_self_pow₀ hs1 (by decide))
      rw [div_le_iff₀ hl0, inv_pow S 2, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hs)]
      nlinarith only [h58, hsmall, hlS, sq_nonneg S]
    rw [← show (649 : ℝ) / S + 1 / S = 650 / S by ring]
    refine w.valuation_witness_of_approx_reductions hr
      (regular_shifted_system_of_witnesses ha hW fun P hP ↦ ⟨_, hC P hP le_rfl⟩) hyz
      (rescaled_three_node_radius_le hS hsT (by linarith) hR) _
      (fun P hP ↦ hC P hP ?_) (g := fun P ↦ ∑ v, d v P)
      (fun P ↦ sum_nonneg fun v _ ↦ hd v P) ?_ ?_ ?_
    · exact le_mul_of_one_le_left (pow_nonneg (inv_nonneg.mpr hs.le) _) (by norm_num)
    · rw [div_le_iff₀ hs]
      nlinarith
    · simp_rw [mul_sum]
      rw [sum_comm]
      refine (sum_le_sum fun v _ ↦ he v).trans ?_
      simp
      field_simp
      norm_num
    · refine hM.mono ω le_rfl fun P hP hQ ↦ ?_
      obtain ⟨hf, hg, hf3, hg3, hconv⟩ := hfg P hP
      exact (ThreeNodeBudget.dist_three_node_bump_reduction w (hsupport hP) (hp P hP).1 hl hU hU1 hf hg hf3 hg3 hconv (hUAB P hP)
        (fun v ↦ hdist v P hP _ (shear v P hP)) (hQ (hsupport hP))).trans (add_le_add_right herror _)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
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
      w.HasValuationTableEntry ω S 1 (fun P (_ : Unit) ↦ singleLevelDigitProfile (f P)) β (fun _ ↦ q₁) (l * fixedEntryIndex ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := table_entry_three_node_bump L c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω β S G fixedEntryIndex l η q₁ _ U hreg data_const_le_T hL hIntegralComparisonOrInputBound hPL hLc hDualCompSum hEmbeddedSizeBound hGrowthUpperEstimate hLFourthLeG hCardDMulLogQ1LeS hη hEtaLeFifth hInvEtaLeL hl hP hHundredPSPow60LeQ1 hMeasurableCells hSecondDigitUniform hLimitTruncationCompatibility h
  have hHundredLeS := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPositiveLimitOrScale : (0 : ℝ) < l := by linarith
  have hSideCondition : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.prime_weights_sum_one
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, hP0MaxPrime⟩ := ω.S.exists_max_image (fun P ↦ (P : ℕ)) hSideCondition
  set modQ2 : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with hFourPSPow20LeQ2
  have hQ2LowerAllPrimes : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ modQ2 := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast hP0MaxPrime P hP'
    have hNormalizationFactorCondition : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ hNormalizationFactorCondition
      linarith
    exact h2.trans (le_ceil _)
  have hQ2NatPos : 0 < modQ2 := by
    have := hQ2LowerAllPrimes P₀ hP₀
    have hSupportedPrimeAtLeastSeven : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero modQ2 := ⟨hQ2NatPos.ne'⟩
  have hQ2SPow40LeQ1 : (modQ2 : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (modQ2 : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (ceil_lt_add_one (by positivity)).le
    have h2 := hHundredPSPow60LeQ1 P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have hExponentFortyComparison : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have hNormalizationFactorCondition : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (modQ2 : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have hSPow60Bound : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hTerminalRelation := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, Y, hXY, hLocPairXY⟩ := exists_uniform_loc_coord_pair (D := w.D) q₁ modQ2
  have hExistsConvWeights :=
    fun P hP' ↦ w.toRationalShuktaData.exists_analytic_window_bump_split (hP P hP').1 (w.toRationalShuktaData.explicit_digit_interval_criteria.1 P) hη hEtaLeFifth hl (hP P hP').2 hMeasurableCells hSecondDigitUniform hLimitTruncationCompatibility
  choose! gammaMain γ₂ hγ using hExistsConvWeights
  classical
  set f : Primes → ℝ → ℝ≥0 := fun P ↦ if P ∈ ω.S then (fun μ ↦ restrictToDigitInterval (P : ℕ) (gammaMain P) μ / l.toNNReal) else 0
    with hPrincipalWeightDef
  set g : Primes → ℝ → ℝ≥0 := fun P ↦ if P ∈ ω.S then (fun μ ↦ restrictToDigitInterval (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with hProfileDef
  have hMeasurableAfterDigitRestriction : ∀ P : Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (restrictToDigitInterval (P : ℕ) γ) := by
    intro P γ hDigitWeightMeasurable
    unfold restrictToDigitInterval
    rw [w.toRationalShuktaData.explicit_digit_interval_criteria.1 P]
    exact hDigitWeightMeasurable.indicator measurableSet_Ioo
  have hRestrictionPreservesUniformBound : ∀ P : Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((restrictToDigitInterval (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ hWeightUniformlyBounded μ
    have hc : (restrictToDigitInterval (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold restrictToDigitInterval
      by_cases h : μ ∈ DigitFiltrationSynthesis.openDigitInterval (P : ℕ)
      · rw [indicator_of_mem h]; exact hWeightUniformlyBounded μ
      · rw [indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ hPositiveLimitOrScale.le, div_le_iff₀ hPositiveLimitOrScale]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hPrincipalWeightDef, hP', if_true]
      exact ((hMeasurableAfterDigitRestriction P _ (hγ P hP').1).div_const _)
    · simp only [hPrincipalWeightDef, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hProfileDef, hP', if_true]
      exact ((hMeasurableAfterDigitRestriction P _ (hγ P hP').2.1).div_const _)
    · simp only [hProfileDef, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hPrincipalWeightDef, hP', if_true]
      exact hRestrictionPreservesUniformBound P _ (hγ P hP').2.2.1 μ
    · simp only [hPrincipalWeightDef, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hProfileDef, hP', if_true]
      exact hRestrictionPreservesUniformBound P _ (hγ P hP').2.2.2.1 μ
    · simp only [hProfileDef, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedWindowTent η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [hPrincipalWeightDef, hP', if_true]
    exact restricted_div_sub_threshold_eq (w.toRationalShuktaData.explicit_digit_interval_criteria.1 P) hη hEtaLeFifth hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have hEndpointWeightFormula : ∀ P : Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      IsDigitWeight (P : ℕ) γ ∧ IsDigitWeight (P : ℕ) (restrictToDigitInterval (P : ℕ) γ) := by
    intro P γ hDigitWeightMeasurable hWeightUniformlyBounded
    have hb := fun μ ↦ (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hWeightUniformlyBounded μ)
    have hcb : ∀ μ, restrictToDigitInterval (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold restrictToDigitInterval
      by_cases h : μ ∈ DigitFiltrationSynthesis.openDigitInterval (P : ℕ)
      · rw [indicator_of_mem h]; exact hb μ
      · rw [indicator_of_notMem h]; exact zero_le
    exact ⟨⟨hDigitWeightMeasurable, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨hMeasurableAfterDigitRestriction P γ hDigitWeightMeasurable, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Primes, ∀ (e₁ e₂ : DigitSampleSpace → ZMod (P : ℕ)) (c : ℕ), IsLocallyUniform (commonRefinement e₁ e₂) →
      IsLocallyUniform (fun ω ↦ e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω ↦ e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = digitConeSpan e₁ e₂ (c : ℤ) := by
      funext ω
      simp [digitConeSpan]
    rw [h2]
    exact DigitWindowLifts.zmod_valuation_contraction_comparison he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : DigitSampleSpace → ZMod (P : ℕ), IsLocallyUniform (commonRefinement e₁ e₂) →
        integerNodeProjectiveConv (P : ℕ) (fun i ↦ ((standardTripleLabels i : ℕ) : ℤ))
                 (fun v ↦ l.toNNReal • w.toRationalShuktaData.specialFiberSingleDigitFiltration P U fun ω ↦ e₁ ω + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.toRationalShuktaData.specialFiberSingleDigitFiltration P (f P) (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂ w.toRationalShuktaData.specialFiberSingleDigitFiltration P (g P) (fun ω ↦ e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he ↦ ?_⟩
    obtain ⟨hGammaMainMeas, hFirstIndexLowerBound, hGammaMainLeThreeL, h2b, -, hSupportHomIdentity⟩ := hγ P hP'
    obtain ⟨hDecayOrScaledComparison, hRestrGamma1Weight⟩ := hEndpointWeightFormula P _ hGammaMainMeas hGammaMainLeThreeL
    obtain ⟨p2, hRestrGamma2Weight⟩ := hEndpointWeightFormula P _ hFirstIndexLowerBound h2b
    have hMainCarrylessInputUniform : IsLocallyUniform (fun ω ↦ e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have hSecondComponentWitness : IsLocallyUniform (fun ω ↦ e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [hPrincipalWeightDef, hProfileDef, hP', if_true]
    rw [smul_box_distrib, w.toRationalShuktaData.smul_special_fiber_div_eq_scaled (hP P hP').1 (w.toRationalShuktaData.explicit_digit_interval_criteria.1 P) hPositiveLimitOrScale hDecayOrScaledComparison hRestrGamma1Weight hMainCarrylessInputUniform,
      w.toRationalShuktaData.smul_special_fiber_div_eq_scaled (hP P hP').1 (w.toRationalShuktaData.explicit_digit_interval_criteria.1 P) hPositiveLimitOrScale p2 hRestrGamma2Weight hSecondComponentWitness]
    exact hSupportHomIdentity e₁ e₂ he
  have hLPowC2LeS : fixedEntryIndex ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have hSlopeFamilyProperties := hc₂ w ω β S G fixedEntryIndex l η q₁ modQ2 U X Y f g hreg data_const_le_T hL hIntegralComparisonOrInputBound hPL hLPowC2LeS hDualCompSum hEmbeddedSizeBound hGrowthUpperEstimate hLFourthLeG hCardDMulLogQ1LeS hη hEtaLeFifth hl hP
    hHundredPSPow60LeQ1 hQ2LowerAllPrimes hQ2SPow40LeQ1 hXY hMeasurableCells hSecondDigitUniform hfg h
  have hLogBoundLeScale : fixedEntryIndex ≤ S := by
    have hsq := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have log_node_abs_le_sq := fun P hP' ↦ (hPL P hP').trans hLogBoundLeScale
  have hShiftDataQ1 : w.ShiftData ω S 1 (fun _ : Unit ↦ q₁) := by
    intro _
    refine ⟨hCardDMulLogQ1LeS, fun P hP' ↦ ?_⟩
    have := hHundredPSPow60LeQ1 P hP'
    have hP0 : (0 : ℝ) ≤ P := cast_nonneg _
    have hNormalizationFactorCondition : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have integerNodeProjectiveConv := uniform_shear_shift (w.binaryFormBasisPolynomial β) hXY 6
  have hV₂ := loc_lift_shear_shift (w.binaryFormBasisPolynomial β) hLocPairXY 2
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hBaseChangeRel : ∀ h : Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      HasBoundedPrimeDigitProfiles ω S 1 (fun P (_ : Unit) ↦ singleLevelDigitProfile (h P)) := by
    intro h hm hb
    refine ⟨fun P _ ↦ ⟨fun _ ↦ is_bounded_decreasing_single_level (hm P) ⟨3, fun μ ↦ ?_⟩, fun _ m μ ↦ ?_⟩, ?_,
      fun P hP' ↦ by simpa using log_node_abs_le_sq P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((singleLevelDigitProfile (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [singleLevelDigitProfile, hm0, if_true]
        linarith [hb P μ]
      · simp only [singleLevelDigitProfile, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [card_unit, cast_one]
      exact hS1
  have hAdmFirstProfile := hBaseChangeRel f hfm hfb
  have hSingleLevelAdmissible := hBaseChangeRel g hgm hgb
  have hst : HasBoundedPrimeDigitProfiles ω S 1
      (fun P ↦ Sum.elim (fun (_ : Unit) ↦ singleLevelDigitProfile (f P)) (fun (_ : Unit) ↦ singleLevelDigitProfile (g P))) := by
    refine ⟨fun P hP' ↦ ⟨fun α ↦ ?_, fun α m μ ↦ ?_⟩, ?_, fun P hP' ↦ by simpa using log_node_abs_le_sq P hP'⟩
    · cases α with
      | inl a => exact (hAdmFirstProfile.1 P hP').1 a
      | inr a => exact (hSingleLevelAdmissible.1 P hP').1 a
    · cases α with
      | inl a => exact (hAdmFirstProfile.1 P hP').2 a m μ
      | inr a => exact (hSingleLevelAdmissible.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → DigitSampleSpace → ZMod ((P : ℕ) ^ 1)),
      w.IsApproximateUniformResidueFamily P 1 (matrixDefectLogSum S) (Sum.elim E E')
        (Sum.elim (fun _ ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o))
          (fun _ ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 2 * w.liftBasisVariable β Y o))) ∧
        Indep (fun o α ↦ E' α o)
          (commonRefinement (fun o (_ : Unit) ↦ w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ 6 * w.liftBasisVariable β Y o) o) (fun o α ↦ E α o)) := by
    intro P hP'
    have hSp := hreg.2.1 hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := hHundredPSPow60LeQ1 P hP'
      have hSPow60Bound : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have hModLeQ2 : (P : ℕ) ^ 1 ≤ modQ2 := by
      have h := hQ2LowerAllPrimes P hP'
      have hNormalizationFactorCondition : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ modQ2 := by nlinarith [cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ modQ2)
    set ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ 1) := w.primePowerResidueHom P hSp 1 with chosenRhoDef
    have hrd := fun a ↦ w.prime_power_residue_eq_tower_hom hSp 1 a
    have hρ : ∃ j, IsUnit (ρ (w.binaryFormBasisPolynomial β j)) := by
      obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hSp β 1
      exact ⟨j, by rw [← hrd]; exact hj⟩
    obtain ⟨E₆, E', hu, hi, hE6MismatchBound, hBasisEmbeddingOrPos⟩ := exists_coupled_mod_reduction_pair (w.binaryFormBasisPolynomial β) hXY ρ hρ hm₁ hModLeQ2
    have hQ1Pos : (0 : ℝ) < q₁ := by exact_mod_cast pos_of_ne_zero (NeZero.ne q₁)
    have hQ2Pos : (0 : ℝ) < modQ2 := by exact_mod_cast hQ2NatPos
    have hScalePowerLowerBound : (0 : ℝ) < S ^ 20 := by positivity
    have ht : matrixDefectLogSum S = (S ^ 20)⁻¹ := by unfold matrixDefectLogSum; rw [inv_pow]
    have hPrimeMembershipOrSizeBound : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [hPrimeMembershipOrSizeBound, div_le_iff₀ hQ1Pos]
      have h := hHundredPSPow60LeQ1 P hP'
      have hExponentFortyComparison : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have hPow60Cancel : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have hSelectedWitnessCondition : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) hExponentFortyComparison
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / modQ2 ≤ (S ^ 20)⁻¹ / 4 := by
      rw [hPrimeMembershipOrSizeBound, div_le_iff₀ hQ2Pos]
      have h := hQ2LowerAllPrimes P hP'
      have hSPow20Factor : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (card w.D : ℝ) * (modQ2 : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ hQ1Pos]
      have hd := hreg.prime_window_upper_bound
      have hSPow40Split : (S ^ 20)⁻¹ / 2 * ((modQ2 : ℝ) * S ^ 40) = (modQ2 : ℝ) * S ^ 20 / 2 := by
        field_simp
      have hConstLeScalePow19 : (24 : ℝ) ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have hSPow20Factor : S ^ 20 = S * S ^ 19 := by ring
      have hExplicitPowerEstimate : 24 * S ≤ S ^ 20 := by rw [hSPow20Factor]; nlinarith
      have := mul_le_mul_of_nonneg_left hQ2SPow40LeQ1 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      calc 12 * (card w.D : ℝ) * (modQ2 : ℝ) ≤ 12 * S * modQ2 := by gcongr
        _ ≤ (modQ2 : ℝ) * S ^ 20 / 2 := by nlinarith
        _ ≤ (S ^ 20)⁻¹ / 2 * q₁ := by rw [← hSPow40Split]; exact this
    have hτ : uniformEventProb (fun ω ↦ E₆ ω ≠ ρ (liftModularBasisVector (w.binaryFormBasisPolynomial β) (translateModularCoords (w.binaryFormBasisPolynomial β) (X ω) (6 * liftModularBasisVector (w.binaryFormBasisPolynomial β) (Y ω))))) +
        uniformEventProb (fun ω ↦ E' ω ≠ ρ (liftModularBasisVector (w.binaryFormBasisPolynomial β) (Y ω))) + 12 * card w.D * (modQ2 : ℝ) / q₁ ≤ matrixDefectLogSum S := by
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    obtain ⟨hH, hI⟩ := coupled_shift_approx_six_two (w.binaryFormBasisPolynomial β) hXY (hP P hP').1 ρ hu hi hτ
    have h2 : (((2 : ℕ) : ℤ) : 𝓞 L) = 2 := by norm_num
    simp only [h2] at hH
    refine ⟨fun _ ↦ E₆, fun _ o ↦ E₆ o - 4 * E' o, ?_, hI⟩
    unfold IsApproximateUniformResidueFamily
    refine ⟨hH.1, fun α ↦ ?_⟩
    simp only [hrd]
    cases α with
    | inl a => exact hH.2 (Sum.inl a)
    | inr a => exact hH.2 (Sum.inr a)
  have hLocalComparisonCondition : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have hOneLeLPowC2 : (1 : ℝ) ≤ fixedEntryIndex ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * fixedEntryIndex ^ c₂ ≤ G := by
    have h1 := mul_le_mul_of_nonneg_left hLPowC2LeS hPositiveLimitOrScale.le
    have h2 := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hEmbeddedSizeBound
    have h3 := mul_le_mul_of_nonneg_left h2 hPositiveLimitOrScale.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have hAdjacentProfileControl := hasValuationTableEntry_of_indep_split hreg hShiftDataQ1 integerNodeProjectiveConv hV₂ hAdmFirstProfile hst hind hB he hSlopeFamilyProperties
  refine hAdjacentProfileControl.mono ?_ ?_
  · have hScalePowThirtyBound : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * fixedEntryIndex ^ c₂ := le_trans hScalePowThirtyBound (le_mul_of_one_le_right hPositiveLimitOrScale.le hOneLeLPowC2)
    have h2 : l * fixedEntryIndex ^ c₂ * 2 ≤ l * fixedEntryIndex ^ c₂ * fixedEntryIndex := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * fixedEntryIndex ^ (c₂ + 1) = l * fixedEntryIndex ^ c₂ * fixedEntryIndex := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
