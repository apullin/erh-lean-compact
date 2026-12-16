module

public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Amplification.Galois.IndicatorLiftBootstrap
public import Amplification.Galois.ThetaTableAssembly
public import Amplification.Galois.ThetaWitnesses
public import PrimeEstimate.TiledWindowSums
public import Amplification.Windows.ModulusBootstrap
public import Amplification.Galois.SingleBumpApproximation
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.ProfileOrder
public import Amplification.Windows.TrimmedWeights
public import DigitFiltration.Probability.SampleSpaces
public import NumberFieldTransfer.Filtrations.InvariantDecomposition

/-! Establishes valuation table estimates for tiled windows and splits single-channel entries into dyadic ramp slices. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

open Set in
/-- Establishes the single-channel Shukta approximation bound for the tiled window function on [j₁, j₂). -/
theorem approx_bound_tiled_window L [Field L] [NumberField L] [IsGalois ℚ L] (hP : HasSingleLevelWindowEntries L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 100 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → Real.log G ≤ fixedEntryIndex → fixedEntryIndex ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ fixedEntryIndex → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) ^ 4 ≤ G →
    ω.HasPrimeSupportInClosedInterval ((l * Real.exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) ^ c) (Real.exp fixedEntryIndex) → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * fixedEntryIndex →
    w.ShiftData ω S 1 (fun _ : Unit ↦ q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Nat.Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ (tiledWindowProfile (fun x ↦ (iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ ↦ q)
      (z * (∫ μ, tiledWindowProfile (fun x ↦ (iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) * (500 * z * h / η ^ 2 + fixedEntryIndex ^ c))
      (fixedEntryIndex ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c1, hc1⟩ := SmoothedDigitProfiles.approx_bound_single_bump L hP
  let c := c1 + 70
  use c
  intro w ω β S G T η h l z Y b q _ _ j1 j2 hreg data_const_le_T hL
    hLogarithmicScaleBound hGrowthUpperEstimate hLc hη hContEps hInvEtaLeScale hh hh'
    hj hK hBaseScalePos hEmbeddedSizeBound hY hG hW hT hb hlb hFieldAdmissible hbq hqz hz
  let g := iteratedTrimProfile T (nnrealTentBump η)
  let e x := (g x : ℝ)
  let I := integral volume e
  let F x := l * Real.exp (x * h)
  let r : ℝ := kernelSupportRadius η h
  let A := F (j2 + r)
  let B := F (j1 - r)
  let s := Finset.Ico j1 j2
  let K : ℝ := ↑(j2 - j1 : ℤ)
  let k := kernelGridNorm e η h
  let t := tiledWindowProfile e η h l j1 j2
  let Q := T ^ c1
  let M (j : ℤ) := F j * I * Real.log q + F j * Q
  have he : IsTiledWindowKernel η e := is_tiled_kernel_iter_trim_tent hη hContEps (by linarith)
  have hS := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 := zero_lt_one.trans_le hS1
  have hFirstWitness : 1 ≤ T := by linarith
  have hz0 := (Real.log_natCast_nonneg q).trans hqz
  have hcard : ↑s.card = K := by
    dsimp [s, K]
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hK1 : 1 ≤ K := by
    dsimp [K]
    norm_cast
    omega
  have hs : ↑s.card ≤ S :=
    hcard ▸ hK.trans (Real.sqrt_le_self_iff.mpr (.inr hS1))
  have hS4 := Real.rpow_le_self_of_one_le hS1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hTS := hLc.trans hS4
  have hT1 := le_self_pow₀ hFirstWitness (by omega : c ≠ 0) |>.trans hTS
  have hScalePowC1LeS : Q ≤ S := (pow_le_pow_right₀ hFirstWitness (by omega : c1 ≤ c)).trans hTS
  have hLogQLeS := hqz.trans (hz.trans hS4)
  have hF : Monotone F := by intro x y hxy; dsimp [F]; gcongr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hjr := (Int.cast_mono hj.le).trans (le_add_of_nonneg_right hr0)
  have hFactorAdmissibility := hEmbeddedSizeBound.trans (hF hjr)
  have haG : A ^ 2 ≤ G :=
    (pow_le_pow_right₀ ((one_le_pow₀ hS1).trans hFactorAdmissibility) (by decide)).trans hG
  have hl j (hjs : j ∈ s) : S ^ c ≤ F j ∧ F j ≤ A := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hjs
    exact ⟨hEmbeddedSizeBound.trans (hF (Int.cast_mono h1)),
      hF ((Int.cast_mono h2.le).trans (le_add_of_nonneg_right hr0))⟩
  have hk : 1 ≤ k :=
    (show 1 ≤ η / (50 * h) by rw [le_div_iff₀ (by positivity)]; nlinarith).trans
      (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')
  let c0 := (k⁻¹).toNNReal
  have hc0 : ↑c0 = k⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hc : (c0 : ℝ) ≤ 1 := hc0.symm ▸ inv_le_one_of_one_le₀ hk
  have hc' : c0 ≤ 1 := mod_cast hc
  let γ j μ := g (μ / F j)
  have hm j : Measurable (γ j) :=
    (measurable_iterated_trim_tent η T).comp (measurable_id.div_const _)
  have hγ j μ : γ j μ ≤ 1 := by
    exact_mod_cast (he.val_le_half (μ / F j)).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  let p (f : ℝ → NNReal) (_ : Nat.Primes) (_ : Unit) := singleLevelDigitProfile f
  let f j μ := c0 * γ j μ
  have hf j μ : f j μ ≤ 1 := mul_le_one' hc' (hγ j μ)
  have hsum_p (u : Finset ℤ) :
      (∑ j ∈ u, c0 • p (γ j)) = p (fun μ ↦ ∑ j ∈ u, f j μ) := by
    funext P α m μ
    cases m <;> simp [p, f, Finset.sum_apply, singleLevelDigitProfile]
  have adm {g : ℝ → NNReal} {C : NNReal} (hm : Measurable g) (hb : ∀ μ, g μ ≤ C)
      (hC : (C : ℝ) ≤ S) : HasBoundedPrimeDigitProfiles ω S 1 (p g) := by
    refine ⟨fun _ _ ↦ ⟨fun _ ↦ is_bounded_decreasing_single_level hm ⟨C, hb⟩, ?_⟩, by simpa, fun P hP ↦ ?_⟩
    · intro _ m μ
      refine (NNReal.coe_le_coe.2 ?_).trans hC
      cases m <;> simp [p, singleLevelDigitProfile, hb]
    · simpa using ((Real.log_le_iff_le_exp (Nat.cast_pos.2 P.2.pos)).2 (hW P hP).2).trans hT1
  have hI0 : 0 ≤ I := integral_nonneg he.nonneg
  have hI1 : I ≤ 1 := by
    refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
      ((integral_le_measure (s := Ioo (1 - η / 4) (1 + η / 2))
        (fun x _ ↦ by linarith only [he.val_le_half x])
        (fun x hx ↦ (not_ne_iff.mp (mt (he.supp x) hx)).le)).trans ?_)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hA j (hj : j ∈ s) X hX :=
    (hc1 c (by omega) w ω β S G T η (F j) A Y b q hreg
      data_const_le_T hL hLogarithmicScaleBound hGrowthUpperEstimate hLc hη hContEps hInvEtaLeScale
      (hl j hj).1 (hl j hj).2 hY hG hW hT hb hlb hFieldAdmissible hbq (hqz.trans hz) X hX
    ).smul_of_le_one_exact hS0.le hreg.2.1
      (fun _ _ _ ↦ is_bounded_decreasing_single_level (hm j) ⟨1, hγ j⟩) hc'
  have hAll := adm (Finset.measurable_sum s fun j _ ↦ (hm j).const_mul c0)
    (fun μ ↦ by simpa using s.sum_le_card_nsmul (fun j ↦ f j μ) 1 (fun j _ ↦ hf j μ))
    (by simpa using hs)
  have hadmj j (_ : j ∈ s) : HasBoundedPrimeDigitProfiles ω S 1 (c0 • p (γ j)) := by
    rw [show c0 • p (γ j) = p (f j) by simpa using hsum_p {j}]
    exact adm ((hm j).const_mul c0) (hf j) (by simpa)
  have h30 : S ^ 30 ≤ A :=
    (pow_le_pow_right₀ hS1 (by omega)).trans hFactorAdmissibility
  have hsumG : ∑ j ∈ s, ↑c0 * M j ≤ G := by
    have h3 : S ^ 3 ≤ A := (pow_le_pow_right₀ hS1 (by omega)).trans hFactorAdmissibility
    refine (s.sum_le_card_nsmul _ (2 * A * S) ?_).trans ?_
    · intro j hj
      dsimp [M]
      grw [hc, (hl j hj).2, hI1, hLogQLeS, hScalePowC1LeS]
      ring_nf
      exact le_rfl
    · rw [nsmul_eq_mul]
      refine le_trans ?_ haG
      have hs2 : 2 ≤ S := by linarith only [hS]
      linear_combination 2 * A * S * hs + A * h3 + A * S ^ 2 * hs2
  have herr : ↑c0 * (Q / S) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) hc).trans ((div_le_one hS0).2 hScalePowC1LeS)
  have hsum := ShuktaAnalyticData.HasValuationTableEntry.joinVal hreg s hs hadmj ((hsum_p s).symm ▸ hAll) hFieldAdmissible
    (fun j hj ↦ (Finset.single_le_sum (f := fun i ↦ ↑c0 * M i) (fun _ _ ↦ by positivity) hj).trans hsumG)
    hsumG (fun _ _ ↦ herr) hA
  rw [hsum_p] at hsum
  have hsum_coe μ : ↑(∑ j ∈ s, f j μ) = ∑ j ∈ s, e (μ / F j) / k := by
    simp [f, γ, e, NNReal.coe_sum, hc0, div_eq_inv_mul]
  have ht μ : t μ ∈ Icc 0 1 := by
    dsimp [t, tiledWindowProfile]
    split
    · exact discrete_window_mem_Icc he hη hContEps hh hh' ..
    · norm_num [mem_Icc]
  have htcoe μ := Real.coe_toNNReal _ (ht μ).1
  have hLogRatioWindowLe : Real.log (A / B) ≤ K * h + 1 := by
    have hrh : (r - 1) * h < η :=
      (lt_div_iff₀ hh).1 (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
    dsimp [A, B, F, K]
    rw [mul_div_mul_left _ _ hBaseScalePos.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    nlinarith only [hrh, hh', hη, hContEps]
  let δ := 550 * h / η
  have hδ : 0 ≤ δ := by positivity
  have hAdmTiledWindow := adm (TiledWindowIntegral.measurable_tiled_window_profile ..).real_toNNReal
    (fun μ ↦ Real.toNNReal_le_one.2 (ht μ).2) (by simpa)
  intro X hX
  have h1 := sum_scaled_kernel_le_tiled_window he hη hContEps hh hh' hBaseScalePos j1 j2
  have h2 := sum_exp_div_kernel_grid_norm_le he hη hContEps hh hh' hBaseScalePos j1 j2
  have h70 : 100 * T + 550 ≤ T ^ 70 :=
    (show 100 * T + 550 ≤ T ^ 3 by
      nlinarith only [hL, mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg T)]).trans
      (pow_le_pow_right₀ hFirstWitness (by decide))
  have hp : 1 ≤ Q := one_le_pow₀ hFirstWitness
  refine ((hsum X hX).of_profile_error_le_sq hAll hAdmTiledWindow (mul_nonneg hδ (Real.sqrt_nonneg (K * h + 1))) (by
    intro P _
    simp [Cone.submoduleDimensionGap, p, singleLevelDigitProfile]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (SmoothedDigitProfiles.digit_error_le_log_integral
      (mul_pos hBaseScalePos (Real.exp_pos _))
      (hF ((sub_le_self _ hr0).trans hjr)) hδ ?_ ?_).trans ?_
    · intro μ
      rw [hsum_coe, htcoe]
      exact SmoothedDigitProfiles.abs_sum_kernel_sub_tiled_window_le he hη hContEps hh hh' hBaseScalePos j1 j2 μ
    · intro μ hμ
      apply SmoothedDigitProfiles.mem_support_of_sum_kernel_ne_tiled he hη hContEps hh hh' hBaseScalePos j1 j2
      change _ ≠ t μ
      rw [← hsum_coe, ← htcoe μ]
      exact_mod_cast hμ
    · gcongr)).mono ?_ ?_
  · calc
      _ = Real.log q * ∑ j ∈ s, F j * I / k + Q * ∑ j ∈ s, F j / k + S ^ 30 := by
        congr 1
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, M, hc0]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := by
        have hmain := mul_le_mul hqz h1 (Finset.sum_nonneg fun j _ ↦ by positivity) hz0
        have hpow : 100 * T + 1 ≤ T ^ 70 := by linarith only [h70, hL]
        linear_combination hmain + Q * h2 + 100 * A * Q * hInvEtaLeScale + A * Q * hpow + A * hp + h30
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ Q / S) hc
    have h2 := one_le_mul_of_one_le_of_one_le hK1 hp
    have h3 : 2 ≤ T ^ 70 := by linarith only [h70,hL]
    have h550 : 550 ≤ T ^ c := (show 550 ≤ T ^ 70 by linarith only [h70,hL]).trans
      (pow_le_pow_right₀ hFirstWitness (by omega))
    linear_combination K * h1 + h2 / S + K * (Q / S) * h3 + h / η * √(K * h + 1) * h550

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem ShuktaAnalyticData.HasValuationTableEntry.of_reindexing {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) {σ'} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.HasValuationTableEntry ω S n a β (fun α ↦ q' (eqv α)) B e) :
    w.HasValuationTableEntry ω S n (fun P ↦ a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : IsLocallyUniform fun o α ↦ X (eqv α) o := by
    have := DigitProbabilityLemmas.locally_uniform_comp_equiv hX (Equiv.piCongrLeft (fun α ↦ modularBasisCoordinates w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α ↦ X (eqv α)) hX').of_reindexing hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X α₁ o)) = fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X (eqv α) o)) ∘ eqv.symm) = fun α o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem reindex_valuation_table_entry {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n Q : ℕ} (h : w.ShiftData ω S n fun _ : Unit ↦ Q)
    (ι : Type) : w.ShiftData ω S n fun _ : ι ↦ Q := fun _ ↦ h ()


theorem iterated_dyadic_split_entry {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ'} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.ShiftData ω S n q) (h' : w.ShiftData ω S n q') : w.ShiftData ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

private theorem ShuktaAnalyticData.HasValuationTableEntry.swap {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n fun P ↦ Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.HasValuationTableEntry ω S n (fun P ↦ Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.HasValuationTableEntry ω S n (fun P ↦ Sum.elim (a' P) (a P)) β (Sum.elim q' q) B e := by
  have h1 := (h.smul_profile_entry (q' := fun x ↦ Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).of_reindexing hst (Equiv.sumComm σ σ')
  exact h1.split_at_threshold fun P _ ↦ by funext x; rcases x with x | x <;> rfl

end Shapes

open Nat in
theorem ShuktaAnalyticData.HasValuationTableEntry.dyadic_halve_slices {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n r : ℕ}
    {a : Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, IsBoundedDecreasingDigitProfile n (a P))
    (hDepthLogPrimeBudget : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (hScaleNonneg : w.ShiftData ω S n fun _ : Unit ↦ Q₀) (hQ₁ : w.ShiftData ω S n fun _ : Unit ↦ Q₁)
    (hQ₂ : w.ShiftData ω S n fun _ : Unit ↦ Q₂) (hWitnessSideConditions : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1) {β : L ≃ₐ[ℚ] L}
    (h : w.HasValuationTableEntry ω S n (fun P (j : Fin (2 ^ r)) m μ ↦ binomialLayer (2 * t) j (a P m μ)) β (fun _ ↦ Q₀) B e) :
    w.HasValuationTableEntry ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ ↦ binomialLayer t k (a P m μ)) β (fun _ ↦ Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS := hreg.1.1
  have hScalePowerLowerBound : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG := le_trans (by positivity) hreg.1.2.1
  have hScalePowThirtyBound : (0 : ℝ) ≤ S ^ 30 := by positivity
  have hInversePowerBound : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have hTwoDivSSplit : 2 / S = 1 / S + 1 / S := by ring
  have hThreeDivSSplit : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have hPositiveOrNonneg := t.2
  have hUniformBound : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx ↦
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have hQ2MulSPow20LeQ0 : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (cast_nonneg _) hScalePowerLowerBound
    linarith
  have hF : HasBoundedPrimeDigitProfiles ω S n fun P (j : Fin (2 ^ r)) m μ ↦ binomialLayer (2 * t) j (a P m μ) := by
    refine ⟨fun P hP ↦ ⟨fun j ↦ (ha P hP).binomialLayer _ _, fun j m μ ↦ hUniformBound _ (centered_val_inf_le_map _ _ _)⟩, ?_, hDepthLogPrimeBudget⟩
    simp only [Fintype.card_fin, cast_pow, cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, cast_pow, cast_ofNat]; linarith)
    (reindex_valuation_table_entry hScaleNonneg _) (reindex_valuation_table_entry hQ₁ _) (fun _ ↦ hWitnessSideConditions) (θ := t) (by linarith)
    (by linarith) (by linarith)
  have hF₁ : HasBoundedPrimeDigitProfiles ω S n fun P ↦ Sum.elim (fun (j : Fin (2 ^ r)) m μ ↦ min (binomialLayer (2 * t) j (a P m μ)) t)
      (fun (j : Fin (2 ^ r)) m μ ↦ binomialLayer (2 * t) j (a P m μ) - t) := by
    refine ⟨fun P hP ↦ ⟨?_, ?_⟩, ?_, hDepthLogPrimeBudget⟩
    · rintro (j | j)
      exacts [((ha P hP).binomialLayer _ _).min_threshold t, ((ha P hP).binomialLayer _ _).sub_threshold t]
    · rintro (j | j) m μ
      · exact hUniformBound _ ((min_le_right _ _).trans h2t)
      · exact hUniformBound _ (tsub_le_self.trans (centered_val_inf_le_map _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, cast_add, cast_pow, cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, cast_add, cast_pow, cast_ofNat]; linarith)
    (iterated_dyadic_split_entry (reindex_valuation_table_entry hScaleNonneg _) (reindex_valuation_table_entry hQ₁ _))
    (reindex_valuation_table_entry hQ₂ _) (by rintro (x | x); exacts [hQ2MulSPow20LeQ0, h12]) (θ := 0) (by simp; linarith)
    (by linarith) (by linarith)
  have hExtendedFactorization := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, cast_add, cast_pow, cast_ofNat]; linarith) 0
  have h4 := h2.swap hExtendedFactorization
  have h5 := h4.drop hreg hExtendedFactorization.swap
    (iterated_dyadic_split_entry (reindex_valuation_table_entry hQ₂ _)
      (iterated_dyadic_split_entry (reindex_valuation_table_entry hScaleNonneg _) (reindex_valuation_table_entry hQ₁ _)))
    (by linarith) (by linarith)
  have hTerminalRelation := h5.of_reindexing hExtendedFactorization.swap.restrict_to_left_inputs (finPowTwoInterleaveEquiv r) (q' := fun _ ↦ Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (j : Fin (2 ^ r)) m μ ↦ min (binomialLayer (2 * t) j (a P m μ)) t)
        (fun (j : Fin (2 ^ r)) m μ ↦ binomialLayer (2 * t) j (a P m μ) - t) x m μ - 0 =
        binomialLayer t (finPowTwoInterleaveEquiv r x) (a P m μ) := by
    rintro P (j | j) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [fin_pow_two_interleave_inl, min_dyadic_slice_double_eq_even]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [fin_pow_two_interleave_inr, sub_dyadic_slice_double_eq_odd]
  have h7 := hTerminalRelation.split_at_threshold (b := fun P (k : Fin (2 ^ (r + 1))) m μ ↦ binomialLayer t k (a P m μ)) fun P _ ↦ by
    funext k m μ
    exact (key P ((finPowTwoInterleaveEquiv r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ValuationTableReindex

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem shifted_system_congr_profile {σ} [Fintype σ] [DecidableEq σ] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} {B e : ℝ} (h : w.HasCubicRadiusDigitLift ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.HasCubicRadiusDigitLift ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE ↦ by rw [← hab P hP]; exact hd P hP E hE⟩

theorem valuation_table_entry_mono {σ} [Fintype σ] [DecidableEq σ] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' :=
  fun X hX ↦ (h X hX).mono hB he

/-- Reindexes a valuation-table entry along a bijection between finite channel index types. -/
theorem hasValuationTableEntry_reindex {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : ShuktaAnalyticData L}
    {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : HasBoundedPrimeDigitProfiles ω S n a) (hLevelLe : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.HasValuationTableEntry ω S n a β p B e) : w.HasValuationTableEntry ω S n a' β q B e := by
  obtain rfl : p = fun α ↦ q (eq α) := funext hp
  intro X hX
  have hX' : IsLocallyUniform fun o (α : σ) ↦ X (eq α) o := by
    have := DigitProbabilityLemmas.locally_uniform_comp_equiv hX (Equiv.piCongrLeft (fun β ↦ modularBasisCoordinates w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α ↦ X (eq α)) hX').of_reindexing hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X β₁ o)) = fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X (eq α) o)) ∘ eq.symm) = fun β' o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine shifted_system_congr_profile h1 fun P hP ↦ ?_
  funext β'
  simp [hLevelLe P hP]

end ValuationTableReindex

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Splits a single-channel valuation-table entry into 2^h rescaled ramp-slice channels at the cost of a modulus factor. -/
theorem hasValuationTableEntry_dyadic_split (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G Θ B e : ℝ} {n h q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {β : L ≃ₐ[ℚ] L}
    (hreg : w.ShiftScaleData ω S G) (hh : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (hThetaLeS : Θ ≤ S)
    (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h)) (hFieldAdmissible : w.ShiftData ω S n fun _ : Fin (2 ^ h) ↦ q)
    (hShiftDataQ1 : w.ShiftData ω S n fun _ : Unit ↦ q₁) {a : Nat.Primes → ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, IsBoundedDecreasingDigitProfile n (a P)) (hProfileLeTheta : ∀ P ∈ ω.S, ∀ m μ, (a P m μ : ℝ) ≤ Θ)
    (hB : B + h * S ^ 46 ≤ G) (he : (2 : ℝ) ^ h * (e + 3 * h / S) ≤ 1)
    (hEntryAtEachLevel : w.HasValuationTableEntry ω S n (fun P (_ : Unit) ↦ a P) β (fun _ ↦ q₁) B e) :
    w.HasValuationTableEntry ω S n (fun P (α : Fin (2 ^ h)) m μ ↦ min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - α))) β
      (fun _ ↦ q) ((2 : ℝ) ^ h / Θ * (B + h * S ^ 46)) ((2 : ℝ) ^ h / Θ * (e + 3 * h / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hω : w.HasFiniteSupportBound ω := hreg.2.1
  have hDoubleScaleEstimate : 2 * (2 : ℝ) ^ h ≤ S := by
    set u := S ^ ((1 : ℝ) / 4) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg hS0.le _
    have hJointInputOrErrorBound : u ^ 4 = S := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
      norm_num
    have hu2 : 2 ≤ u := by
      by_contra hc'
      have hc : u < 2 := lt_of_not_ge hc'
      have := pow_lt_pow_left₀ hc hu0 (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at this
      linarith
    have hu3 : (8 : ℝ) ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu2 3
      norm_num at this
      linarith
    have : 2 * u ≤ u ^ 4 := by nlinarith
    linarith
  have hScalePowThirtyBound : (0 : ℝ) ≤ S ^ 30 := by positivity
  have he1 : e + 3 * h / S ≤ 1 := by
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
      nlinarith
  have hThreeHSPow30Le : (3 * h : ℝ) * S ^ 30 ≤ h * S ^ 46 := by
    have hThreeSPow30Le46 : 3 * S ^ 30 ≤ S ^ 46 := by
      have hSixteenQuotientLe : S ≤ S ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  set c0 : ℕ := ⌈S ^ 20⌉₊ with hc0
  have hSPow20LeCeil : S ^ 20 ≤ c0 := Nat.le_ceil _
  have hCeilSPow20Pos : 0 < c0 := Nat.ceil_pos.2 (by positivity)
  have hModulusPositive : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hModPowCeilNeZero : ∀ k, NeZero (q * c0 ^ k) := fun k ↦ ⟨(Nat.mul_pos hModulusPositive (pow_pos hCeilSPow20Pos k)).ne'⟩
  have hShiftDataQ0 : w.ShiftData ω S n fun _ : Unit ↦ q := fun _ ↦ hFieldAdmissible ⟨0, by positivity⟩
  have hDenominatorCondition : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hShiftDataPowCeil : ∀ k ≤ 2 * h, w.ShiftData ω S n fun _ : Unit ↦ q * c0 ^ k := fun k hk _ ↦ by
    have hlo : q ≤ q * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos hCeilSPow20Pos k)
    have hhi : q * c0 ^ k ≤ q₁ := hq₁ ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hCeilSPow20Pos hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hModulusPositive.trans_le hlo)
      (by exact_mod_cast hhi)) hDenominatorCondition).trans (hShiftDataQ1 ()).1, fun P hP ↦ ((hShiftDataQ0 ()).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have hModStepSPow20Le : ∀ k, ((q * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (k + 1) : ℕ) : ℝ) := fun k ↦ by
    push_cast
    have : (0 : ℝ) ≤ q * c0 ^ k := by positivity
    calc (q : ℝ) * c0 ^ k * S ^ 20 ≤ q * c0 ^ k * c0 := mul_le_mul_of_nonneg_left hSPow20LeCeil this
      _ = q * c0 ^ (k + 1) := by ring
  have hLogModulusLeTime : Real.log q ≤ S := by
    have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
    have h0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hModulusPositive)
    nlinarith [(hShiftDataQ0 ()).1]
  have hDepthLogPrimeBudget : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP ↦ by
    have h1 := (hShiftDataQ0 ()).2 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have hScalePowerLowerBound : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have : ((P : ℕ) : ℝ) ^ n ≤ q := by nlinarith
    calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log hP0 this
      _ ≤ S := hLogModulusLeTime
  have hDyadicSplitInd : ∀ r, r ≤ h → w.HasValuationTableEntry ω S n (fun P (j : Fin (2 ^ r)) m μ ↦ binomialLayer (Θ.toNNReal / 2 ^ r) j (a P m μ))
      β (fun _ ↦ q * c0 ^ (2 * (h - r))) (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have e0 : Unit ≃ Fin (2 ^ 0) := ⟨fun _ ↦ ⟨0, by norm_num⟩, fun _ ↦ (), fun _ ↦ rfl, fun k ↦
        Fin.ext (by have := k.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp)⟩
      have hAdmA0 : HasBoundedPrimeDigitProfiles ω S n fun P (_ : Unit) ↦ a P :=
        ⟨fun P hP ↦ ⟨fun _ ↦ ha P hP, fun _ m μ ↦ (hProfileLeTheta P hP m μ).trans hThetaLeS⟩, by simp; linarith, hDepthLogPrimeBudget⟩
      have h0 := ValuationTableReindex.hasValuationTableEntry_reindex e0 (q := fun _ ↦ q * c0 ^ (2 * (h - 0))) (p := fun _ ↦ q₁)
        (fun _ ↦ by simp [hq₁]) hAdmA0 (a' := fun P (j : Fin (2 ^ 0)) m μ ↦ binomialLayer (Θ.toNNReal / 2 ^ 0) j (a P m μ))
        (fun P hP _ ↦ by
          funext m μ
          have hx : a P m μ ≤ Θ.toNNReal := by
            rw [Real.le_toNNReal_iff_coe_le hThetaNonneg]
            exact hProfileLeTheta P hP m μ
          have hj : ((e0 () : Fin (2 ^ 0)) : ℕ) = 0 := by
            have := (e0 ()).2
            simp only [pow_zero, Nat.lt_one_iff] at this
            exact this
          simp only [hj, binomialLayer, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
          exact (min_eq_right hx).symm) hEntryAtEachLevel
      exact h0.mono (by simp) (by simp)
    | succ r ih =>
      intro hr1
      have ih' := ih (by omega)
      have hRightSideCondition : Θ.toNNReal / 2 ^ r = 2 * (Θ.toNNReal / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      rw [hRightSideCondition] at ih'
      have hRSuccLeH : (r : ℝ) + 1 ≤ h := by exact_mod_cast hr1
      have ht : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) = Θ / 2 ^ r := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hThetaNonneg]
          push_cast
          ring
        rw [h1]
        exact (div_le_self hThetaNonneg (one_le_pow₀ (by norm_num))).trans hThetaLeS
      have hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
        linarith
      have e1 : 2 * (h - r) = (2 * (h - r) - 1) + 1 := by omega
      have e2 : 2 * (h - r) - 1 = 2 * (h - (r + 1)) + 1 := by omega
      have hWitnessSideConditions : ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r)) : ℕ) : ℝ) := by
        have := hModStepSPow20Le (2 * (h - r) - 1)
        rwa [← e1] at this
      have h12 : ((q * c0 ^ (2 * (h - (r + 1))) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) := by
        have := hModStepSPow20Le (2 * (h - (r + 1)))
        rwa [← e2] at this
      have hB' : B + 3 * r * S ^ 30 + 2 * S ^ 30 ≤ G := by
        nlinarith [mul_le_mul_of_nonneg_right hRSuccLeH hScalePowThirtyBound]
      have hBasisEmbeddingOrPos : e + 3 * r / S + 2 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 2) / S ≤ 3 * h / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 2 / S = e + (3 * r + 2) / S := by ring
        linarith
      have hDiscretizationApproximation := ShuktaAnalyticData.HasValuationTableEntry.dyadic_halve_slices hreg ha hDepthLogPrimeBudget ht hr (Q₀ := q * c0 ^ (2 * (h - r)))
        (Q₁ := q * c0 ^ (2 * (h - r) - 1)) (Q₂ := q * c0 ^ (2 * (h - (r + 1)))) (hShiftDataPowCeil _ (by omega))
        (hShiftDataPowCeil _ (by omega)) (hShiftDataPowCeil _ (by omega)) hWitnessSideConditions h12 hB' hBasisEmbeddingOrPos ih'
      refine hDiscretizationApproximation.mono ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : w.HasValuationTableEntry ω S n (fun P (j : Fin (2 ^ h)) m μ ↦ binomialLayer (Θ.toNNReal / 2 ^ h) j (a P m μ)) β (fun _ ↦ q)
      (B + 3 * h * S ^ 30) (e + 3 * h / S) := (hDyadicSplitInd h le_rfl).smul_profile_entry (by funext; simp)
  have hThetaPos : 0 < Θ := by linarith
  set c : ℝ≥0 := ((2 : ℝ) ^ h / Θ).toNNReal with hCenteredTermDef
  have hc : (c : ℝ) = 2 ^ h / Θ := Real.coe_toNNReal _ (by positivity)
  have hcle : (c : ℝ) ≤ 2 ^ h := by
    rw [hc]
    exact div_le_self (by positivity) hΘ
  have hAdmSplitLayers : HasBoundedPrimeDigitProfiles ω S n fun P (j : Fin (2 ^ h)) m μ ↦ binomialLayer (Θ.toNNReal / 2 ^ h) j (a P m μ) := by
    refine ⟨fun P hP ↦ ⟨fun j ↦ (ha P hP).binomialLayer _ _, fun j m μ ↦ ?_⟩, ?_, hDepthLogPrimeBudget⟩
    · have h1 : ((binomialLayer (Θ.toNNReal / 2 ^ h) j (a P m μ) : ℝ≥0) : ℝ) ≤ ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (centered_val_inf_le_map _ _ _)
      have h2 : ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) ≤ Θ := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ hThetaNonneg]
        push_cast
        exact div_le_self hThetaNonneg (one_le_pow₀ (by norm_num))
      linarith
    · simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have hAdmScaledSplitLayers : HasBoundedPrimeDigitProfiles ω S n (c • fun P (j : Fin (2 ^ h)) m μ ↦ binomialLayer (Θ.toNNReal / 2 ^ h) j (a P m μ)) := by
    refine ⟨fun P hP ↦ ⟨fun j ↦ ((ha P hP).binomialLayer _ _).const_mul_of_profile_bound c, fun j m μ ↦ ?_⟩, hAdmSplitLayers.2.1, hDepthLogPrimeBudget⟩
    show ((c * binomialLayer (Θ.toNNReal / 2 ^ h) j (a P m μ) : ℝ≥0) : ℝ) ≤ S
    rw [hCenteredTermDef, rescaled_dyadic_slice_eq_ramp hThetaPos]
    have : ((min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - (j : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    linarith
  have hce : (c : ℝ) * (e + 3 * h / S) ≤ 1 := by
    rw [hc]
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ h / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ h / Θ ≤ 2 ^ h := div_le_self (by positivity) hΘ
      nlinarith
  have hfin : w.HasValuationTableEntry ω S n (c • fun P (j : Fin (2 ^ h)) m μ ↦ binomialLayer (Θ.toNNReal / 2 ^ h) j (a P m μ)) β
      (fun _ ↦ q) (c * (B + 3 * h * S ^ 30)) (c * (e + 3 * h / S) + 1 / S) := by
    intro X hX
    exact (hH X hX).smul hreg (split_mismatch_prob_le_ratio w (by linarith) hω hAdmSplitLayers hFieldAdmissible hX) (by linarith)
      (split_mismatch_prob_le_ratio w (by linarith) hω hAdmScaledSplitLayers hFieldAdmissible hX) (by linarith) he1 hce
  refine (hfin.split_at_threshold fun P _ ↦ ?_).mono ?_ ?_
  · funext j m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact rescaled_dyadic_slice_eq_ramp hThetaPos h j (a P m μ)
  · rw [hc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hc]

theorem ShuktaAnalyticData.HasValuationTableEntry.mono_bounds {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hNonnegOrNonzero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hNonnegOrNonzero, hfe.trans he, hf⟩


end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
