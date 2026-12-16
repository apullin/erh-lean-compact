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
  have hS := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 := zero_lt_one.trans_le hS1
  have hFirstWitness : 1 ≤ T := by linarith
  have he : IsTiledWindowKernel η e := is_tiled_kernel_iter_trim_tent hη hContEps hFirstWitness
  have hz0 := (Real.log_natCast_nonneg q).trans hqz
  have hcard : ↑s.card = K := by
    dsimp [s, K]
    exact_mod_cast Int.card_Ico_of_le j1 j2 hj.le
  have hK1 : 1 ≤ K := by
    dsimp [K]
    exact_mod_cast (by omega : 1 ≤ j2 - j1)
  have hs : ↑s.card ≤ S :=
    hcard ▸ hK.trans (Real.sqrt_le_self_iff.mpr (.inr hS1))
  have hS4 := Real.rpow_le_self_of_one_le hS1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hTS := hLc.trans hS4
  have hT1 := (le_self_pow₀ hFirstWitness (by omega : c ≠ 0)).trans hTS
  have hQ : Q ≤ S := (pow_le_pow_right₀ hFirstWitness (by omega : c1 ≤ c)).trans hTS
  have hLogQLeS := hqz.trans (hz.trans hS4)
  have hF : Monotone F := by intro x y hxy; dsimp [F]; gcongr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hjr := (Int.cast_mono hj.le).trans (le_add_of_nonneg_right hr0)
  have hApow {i : ℕ} (hi : i ≤ c) : S ^ i ≤ A :=
    (pow_le_pow_right₀ hS1 hi).trans (hEmbeddedSizeBound.trans (hF hjr))
  have haG : A ^ 2 ≤ G :=
    (pow_le_pow_right₀ (by simpa using hApow (Nat.zero_le c)) (by decide)).trans hG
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
  have adm {g : ℝ → ℝ≥0} {C : ℝ≥0} (hm : Measurable g) (hb : ∀ μ, g μ ≤ C)
      (hC : (C : ℝ) ≤ S) : HasBoundedPrimeDigitProfiles ω S 1 (p g) :=
    ThreeNodeBump.admissible_prime_weight_family hS1 hC
      (fun P hP ↦ ((Real.log_le_iff_le_exp (Nat.cast_pos.2 P.2.pos)).2 (hW P hP).2).trans hT1)
      (fun _ _ ↦ ⟨hm, fun μ ↦ NNReal.coe_le_coe.2 (hb μ)⟩)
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
      (fun P hP ↦ ((adm (hm j) (hγ j) (by simpa)).1 P hP).1) hc'
  have hAll := adm (Finset.measurable_sum s fun j _ ↦ (hm j).const_mul c0)
    (fun μ ↦ by simpa using s.sum_le_card_nsmul (fun j ↦ f j μ) 1 (fun j _ ↦ hf j μ))
    (by simpa using hs)
  have hadmj j (_ : j ∈ s) : HasBoundedPrimeDigitProfiles ω S 1 (c0 • p (γ j)) := by
    rw [show c0 • p (γ j) = p (f j) by simpa using hsum_p {j}]
    exact adm ((hm j).const_mul c0) (hf j) (by simpa)
  have h30 : S ^ 30 ≤ A := hApow (by omega)
  have hsumG : ∑ j ∈ s, ↑c0 * M j ≤ G := by
    have h3 : S ^ 3 ≤ A := hApow (by omega)
    refine (s.sum_le_card_nsmul _ (2 * A * S) ?_).trans ?_
    · intro j hj
      dsimp [M]
      grw [hc, (hl j hj).2, hI1, hLogQLeS, hQ]
      ring_nf
      rfl
    · rw [nsmul_eq_mul]
      refine le_trans ?_ haG
      have hs2 : 2 ≤ S := by linarith only [hS]
      linear_combination 2 * A * S * hs + A * h3 + A * S ^ 2 * hs2
  have herr : ↑c0 * (Q / S) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) hc).trans ((div_le_one hS0).2 hQ)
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
    · exact ⟨le_rfl, zero_le_one⟩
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
        have h1 := sum_scaled_kernel_le_tiled_window he hη hContEps hh hh' hBaseScalePos j1 j2
        have h2 := sum_exp_div_kernel_grid_norm_le he hη hContEps hh hh' hBaseScalePos j1 j2
        have hmain := mul_le_mul hqz h1 (Finset.sum_nonneg fun _ _ ↦ by positivity) hz0
        have hpow : 100 * T + 1 ≤ T ^ 70 := by linarith only [h70, hL]
        linear_combination hmain + Q * h2 + 100 * A * Q * hInvEtaLeScale + A * Q * hpow + A * hp + h30
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    grw [hc]
    have h2 := one_le_mul_of_one_le_of_one_le hK1 hp
    have h3 : 2 ≤ T ^ 70 := by linarith only [h70,hL]
    have h550 : 550 ≤ T ^ c := (show 550 ≤ T ^ 70 by linarith only [h70,hL]).trans
      (pow_le_pow_right₀ hFirstWitness (by omega))
    linear_combination h2 / S + K * (Q / S) * h3 + h / η * √(K * h + 1) * h550

open scoped NumberField
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {σ : Type} [Fintype σ] [DecidableEq σ] in
theorem ShuktaAnalyticData.HasValuationTableEntry.of_reindexing {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) {σ'} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.HasValuationTableEntry ω S n a β (fun α ↦ q' (eqv α)) B e) :
    w.HasValuationTableEntry ω S n (fun P ↦ a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : IsLocallyUniform fun o α ↦ X (eqv α) o :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hX
      (Equiv.piCongrLeft (fun α ↦ modularBasisCoordinates w.D (q' α)) eqv).symm
  convert (h _ hX').of_reindexing hst eqv using 1
  funext α
  exact congrArg (fun i o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X i o))
    (eqv.apply_symm_apply α).symm

namespace ValuationTableReindex

theorem valuation_table_entry_mono {σ} [Fintype σ] [DecidableEq σ] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' :=
  h.mono hB he

/-- Reindexes a valuation-table entry along a bijection between finite channel index types. -/
theorem hasValuationTableEntry_reindex {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : ShuktaAnalyticData L}
    {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : HasBoundedPrimeDigitProfiles ω S n a) (hLevelLe : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.HasValuationTableEntry ω S n a β p B e) : w.HasValuationTableEntry ω S n a' β q B e := by
  obtain rfl : p = fun α ↦ q (eq α) := funext hp
  refine (h.of_reindexing hst eq).split_at_threshold fun P hP ↦ ?_
  funext α
  simp [hLevelLe P hP]

end ValuationTableReindex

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
  have hS := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hTheta0 : 0 < Θ := by linarith
  have hcard : 2 * (2 : ℝ) ^ h ≤ S := by
    rw [← Real.mul_self_sqrt hS0.le]
    refine mul_le_mul (Real.le_sqrt_of_sq_le (by linarith)) (hh.trans ?_) (by positivity) (by positivity)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hcost : 3 * S ^ 30 ≤ S ^ 46 := calc
    _ ≤ S ^ 30 * S := by rw [mul_comm 3]; gcongr; linarith
    _ = S ^ 31 := (pow_succ S 30).symm
    _ ≤ _ := pow_le_pow_right₀ hS1 (by decide)
  let cost (r : ℕ) := B + r * S ^ 46
  let err (r : ℕ) := e + 3 * r / S
  have herr {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2 ^ h) : x * err h ≤ 1 := by
    by_cases hnonneg : 0 ≤ err h
    · exact (mul_le_mul_of_nonneg_right hx' hnonneg).trans he
    · exact (mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge hnonneg)).trans zero_le_one
  have he1 : err h ≤ 1 := by simpa using herr zero_le_one (one_le_pow₀ one_le_two)
  have hbudget {r : ℕ} (hr : r ≤ h) : cost r ≤ G ∧ err r ≤ 1 :=
    ⟨(show cost r ≤ cost h by dsimp [cost]; gcongr).trans hB,
      (show err r ≤ err h by dsimp [err]; gcongr).trans he1⟩
  let c0 := ⌈S ^ 20⌉₊
  let modulus k := q * c0 ^ k
  have hc0 : 0 < c0 := Nat.ceil_pos.2 (by positivity)
  have hpos k : 0 < modulus k := Nat.mul_pos (NeZero.pos q) (pow_pos hc0 k)
  have : ∀ k, NeZero (modulus k) := fun k ↦ ⟨(hpos k).ne'⟩
  let first : Fin (2 ^ h) := ⟨0, by positivity⟩
  have hbase := hFieldAdmissible first
  have hmono {i j : ℕ} (hij : i ≤ j) : modulus i ≤ modulus j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc0 hij)
  have hmod {σ : Type} [Fintype σ] [DecidableEq σ] k (hk : k ≤ 2 * h) :
      w.ShiftData ω S n (fun _ : σ ↦ modulus k) := fun _ ↦ by
    have hlo : q ≤ modulus k := by simpa [modulus] using hmono (Nat.zero_le k)
    have hhi : modulus k ≤ q₁ := hq₁ ▸ hmono hk
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hpos k)
      (by exact_mod_cast hhi)) (Nat.cast_nonneg _)).trans (hShiftDataQ1 ()).1, fun P hP ↦ ?_⟩
    exact (hbase.2 P hP).trans (by exact_mod_cast hlo)
  have hstep k : (modulus k : ℝ) * S ^ 20 ≤ modulus (k + 1) := by
    push_cast [modulus]
    rw [pow_succ (↑c0 : ℝ) k, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hlog (P : Nat.Primes) (hP : P ∈ ω.S) : (n : ℝ) * Real.log P ≤ S := by
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
    have hPq : (P : ℝ) ^ n ≤ q := calc
      _ ≤ 4 * (P : ℝ) ^ n := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ 4 * (P : ℝ) ^ n * S ^ 20 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS1)
      _ ≤ _ := hbase.2 P hP
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 _) hPq).trans
      ((ShuktaAnalyticData.ShiftData.toRationalShuktaData w hFieldAdmissible first).1)
  let width (r : ℕ) := Θ.toNNReal / 2 ^ r
  let layer r (P : Nat.Primes) (j : Fin (2 ^ r)) m μ := binomialLayer (width r) j (a P m μ)
  have hwidth r : (width r : ℝ) ≤ S := by
    simp only [width, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_toNNReal _ hTheta0.le]
    exact (div_le_self hTheta0.le (one_le_pow₀ one_le_two)).trans hThetaLeS
  have hcards {r : ℕ} (hr : r ≤ h) : 2 * (Fintype.card (Fin (2 ^ r)) : ℝ) ≤ S := by
    simpa using (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hr) (by norm_num) |>.trans hcard)
  have hadm r (hr : r ≤ h) : HasBoundedPrimeDigitProfiles ω S n (layer r) := by
    refine ⟨fun P hP ↦ ⟨fun j ↦ (ha P hP).binomialLayer _ _, fun j m μ ↦
      (NNReal.coe_le_coe.2 (centered_val_inf_le_map _ _ _)).trans (hwidth r)⟩, by linarith [hcards hr], hlog⟩
  have hsplit : ∀ r ≤ h, w.HasValuationTableEntry ω S n (layer r)
      β (fun _ ↦ modulus (2 * (h - r))) (cost r) (err r) := by
    intro r
    induction r with
    | zero =>
      intro _
      have ha0 : HasBoundedPrimeDigitProfiles ω S n (fun P (_ : Unit) ↦ a P) :=
        ⟨fun P hP ↦ ⟨fun _ ↦ ha P hP, fun _ m μ ↦ (hProfileLeTheta P hP m μ).trans hThetaLeS⟩,
          by simp; linarith, hlog⟩
      have h0 := ValuationTableReindex.hasValuationTableEntry_reindex
        (σ' := Fin (2 ^ 0)) finOneEquiv.symm (q := fun _ ↦ modulus (2 * (h - 0)))
        (fun _ ↦ by simpa [modulus, c0] using hq₁) ha0 (a' := layer 0)
        (fun P hP _ ↦ by
          funext m μ
          have hx := (Real.le_toNNReal_iff_coe_le hTheta0.le).2 (hProfileLeTheta P hP m μ)
          simp [layer, width, binomialLayer, min_eq_right hx]) hEntryAtEachLevel
      simpa [cost, err] using h0
    | succ r ih =>
      intro hr
      let k := 2 * (h - (r + 1))
      have hk : 2 * (h - r) = k + 2 := by dsimp [k]; omega
      have hr0 : r ≤ h := by omega
      have hA := hadm r hr0
      have hG : 0 ≤ G := le_trans (by positivity) hreg.1.2.1
      have hp0 : 0 ≤ S ^ 30 := by positivity
      have hinv : 0 ≤ 1 / S := by positivity
      have hb := (hbudget hr).1
      have he' := (hbudget hr).2
      rw [show cost (r + 1) = cost r + S ^ 46 by push_cast [cost]; ring] at hb
      rw [show err (r + 1) = err r + 1 / S + 1 / S + 1 / S by push_cast [err]; ring] at he'
      have shift0 := hmod (σ := Fin (2 ^ r)) (k + 2) (by dsimp [k]; omega)
      have shift1 := hmod (σ := Fin (2 ^ r)) (k + 1) (by dsimp [k]; omega)
      have shift2 := hmod (σ := Fin (2 ^ r) ⊕ Fin (2 ^ r)) k (by dsimp [k]; omega)
      have hI := ih hr0
      rw [hk] at hI
      -- Split at the halved width, then lower both channel moduli together.
      have splitEntry := hI.split hreg hA (hcards hr0) shift0 shift1 (fun _ ↦ hstep (k + 1)) (θ := width (r + 1))
        (hwidth _) (by linarith [hcost]) (by linarith)
      have hAs := hA.split (hcards hr0) (width (r + 1))
      have reducedEntry := splitEntry.exists_three_step_width_amplification hreg hAs
        (by simpa [Fintype.card_sum, Fintype.card_fin, pow_succ, mul_two] using hcards hr)
        (by rintro (x | x); exacts [shift0 x, shift1 x]) shift2
        (by
          have hle : (modulus (k + 1) : ℝ) ≤ modulus (k + 2) := by
            exact_mod_cast hmono (Nat.le_succ (k + 1))
          rintro (x | x)
          exacts [(hstep k).trans hle, hstep k])
        (by linarith [hcost]) (by linarith)
      have hhalf : width r = 2 * width (r + 1) := by
        apply NNReal.eq
        push_cast [width]
        ring
      refine (ValuationTableReindex.hasValuationTableEntry_reindex (finPowTwoInterleaveEquiv r)
        (fun _ ↦ rfl) hAs ?_ reducedEntry).mono ?_ ?_
      · rintro P - (j | j)
        · funext m μ
          simp [layer, hhalf, fin_pow_two_interleave_inl, min_dyadic_slice_double_eq_even]
        · funext m μ
          simp [layer, hhalf, fin_pow_two_interleave_inr, sub_dyadic_slice_double_eq_odd]
      · push_cast [cost]
        linarith only [hcost]
      · push_cast [err]
        ring_nf
        rfl
  have hfinal := (hsplit h le_rfl).smul_profile_entry (q' := fun _ ↦ q) (by funext; simp [modulus])
  let c := ((2 : ℝ) ^ h / Θ).toNNReal
  have hc : (c : ℝ) = 2 ^ h / Θ := Real.coe_toNNReal _ (by positivity)
  have hcle : (c : ℝ) ≤ 2 ^ h := hc.symm ▸ div_le_self (by positivity) hΘ
  have hA := hadm h le_rfl
  have hscale P (j : Fin (2 ^ h)) m μ := rescaled_dyadic_slice_eq_ramp hTheta0 h j (a P m μ)
  have hscaled : HasBoundedPrimeDigitProfiles ω S n (c • layer h) :=
    ⟨fun P hP ↦ ⟨fun j ↦ ((hA.1 P hP).1 j).const_mul_of_profile_bound c,
      fun j m μ ↦ by
        change ↑(c * layer h P j m μ) ≤ S
        rw [hscale]
        exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans hS1⟩, hA.2⟩
  have hs := hfinal.smul hreg hA (hcle.trans (by linarith)) hscaled hFieldAdmissible hB he1 (herr c.2 hcle)
  rw [← hc]
  exact hs.split_at_threshold fun P _ ↦ by
    funext j m μ
    exact hscale P j m μ

theorem ShuktaAnalyticData.HasValuationTableEntry.mono_bounds {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' :=
  h.mono hB he

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
