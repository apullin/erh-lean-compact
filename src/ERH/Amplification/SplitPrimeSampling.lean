module

public import ERH.NumberFieldTransfer.InvariantFiltrationDecomposition
public import Mathlib
public import Shukta.DigitFiltration.DigitWindowTowerLimits
public import ERH.PrimeEstimate.QuarticWindowDiscretization
public import ERH.NumberFieldTransfer.NodeLevelTransitions
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import ERH.Amplification.NodeInterpolationScales
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Shukta.DigitFiltration.FourierProfileDerivativeBounds
public import ERH.Amplification.ThetaQuadraticContraction
public import ERH.PrimeEstimate.QuarticPrimeDiscrepancy

/-! Controls translated sampling boxes and their entropy errors, constructs short split-prime clusters with bounded generators and logarithmic mass, and proves interval node comparisons for interlaced profiles. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Rounds down the ideal-norm root multiplied by the inverse two-hundredth power of the scale. -/
def fieldSamplingBoxWidth Y S := ⌊w.idealNormRoot Y * S⁻¹ ^ 200⌋₊

/-- Sums the modular splitting error and the basis-size-weighted errors from local translations and prime-power reduction. -/
def fieldTripleMismatchBudget (S : ℝ) (P n Y N' : ℕ) :=
  4 * TripleWindowEstimates.originEvaluationDefectSum P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

/-- Converts the field triple mismatch budget into an entropy radius for the field tensor sample space. -/
def fieldTripleEntropyRadius (S : ℝ) (P n Y N' : ℕ) :=
  2 * entropyMismatchRadius (w.fieldTripleMismatchBudget S P n Y N') (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N') + 2)

/-- Bounds the relative boundary loss from translating a basis-coordinate sampling grid by a local perturbation. -/
def gridTranslationError Y S :=
  (Fintype.card w.D : ℝ) * w.fieldConstant * S⁻¹ ^ 300 * w.idealNormRoot Y / w.fieldSamplingBoxWidth Y S

open Real in
set_option maxHeartbeats 800000 in
/-- Derives the field-specific width, size, and error estimates for the short-window triple construction. -/
theorem field_triple_window_numeric_bounds {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S)
    (hc1 : 100 ≤ w.fieldConstant) (hDerivedBoundOrVanishing : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (hWindowBaseLtPrime : Y < P)
    (hPrimeLeShortWindowEnd : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      sqrt (2 * log ((Y : ℝ) * w.tripleFiberCard Y N')) + 1 ≤ S) ∧
    (1 ≤ w.fieldSamplingBoxWidth Y S ∧ k ≤ w.fieldSamplingBoxWidth Y S ∧ 2 * w.fieldSamplingBoxWidth Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y ∧ (2 * w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S) ^ Fintype.card w.D < P ∧ 2 * w.fieldConstant * w.idealNormRoot Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ TripleWindowEstimates.originEvaluationDefectSum P n N' ∧ TripleWindowEstimates.originEvaluationDefectSum P n N' ≤ 1 / 8 ∧
      TripleWindowEstimates.originEvaluationDefectSum P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.fieldTripleMismatchBudget S P n Y N' ∧ w.fieldTripleMismatchBudget S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.fieldTripleEntropyRadius S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (TripleWindowEstimates.tripleProjectionError S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.fieldTripleEntropyRadius S P n Y N' + TripleWindowEstimates.reciprocalBlockError S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.gridTranslationError Y S ∧ w.gridTranslationError Y S ≤ S⁻¹ ^ 30) ∧
    (sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.gridTranslationError Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.fieldSamplingBoxWidth Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.fieldSamplingBoxWidth Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  generalize eη : w.fieldTripleEntropyRadius S P n Y N' = η at *
  unfold fieldTripleEntropyRadius entropyMismatchRadius at eη
  generalize hGrid : w.gridTranslationError Y S = ζ at *
  unfold gridTranslationError at hGrid
  generalize hMismatch : w.fieldTripleMismatchBudget S P n Y N' = τ at *
  unfold fieldTripleMismatchBudget at hMismatch
  generalize hFloor : w.fieldSamplingBoxWidth Y S = H at *
  unfold fieldSamplingBoxWidth at hFloor
  generalize hFiber : w.tripleFiberCard Y N' = M at *
  unfold tripleFiberCard at hFiber
  generalize hRoot : w.idealNormRoot Y = r at *
  unfold idealNormRoot at hRoot
  rw [one_div] at hRoot
  generalize w.fieldConstant = c, Fintype.card w.D = d at *
  symm at eη hGrid hMismatch hFloor hFiber hRoot
  set u := S⁻¹ with ← hu
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hDerivedBoundOrVanishing
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 $ by omega
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' := hSd.trans hk
  have hk1 := (one_le_pow₀ hS1).trans hk'
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hk1 ((one_le_pow₀ hS1).trans ht')) (by omega)).trans hY
  have invBound {x : ℝ} (hx : S ^ 300 ≤ x) : x⁻¹ ≤ u ^ 300 := by
    simpa only [u, inv_pow] using inv_anti₀ (pow_pos hS0 _) hx
  have hInv := invBound hSd
  have hki := invBound hk'
  have hShort : (P : ℝ) ≤ Y * (1 + u ^ 300) :=
    hPrimeLeShortWindowEnd.trans (by gcongr)
  have hLog0 : 0 ≤ log ((Y : ℝ) * N') := by exact_mod_cast log_natCast_nonneg $ Y * N'
  have hLogq := (le_mul_of_one_le_left hLog0 hd1).trans hlq
  obtain ⟨hBasic, -, ⟨hY2, hN2, -, hY5⟩, hDefects, hProj, -, -⟩ := TripleWindowEstimates.triple_window_numeric_bounds hS ht' hk' hY' hWindowBaseLtPrime hShort hq hLogq
  have hu0 : 0 < u := inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by simpa only [one_div, u] using inv_anti₀ (by norm_num) hS
  have cancel (a : ℕ) : S ^ a * u ^ a = 1 := by simp [u, hS0.ne']
  have key (a b c : ℕ) (h : b + a = c := by rfl) : S ^ a * u ^ c = u ^ b := by
    rw [← h, pow_add, mul_left_comm, cancel, mul_one]
  have small (a e b : ℕ) (h : a + e ≤ b := by decide) : u ^ b ≤ u ^ a * (1 / 100) ^ e := by
    refine (pow_le_pow_of_le_one hu0.le (by linarith) h).trans ?_
    rw [pow_add]
    gcongr
  have hc0 : 0 ≤ c := by linarith
  have hcS : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  obtain ⟨hWidths, hH, hkH, hrH, hr0, hSY⟩ :=
    FieldWindowNumericBounds.exists_scale_budget hS hu hc hc1 hDerivedBoundOrVanishing ht hk hY
      hWindowBaseLtPrime hRoot hFloor
  have hH0 : (0 : ℝ) < H := by linarith
  have hk4 : (k : ℝ) ^ 4 ≤ 2 * H * u ^ 800 := by
    linear_combination u ^ 800 * hkH - (k : ℝ) ^ 4 * cancel 800
  have hY0 : (0 : ℝ) < Y := Nat.cast_pos.2 $ by omega
  have hN0 : (0 : ℝ) < N' := Nat.cast_pos.2 $ by omega
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    linear_combination hShort + (Y : ℝ) * (pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 300))
  have hpN : (Y : ℝ) * (2 * (P : ℝ) ^ n) ≤ N' := by
    refine le_of_mul_le_mul_left ?_ hY0
    calc
      _ ≤ (2 * (Y : ℝ)) ^ (n + 2) := by
        rw [pow_add, pow_two]
        grw [hP2]
        linear_combination 2 * (2 * (Y : ℝ)) ^ n * sq_nonneg (Y : ℝ)
      _ ≤ _ := (pow_le_pow_right₀ (by linarith only [show (2 : ℝ) ≤ Y by exact_mod_cast hY2]) (by omega)).trans hq
  have hYu : 1 ≤ (Y : ℝ) * u ^ 1000 := by rw [← cancel 1000]; gcongr
  have hDefect : TripleWindowEstimates.originEvaluationDefectSum P n N' ≤ u ^ 1000 := by
    rw [TripleWindowEstimates.originEvaluationDefectSum, div_le_iff₀ hN0]
    linear_combination u ^ 1000 * hpN + 2 * (P : ℝ) ^ n * hYu
  have hRatio : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    refine le_trans ?_ hDefect
    rw [TripleWindowEstimates.originEvaluationDefectSum, div_le_div_iff₀ (by positivity) hN0, pow_succ]
    linear_combination ((P : ℝ) ^ n * N') * hP2
  have hLog : log ((Y : ℝ) * M) ≤ S / 2 := by
    have h := Shukta.TensorValuations.FiltrationTensorCounts.log_nat_cast_mono
      (show Y * M ≤ (Y * N') ^ d from hFiber ▸ Nat.mul_div_le _ _)
    simp only [Nat.cast_mul, Nat.cast_pow, log_pow] at h
    exact h.trans hlq
  obtain ⟨htau0, htau, heta⟩ :=
    FieldWindowNumericBounds.mismatch_and_entropy_radius_bounds hS hu hc hc1 hd hDefects.2.2.1
      hDefect (by positivity) hRatio hLog hMismatch eη
  have hzeta0 : 0 ≤ ζ := by rw [hGrid]; positivity
  have hzeta : ζ ≤ u ^ 30 := by
    rw [hGrid, div_le_iff₀ hH0]
    calc
      _ = (d : ℝ) * c * u ^ 100 * (r * u ^ 200) := by ring
      _ ≤ u ^ 98 * (2 * H) := by
        gcongr
        rw [← key 2 98 100, sq]
        gcongr
        exact hd.trans hcS
      _ ≤ _ := by nlinarith only [small 30 1 98, hH, pow_pos hu0 30]
  have hk3 : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ hH0]
    linarith only [hk4, pow_le_pow_right₀ hk1 (by norm_num : 3 ≤ 4)]
  cases_type* And
  repeat' first | assumption | apply And.intro
  · rw [← le_sub_iff_add_le, sqrt_le_left (by linarith)]
    nlinarith only [hS, hLog, sq_nonneg (S - 2)]
  · linarith only [heta, small 70 3 73, pow_pos hu0 70]
  · unfold TripleWindowEstimates.reciprocalBlockError
    nlinarith only [heta, hki, sq_nonneg S, key 2 298 300, small 60 1 73, small 60 1 298, pow_pos hu0 60]
  · rw [sqrt_le_left (by positivity)]
    nlinarith only [hzeta, hki, (invBound ht' ), hk3, small 30 1 300, small 30 1 800,
      sq_nonneg (S ^ 2), key 4 26 30, small 16 10 26, pow_pos hu0 16]
  · rw [div_mul_eq_mul_div₀, div_le_iff₀ hH0]
    nlinarith only [hk4, pow_le_pow_right₀ hk1 (by decide : 2 ≤ 4), le_self_pow₀ hk1 (by decide : 2 ≠ 0),
      sq_nonneg S, key 2 798 800, small 8 2 798, pow_pos hu0 8, hH]


end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.TranslatedBoxSums

open Finset in
theorem abs_sum_sub_int_shift_le n {C} s (f : ℤ → ℝ) (hf : ∀ x, |f x| ≤ C) :
    |∑ k ∈ range n, f k - ∑ k ∈ range n, f (k + s)| ≤ 2 * C * |(s : ℝ)| := by
  have natShift (m : ℕ) (g : ℤ → ℝ) (hg : ∀ x, |g x| ≤ C) :
      |∑ k ∈ range n, g k - ∑ k ∈ range n, g (k + m)| ≤ 2 * C * m := by
    have hm := sum_range_add (fun k : ℕ ↦ g k) n m
    have hn := sum_range_add (fun k : ℕ ↦ g k) m n
    rw [Nat.add_comm m n] at hn
    push_cast at hm hn
    simp only [add_comm (n : ℤ), add_comm (m : ℤ)] at hm hn
    rw [show (∑ k ∈ range n, g k) - (∑ k ∈ range n, g (k + m)) =
      (∑ k ∈ range m, g k) - (∑ k ∈ range m, g (k + n)) by linarith]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans $ (sum_le_card_nsmul _ _ (2 * C) fun k _ ↦ ?_).trans_eq ?_
    · exact (abs_sub _ _).trans $ by linarith [hg k, hg (k + n)]
    · simp [nsmul_eq_mul, mul_comm]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · simpa using natShift m f hf
  · rw [abs_sub_comm]
    simpa [sub_eq_add_neg] using natShift m (fun x ↦ f (x - m)) (fun x ↦ hf _)

private theorem expect_update_mean {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Nonempty A]
    (a : D) (F : (D → A) → ℝ) :
    (𝔼 x : D → A, 𝔼 k : A, F (Function.update x a k)) = 𝔼 x : D → A, F x := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Shukta.TensorValuations.GridTensorBounds.sum_sum_update_eq_card_mul, mul_div_cancel_left₀ _ (by positivity)]

/-- Translation changes a bounded box average by at most twice the bound times the relative shift length. -/
theorem abs_box_sum_sub_translate_le {D : Type} [Fintype D] [DecidableEq D] {H : ℕ} (hH : 0 < H)
    (g : (D → ℤ) → ℝ) {C} (hg : ∀ x, |g x| ≤ C) (t : D → ℤ) :
    |(𝔼 j : D → Fin H, g (fun c ↦ (j c : ℤ))) - (𝔼 j : D → Fin H, g ((fun c ↦ (j c : ℤ)) + t))| ≤
      2 * C * (∑ c, |(t c : ℝ)|) / H := by
  have : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  have single (g : (D → ℤ) → ℝ) (hg : ∀ x, |g x| ≤ C) a s :
      |(𝔼 j : D → Fin H, g (fun c ↦ (j c : ℤ))) -
        (𝔼 j : D → Fin H, g ((fun c ↦ (j c : ℤ)) + Pi.single a s))| ≤ 2 * C * |(s : ℝ)| / H := by
    let X (r : D → Fin H) (m : ℤ) := Function.update (fun c ↦ (r c : ℤ)) a m
    have hX r (m : ℤ) : X r m + Pi.single a s = X r (m + s) := by
      funext c
      by_cases h : c = a <;> simp [X, h]
    have split (F : (D → ℤ) → ℝ) : (𝔼 j : D → Fin H, F (fun c ↦ (j c : ℤ))) =
        𝔼 r : D → Fin H, 𝔼 k : Fin H, F (X r (k : ℤ)) := by
      rw [← expect_update_mean a (fun j : D → Fin H ↦ F (fun c ↦ (j c : ℤ)))]
      refine Finset.expect_congr rfl fun r _ ↦ Finset.expect_congr rfl fun k _ ↦ congrArg F ?_
      funext c
      by_cases h : c = a <;> simp [X, h]
    rw [split (fun x ↦ g (x + (Pi.single a s : D → ℤ))), split g, ← Finset.expect_sub_distrib]
    simp only [hX]
    refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun r _ ↦ ?_).trans_eq
      (Fintype.expect_const (2 * C * |(s : ℝ)| / H)))
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sub_div, abs_div, Nat.abs_cast]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ g (X r (m : ℤ))),
      Fin.sum_univ_eq_sum_range (fun m ↦ g (X r ((m : ℤ) + s)))]
    exact div_le_div_of_nonneg_right (abs_sum_sub_int_shift_le H s (fun m ↦ g (X r m)) fun _ ↦ hg _) $ Nat.cast_nonneg _
  have key (S : Finset D) : |(𝔼 j : D → Fin H, g (fun c ↦ (j c : ℤ))) -
      (𝔼 j : D → Fin H, g ((fun c ↦ (j c : ℤ)) + ∑ c ∈ S, Pi.single c (t c)))| ≤
        2 * C * (∑ c ∈ S, |(t c : ℝ)|) / H := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h := single (fun x ↦ g (x + ∑ c ∈ S, Pi.single c (t c))) (fun _ ↦ hg _) a $ t a
      simp [← add_assoc]
      grind
  simpa only [Finset.univ_sum_single] using key Finset.univ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.TranslatedBoxSums

open MeasureTheory
open scoped NNReal

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Forms an integral sampling point whose basis coefficients run from one through the sampling-box width. -/
def basisSamplingBoxPoint (β : L ≃ₐ[ℚ] L) {H'} (j : w.D → Fin H') := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.binaryFormBasisPolynomial β c

/-- Pairs a Boolean tag with the integral point indexed by the given basis-coordinate sample. -/
def taggedBasisBoxPoint (β : L ≃ₐ[ℚ] L) {H'} (θ : Bool × (w.D → Fin H')) := (θ.1, w.basisSamplingBoxPoint β θ.2)

/-- Tags an unshifted integral sampling point with false. -/
def unshiftedBasisBoxPoint (β : L ≃ₐ[ℚ] L) {H'} (j : w.D → Fin H') := (false, w.basisSamplingBoxPoint β j)

end ShuktaAnalyticData

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ}
  (T : w.TripleDivisorWitness ω Y ζ)

/-- Tags a basis sample with true and adds the local perturbation to the integral point. -/
def shiftedBasisBoxPoint (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.basisSamplingBoxPoint β j + T.u P)

/-- Collects the normalized residues of all Boolean-tagged sampling points. -/
def taggedGridResidues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') ↦ ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P)

open Finset in
/-- Given enough unused residues, a finite set of the prescribed size exists disjoint from the tagged grid residues. -/
theorem exists_finset_disjoint_grid_residues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.taggedGridResidues β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.taggedGridResidues β P n H') := by
  have hc : k ≤ (univ \ T.taggedGridResidues β P n H').card := by
    rw [card_univ_sdiff, ZMod.card]
    omega
  obtain ⟨N', hUnusedResiduesSubset, hUnusedResiduesCard⟩ := exists_subset_card_eq hc
  exact ⟨N', hUnusedResiduesCard, sdiff_disjoint.mono_left hUnusedResiduesSubset⟩

open Classical in
/-- Chooses a residue set of the required size disjoint from the tagged grid when sufficient room is available. -/
def unusedGridResidues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) n H' k :=
  if h : (T.taggedGridResidues β P n H').card + k ≤ (P : ℕ) then (T.exists_finset_disjoint_grid_residues β P n H' k h).choose else ∅

open Finset in
/-- If the prime exceeds the tagged grid size bound by the required amount, the chosen set has the desired cardinality and avoids all grid residues. -/
theorem unused_grid_residues_card_and_avoid (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) n H' k
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.unusedGridResidues β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P) ∉ T.unusedGridResidues β P n H' k := by
  have hcard : (T.taggedGridResidues β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
    exact card_image_le.trans $ by simp
  have h' := (Nat.add_le_add_right hcard k).trans h
  rw [unusedGridResidues, dite_eq_left h']
  obtain ⟨hc, hd⟩ := (T.exists_finset_disjoint_grid_residues β P n H' k h').choose_spec
  exact ⟨hc, fun θ hθ ↦ disjoint_left.1 hd hθ (mem_image_of_mem _ (mem_univ θ))⟩

open Finset in
/-- Comparing tagged grid samples with their locally shifted versions costs at most the uniform function bound times the grid translation error. -/
theorem expect_tagged_grid_le_shifted_expect (β : L ≃ₐ[ℚ] L) {S} {P : Nat.Primes} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.fieldConstant ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (hParameterLowerBound : 1 ≤ w.fieldSamplingBoxWidth Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S)), f (w.taggedBasisBoxPoint β θ) ≤
      𝔼 j : w.D → Fin (w.fieldSamplingBoxWidth Y S), (f (w.unshiftedBasisBoxPoint β j) + f (T.shiftedBasisBoxPoint β P j)) / 2 + C * w.gridTranslationError Y S := by
  let H := w.fieldSamplingBoxWidth Y S
  let b := w.binaryFormBasisPolynomial β
  let t := b.repr $ T.u P
  let g (x : w.D → ℤ) := f (true, ∑ c, (x c + 1) • b c)
  have e2 (j : w.D → Fin H) : f (T.shiftedBasisBoxPoint β P j) = g (fun c ↦ (j c : ℤ) + t c) := by
    simp only [shiftedBasisBoxPoint, basisSamplingBoxPoint, g]
    conv_lhs => rw [← b.sum_repr (T.u P)]
    rw [← sum_add_distrib]
    grind
  have ht : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.fieldConstant * (S⁻¹ ^ 300 * w.idealNormRoot Y)) := by
    have hb := mul_le_mul_of_nonneg_left
      ((T.local_perturbation_house_le P hP).trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (show 0 ≤ w.fieldConstant by linarith [w.uniform_field_degree_estimates.hundred])
    simpa using sum_le_sum (s := univ) fun c _ ↦
      ((w.uniform_field_degree_estimates.house β (T.u P)).1 c).trans hb
  have h := (le_abs_self _).trans $ TranslatedBoxSums.abs_box_sum_sub_translate_le hParameterLowerBound g (fun _ ↦ hf _) t
  change (𝔼 θ : Bool × (w.D → Fin H), _) ≤ (𝔼 j : w.D → Fin H, _) + _
  apply sub_le_iff_le_add'.1
  rw [← univ_product_univ, expect_product, expect_comm, ← expect_sub_distrib]
  simp only [Fintype.expect_eq_sum_div_card (ι := Bool), Fintype.sum_bool, Fintype.card_bool,
    Nat.cast_ofNat, taggedBasisBoxPoint, unshiftedBasisBoxPoint]
  simp_rw [e2, ← sub_div, add_comm (f (false, _)), add_sub_add_right_eq_sub, ← expect_div,
    expect_sub_distrib]
  simp only [g, b] at h
  refine (div_le_div_of_nonneg_right h (by norm_num)).trans ?_
  have ht' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht ((abs_nonneg _).trans (hf (true, 0)))) $ Nat.cast_nonneg H
  unfold gridTranslationError
  convert ht' using 1 <;> ring

open Classical Finset in
/-- A residue fiber of the normalized tagged sampling grid occupies at most the reciprocal of the sampling-box width. -/
theorem normalized_grid_residue_fiber_le (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (hParameterLowerBound : 1 ≤ H') (hc : 1 ≤ w.fieldConstant) (hSamplingBoxNormLtPrime : (2 * w.fieldConstant ^ 3 * H') ^ Fintype.card w.D < P) c :
    ((univ.filter fun θ : Bool × (w.D → Fin H') ↦ ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  let b := w.binaryFormBasisPolynomial β
  let p : (w.D → Fin H') → 𝓞 L := w.basisSamplingBoxPoint β
  let f (θ : Bool × (w.D → Fin H')) : ZMod P :=
    ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P)
  let chart := T.chartTransformedFamily ∘ w.taggedBasisBoxPoint β (H' := H')
  have hd := Fintype.card_pos_iff.2 b.index_nonempty
  have hH : (1 : ℝ) ≤ H' := by exact_mod_cast hParameterLowerBound
  have hd' := hd.ne'
  have hcc : w.fieldConstant ≤ 2 * w.fieldConstant ^ 3 * H' := by
    nlinarith [le_self_pow₀ hc (by decide : (3 : ℕ) ≠ 0), one_le_pow₀ (n := 3) hc]
  have hm : (T.m₀ : ℝ) < (P : ℕ) :=
    (T.divisor_multiplier_le_field_constant.trans (hcc.trans (le_self_pow₀ (hc.trans hcc) hd'))).trans_lt hSamplingBoxNormLtPrime
  have reprPoint (j : w.D → Fin H') i : b.repr (p j) i = (j i : ℤ) + 1 := by
    simpa [p, basisSamplingBoxPoint] using congrFun (b.repr_sum_self fun c ↦ (j c : ℤ) + 1) i
  have inject (tag : Bool) (j k : w.D → Fin H') (hjk : f (tag, j) = f (tag, k)) : j = k := by
    let ι := w.ι P $ hIn hP
    let δ := p j - p k
    have hiota : ι (chart (tag, j)) = ι (chart (tag, k)) := by
      simp only [ι, chart, Function.comp_apply, T.window_coefficient_residue_factor hIn hP hn]
      congr 1
      simpa [f] using congrArg (algebraMap (ZMod (P : ℕ)) (primeFieldAlgClosure P)) hjk
    have hchart : chart (tag, j) - chart (tag, k) = (T.m₀ : 𝓞 L) * δ := by
      cases tag <;> simp [chart, chartTransformedFamily, δ, p, taggedBasisBoxPoint] <;> ring
    have hunit : ι (T.m₀ : 𝓞 L) ≠ 0 := by
      intro h
      change w.ι P (hIn hP) _ = 0 at h
      rw [w.residue_embedding_eq_zero_iff_level_one (hIn hP), w.prime_power_residue_natCast (hIn hP),
        ZMod.natCast_eq_zero_iff, pow_one] at h
      exact hm.not_ge $ by exact_mod_cast Nat.le_of_dvd T.divisor_multiplier_pos h
    have hdvd := w.prime_dvd_norm_of_residue_zero (hIn hP)
      ((w.residue_embedding_eq_zero_iff_level_one (hIn hP) _).1
        ((mul_eq_zero.1 (show ι (T.m₀ : 𝓞 L) * ι δ = 0 by rw [← map_mul, ← hchart, map_sub, hiota, sub_self])).resolve_left hunit))
    have hrepr i : b.repr δ i = (j i : ℤ) - (k i : ℤ) := by
      simp [δ, reprPoint]
    by_contra hne
    have hdelta : δ ≠ 0 := fun h ↦ hne (funext fun i ↦ Fin.ext (by
      have hi := hrepr i
      simp [h] at hi
      omega))
    have hnorm : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {δ}) := by
      rw [Ideal.absNorm_span_singleton]
      have h := Int.natAbs_le_of_dvd_ne_zero hdvd $ Algebra.norm_ne_zero_iff.2 hdelta
      exact_mod_cast (Int.natAbs_natCast _ ▸ h)
    have hsum : ∑ i, |(b.repr δ i : ℝ)| ≤ (Fintype.card w.D : ℝ) * H' := by
      simpa using sum_le_sum (s := univ) fun i _ ↦ (show |(b.repr δ i : ℝ)| ≤ H' by
        exact_mod_cast (show |b.repr δ i| ≤ (H' : ℤ) by rw [hrepr, abs_le]; omega))
    have hh : NumberField.house (δ : L) ≤ 2 * w.fieldConstant ^ 3 * H' := by
      refine ((w.uniform_field_degree_estimates.house β δ).2.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans ?_
      have := mul_le_mul_of_nonneg_right w.uniform_field_degree_estimates.generated_integral_le_generic_pairing $ show 0 ≤ (H' : ℝ) from Nat.cast_nonneg _
      have := le_self_pow₀ hc (by decide : 2 ≠ 0)
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ w.fieldConstant * H')]
    exact hSamplingBoxNormLtPrime.not_ge (hnorm.trans ((abs_norm_span_singleton_le_house_pow b δ).trans (by gcongr; exact NumberField.house_nonneg _)))
  have hcard : (univ.filter fun θ ↦ f θ = c).card ≤ 2 := by
    simpa using card_le_card_of_injOn (t := (univ : Finset Bool)) Prod.fst
      (fun _ _ ↦ mem_univ _) (by
      rintro ⟨tag, j⟩ hj ⟨tag', k⟩ hk h
      change tag = tag' at h
      subst tag'
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj hk
      rw [inject tag j k (hj.trans hk.symm)])
  have hdeg := le_self_pow₀ hH hd' 
  change ((univ.filter fun θ ↦ f θ = c).card : ℝ) / _ ≤ _
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith [show ((univ.filter fun θ ↦ f θ = c).card : ℝ) ≤ 2 by exact_mod_cast hcard]

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
open Shukta Shukta.DigitFiltrations

open DigitProbability Finset in
/-- A conditional map with uniformly bounded event excess has a uniform replacement independent of the side factor and with mismatch at most that excess. -/
theorem exists_uniform_indep_conditional_output {Γ Δ Θ ρ} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W} {X : DigitSampleSpace → Δ} {Z : DigitSampleSpace → Θ} (hW : Loc W) (hX : IsLocallyUniform X) (hi : Indep X W) (integerNodeProjectiveConv : IsDeterminedBy Z W)
    (G : Γ → Δ → ρ) {τ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((univ.filter fun x ↦ G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : DigitSampleSpace → ρ, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun o ↦ E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have : Nonempty Θ := ⟨Z (Classical.arbitrary _)⟩
  obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff Z).1 (fun _ _ h ↦ integerNodeProjectiveConv _ _ h)
  have hV := loc_map_pair hW hX.1 G
  refine exists_fresh_conditional_sampler (hW.comp f) hV fun A ↦ ?_
  let S w := univ.filter $ fun c ↦ (f w, c) ∈ A
  let p w := uniformEventProb $ fun o ↦ W o = w
  have split {B : DigitSampleSpace → Prop} (hB : Loc B) :=
    eventProb_eq_sum_of_finite_values hB hW (s := univ) fun _ ↦ mem_univ _
  rw [split (loc_map_pair (hW.comp f) hV (fun a b ↦ (a, b) ∈ A))]
  have he (c : ρ) : uniformEventProb (fun o ↦ (f (W o), c) ∈ A) =
      ∑ w, if c ∈ S w then p w else 0 := by
    rw [DigitProbabilityLemmas.uniform_event_prob_comp_equiv hW (fun w ↦ (f w, c) ∈ A)
      (s := univ) (fun _ ↦ mem_univ _), sum_filter]
    simp [S, p]
  change _ ≤ (𝔼 c : ρ, uniformEventProb (fun o ↦ (f (W o), c) ∈ A)) + τ
  simp_rw [he]
  rw [expect_sum_comm]
  rw [← mul_one τ, ← DigitProbabilityLemmas.sum_fiber_dens_eq_one hW (s := univ) (fun _ ↦ mem_univ _),
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  have equiv : uniformEventProb (fun o ↦ (f (W o), G (W o) (X o)) ∈ A ∧ W o = w) =
      uniformEventProb (fun o ↦ G w (X o) ∈ S w ∧ W o = w) :=
    fin_prob_congr fun o ↦ and_congr_left fun h ↦ by simp [S, h]
  simp only [Function.comp_apply]
  rw [equiv, eventProb_indep_and_value_eq_mul hi (fun x ↦ G w x ∈ S w),
    DigitProbabilityLemmas.event_prob_of_locally_uniform hX (fun x ↦ G w x ∈ S w), Fintype.expect_eq_sum_div_card]
  simp only [SharedLabelAssignment.uniformEventProb, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  convert mul_le_mul_of_nonneg_right (hG w (S w)) (uniform_event_prob_nonneg (fun o ↦ W o = w)) using 1 <;>
    simp [p, add_mul, mul_div_right_comm]
  left
  congr 2
  exact congrArg card $ filter_congr_decidable _ _ _

open ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}

open Finset in
/-- The residue law along a fixed ideal coset has event probability at most uniform mass plus the prime power divided by the auxiliary modulus. -/
theorem window_coset_residue_prob_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    [NeZero (w.tripleFiberCard Y N')] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (hImageMonotone : Y < (P : ℕ))
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] a s (S : Finset (ZMod ((P : ℕ) ^ n))) :
    ((univ.filter fun t ↦
        w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' (a, t))) - s ∈ S).card : ℝ) / Fintype.card (ZMod (w.tripleFiberCard Y N')) ≤
      (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  let E := T.windowBump β N'
  let b := w.binaryFormBasisPolynomial β
  let f := w.readIndexedCoordinate P n
  let R (x : modularBasisCoordinates w.D (Y * N')) := f (liftModularBasisVector b x) - s ∈ S
  let C := univ.filter fun x ↦ (E.symm x).1 = a
  have hmem x : x ∈ C ↔ liftModularBasisVector b x - liftModularBasisVector b (E (a, 0)) ∈ T.𝔞 := by
    simpa [C, b, E, ShuktaAnalyticData.TripleDivisorWitness.windowBump] using
      ((T.exists_equiv_ideal_coset_coordinates β N').choose_spec (E.symm x).1 a (E.symm x).2 0).symm
  have count (Q : modularBasisCoordinates w.D (Y * N') → Prop) [DecidablePred Q] :
      (univ.filter fun t ↦ Q (E (a, t))).card = (C.filter Q).card := by
    refine card_bij (fun t _ ↦ E (a, t)) ?_ ?_ ?_
    · simp [C]
    · simp
    · intro x hx
      have ha : (E.symm x).1 = a := by simpa [C] using (mem_filter.1 hx).1
      exact ⟨(E.symm x).2, by simpa [← ha] using (mem_filter.1 hx).2, by simp [← ha]⟩
  have hC : C.card = w.tripleFiberCard Y N' := by simpa using (count fun _ ↦ True).symm
  obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hP β n
  let e (t : ZMod N') : modularBasisCoordinates w.D (Y * N') := Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N'))
  let q (x : modularBasisCoordinates w.D (Y * N')) := (x j).val / Y
  let r (x : modularBasisCoordinates w.D (Y * N')) := (x j).val % Y
  have liftShift x t : liftModularBasisVector b (x + e t) =
      liftModularBasisVector b x + ((Y : ℤ) * (((t + (q x : ZMod N')).val : ℤ) - q x)) • b j := by
    have hr : r x < Y := Nat.mod_lt _ $ NeZero.pos Y
    have hq : q x < N' := Nat.div_lt_of_lt_mul $ ZMod.val_lt _
    have hx : (x j).val = r x + Y * q x := (Nat.mod_add_div _ _).symm
    have ht : (x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val = r x + Y * (t + (q x : ZMod N')).val := by
      rw [ZMod.val_add (x j), ZMod.val_natCast, Nat.add_mod_mod, ZMod.val_add t, ZMod.val_cast_of_lt hq, hx,
        show r x + Y * q x + t.val * Y = r x + Y * (t.val + q x) by ring, Nat.mod_mul,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (NeZero.pos Y),
        Nat.div_eq_of_lt hr, zero_add]
    unfold e liftModularBasisVector
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single j]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      rw [← sub_smul, ht, hx]
      push_cast
      congr 1
      ring
    · simp_all
    · simp
  have hYmem : (Y : 𝓞 L) ∈ T.𝔞 := by simpa [T.absNorm_eq] using Ideal.absNorm_mem T.𝔞
  have hinv x t : liftModularBasisVector b (x + e t) - liftModularBasisVector b x ∈ T.𝔞 := by
    rw [liftShift, add_sub_cancel_left, zsmul_eq_mul]
    push_cast
    exact T.𝔞.mul_mem_right _ $ T.𝔞.mul_mem_right _ hYmem
  have hshift t : (C.filter fun x ↦ R (x + e t)).card = (C.filter R).card := by
    refine card_equiv (Equiv.addRight (e t)) fun x ↦ ?_
    change x ∈ C.filter _ ↔ x + e t ∈ C.filter R
    suffices x + e t ∈ C ↔ x ∈ C by simp only [mem_filter, this]
    rw [hmem, hmem]
    exact ⟨fun hx ↦ by simpa using T.𝔞.sub_mem hx (hinv x t),
      fun hx ↦ by simpa using T.𝔞.add_mem (hinv x t) hx⟩
  have hsum : (N' : ℝ) * (C.filter R).card =
      ∑ x ∈ C, ((univ.filter fun t ↦ R (x + e t)).card : ℝ) := by
    calc
      _ = ∑ t : ZMod N', ((C.filter fun x ↦ R (x + e t)).card : ℝ) := by simp [hshift, nsmul_eq_mul]
      _ = _ := by simp only [card_filter, Nat.cast_sum]; exact sum_comm
  let m := (P : ℕ) ^ n
  let v : ZMod m := (Y : ZMod m) * f (b j)
  have hv : IsUnit v := by
    exact ((ZMod.isUnit_iff_coprime Y _).2 (((P.2.coprime_iff_not_dvd.2
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos Y) hImageMonotone)).symm).pow_right n)).mul hj
  have pointwise x : ((univ.filter fun t ↦ R (x + e t)).card : ℝ) ≤
      S.card * ((N' : ℝ) / m + 1) := by
    let c := f (liftModularBasisVector b x) - s - ((Y * q x : ℕ) : ZMod m) * f (b j)
    have key (t : ZMod N') : R (x + e t) ↔ c + ((t + (q x : ZMod N')).val : ZMod m) * v ∈ S := by
      unfold R c v
      rw [liftShift, map_add, map_zsmul, zsmul_eq_mul]
      push_cast
      ring_nf
    rw [filter_congr (fun t _ ↦ key t),
      card_equiv (Equiv.addRight (q x : ZMod N'))
        (t := univ.filter fun t : ZMod N' ↦ c + (t.val : ZMod m) * v ∈ S) (by simp)]
    let F (t : ZMod N') := c + (t.val : ZMod m) * v
    have h := card_le_card_of_injOn (s := univ.filter fun t ↦ F t ∈ S) (t := S ×ˢ range (N' / m + 1))
      (fun t ↦ (F t, t.val / m))
      (by intro t ht; exact mem_product.2 ⟨(mem_filter.1 ht).2, mem_range.2
        (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt t).le))⟩)
      (by intro x _ y _ e
          obtain ⟨he, hq⟩ := Prod.mk.inj e
          exact ZMod.val_injective N' ((Nat.div_add_mod x.val m).symm.trans (by rw [hq, ((ZMod.natCast_eq_natCast_iff' _ _ _).1 (hv.mul_right_cancel (add_left_cancel he))), Nat.div_add_mod])))
    rw [card_product, card_range] at h
    calc
      _ ≤ ((S.card * (N' / m + 1) : ℕ) : ℝ) := Nat.cast_le.2 h
      _ ≤ _ := by push_cast; gcongr <;> exact Nat.cast_div_le
  change ((univ.filter fun t ↦ R (E (a, t))).card : ℝ) / _ ≤ _
  rw [count R, ZMod.card, ZMod.card, ← Nat.cast_pow]
  let M : ℝ := w.tripleFiberCard Y N'
  have hM : 0 < M := Nat.cast_pos.2 $ NeZero.pos _
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 $ NeZero.pos ((P : ℕ) ^ n)
  have hN' : (0 : ℝ) < N' := Nat.cast_pos.2 $ NeZero.pos _
  have hS : (S.card : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (card_le_univ S).trans_eq (ZMod.card _)
  have bound : (N' : ℝ) * (C.filter R).card ≤ M * (S.card * ((N' : ℝ) / m + 1)) := by
    rw [hsum]
    simpa [hC, nsmul_eq_mul, M, m] using sum_le_sum (s := C) fun x _ ↦ pointwise x
  rw [← le_div_iff₀' hN'] at bound
  rw [div_le_iff₀ hM]
  calc
    _ ≤ ((S.card : ℝ) / m + S.card / N') * M := by
      convert bound using 1
      field_simp
    _ ≤ _ := by gcongr

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
namespace ShuktaAnalysis
open Shukta

/-- There exists an arithmetic Shukta with exact localization of generating-step joins and Frobenius-invariant special-fiber ranks. -/
theorem exists_frobenius_invariant_shukta : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A ∧ Field.IsFrobeniusInvariant A :=
  nonempty_filtered_construction_model.some.toGaussianModel.nonempty_general_model_of_binary.some.nonempty_lifted_shukta_model.some.nonempty_shukta_construction_data.some.exists_exact_frobenius_shukta

end ShuktaAnalysis
end
namespace ShuktaAnalysis

open Real Filter NumberField HasShortIntervalPrimeSupport

variable {L} [Field L] [NumberField L] [IsGalois ℚ L]

open Ideal in
omit [IsGalois ℚ L] in
/-- Every prime above a completely split rational prime has that absolute norm, and the rational prime avoids the discriminant. -/
theorem abs_norm_eq_and_discr_of_split {P} (hP : P ∈ completelySplitPrimeSet L) {𝔓}
    (hPrimeSupportCondition : 𝔓 ∈ (span {(P : ℤ)}).primesOver (𝓞 L)) :
    absNorm 𝔓 = P ∧ ¬ (P : ℤ) ∣ discr L := by
  obtain ⟨hPp, h1⟩ := hP
  unfold arithmeticFrobeniusShare at h1
  split_ifs at h1 with hc
  · have := (finite_primes_over_int_span (L := L) P).to_subtype
    rw [div_eq_one_iff_eq (by aesop), Nat.cast_inj] at h1
    obtain ⟨⟨Q, _, hF⟩, hQ⟩ := ((Subtype.impEmbedding _ _ fun Q h ↦ h.1).injective.bijective_of_nat_card_le
      h1.ge).2 ⟨𝔓, hPrimeSupportCondition⟩
    cases hQ
    exact ⟨(is_arith_frob_one_iff_abs_norm_eq hPp hPrimeSupportCondition).1 hF, hc.2⟩
  · simp_all

open RingHom Field Finset Ideal in
/-- Computes a Frobenius share by counting compatible residue homomorphisms and dividing by the field degree. -/
theorem frob_share_eq_card_homs_div_finrank {P : ℕ} [Fact P.Prime] (hd : ¬ (P : ℤ) ∣ discr L)
    (σ : L ≃ₐ[ℚ] L) :
    arithmeticFrobeniusShare L σ P =
      (Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P} : ℝ) /
        Module.finrank ℚ L := by
  have hP : P.Prime := Fact.out
  let T := {Q : Ideal (𝓞 L) // Q ∈ (span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ σ Q}
  let S := {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P}
  let g : S → T := fun ι ↦ ⟨ker ι.1, ⟨ker_isPrime _, (residue_kernel_maximal_lies_over P ι.1).2⟩,
    (residue_frob_iff_is_arith_frob P ι.1 σ).1 ι.2⟩
  have :=
    Nat.finite_of_card_ne_zero ((card_residue_homs_eq_finrank P hd).trans_ne Module.finrank_pos.ne')
  have := @Fintype.ofFinite T ((finite_primes_over_int_span (L := L) P).subset fun Q hQ ↦ hQ.1).to_subtype
  have hS : Nat.card S = ∑ Q : T, Q.1.inertiaDeg ℤ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    refine sum_congr rfl fun Q _ ↦ ?_
    have := is_maximal_of_mem_primes_over_prime hP Q.2.1
    have := Q.2.1.2
    obtain ⟨iota0, h0⟩ := Field.exists_residue_hom_with_kernel P Q.1
      (by simpa using (mem_of_liesOver Q.1 (span {(P : ℤ)}) (P : ℤ)).1 (mem_span_singleton_self _))
    rw [← h0, ← Nat.card_fin ((RingHom.ker iota0).inertiaDeg ℤ),
      ← Nat.card_range_of_injective (iterate_frobenius_residue_injective P iota0),
      ← residue_homs_same_kernel_eq_frob_orbit]
    exact Nat.card_congr
      { toFun ι := ⟨ι.1.1, by aesop⟩
        invFun ι := ⟨⟨ι.1, (residue_frob_iff_is_arith_frob P ι.1 σ).2 (by aesop)⟩, Subtype.ext (by aesop)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  rw [arithmeticFrobeniusShare, if_pos ⟨hP, hd⟩, div_eq_div_iff (by exact_mod_cast card_primes_over_prime_ne_zero hP)
    (by exact_mod_cast Module.finrank_pos.ne')]
  exact_mod_cast (by
    rw [hS, sum_mul, sum_congr rfl fun Q _ ↦ (mul_comm _ _).trans (card_primes_mul_inertia_deg_eq_finrank hP hd Q.2.1)]
    simp
    exact .inl rfl : _ = _)

variable (L) in
open Module in
/-- Specifies a base split prime ideal, a controlled generator, and nearby split primes with small perturbations of valuation one. -/
def IsShortSplitPrimeCluster (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ completelySplitPrimeSet L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ completelySplitPrimeSet L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

variable (L) in
open Ideal Module Fintype in
/-- Eventually a short split prime cluster admits controlled generators and perturbations, with logarithmic mass bounded below by its relative width to dimension plus one. -/
theorem exists_short_split_prime_cluster {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          IsShortSplitPrimeCluster L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  open Finset Real in
  classical
  set d := finrank ℚ L
  have hd : 0 < d := finrank_pos
  obtain ⟨cg, gBound, hcg, hGBound, h⟩ := Field.exists_balanced_ideal_element_factor L
  have hgen : ∀ P ∈ completelySplitPrimeSet L, ∃ 𝔓 𝔪 z, 𝔓 ∈ (span {(P : ℤ)}).primesOver (𝓞 L) ∧ absNorm 𝔓 = P ∧
      span {(z : 𝓞 L)} = 𝔓 * 𝔪 ∧ (⌈gBound⌉₊.factorial : 𝓞 L) ∈ 𝔪 ∧ ∀ σ : L →+* ℂ,
        cg * (P : ℝ) ^ ((1 : ℝ) / d) ≤ ‖σ z‖ ∧ ‖σ z‖ ≤ gBound * (P : ℝ) ^ ((1 : ℝ) / d) := by
    intro P hP
    have := int_span_nat_prime_is_maximal hP.1
    obtain ⟨⟨𝔓, h𝔓⟩⟩ : Nonempty ((span {(P : ℤ)}).primesOver (𝓞 L)) := inferInstance
    obtain ⟨z, -, -, hsigma, 𝔪, h1, -, h2⟩ := h 𝔓 (ne_bot_of_mem_primes_over_prime hP.1 h𝔓)
    have hn := (abs_norm_eq_and_discr_of_split hP h𝔓).1
    exact ⟨𝔓, 𝔪, z, h𝔓, hn, h1, le_of_dvd h2 (mem_span_singleton_self _), hn ▸ hsigma⟩
  set m₀ := Nat.factorial ⌈gBound⌉₊
  have hm : 0 < m₀ := by positivity
  choose! 𝔓 𝔪 z hgen using hgen
  have := @ofFinite _ $ finiteQuotientOfFreeOfNeBot (span {(m₀ : 𝓞 L)}) (by simpa using hm.ne')
  set K := card (𝓞 L ⧸ span {(m₀ : 𝓞 L)}) * (3 * (8 * gBound / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, hBc⟩ := exists_split_prime_dyadic_log_mass L hA
  obtain ⟨C, hC1, hC2, hC3⟩ : ∃ C, 4 * K / c ≤ C ∧ cg⁻¹ ≤ C ∧ gBound ≤ C :=
    ⟨max (max (4 * K / c) cg⁻¹) gBound, by simp⟩
  refine ⟨B + 1, C, m₀, hGBound.trans_le hC3, hm, ?_⟩
  filter_upwards [hBc, eventually_log_le_short_window_mass hA (half_pos (div_pos hc hK0)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x ⟨Y₀, hY₀x, hY₀B, hsum⟩ hlog hx2 hxm ζ hζ hζ1
  have hx0 : 0 < x := by linarith
  have hzeta0 := (rpow_pos_of_pos hx0 _).trans_le hζ
  have hY0 := (rpow_pos_of_pos hx0 _).trans_le hY₀x
  set s := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2
  have hs0 : 0 < s := by positivity
  set N := ⌈gBound * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊
  set T := (Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ completelySplitPrimeSet L)
  have hTm : ∀ P ∈ T, P ∈ completelySplitPrimeSet L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    simpa [T, Nat.ceil_le, Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y₀), and_left_comm, and_comm, and_assoc]
  set key := fun P : ℕ ↦ (Ideal.Quotient.mk (span {(m₀ : 𝓞 L)}) (z P), infinitePlaceCell s (z P : L),
    ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with hkey
  have hmaps : ∀ P ∈ T, key P ∈ univ ×ˢ (infinitePlaceGrid N ×ˢ range (⌊2 / ζ⌋₊ + 1)) := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    simp only [hkey, mem_product, mem_univ, true_and, mem_range, Nat.lt_succ_iff]
    refine ⟨infinite_place_cell_mem_grid hs0 ((house_le_iff_all_embedding_norms (by positivity)).2
      fun σ ↦ ((hgen P hPs).2.2.2.2 σ).2.trans (by gcongr)), Nat.floor_le_floor ?_⟩
    rw [div_le_div_iff₀ (by positivity) hzeta0]
    nlinarith
  set b := c * Y₀ * ζ ^ (d + 1) / K with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨y, -, hy⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ (nonempty_of_sum_ne_zero ((mul_pos hc hY0).trans_le hsum).ne').choose_spec⟩
    (b := b) (by
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ K / ζ ^ (d + 1)) hb0.le).trans $ le_of_eq_of_le ?_ hsum
      · rw [card_product, card_product, card_univ, card_infinite_place_grid_le,
          Finset.card_range, Nat.cast_mul, hK, mul_div_assoc]
        gcongr
        exact short_interval_box_count_le hd hm hGBound.le hzeta0 hζ1 hY0
      rw [hb]
      field_simp)
  set F := T.filter (key · = y)
  have hFne := nonempty_of_sum_ne_zero (hb0.trans_le hy).ne'
  set Y := F.min' hFne
  have hYF := F.min'_mem hFne
  obtain ⟨hYT, hYy⟩ := mem_filter.1 hYF
  obtain ⟨hYs, hY0Y, hY2⟩ := hTm Y hYT
  obtain ⟨hPY, hnY, hspanY, hmemY, hsigmaY⟩ := hgen Y hYs
  have hYx := hY₀x.trans hY0Y
  have hmY : m₀ < Y := by exact_mod_cast hxm.trans_le hYx
  refine ⟨Y, F.erase Y, 𝔓 Y, z Y, 𝔓, hYx, ?_, hmY, ⟨hPY.1, hnY, hYs,
    fun x hx ↦ mem_span_singleton.1 (hspanY ▸ mul_mem_mul_rev hx hmemY),
    fun φ ↦ ⟨((le_div_iff₀' hcg).2 (hsigmaY φ).1).trans (by rw [div_eq_inv_mul]; gcongr), (hsigmaY φ).2.trans (by gcongr)⟩,
    fun P hP ↦ ?_⟩, ?_⟩
  · rw [rpow_add_one hx0.ne']
    nlinarith [rpow_nonneg hx0.le B]
  · obtain ⟨hne, hPF⟩ := mem_erase.1 hP
    obtain ⟨hPT, hPy⟩ := mem_filter.1 hPF
    have hPs := (hTm P hPT).1
    obtain ⟨hPP, hnP, hspanP, hmemP, -⟩ := hgen P hPs
    have hYP := lt_of_le_of_ne (F.min'_le P hPF) hne.symm
    have hmP : (m₀ : 𝓞 L) ∉ 𝔓 P := fun h ↦ by
      have := hPP.2
      have := Int.le_of_dvd (by omega)
        (mem_span_singleton.1 ((mem_of_liesOver (𝔓 P) (span {(P : ℤ)}) (m₀ : ℤ)).2 (by simpa)))
      omega
    have hk := hPy.trans hYy.symm
    simp only [hkey, Prod.mk.injEq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨hPs, hYP, ?_, hPP, ?_, ?_⟩
    · have := h3 ▸ Nat.lt_floor_add_one ((P : ℝ) / (ζ * Y₀))
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ Y / (ζ * Y₀))
      have : (P : ℝ) - Y < ζ * Y₀ := by rw [← div_lt_one (by positivity), sub_div]; linarith
      nlinarith
    · rw [← span_singleton_le_iff_mem, hspanY, hPP.1.mul_le]
      rintro (h | h)
      · exact hne $ by rw [← hnP, ← hnY, (is_maximal_of_mem_primes_over_prime hYs.1 hPY).eq_of_le hPP.1.ne_top h]
      · exact hmP $ h hmemY
    · obtain ⟨w, hw⟩ := mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
      have h4 := house_sub_le_of_same_arch_cell hs0 h2
      have hw' : (z P : L) - z Y = (m₀ : L) * (w : L) := by exact_mod_cast hw
      rw [hw', house_nat_mul] at h4
      replace hw := eq_add_of_sub_eq' hw
      refine ⟨w, ?_, ?_, ?_⟩
      · have hle : house (w : L) ≤ ζ * Y₀ ^ ((1 : ℝ) / d) :=
          le_of_mul_le_mul_left (h4.trans_eq (by dsimp only [s]; ring)) (by positivity)
        exact hle.trans $ by gcongr
      · rw [← hw, ← span_singleton_le_iff_mem, hspanP]
        exact mul_le_left
      · rw [← hw, ← span_singleton_le_iff_mem, hspanP, ← dvd_iff_le, pow_two,
          mul_dvd_mul_iff_left (ne_bot_of_mem_primes_over_prime hPs.1 hPP), dvd_iff_le]
        exact fun h ↦ hmP $ h hmemP
  · have hmid : c / K / 2 * Y₀ * ζ ^ (d + 1) = b / 2 := by ring
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 :=
      calc _ ≤ ζ ^ (d + 1) * (2 * Y₀) / (4 * K / c) := by gcongr
        _ = b / 2 := by
          rw [hb]
          field_simp
          ring
    linarith [sum_erase_add _ (fun P : ℕ ↦ log P) hYF,
      log_le_log (hY0.trans_le hY0Y) hY2, hlog Y₀ ζ hY₀x hζ]

end ShuktaAnalysis
end
@[expose] public section
noncomputable section
namespace ShuktaAnalysis

namespace ShiftDigitProfiles
open MeasureTheory ShiftedProfileRecurrence ShuktaAnalysis.PointwiseShiftProfile
open scoped NNReal














variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}













end ShiftDigitProfiles

namespace ShiftProfilePairing
open MeasureTheory Shukta Shukta.DigitFiltrations
open scoped NNReal


variable {f g : ℝ → ℝ}












end ShiftProfilePairing

namespace ProjectiveNodeScores
open Polynomial Shukta Shukta.DigitFiltrations

section Field
variable {k : Type} [Field k]






end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]






end Frobenius

open Polynomial Filter Topology Shukta Shukta.DigitFiltrations
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]






variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)






open UniformWeightBounds in
/-- With at least three nodes and total uniform weight at most two, the uniform limit score is bounded by node count divided by the prime. -/
theorem uniform_limit_score_le_card_div_prime (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (uniformLimitScore N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1p : (1 : ℝ) ≤ p := by aesop
  have hk' : (3 : ℝ) ≤ N.card := by simp_all
  refine uniform_limit_le_of_score_bound N w (c := 0) fun e f g hc ↦ ?_
  have hq : (0 : ℝ) < (p : ℝ) ^ e := by simp_all
  have hm : 0 ≤ (N.card : ℝ) / p * (p : ℝ) ^ e := by positivity
  rw [add_zero]
  by_cases hD : polynomialPairNatDegree f g = 0
  · have h0 := (Int.cast_le (R := ℝ)).2 (uniform_score_le_of_degree_zero (realizeFiltration p w e) N hc hD)
    push_cast at h0
    nlinarith
  obtain ⟨r, f0, g0, rfl, rfl, hc0, hW, hD0, -, -, -⟩ := exists_frobenius_root_pair hc hD
  have hpr := pow_pos hp0 r
  rcases le_or_gt e r with h | h
  · have c2 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_weight_sum (fun _ ↦ realizeFiltration p w e) N r f0 g0)
    push_cast [Finset.sum_const, nsmul_eq_mul] at c2
    have : (1 : ℝ) ≤ polynomialPairNatDegree f0 g0 := by simp_all
    linarith [mul_le_mul_of_nonneg_left (uniform_weight_le_prime_pow_mul p w e) (Nat.cast_nonneg (α := ℝ) N.card), mul_le_mul_of_nonneg_left hw hq.le,
      mul_le_mul_of_nonneg_left this hpr.le, pow_le_pow_right₀ h1p h]
  · have c1 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_card_sub_two (fun _ ↦ realizeFiltration p w e) N (r := r) hc0 hW)
    push_cast at c1
    have : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := pow_le_pow_right₀ h1p h
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
    nlinarith

open MeasureTheory




end ProjectiveNodeScores

open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone
open scoped NNReal
section
open CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] (I₀ : Finset RichIndex)


variable {I₀}





variable {g : DigitRenamingGroup}











end
section
open CompleteCAT0Space PolynomialFiltrations
open scoped BigOperators

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {SecondLabelType : Type} [Fintype SecondLabelType]

/-- A tuple is valid when its classes are distinct and all belong to the specified set. -/
def IsValidClassTuple (cls : SecondLabelType → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → SecondLabelType) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
/-- Constructs a Fourier kernel from the classes and filtration steps of a finite tuple. -/
def tupleClassFourierKernel (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) {k : ℕ} (x : Fin k → SecondLabelType) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.image (cls ∘ x)) fun v ↦ if h : ∃ j, cls (x j) = v then indexedStep (x h.choose) else 0

open Classical in
/-- Selects a representative's filtration step at a represented class and returns zero outside the represented classes. -/
def stepAtIndexedClass {ι : Type} (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (y : ι → SecondLabelType) (v : OnePoint K) : DigitFiltration M :=
  if h : ∃ i, cls (y i) = v then indexedStep (y h.choose) else 0

open Classical in
/-- Constructs the Fourier kernel of a finite family of filtration steps indexed by their projective classes. -/
def indexedClassFourierKernel {ι : Type} [Fintype ι] (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (y : ι → SecondLabelType) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.image (cls ∘ y)) (stepAtIndexedClass cls indexedStep y)

variable {p}

theorem step_at_indexed_class_eq {ι : Type} {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : stepAtIndexedClass cls indexedStep y (cls (y i)) = indexedStep (y i) := by
  have h : ∃ i', cls (y i') = cls (y i) := by simp
  rw [stepAtIndexedClass, dif_pos h, hy h.choose_spec]

open Classical Finset in
theorem dist_indexed_kernel_erase_le {ι : Type} [Fintype ι] [DecidableEq ι] {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (indexedClassFourierKernel p cls indexedStep y) (indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ i₀} => y i) ≤ radialNorm (indexedStep (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → SecondLabelType := fun i ↦ y i
  set N' := univ.image $ cls ∘ y'
  have hnot : cls (y i₀) ∉ N' := fun h => by obtain ⟨i, -, hi⟩ := mem_image.1 h
                                             exact i.2 $ hy hi
  have hN : univ.image (cls ∘ y) = insert (cls (y i₀)) N' := by
    ext v
    simp only [N', mem_insert, mem_image, mem_univ, true_and, Function.comp]
    simp only [Subtype.exists]
    grind
  have h0 : stepAtIndexedClass cls indexedStep y' (cls (y i₀)) = 0 := dif_neg fun ⟨i, h⟩ ↦ i.2 $ hy h
  have e : ∀ ξ : FrobeniusFamilyFiltration p M, CompletedFamilyFiltration.divisorDegree (univ.image (cls ∘ y)) (stepAtIndexedClass cls indexedStep y') ξ = CompletedFamilyFiltration.divisorDegree N' (stepAtIndexedClass cls indexedStep y') ξ := fun ξ => by
    simp only [CompletedFamilyFiltration.divisorDegree, hN, sum_insert hnot, h0, CompletedFamilyFiltration.completed_filtration_pairing_zero, zero_add]
  have H' := projective_limit_is_objective_support p N' $ stepAtIndexedClass cls indexedStep y'
  refine ((projective_limit_is_objective_support p _ _).dist_le_of_near_minimizers ⟨H'.fin, fun ξ hξ => (e ξ).trans_le (H'.le ξ hξ), (e _).trans H'.eq⟩).trans_eq ?_
  rw [hN, sum_insert hnot, h0, sum_eq_zero fun v hv => ?_, add_zero, step_at_indexed_class_eq indexedStep hy]
  · rfl
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    rw [show (cls ∘ y') i = cls (y i) from rfl, step_at_indexed_class_eq indexedStep hy i,
      step_at_indexed_class_eq indexedStep (y := y') (fun _ _ h ↦ Subtype.ext (hy h)) i]
    exact dist_self _

open Classical in
/-- The expected squared kernel norm on valid tuples is controlled by the expected score, the kernel correction, and a per-coordinate error. -/
theorem expect_kernel_norm_sq_le_score [Nonempty SecondLabelType] (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → FrobeniusFamilyFiltration p M → ℝ) {ℓ localPrime ε : ℝ} (node_prime_approx : ∀ θ, radialNorm (indexedStep θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ localPrime * dist w w') (hAuxiliaryConstraint : 0 ≤ localPrime) (hε : 0 ≤ ε)
    (hyp : ∀ w : FrobeniusFamilyFiltration p M, radialNorm w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then CompletedFamilyFiltration.asymptoticJetPairing (cls θ) (indexedStep θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then radialNorm (tupleClassFourierKernel p cls indexedStep x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then
          (∑ j, Ψ (cls (x j)) (tupleClassFourierKernel p cls indexedStep x)) - (tupleClassFourierKernel p cls indexedStep x).degreeDefect else 0) +
        k * (ε + ℓ ^ 2 + ℓ * localPrime) := by
  classical
  have hr (x : Fin k → SecondLabelType) : tupleClassFourierKernel p cls indexedStep x = indexedClassFourierKernel p cls indexedStep x := by
    unfold tupleClassFourierKernel indexedClassFourierKernel
    congr
    funext v
    congr
  simp [hr]
  have hl := (radial_norm_nonneg _).trans $ node_prime_approx (Classical.arbitrary _)
  set T := fun (j : Fin k) (x : Fin k → SecondLabelType) ↦
    CompletedFamilyFiltration.asymptoticJetPairing (cls (x j)) (indexedStep (x j)) (indexedClassFourierKernel p cls indexedStep x) - Ψ (cls (x j)) (indexedClassFourierKernel p cls indexedStep x) with hT
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0) ≤ ε + (ℓ ^ 2 + ℓ * localPrime) := fun j ↦ by
    rw [← Field.GaloisShuktaAnalysis.TranslatedBoxSums.expect_update_mean j]
    refine (Finset.expect_le_expect fun x _ ↦ ?_).trans_eq $ Finset.expect_const Finset.univ_nonempty _
    set w := indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ j} ↦ x i
    set A' := cls '' {θ | IsValidClassTuple cls A (Function.update x j θ)}
    have hv : ∀ θ, IsValidClassTuple cls A (Function.update x j θ) ↔ cls θ ∈ A' := fun θ => ⟨fun h => ⟨θ, h, rfl⟩, fun ⟨θ', h, e⟩ => by
      have c : ∀ i, cls (Function.update x j θ' i) = cls (Function.update x j θ i) := by grind
      exact ⟨fun a b hab => h.1 ((c a).trans (hab.trans (c b).symm)), fun i => c i ▸ h.2 i⟩⟩
    refine (Finset.expect_le_expect fun θ _ => ?_).trans ((Finset.expect_add_distrib _ _ _).trans_le (add_le_add (hyp w ((norm_projective_support_eq_section_norm p _ _ OnePoint.infty).trans_le <| (norm_projective_conv_le_sum p _ _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ ℓ fun v _ => by unfold stepAtIndexedClass
                                                    simp_all).trans <| by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k))) A' fun _ ⟨θ, h, e⟩ => e ▸ by simpa using h.2 j) (Finset.expect_const Finset.univ_nonempty _).le))
    by_cases h : IsValidClassTuple cls A (Function.update x j θ)
    · rw [if_pos h, if_pos ((hv θ).1 h)]
      simp only [hT, Function.update_self]
      set v := indexedClassFourierKernel p cls indexedStep $ Function.update x j θ
      have hd : dist v w ≤ ℓ := by
        have := (dist_indexed_kernel_erase_le (p := p) indexedStep h.1 j).trans $ node_prime_approx _
        grind
      linarith [CompletedFamilyFiltration.completed_pairing_sub_le_family_dist v w (cls θ) (indexedStep θ),
        hΨ (cls θ) w v, mul_le_mul (node_prime_approx θ) hd dist_nonneg hl,
        mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hd) hAuxiliaryConstraint]
    · rw [if_neg h, if_neg (mt (hv θ).2 h), zero_add]
      positivity
  rw [← sub_le_iff_le_add', ← Finset.expect_sub_distrib]
  calc _ = ∑ j, 𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0 := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun x _ => ?_
        by_cases hg : IsValidClassTuple cls A x
        · have H : CompletedFamilyFiltration.IsDegreeRealizingFiltration _ _ (indexedClassFourierKernel p cls indexedStep x) :=
            projective_limit_is_objective_support p (Finset.univ.image (cls ∘ x)) (stepAtIndexedClass cls indexedStep x)
          rw [if_pos hg, if_pos hg, ← H.eq, CompletedFamilyFiltration.divisorDegree, Finset.sum_image hg.1.injOn]
          simp [hg, Function.comp_apply, step_at_indexed_class_eq indexedStep hg.1, hT, Finset.sum_sub_distrib]
        simp_all
    _ ≤ ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * localPrime)) := by bound
    _ = _ := by simp [mul_add, add_assoc]

end

section

open DigitProbabilityLemmas PrimeLocalFiltrationGeometry.PartitionEntropy in
/-- The coordinate, node, and complementary partition filtrations all satisfy the same logarithmic norm bound. -/
theorem interval_partitions_and_compl_norm_le {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates (tripleTensorSupport Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, radialNorm (kernelPartitionFiltration W (tripleAffineVariable Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      radialNorm (digitSupportComplement W (tripleTensorSupport Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  let I := tripleTensorSupport Y N'
  let U := restrictDigitCoordinates I
  have hU := locally_uniform_restrict_digits I
  have hE : H U ≤ 2 * Real.log ((Y : ℝ) * N') := by
    rw [hU.H, card_rich_index_alphabet_product hY hN]
    push_cast
    simp only [Real.log_mul (by positivity : (Y : ℝ) ≠ 0)
      (by positivity : (N' : ℝ) * N' ≠ 0), Real.log_mul (by positivity : (N' : ℝ) ≠ 0)
      (by positivity : (N' : ℝ) ≠ 0)]
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by bound)]
  have aff (v : ℤ) : IsDeterminedBy (tripleAffineVariable Y N' v) U := by
    intro o o' e
    have E (q i : ℕ) (hi : digitCoordinate q i ∈ I) : tensorFunctional q i o = tensorFunctional q i o' :=
      congrArg (fun x : Fin _ ↦ (x.val : ZMod q)) (congrFun e ⟨_, hi⟩)
    simp [tripleAffineVariable, tripleBaseVariable, tripleDifferenceVariable, liftModularBasisVector,
      E Y 0 (by simp [I, tripleTensorSupport]), E N' 1 (by simp [I, tripleTensorSupport]),
      E N' 2 (by simp [I, tripleTensorSupport])]
  exact ⟨Real.le_sqrt_of_sq_le ((norm_sq_partitionFiltration (W := W) hU.1).trans_le hE),
    fun v ↦ Real.le_sqrt_of_sq_le ((norm_sq_partitionFiltration (W := W)
      (hU.1.local_of_determined_by (aff v))).trans_le ((entropy_le_of_fiber_imp hU.1 (aff v)).trans hE)),
    Real.le_sqrt_of_sq_le ((digit_complement_moments_norm_sq (W := W) I).2.trans_le hE)⟩

section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W)

open Lift in
theorem level_slice_partition_projection {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : c.W'.M.F) : c.levelSliceRel (projFixedOverVariable Z u) = projFixedOverVariable Z (c.levelSliceRel u) := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨I, h1, h2⟩ :=
    ((finite_stabilizer_project_eventually_le integerNodeProjectiveConv u (half_pos hε)).and (finite_stabilizer_project_eventually_le integerNodeProjectiveConv (c.levelSliceRel u) (half_pos hε))).exists
  haveI := projection_comparison_bound Z I
  let S := projectionAuxiliary Z I
  have avg : c.levelSliceRel (projectSubgroupFixedPoints S u) = projectSubgroupFixedPoints S (c.levelSliceRel u) := by
    haveI := Fintype.ofFinite S
    haveI : IsIsometricSMul S c.W'.M.F := ⟨fun g ↦ isometry_smul _ g.1⟩
    haveI : IsIsometricSMul S W.M.F := ⟨fun g ↦ isometry_smul _ g.1⟩
    have fix (X : Type) [MulAction DigitRenamingGroup X] :
        {y : X | ∀ g ∈ S, g • y = y} = MulAction.fixedPoints S X := by
      ext y
      simp [MulAction.fixedPoints, Subgroup.smul_def]
    simp only [Lift.projectSubgroupFixedPoints, fix]
    rw [← CompleteCAT0Space.barycenter_orbit_eq_proj_fixedPoints (G := S) u,
      ← CompleteCAT0Space.barycenter_orbit_eq_proj_fixedPoints (G := S) (c.levelSliceRel u)]
    rw [CompleteCAT0Space.isometry_map_weighted_barycenter Finset.univ (fun _ : S ↦ (1 / Fintype.card S : ℝ))
      (fun g : S ↦ g • u) (by simp) (by simp) c.isometry_core_filtration_map]
    congr 1
    funext g
    exact c.core_map_action g u
  have hd := dist_triangle_left (c.levelSliceRel (projFixedOverVariable Z u)) (projFixedOverVariable Z (c.levelSliceRel u)) $ c.levelSliceRel (projectSubgroupFixedPoints S u)
  rw [c.isometry_core_filtration_map.dist_eq, avg] at hd
  linarith

theorem level_slice_centering_comm (u : c.W'.M.F) : c.levelSliceRel (projGloballyFixed u) = projGloballyFixed (c.levelSliceRel u) := by
  rw [← proj_over_constant_eq_global_proj () u, ← proj_over_constant_eq_global_proj () (c.levelSliceRel u)]
  exact level_slice_partition_projection c (⟨∅, fun _ _ _ ↦ rfl⟩) u


end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)

theorem level_slice_integer_node_conv {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i ↦ (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.levelSliceRel (integerNodeProjectiveConv p e z s) = integerNodeProjectiveConv p e (fun v ↦ c.levelSliceRel (z v)) s := (map_integer_node_projective_conv p he c.φ (c.subspaceRank Unit) z s).symm

end Char

end

namespace FiniteResidueProbabilities
open Shukta.DigitFiltrations.DigitProbabilityLemmas

theorem uniform_event_prob_mono2 {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono fun ω hω ↦ h ω hω

theorem uniform_event_prob_union_le (A B : DigitSampleSpace → Prop) : uniformEventProb (fun ω ↦ A ω ∨ B ω) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem uniform_event_prob_disjoint_union {A B : DigitSampleSpace → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    uniformEventProb (fun ω ↦ A ω ∨ B ω) = uniformEventProb A + uniformEventProb B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb ↦ h ω ha hb) (measurable_set_of_local_event hB)

theorem modular_approximation_bound {r : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (P : ℕ → Prop) [DecidablePred P] :
    uniformEventProb (fun ω ↦ P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [event_prob_of_locally_uniform hX (fun x ↦ P x.val), SharedLabelAssignment.uniformEventProb, ZMod.card]
  congr 2
  exact Finset.card_bij (fun x _ ↦ x.val) (by grind) (fun _ _ _ _ h ↦ ZMod.val_injective r h) fun v hv ↦ by
    simp at hv
    exact ⟨v, by simp [ZMod.val_cast_of_lt hv.1, hv.2], ZMod.val_cast_of_lt hv.1⟩

open Finset in
theorem uniform_prob_zmod_val_lt {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω ↦ (X ω).val < t) = t / r := by
  rw [modular_approximation_bound hX (· < t)]
  rw [show (range r).filter (· < t) = range t by grind, card_range]

theorem uniform_prob_zmod_val_ge {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω ↦ t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [modular_approximation_bound hX (t ≤ ·)]
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by aesop, Nat.card_Ico]

open Finset in
theorem card_range_mod_eq_of_mul {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((range (s * u)).filter fun v ↦ v % s = v₀).card = u := by
  have hs : 0 < s := by omega
  rw [← Nat.count_eq_card_filter_range]
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hv₀, Nat.mul_div_cancel_left _ hs] using
    Nat.count_modEq_card (s * u) hs v₀

theorem cast_div_le_div_of_nat_cross_mul {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := (div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)).2 (by exact_mod_cast h)

end FiniteResidueProbabilities
namespace ProjectiveNodeScores
open Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]






variable (w : ι → ℝ≥0)








variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)






end ProjectiveNodeScores

section
open CompleteCAT0Space PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open CompletedFamilyFiltration in
/-- A pairing lower bound and a comparison kernel norm bound control squared evaluation distance under perturbations of the steps. -/
theorem projective_conv_dist_sq_le_pairing_gap (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree)
    (s : OnePoint K) (x : DigitFiltration M) {D δ ε ε' : ℝ} (hD : D ≤ divisorDegree N z' ξ) (hn : radialNorm ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.evaluationFiber s) x ≤ ε') :
    dist (projectiveConv p N z s) x ^ 2 ≤
      2 * (radialNorm (complexPlaceFourierKernel p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * radialNorm ξ + 2 * ε' ^ 2 := by
  let K := complexPlaceFourierKernel p N z
  have hs := (projective_limit_is_objective_support p N z).two_objective_sub_norm_sq_le hξ
  have hW := Finset.sum_le_sum fun v hv ↦ (slope_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := v) (z := z' v) (z' := z v)).trans
    (mul_le_mul_of_nonneg_right ((dist_comm _ _).trans_le (hz v hv)) (radial_norm_nonneg ξ))
  simp at hW
  have hF : dist (projectiveConv p N z s) x ≤ dist ξ K + ε' := by
    rw [← eval_projective_support_eq_section p N z s, dist_comm ξ]
    exact (dist_triangle _ (ξ.evaluationFiber s) _).trans $ add_le_add (dist_triple_fiber_scaled_le _ _ _) hx
  unfold divisorDegree at hs hD
  nlinarith [sq_nonneg (dist ξ K - ε'), pow_le_pow_left₀ dist_nonneg hF 2]

end

section

/-- Computes the triangular slope expression with breakpoint at the scale divided by the node count. -/
def triangularSlopeExpression (k : ℕ) (lam μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

open Real in
theorem hundred_mul_pow_four_le_of_log_le {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : 1 + log y ≤ k) : 100 * y ^ 4 ≤ (100 : ℝ) ^ k := by
  have he : exp 1 ^ 4 ≤ 100 := (pow_le_pow_left₀ (by positivity) exp_one_lt_d9.le 4).trans $ by norm_num
  have he' := log_le_log (by positivity) he
  rw [log_pow, log_exp] at he'
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]
  norm_num at he' ⊢
  nlinarith [mul_le_mul_of_nonneg_right he' (log_nonneg hy)]

open Real in
/-- The Gaussian clipping threshold fits within the cubic scale budget after reserving twice the squared scale. -/
theorem gaussian_clip_threshold_le_budget {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (hNormCapLeScaleSq : ν ≤ S ^ 2) :
    20 * ν * sqrt (1 + log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hs := log_le_sub_one_of_pos $ show 0 < S / 64 by positivity
  rw [log_div hS0.ne' (by norm_num), show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow] at hs
  norm_num at hs
  have h := log_le_log (by positivity) $ show ν * S ≤ S ^ 3 by nlinarith
  rw [log_pow] at h
  norm_num at h
  have hs' : sqrt (1 + log (ν * S)) ≤ S / 20 - 1 / 10 :=
    (sqrt_le_left (by linarith)).2 (by nlinarith [log_two_lt_d9, sq_nonneg (S - 100)])
  nlinarith

open Real in
/-- Gaussian even moment bounds control the distance to a slope clipping at the stated logarithmic cutoff. -/
theorem dist_slope_clip_le_of_gaussian_moments {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} (hx : HasGaussianEvenMomentBounds x) {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν)
    (hNormCapLeScaleSq : ν ≤ S ^ 2) (hn : radialNorm x ≤ ν) :
    dist x (x.truncateRange (20 * ν * sqrt (1 + log (ν * S))).toNNReal) ≤ 1 / (3 * S) := by
  have hy : 100 ≤ ν * S := by nlinarith
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 + log (ν * S) ≤ k ∧ (k : ℝ) < 1 + log (ν * S) + 1 := by bound
  have hp := hundred_mul_pow_four_le_of_log_le (by linarith) hk1
  have h1 : 1 ≤ 1 + log (ν * S) := by bound
  have h2 : 1 + log (ν * S) ≤ ν * S := by linarith [log_le_sub_one_of_pos (by positivity : 0 < ν * S)]
  generalize 1 + log (ν * S) = a at h1 h2 hk1 hk2 ⊢
  have h := hx.opposite_truncation_dist_eq hn (toNNReal_pos.2 (show 0 < 20 * ν * sqrt a by positivity))
    (k := k) (by exact_mod_cast h1.trans hk1)
  rw [coe_toNNReal _ (by positivity), mul_pow, mul_pow, sq_sqrt (by linarith)] at h
  have hr : 2 * k * ν ^ 2 / (20 ^ 2 * ν ^ 2 * a) ≤ (100 : ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk2.le (sq_nonneg ν)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 $ h.trans ?_
  calc
    _ ≤ 20 ^ 2 * ν ^ 2 * a * (100 : ℝ)⁻¹ ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
    _ ≤ 20 ^ 2 * ν ^ 2 * (ν * S) / (100 * (ν * S) ^ 4) := by
      rw [inv_pow, ← div_eq_mul_inv]
      gcongr
    _ ≤ _ := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ ν * S by linarith) (show 0 ≤ (ν * S) ^ 3 by positivity)]

/-- Two filtrations are related when every step of one lies between oppositely shifted steps of the other. -/
def IsWithinSlopeShift {L : Type*} [NormalizedCompleteValuedLattice L] (r : ℝ) (x y : ValuedFiltration L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem IsWithinSlopeShift.trans {r r' : ℝ} {x y z : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (h' : IsWithinSlopeShift r' y z) : IsWithinSlopeShift (r + r') x z := by grind [IsWithinSlopeShift]

theorem IsWithinSlopeShift.mono {r r' : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (hr : r ≤ r') : IsWithinSlopeShift r' x y := fun a ↦
  ⟨(y.anti (by linarith)).trans (h a).1, (h a).2.trans (y.anti (by linarith))⟩

theorem IsWithinSlopeShift.smul_filtration_step {r : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [ValuedFiltration.smul_filtration_step ht]
  exact h $ a / t

end Lat


theorem projective_point_rep_ne_zero {K : Type} [Field K] (s : OnePoint K) : PolynomialFiltrations.toRealCoordinates s ≠ 0 := PolynomialFiltrations.projective_coordinates_ne_zero s


theorem bounded_slope_range_of_integral_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration z R) :
    HasBoundedSlopeRange z R := by
  refine ⟨h.2.1, fun a ha ↦ ?_⟩
  rw [h.1, ← le_bot_iff, ← h.2.2]
  exact z.anti $ by exact_mod_cast Int.lt_ceil.2 (by simpa using ha : (R : ℝ) < a)

open PolynomialFiltrations in
/-- Projectively proportional representatives give the same frame evaluation when the representative used for the frame is admissible. -/
theorem frame_eval_eq_of_cross_mul_eq {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : DivisorFiltrationData M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.IsOffDivisor y) (h : x.1 * y.2 = x.2 * y.1) : D.divisorFiltration.evaluationFiber x = D.evaluationFiber y := by
  have proportional : ∃ c : K, c ≠ 0 ∧ x = c • y := by
    have hy0 := hy.1
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp at h hx hy0 ⊢
    by_cases hd : d = 0
    · have hc : c ≠ 0 := by tauto
      exact ⟨a / c, by simp_all, by field_simp, by simp_all⟩
    · exact ⟨b / d, by aesop, by grind, by field_simp⟩
  obtain ⟨c, hc, rfl⟩ := proportional
  rw [generated_fiber_shift_of_embedding D D (Function.Embedding.refl _) 0 (fun v ↦ ⟨1, by simp⟩)
    (fun v ↦ by simp) (fun w hw ↦ absurd (Set.mem_range_self w) hw) y c hc]
  simp 
  exact DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes D hy

open Classical in
def specializedLineFiltration {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  roundedConv (Finset.univ.image nd) z R s

namespace IsSplitCodimOne

theorem modulus_ratio_le_defect_log_sum {m q S : ℝ} (hS : 0 < S) (hm : 0 ≤ m) (h : 4 * m * S ^ 20 ≤ q) : m / q ≤ matrixDefectLogSum S / 4 := by
  rcases hm.eq_or_lt with rfl | hm
  · rw [zero_div, matrixDefectLogSum]
    positivity
  rw [matrixDefectLogSum, inv_pow, ← one_div, div_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) (by positivity)]
  linarith

theorem ratio_le_matrix_defect_of_pow_gap {q' q S : ℝ} (hS : 0 < S) (hq' : 0 < q') (h : q' * S ^ 20 ≤ q) : q' / q ≤ matrixDefectLogSum S := by
  have h' := modulus_ratio_le_defect_log_sum hS (show 0 ≤ q' / 4 by positivity)
    (show 4 * (q' / 4) * S ^ 20 ≤ q by linarith)
  rw [div_right_comm] at h'
  linarith

theorem nat_le_modulus_of_scale_gap {m q : ℕ} {S : ℝ} (hS : 100 ≤ S) (h : 4 * (m : ℝ) * S ^ 20 ≤ q) : m ≤ q := by
  have := one_le_pow₀ (n := 20) (by linarith : 1 ≤ S)
  exact_mod_cast (by nlinarith : (m : ℝ) ≤ q)

private theorem entropy_radius_le_of_fourth {t h a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h₁ : t ≤ a ^ 4) (h₂ : 3 * a ^ 3 + t * h ≤ b ^ 2) :
    entropyMismatchRadius t h ≤ b := by
  have ht' := Real.rpow_le_rpow ht h₁ (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha] at ht'
  norm_num at ht'
  rw [entropyMismatchRadius, Real.sqrt_le_left hb]
  linarith

open Real in
theorem twice_entropy_error_le_inv_pow_six {S t h : ℝ} (hS : 100 ≤ S) (ht₀ : 0 ≤ t) (ht : t ≤ S⁻¹ ^ 19) (hh₀ : 0 ≤ h) (hh : h ≤ S ^ 2) :
    2 * entropyMismatchRadius t h ≤ S⁻¹ ^ 6 := by
  have hu : 0 < S⁻¹ := by positivity
  have hu' := inv_anti₀ (by norm_num : (0 : ℝ) < 100) hS
  have dec (i j : ℕ) : S⁻¹ ^ (i + j) ≤ S⁻¹ ^ i * (100⁻¹ : ℝ) ^ j := by rw [pow_add]; gcongr
  rw [← le_div_iff₀' two_pos]
  apply entropy_radius_le_of_fourth ht₀ (a := S⁻¹ ^ 4 / 4) (by positivity) (by positivity)
  · linarith only [ht, dec 16 3, pow_pos hu 16]
  have hh' : t * h ≤ S⁻¹ ^ 17 :=
    (mul_le_mul ht hh hh₀ (by positivity)).trans_eq (by field_simp)
  linarith only [hh', dec 12 5, pow_pos hu 12]

theorem card_mul_inv_T_pow_five_le {S θ f : ℝ} (hS : 100 ≤ S) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ S) :
    S⁻¹ ^ 8 + (f + S⁻¹ ^ 4) + ((2 * θ + 2 * S) * S⁻¹ ^ 6 + 4 * S⁻¹ ^ 4) ≤ f + S⁻¹ ^ 2 := by
  have hu0 : 0 < S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [one_div]
                                 bound
  have : (2 * θ + 2 * S) * S⁻¹ ^ 6 ≤ 4 * S⁻¹ ^ 5 := by
    calc _ ≤ 4 * S * S⁻¹ ^ 6 := by bound
      _ = _ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 2) (pow_pos hu0 2).le, mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 1) hu0.le (by linarith)) (pow_pos hu0 4).le]

theorem mul_quarter_defect_le_inv_pow_nineteen {S c : ℝ} (hS : 100 ≤ S) (hc₀ : 0 ≤ c) (hc : c ≤ S) : c * (matrixDefectLogSum S / 4) ≤ S⁻¹ ^ 19 := by
  calc c * (S⁻¹ ^ 20 / 4) ≤ S * (S⁻¹ ^ 20 / 4) := by gcongr
    _ = S⁻¹ ^ 19 / 4 := by field_simp
    _ ≤ _ := by bound

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Splitting each profile into its minimum with a threshold and its truncated remainder preserves admissibility under the doubled cardinality bound. -/
theorem admissible_profiles_split_at {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    HasBoundedPrimeDigitProfiles ω S n fun P ↦ Sum.elim (fun α i μ ↦ min (a P α i μ) θ) (fun α i μ ↦ a P α i μ - θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP ↦ ⟨?_, ?_⟩, ?_, h3⟩
  · rintro (α | α)
    · exact bounded_decreasing_profile_min_const ((h1 P hP).1 α) θ
    · exact bounded_decreasing_profile_tsub ((h1 P hP).1 α) θ
  · rintro (α | α) i μ <;> refine le_trans ?_ ((h1 P hP).2 α i μ) <;> simp
  · rw [Fintype.card_sum, Nat.cast_add]
    linarith

end IsSplitCodimOne
end

section

namespace RoundedConvolutionBounds

theorem integral_slope_bound_of_unit_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : HasSlopeGrid z 1 R) :
    PolynomialFiltrations.IsBoundedIntegralFiltration z R :=
  ⟨fun a ↦ by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem bounded_slope_radius_nonneg_of_mass_one {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1) {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) :
    0 ≤ R := by
  by_contra hR
  rw [totalValuation, ← ((h.2 (-R) (by linarith)).symm.trans h.1), NormalizedCompleteValuedLattice.val_bot] at hm
  simp_all

theorem defect_div_prime_weight_le_third {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have h12 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 := le_trans (by norm_num) $ pow_le_pow_left₀ (by norm_num) hS 12
  calc X / Λ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 := by gcongr
    _ ≤ 1 / S / 3 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h12 (pow_pos (by linarith : (0 : ℝ) < S) 8).le]
    _ ≤ δ / 3 := by gcongr

end RoundedConvolutionBounds

end
section

theorem initial_indicator_profile_le_one (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : initialIndicatorProfile j I m μ ≤ 1 := by
  unfold initialIndicatorProfile
  split <;> first | exact Set.indicator_le_self _ _ _ | simp

theorem bounded_decreasing_step_profile {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : IsBoundedDecreasingDigitProfile n (initialIndicatorProfile j I) :=
  Cone.bounded_decreasing_profile_of_step (γ := I.indicator 1) hjn
    (measurable_one.indicator hI) (Set.indicator_le_self _ _)


namespace IndicatorLiftBounds

def exponentFinsupp (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem one_le_lift_exponent (c : ℕ) : 1 ≤ exponentFinsupp c := by simp [exponentFinsupp, Nat.succ_le_iff]

theorem pow_le_pow_of_mul_exponents_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]
                                        bound)

theorem two_mul_pow_le_of_lt_exponent {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k :=
  (mul_le_mul_of_nonneg_right hx (by positivity)).trans (by rw [← pow_succ']
                                                            bound)

structure DivisorFiltrationData (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ exponentFinsupp c ≤ lam
  scaled_lambda_lt_lower : 0.96 * lam < lo
  lower_endpoint_lt_upper : lo < hi
  hi_lt : hi < 1.09 * lam
  lambda_le_exp_time : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace DivisorFiltrationData

variable {c : ℕ} {T lam lo hi S : ℝ} (h : DivisorFiltrationData c T lam lo hi S)
include h

theorem one_le_lift_time : 1 ≤ T := by linarith [h.two_le]

theorem time_le_window_lambda : T ≤ lam :=
  (le_self_pow₀ h.one_le_lift_time (by unfold exponentFinsupp
                                       positivity)).trans h.pow_le

theorem two_le_window_lambda : 2 ≤ lam := h.two_le.trans h.time_le_window_lambda

theorem lower_endpoint_pos_and_le_upper : 0 < lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_window_lambda]

theorem one_le_lower_endpoint : 1 ≤ lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_window_lambda]

theorem one_le_upper_endpoint : 1 ≤ hi := by linarith [h.one_le_lower_endpoint, h.lower_endpoint_lt_upper]

theorem star_norm_le_prime_sub_one_mul (k : ℕ) : S ^ k ≤ T ^ (9 * (c + 1) * k) := by
  have hT := h.two_le
  have := pow_le_pow_left₀ (by norm_num) hT 7
  rw [h.scale, pow_mul, pow_mul]
  gcongr
  nlinarith

theorem hundred_mul_time_sq_le_lift_scale : 100 * T ^ 2 ≤ S := by
  rw [h.scale]
  exact le_self_pow₀ (by nlinarith [h.two_le]) $ by omega

theorem one_le_lift_scale : 1 ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem time_le_lift_scale : T ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem upper_mul_scale_le_lambda_pow : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul ((by simpa using h.star_norm_le_prime_sub_one_mul 1 : S ≤ T ^ (9 * (c + 1))).trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.time_le_window_lambda _))
    (by nlinarith [h.hi_lt, h.two_le_window_lambda]) (by linarith [h.one_le_upper_endpoint]) (pow_nonneg (by linarith [h.two_le_window_lambda]) _)

theorem one_le_upper_mul_scale : 1 ≤ hi * S := by nlinarith [h.one_le_upper_endpoint, h.one_le_lift_scale]

theorem growth_pow_thousand_le_lambda_pow : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ exponentFinsupp c := by
  rw [← pow_mul]
  exact pow_le_pow_of_mul_exponents_le (by linarith [h.two_le_window_lambda]) (by linarith [h.one_le_upper_mul_scale]) h.upper_mul_scale_le_lambda_pow
    (by unfold exponentFinsupp
        nlinarith)

theorem scale_pow_fifty_le_upper_scale_pow : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.one_le_lift_scale]) (by nlinarith [h.one_le_upper_endpoint, h.one_le_lift_scale]) 50

theorem slope_range_control : (S * hi / lo) ^ c ≤ lo := by
  have h4 := two_mul_pow_le_of_lt_exponent h.two_le (show (9 * (c + 1) + 1) * c + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                           nlinarith)
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.lower_endpoint_pos_and_le_upper]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [h.hi_lt, h.scaled_lambda_lt_lower, h.two_le_window_lambda] : hi ≤ 2 * lo) (by linarith [h.one_le_lift_scale] : (0 : ℝ) ≤ S)]
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]
    nlinarith [(by simpa using h.star_norm_le_prime_sub_one_mul 1 : S ≤ T ^ (9 * (c + 1))), h.two_le, pow_nonneg (by linarith [h.two_le] : (0 : ℝ) ≤ T) (9 * (c + 1))]
  linarith [h.scaled_lambda_lt_lower, h.pow_le, h.two_le_window_lambda, pow_le_pow_of_mul_exponents_le (k := c) h.one_le_lift_time (div_nonneg (mul_nonneg (by linarith [h.one_le_lift_scale]) (by linarith [h.one_le_upper_endpoint])) h.lower_endpoint_pos_and_le_upper.le) (h1.trans h2) le_rfl]

theorem twice_upper_scale_pow_le_lambda_pow : 2 * (hi * S) ^ c ≤ lam ^ exponentFinsupp c :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_of_mul_exponents_le (by linarith [h.two_le_window_lambda]) (by linarith [h.one_le_upper_mul_scale])
    h.upper_mul_scale_le_lambda_pow le_rfl) zero_le_two).trans (two_mul_pow_le_of_lt_exponent h.two_le_window_lambda (by unfold exponentFinsupp
                                                                                                                         nlinarith))

theorem upper_scale_pow_le_lambda_pow : (hi * S) ^ c ≤ lam ^ exponentFinsupp c := by
  linarith [h.twice_upper_scale_pow_le_lambda_pow, pow_nonneg (by linarith [h.one_le_upper_mul_scale] : (0 : ℝ) ≤ hi * S) c]

theorem four_scale_pow_le_lambda_pow : 4 * S ^ 20 ≤ lam ^ exponentFinsupp c := by
  have h3 := two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 20 + 1 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                          nlinarith)
  have h1 := h.star_norm_le_prime_sub_one_mul 20
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le $ le_refl (9 * (c + 1) * 20 + 1)
  linarith [h.pow_le, le_self_pow₀ (by linarith [h.two_le_window_lambda] : 1 ≤ lam) (by unfold exponentFinsupp
                                                                                        positivity : exponentFinsupp c ≠ 0)]

theorem scale_cube_add_one_le_time_pow : S ^ 3 + 1 ≤ T ^ exponentFinsupp c := by
  linarith [h.star_norm_le_prime_sub_one_mul 3,
    one_le_pow₀ (n := 3) h.one_le_lift_scale, two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 3 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                                                      nlinarith)]

theorem base_pow_le_lift_scale : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]
  have := h.two_le
  gcongr <;> nlinarith

theorem total_degree_cost_le : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ exponentFinsupp c := by
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 30 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                      nlinarith)
  have h1 := h.star_norm_le_prime_sub_one_mul 30
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.base_pow_le_lift_scale.trans (le_self_pow₀ h.one_le_lift_scale (by norm_num))) (by linarith [h.one_le_upper_endpoint])
  have a2 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  nlinarith [h.two_le_window_lambda]

theorem indicator_cost_le_growth : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.base_pow_le_lift_scale (by linarith [h.one_le_upper_endpoint])).trans
    (le_self_pow₀ h.one_le_upper_mul_scale (by norm_num))

open Real in
theorem ten_pow_five_le_time : 10 ^ 5 ≤ T := by
  have h1 := le_log_of_pow_le (by norm_num : (0 : ℝ) < 2)
    ((pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le)
  have h2 : (10 : ℝ) ^ 6 ≤ exponentFinsupp c := by
    exact_mod_cast Nat.le_mul_of_pos_right (10 ^ 6) (by positivity : 0 < (c + 1) ^ 2)
  nlinarith [((log_le_iff_le_exp (by linarith [h.two_le_window_lambda])).2 h.lambda_le_exp_time), log_two_gt_d9]

open Real in
theorem log_growth_le_lift_scale : log ((hi * S) ^ 50) ≤ S := by
  have ht := h.ten_pow_five_le_time
  have hS := h.hundred_mul_time_sq_le_lift_scale
  have hS0 : 0 < S := by nlinarith
  have hl : 0 < lam := by linarith [h.two_le_window_lambda]
  have hhi : 0 < hi := by linarith [h.one_le_upper_endpoint]
  have e := log_le_log hhi $ show hi ≤ 2 * lam by linarith [h.hi_lt]
  rw [log_mul (by norm_num) hl.ne'] at e
  have hs := log_le_sub_one_of_pos $ show 0 < S / 100 by positivity
  rw [log_div hS0.ne' (by norm_num)] at hs
  rw [log_pow, log_mul hhi.ne' hS0.ne']
  push_cast
  nlinarith [log_le_sub_one_of_pos (by norm_num : 0 < (100 : ℝ)), log_two_lt_d9,
    (log_le_iff_le_exp hl).2 h.lambda_le_exp_time, sq_nonneg (T - 100)]

open Real in
theorem four_entropy_error_le_half_inv : 4 * entropyMismatchRadius (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have ht := h.ten_pow_five_le_time
  have ht0 : 0 < T := by linarith
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
  apply IsSplitCodimOne.entropy_radius_le_of_fourth (a := 2 / T) (by positivity)
    (by positivity) (by positivity)
  · field_simp
    norm_num
  · field_simp
    nlinarith

theorem matrix_defect_le_complement : matrixDefectLogSum S ≤ (T ^ 4)⁻¹ := by
  unfold matrixDefectLogSum
  rw [inv_pow]
  have hT := h.two_le
  have hS := h.one_le_lift_scale
  apply inv_anti₀ $ by positivity
  calc
    _ ≤ S ^ 4 := by gcongr; exact h.time_le_lift_scale
    _ ≤ _ := by gcongr ; norm_num

theorem inv_fourth_pow_le_quarter : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem inv_time_pow_le_inv_scale_pow : (T ^ exponentFinsupp c)⁻¹ ≤ (S ^ c)⁻¹ := by
  have := h.one_le_lift_scale
  exact inv_anti₀ (by positivity) ((h.star_norm_le_prime_sub_one_mul c).trans
    (pow_le_pow_right₀ h.one_le_lift_time (by unfold exponentFinsupp; nlinarith)))

end DivisorFiltrationData

end IndicatorLiftBounds

open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

namespace IntervalProfileBounds

theorem admissible_const_unit_profile {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) ↦ a) :=
  by simp_all [HasBoundedPrimeDigitProfiles]

theorem theta_iterate_le_count_div_four {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (geometricIteration γ e N i μ : ℝ) ≤ N / 4 :=
  (coe_theta_iterate_apply ..).trans_le (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)

/-- A measurable theta profile with the given input bound and vanishing tail is a bounded decreasing digit profile. -/
theorem bounded_theta_profile_of_vanish {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, geometricIteration γ e N i μ = 0) : IsBoundedDecreasingDigitProfile n (geometricIteration γ e N) :=
  ShuktaAnalysis.theta_iterate_bounded_digit_profile hDigitWeightMeasurable hγ he le_rfl
    fun μ ↦ real_theta_iterate_vanishes_of_nnreal hz μ

open Real in
theorem order_mul_log_prime_le_of_shift_data {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : ShiftData ω S n (fun _ : Unit ↦ q)) :
    ∀ P ∈ ω.S, (n : ℝ) * log P ≤ S := fun P hP ↦
  (le_log_of_pow_le (by exact_mod_cast P.2.pos) (by nlinarith [(hq ()).2 P hP, one_le_pow₀ (n := 20) hS])).trans (hq ()).1



theorem bounded_initial_indicator_ioc (j : ℕ) (lo hi : ℝ) : IsBoundedDecreasingDigitProfile j (initialIndicatorProfile j (Set.Ioc lo hi)) :=
  bounded_decreasing_step_profile le_rfl measurableSet_Ioc

end IntervalProfileBounds

namespace ThetaIterationBounds

theorem step_weight_le_one2 {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : adjacentProfileIncrement t lam μ ≤ 1 := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  have := min_le_left (1 : ℝ) $ max μ 0 / t
  have : 0 ≤ max μ 0 / lam := by positivity
  linarith

theorem measurable_step_weight (t lam : ℝ) : Measurable (adjacentProfileIncrement t lam) := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  fun_prop

theorem theta_iterate_bounded_digit_profile {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : IsBoundedDecreasingDigitProfile m (geometricIteration γ (1 / (2 * (B : ℝ))) r) :=
  IntervalProfileBounds.bounded_theta_profile_of_vanish hDigitWeightMeasurable hγ (by positivity) fun i hi μ ↦ by
    simp only [geometricIteration, AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le (hγ μ) hB r (hm.trans hi), Real.toNNReal_zero]

theorem theta_profile_le_quarter_iterations {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ r / 4 :=
  IntervalProfileBounds.theta_iterate_le_count_div_four hγ he r i μ

theorem theta_profile_le_succ_add_pos_part (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ geometricIteration γ e r (i + 1) μ + max (γ μ) 0 :=by
  simp [coe_theta_iterate_apply]
  exact AdjacentProfileAveraging.theta_iterate_le_succ_add_shift he r i

/-- The iterated profile is Lipschitz in the logarithmic coordinate with constant half the iteration count. -/
theorem theta_profile_log_lipschitz {t lam : ℝ} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(geometricIteration (adjacentProfileIncrement t lam) e r i μ : ℝ) - geometricIteration (adjacentProfileIncrement t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| :=by
  have hg : ∀ x, 0 < x → adjacentProfileIncrement t lam x = coordinateRenaming.valuationFiltrationPairingSum t lam x := fun x hx ↦ by
    unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio coordinateRenaming.valuationFiltrationPairingSum
    grind
  simp [coe_theta_iterate_apply]
  refine (AdjacentProfileAveraging.abs_theta_iterate_sub_le_shift he r i).trans ?_
  rw [hg μ hμ, hg μ' hμ']
  nlinarith [coordinateRenaming.pairing_pos_part_log_lipschitz ht hRepresentativeConstraint hμ hμ', (by positivity : (0 : ℝ) ≤ r)]

/-- The indexed weight and its equivalent step parameterization give the same iterated theta profile. -/
theorem theta_profile_eq_of_step_div {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    geometricIteration (triangularSlopeExpression k lam) e N = geometricIteration (adjacentProfileIncrement (lam / k) ((k : ℝ) * (lam / k))) e N :=by
  funext i μ
  have hk' : (1 : ℝ) ≤ k := by simpa
  simp [geometricIteration, triangularSlopeExpression, adjacentProfileIncrement, cappedScaleRatio, positiveScaleRatio]
  rcases le_or_gt 0 μ with hμ | hμ
  · grind
  · have : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
    rw [max_eq_right hμ.le, AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (by grind) he,
      AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (by simp) he]


open Real in
theorem log_enlarged_window_le {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (hDigitCountMulLogYLe : n * log Y ≤ z) (hqz : log q ≤ z) (hTwentyLogScaleLeZ : 20 * log S ≤ z) :
    log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z :=by
  have h6 : (6 : ℝ) ≤ n := by simp_all
  have l2 := log_two_lt_d9
  have P := mul_nonneg (sub_nonneg.2 h6) $ log_nonneg (show (1 : ℝ) ≤ Y by exact_mod_cast hY)
  have hC := log_le_log (by positivity : (0 : ℝ) < ⌈S ^ 20⌉₊)
    (Nat.ceil_le_two_mul (by have := one_le_pow₀ (n := 20) hS; linarith : (2 : ℝ)⁻¹ ≤ S ^ 20))
  rw [log_mul two_ne_zero (by positivity), log_pow] at hC
  push_cast at hC ⊢
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  rcases max_cases (q : ℝ) ((2 * Y) ^ (n + 6)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith
  · rw [log_pow, log_mul two_ne_zero (by positivity)]
    push_cast
    nlinarith

end ThetaIterationBounds


/-- The theta window formula is unchanged by taking the positive part of its first profile difference before clipping. -/
theorem coordinateRenaming.theta_window_eq_pos_part_form (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL : ℝ) (i : ℕ) (μ : ℝ) :
    coordinateRenaming.thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ =
      max (min (4 * max (AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum dualComponentData heightLambda μ) e ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 :=
  by grind [thetaWindowProfile]

end



section

/-- The first theta iterate is the single-level profile given by the clipped and rescaled positive input. -/
theorem theta_first_iterate_eq_single_level (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    geometricIteration γ e 1 = singleLevelDigitProfile fun μ ↦ (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  funext i μ
  cases i <;> simp [geometricIteration, singleLevelDigitProfile, AdjacentProfileAveraging.geometricIteration, AdjacentProfileAveraging.thetaSeries, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.forwardAverageProfile, AdjacentProfileAveraging.finPredSaturating, max_eq_right (neg_nonpos.mpr he)]

theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (hWeightUniformBound : ∀ μ, (g μ : ℝ) ≤ M) (hWeightBoundLeScale : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) ↦ singleLevelDigitProfile g) := by
  refine IntervalProfileBounds.admissible_const_unit_profile ?_ (fun m μ ↦ ?_) hS hP
  · have h := Cone.bounded_decreasing_profile_of_step hn hg (B := ⟨M, hM⟩)
      (fun μ ↦ NNReal.coe_le_coe.1 (hWeightUniformBound μ))
    convert h using 1
    ext i μ
    simp [singleLevelDigitProfile, Cone.buildLocalModel, Nat.lt_one_iff]
  · simp only [singleLevelDigitProfile]
    split
    · exact (hWeightUniformBound μ).trans hWeightBoundLeScale
    · simpa using (show 0 ≤ S by linarith)

/-- The first theta weight is measurable, bounded above by one quarter and bounded below by one sixteenth on the specified window. -/
theorem first_theta_weight_bounds_on_window {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ ↦ (max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  refine ⟨by unfold triangularSlopeExpression; fun_prop, fun μ ↦ ?_, fun μ hμ ↦ ?_⟩ <;>
    rw [Real.coe_toNNReal _ (by positivity)]
  · have h : triangularSlopeExpression k (8 * l) μ ≤ 1 := by
      rw [triangularSlopeExpression, mul_div_assoc 2, mul_div_right_comm μ]
      rcases le_or_gt 0 (μ / (8 * l)) with h | h
      · linarith [min_le_left (1 : ℝ) (μ / (8 * l) * k)]
      · nlinarith [min_le_right 1 (μ / (8 * l) * k)]
    grind
  · obtain ⟨h1, h2⟩ := hμ
    unfold triangularSlopeExpression
    rw [min_eq_left ((le_div_iff₀ (by positivity)).2 (by nlinarith))]
    have := (div_le_iff₀ (show 0 < 8 * l by positivity)).2 $ show 2 * μ ≤ 1 / 2 * (8 * l) by linarith
    grind

/-- A sufficiently large window scale permits a count satisfying the lower size and step separation requirements. -/
theorem exists_count_of_large_window_scale {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hs : 1 ≤ S := by linarith
  have hp := one_le_pow₀ (n := c) hs
  set k := ⌊S ^ (c + 1)⌋₊
  have hk : (k : ℝ) ≤ S ^ (c + 1) := Nat.floor_le $ by positivity
  have h : 99 * S ^ c < k := by
    have := Nat.lt_floor_add_one $ S ^ (c + 1)
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ S ^ c), pow_succ S c]
  refine ⟨k, by linarith, by linarith, (le_div_iff₀ (by linarith)).2 ?_⟩
  calc
    _ ≤ (S ^ (c + 1) * S) ^ c * S ^ (c + 1) := by gcongr
    _ = S ^ (c * c + 3 * c + 1) := by ring
    _ ≤ l := (pow_le_pow_right₀ hs (by nlinarith)).trans hl
    _ ≤ 8 * l := by linarith [show 0 ≤ S ^ (c * c + 4 * c + 40) by positivity]

/-- The amplified single-level construction has degree cost bounded by both the growth parameter and the enlarged logarithmic power. -/
theorem single_level_degree_cost_bounds {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (hDualCompSum : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (hWindowLengthBound : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hp : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm ↦ (pow_le_pow_right₀ (by linarith) hm).trans hl
  have hL1 : 1 ≤ L ^ (c + 1) := by bound
  have h1 :=
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := by gcongr <;> nlinarith
      _ = S ^ (c + 3) := by ring
      _ ≤ l := by grind
  have hl1 : (0 : ℝ) ≤ l := by linarith
  have h4 : (2 : ℝ) ≤ l * l := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ l * l)
  have h7 := mul_le_mul_of_nonneg_left h1 hl1
  have h8 := mul_le_mul_of_nonneg_left (calc 16384 * L ^ (c + 1) = 2 ^ 14 * L ^ (c + 1) := by norm_num
      _ ≤ L ^ 14 * L ^ (c + 1) := by gcongr
      _ = L ^ (c + 15) := by ring
      _ ≤ L ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)) hl1
  have h9 := mul_le_mul_of_nonneg_left hL1 hl1
  grind

open Real in
/-- A common enlarged modulus satisfies the shift conditions through order thirteen, the required separation bounds and a logarithmic size bound. -/
theorem exists_shift_modulus_through_thirteen {ω : PrimeWeightDistribution} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (hIntegralComparisonOrInputBound : log S ≤ L) (hDualCompSum : 100 * L ≤ S) (hLocalComponentIdentity : (1 : ℝ) ≤ Y) (hLogYUpper : log Y ≤ L)
    (hSupportedPrimesLeTwiceY : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (hMismatchOrLogBound : log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, ShiftData ω S m (fun _ : Unit ↦ Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ log Q ≤ 100 * L := by
  have hY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr $ NeZero.ne q
  have hS1 : 1 ≤ S := by linarith
  have hT := Nat.le_ceil S
  let Q := q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40)
  have hQ0 : (0 : ℝ) < Q := by dsimp only [Q]; push_cast; positivity
  have hlog : log Q ≤ 100 * L := by
    have hc := log_le_log (show 0 < (⌈S⌉₊ : ℝ) by positivity) $ Nat.ceil_le_two_mul (by linarith : (2 : ℝ)⁻¹ ≤ S)
    rw [log_mul two_ne_zero (by positivity)] at hc
    have h8 := log_le_self (by norm_num : (0 : ℝ) ≤ 8)
    dsimp only [Q]
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow, log_pow, log_mul two_ne_zero (by positivity)]
    norm_num
    linarith [log_two_lt_d9]
  have hp (P : Nat.Primes) (hP : P ∈ ω.S) (m : ℕ) (hm : m ≤ 13) :
      (8 : ℝ) * (P : ℝ) ^ m * S ^ 40 ≤ Q := by
    dsimp only [Q]
    push_cast
    refine le_trans ?_ $ le_mul_of_one_le_left (by positivity) hq
    gcongr
    exact ((pow_le_pow_left₀ (by positivity) (hSupportedPrimesLeTwiceY P hP) m).trans (pow_le_pow_right₀ hY hm))
  refine ⟨Q, (Nat.cast_pos.mp hQ0).ne', fun m hm _ ↦ ⟨hlog.trans hDualCompSum, fun P hP ↦ ?_⟩,
    fun P hP ↦ hp P hP 1 (by decide), ?_, hlog⟩
  · refine le_trans ?_ (hp P hP m hm)
    gcongr <;> norm_num
  · dsimp only [Q]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ $ by positivity
    refine ((pow_le_pow_right₀ hS1 (by decide : 20 ≤ 40)).trans (pow_le_pow_left₀ (by positivity) hT _)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by have := one_le_pow₀ (n := 13) hY; linarith)

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- The special fiber single-digit filtration is transported through the core level slice map. -/
def singleDigitFiberSlice (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : DigitSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).levelSliceRel ((w.digits P).specialFiberSingleDigitFiltration γ e)

end ShuktaAnalyticData

/-- The weight is reduced by the nonnegative input divided by the count, with half the original weight as a lower bound. -/
def dampedDigitWeight (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ ↦ max (f μ - Real.toNNReal μ / k) (f μ / 2)

theorem bounded_grid_mono_range {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R S : ℝ} (h : IsBoundedGridFiltration y δ R) (hRS : R ≤ S) :
    IsBoundedGridFiltration y δ S := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha ↦ h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti $ neg_le_neg hRS

open ValuedFiltration in
theorem zero_bounded_grid_filtration {L : Type} [NormalizedCompleteValuedLattice L] {δ : ℝ} (hδ : 0 < δ) : IsBoundedGridFiltration (0 : ValuedFiltration L) δ 0 := by
  refine ⟨fun a ↦ ?_, by simp [zero_filtration_step], fun a ha ↦ by simp [zero_filtration_step, not_le.2 ha]⟩
  simp [zero_filtration_step, mul_nonpos_iff, div_nonpos_iff, Int.ceil_le, hδ.le, not_le.2 hδ]

theorem mean_zero_filtration {L : Type} [NormalizedCompleteValuedLattice L] : (0 : ValuedFiltration L).slopeMoment = 0 := ValuedFiltration.slope_moment_zero

/-- The multiplicative grid ratio at an index is the exponential of that index times the logarithmic spacing. -/
def IsScaledIntegral.gridRatioPower (g : IsScaledIntegral) (L : ℕ) : ℝ := Real.exp (L * g.η)

/-- The endpoint at a grid index is the base scale multiplied by the corresponding exponential ratio. -/
def IsScaledIntegral.gridEndpoint (g : IsScaledIntegral) (L : ℕ) : ℝ := g.β * g.gridRatioPower L

open ShuktaAnalysis.StepBoxUnion

/-- Returns the step-box band upper index m / 4 - 1. -/
def stepBandLimit (m : ℕ) : ℕ := m / 4 - 1

/-- Computes the base step-box gadget height at scale parameter 1/(2k) for band index a. -/
def initialStepBoxHeight (m A k a : ℕ) : ℕ := exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A a) (1 / (2 * k))

/-- Defines the piecewise step-box height profile on the exponential grid. -/
def stepBoxProfile (g : IsScaledIntegral) (L m A k : ℕ) (wd r : ℝ) (tileEnd a i : ℕ) : ℕ :=
  if i < L then initialStepBoxHeight m A k a
  else if i < tileEnd then
    exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

/-- Evaluates the normalized depth ratio at parameter mu scaled by r * wd. -/
def scaledDepthRatio (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (boxScale (stepBandLimit m)) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

/-- Packages parameter inequalities ensuring valid step-box union tiling and scale bounds. -/
structure StepBoxUnionParams (g : IsScaledIntegral) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA tileEnd : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  one_le_tile_count : 1 ≤ A
  mesh_le_tile_count : m ≤ A
  one_le_lower_index : 1 ≤ L
  mesh_mul_step_le_one : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  scale_parameter_pos : 0 < wd
  scale_factor_mem_Icc : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K
  lower_scale_ratio_ge : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.gridEndpoint L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (tileEnd α * g.η)
  lower_level_le : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma band_capacity_le_mesh {m : ℕ} (hm : 12 ≤ m) : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
  exact_mod_cast (by unfold boxScale stepBandLimit; omega)

private lemma band_offset_nonneg (B₁ A a : ℕ) : 0 ≤ depthGridThreshold B₁ A a := by
  unfold depthGridThreshold profileHeightBound
  positivity

open Real in
private lemma scaled_exp_mono (g : IsScaledIntegral) :
    StrictMono (fun i : ℕ ↦ g.β * exp (i * g.η)) := fun _ _ hij ↦
  mul_lt_mul_of_pos_left (exp_lt_exp.2 (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) g.log_step_pos)) g.base_scale_pos

private lemma level_gadget_le_initial_height (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y ≤ initialStepBoxHeight m A k a := by
  refine le_trans (padded_count_antitone_mu _ _ hy) ?_
  have hc : depthGridThreshold (stepBandLimit m) A a ≤ depthGridThreshold (stepBandLimit m) A (a + 1) := by
    unfold depthGridThreshold profileHeightBound
    gcongr
    exact Nat.le_succ a
  simp only [initialStepBoxHeight, exists_level_extension_gadget, boxSuperlevelCount]
  gcongr

/-- Shows that the step-box height profile is antitone in the grid index. -/
theorem StepBoxProfile.step_box_profile_antitone {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}
    (h : StepBoxUnionParams g L m A k wd r iA tileEnd) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (stepBoxProfile g L m A k wd (r α) (tileEnd α) a) := by
  have hr := mul_pos (by linarith [(h.scale_factor_mem_Icc α hα).1]) h.scale_parameter_pos
  have hd {i j : ℕ} (hij : i ≤ j) := div_le_div_of_nonneg_right ((scaled_exp_mono g).monotone hij) hr.le
  intro i j hij
  simp [stepBoxProfile]
  split_ifs <;> first
    | omega
    | exact level_gadget_le_initial_height _ _ _ _ ((h.lower_scale_ratio_ge α hα).trans (hd (not_lt.mp ‹¬ j < L›)))
    | exact padded_count_antitone_mu _ _ (hd hij)

/-- Approximates the level-extension gadget by depth divided by y up to an additive error of 6. -/
private lemma level_gadget_approx_depth_div {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    let B := stepBandLimit m
    let c := depthGridThreshold B A $ a + 1
    let d := depth (boxScale B) c y / y
    let n := (exists_level_extension_gadget B c y : ℝ)
    d ≤ n ∧ n ≤ d + 6 := by
  have hB : 2 ≤ stepBandLimit m := by unfold stepBandLimit; omega
  have hc := band_offset_nonneg (stepBandLimit m) A $ a + 1
  dsimp only
  exact ⟨(div_le_iff₀' hy).2 (depth_le_mul_padded_count hB hc hy), by
    rw [div_add' _ _ _ hy.ne', le_div_iff₀' hy]
    exact mul_padded_count_le_depth_add_six hB hc hy⟩

/-- Constructs the equivariant limit data associated with the step-box profile at indices alpha and a. -/
def stepBoxLimitData {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}
    (h : StepBoxUnionParams g L m A k wd r iA tileEnd) (α a : ℕ) (hα : α < A) : EquivariantLimitData g L where
  rankProfile := stepBoxProfile g L m A k wd (r α) (tileEnd α) a
  anti := StepBoxProfile.step_box_profile_antitone h hα a
  flat := by
    intro i hi
    have := h.one_le_lower_index
    unfold stepBoxProfile
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold stepBoxProfile
    split_ifs <;> first | rfl | omega

variable {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ} (h : StepBoxUnionParams g L m A k wd r iA tileEnd)
include h

private lemma scaled_ratio_pos_and_ge {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hrw := mul_pos (by linarith [(h.scale_factor_mem_Icc α hα).1] : 0 < r α) h.scale_parameter_pos
  exact ⟨hrw, (mul_pos g.base_scale_pos (Real.exp_pos _)).trans_le hμ,
    (h.lower_scale_ratio_ge α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem step_box_limit_data_height_eq {α : ℕ} (hα : α < A) (a : ℕ) : (stepBoxLimitData h α a hα).n = initialStepBoxHeight m A k a := by
  simp [EquivariantLimitData.n, stepBoxLimitData, stepBoxProfile, show 0 < L from h.one_le_lower_index]

theorem step_box_profile_eq_one_on_tile {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < tileEnd α) :
    stepBoxProfile g L m A k wd (r α) (tileEnd α) a i = 1 := by
  have ht := h.tiles α hα
  have hr : 0 < r α := by linarith [(h.scale_factor_mem_Icc α hα).1]
  have hw := h.scale_parameter_pos
  have hm := mul_le_mul (band_capacity_le_mesh h.m_ge) (h.scale_factor_mem_Icc α hα).2 hr.le $ Nat.cast_nonneg m
  unfold stepBoxProfile
  simp only [show ¬ i < L by omega, hi']
  apply padded_count_eq_one_of_mu_ge $ band_offset_nonneg _ _ _
  rw [le_div_iff₀ (mul_pos hr hw)]
  calc
    _ ≤ 2 * (m * wd) / 3 := by nlinarith [mul_le_mul_of_nonneg_right hm hw.le]
    _ ≤ _ := (h.lower_level_le α hα).trans ((scaled_exp_mono g).monotone hi)

theorem initial_step_box_height_le_two_mul (a : ℕ) (ha : a < A) : initialStepBoxHeight m A k a ≤ 2 * m := by
  have := h.m_ge
  unfold initialStepBoxHeight exists_level_extension_gadget boxSuperlevelCount
  refine max_le (by omega) $ (Finset.card_filter_le _ _).trans ?_
  simp only [Finset.card_range, boxScale, stepBandLimit]
  omega

theorem measurable_scaled_depth_ratio (α a : ℕ) : Measurable (scaledDepthRatio m A wd (r α) a) := by
  unfold scaledDepthRatio
  exact ((depth_monotone_mu (by bound) (band_offset_nonneg _ _ _)).measurable.comp (by fun_prop)).div $ by fun_prop

/-- Bounds the scaled depth ratio between zero and min(m, m * wd / mu). -/
theorem scaled_depth_ratio_bounds {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ) :
    0 ≤ scaledDepthRatio m A wd (r α) a μ ∧ scaledDepthRatio m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hr, hμ, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have hy := div_pos hμ hr
  have hcap := band_capacity_le_mesh h.m_ge
  have hp : (0 : ℝ) < boxScale (stepBandLimit m) := by unfold boxScale; positivity
  have H := depth_le_scaled_min_div_eight (c := depthGridThreshold (stepBandLimit m) A (a + 1)) hp hy
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1) hp.le
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1) hp.le
  unfold scaledDepthRatio
  exact ⟨div_nonneg ENNReal.toReal_nonneg hy.le, le_min ((div_le_iff₀ hy).2 (by nlinarith))
    (by rw [div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hμ.le
        have hw := h.scale_parameter_pos
        nlinarith [mul_le_mul_of_nonneg_right hcap hr.le,
          mul_le_mul_of_nonneg_right (h.scale_factor_mem_Icc α hα).2 (show 0 ≤ (m : ℝ) * wd by positivity)])⟩

/-- Shows that the scaled depth ratio increases by at most 10 when mu increases. -/
theorem scaled_depth_ratio_almost_antitone {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : scaledDepthRatio m A wd (r α) a μ' ≤ scaledDepthRatio m A wd (r α) a μ + 10 := by
  obtain ⟨hr, hp, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have h2 := (level_gadget_approx_depth_div h.m_ge A a (div_pos hp hr)).2
  unfold scaledDepthRatio
  exact ((level_gadget_approx_depth_div h.m_ge A a (div_pos (hp.trans_le hμμ') hr)).1).trans $ (Nat.cast_le.2 (padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hμμ' hr.le))).trans (h2.trans (by linarith))

/-- Shows that mu times the scaled depth ratio is monotone increasing above the lower grid endpoint. -/
theorem mul_scaled_depth_ratio_mono {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * scaledDepthRatio m A wd (r α) a μ ≤ μ' * scaledDepthRatio m A wd (r α) a μ' := by
  obtain ⟨hr, hp, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  simp only [scaledDepthRatio, div_div_eq_mul_div, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ (hp.trans_le hμμ').ne']
  gcongr
  exact depth_monotone_mu (by bound) (band_offset_nonneg _ _ _) $ by gcongr

/-- Bounds the scaled depth ratio above by the equivariant limit profile on the active interval. -/
theorem scaled_depth_ratio_le_limit_profile {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    scaledDepthRatio m A wd (r α) a μ ≤ (stepBoxLimitData h α a hα).limitRankIntegrand μ := by
  obtain ⟨hr, hmu0, hy⟩ := scaled_ratio_pos_and_ge h hα hμ
  let f (i : ℕ) := g.β * Real.exp (i * g.η)
  have hf : StrictMono f := scaled_exp_mono g
  have hb : f 0 < μ := (hf (show 0 < L from h.one_le_lower_index)).trans_le hμ
  have hu : μ ∈ Set.Ioc (f 0) (f (tileEnd α)) := ⟨hb, hμ'.trans_eq (h.top_eq α hα)⟩
  rw [← hf.monotone.biUnion_Ico_Ioc_map_succ] at hu
  obtain ⟨i, hi, hu⟩ := Set.mem_iUnion₂.1 hu
  have hm : μ ∈ g.encodedInput i := by simpa [IsScaledIntegral.encodedInput, f, Nat.succ_eq_add_one] using hu
  rw [EquivariantLimitData.limitRankIntegrand, ite_eq_right (by simpa [f] using hb.not_ge),
    grid_indicator_sum_eq_of_mem g _ (hi.2.trans_le (h.tiles α hα).2.2) hm]
  simp only [stepBoxLimitData, stepBoxProfile, ite_eq_left hi.2]
  refine (level_gadget_approx_depth_div h.m_ge A a (div_pos hmu0 hr)).1.trans ?_
  split_ifs
  · exact_mod_cast level_gadget_le_initial_height m A k a hy
  · exact_mod_cast padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hm.1.le hr.le)

end
end ShuktaAnalysis
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open MeasureTheory Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations Cone ShiftDigitProfiles ShiftProfilePairing DigitPairingBounds DigitProfilePairing DigitProfileIntegration ShiftedProfileRecurrence

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

/-- A sufficiently large node set admits comparison data with error bounded by the squared scale times its inverse cardinality and the tolerance. -/
theorem exists_node_comparison_data (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  let Profile := ℕ → ℝ → ℝ≥0
  let A := pS t lam e om n
  let C := lowerShiftDigitProfile t lam e om n
  let gap := A - C
  let X := backwardShiftDigitAverage t lam e om
  let Y := forwardShiftDigitAverage e om
  let U := upperEnvelopeDigitProfile t lam e om n
  let L := lowerEnvelopeDigitProfile t lam e om n
  let R := lowerRawDigitProfile t lam e om n
  let T := truncatedUpperRawProfile t lam e om n
  let q := t.toNNReal
  let ρ := asymptoticSlope t
  let I := openDigitInterval p
  let Bounded (a : Profile) z := ∀ m μ, μ ∈ I → (a m μ : ℝ) ≤ z
  let d a b := digitWeightPairing p (restrictToDigitInterval p a) $ restrictToDigitInterval p b
  let P := limitTowerPairing p n
  let c := (N'.card : ℝ)⁻¹
  let E := 10 * M ^ 2 * (c + δ)
  have ht0 := h.interval_scale_pos
  have hq : ↑q = t := Real.coe_toNNReal _ ht0.le
  have hn0 : n - 1 < n := by
    have := PointwiseShiftProfile.cutoff_le_total_depth $ pointwise_shift_conditions_of_profile h one_pos
    omega
  have pos := @projective_grid_center_pos p hw
  have point {μ} (hm : μ ∈ I) := pointwise_shift_conditions_of_profile h $ pos hm
  have coe {μ} (hm : μ ∈ I) m := coe_shift_digit_profiles_eq_pointwise h (pos hm) m
  have inter m {μ} (hm : μ ∈ I) := digit_profile_pairs_interlace h m $ pos hm
  obtain ⟨hA, hC, hU, hL⟩ := shift_envelopes_bounded_decreasing h
  obtain ⟨-, -, hR, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨hX, hY⟩ := shift_averages_bounded_decreasing h
  obtain ⟨hBt, hOt, hB, hT⟩ := scaled_and_augmented_profiles_bounded h
  have hO := DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate $ cutoff_le_total_depth h
  have hSlope μ : ρ μ ≤ q := Real.toNNReal_le_toNNReal $ min_le_right _ _
  have hSlopeEq {μ} (hm : μ ∈ I) : ↑(ρ μ) = min μ t :=
    Real.coe_toNNReal _ (le_min (pos hm).le ht0.le)
  have hSlopeLe μ (hm : μ ∈ I) : (ρ μ : ℝ) ≤ μ := (hSlopeEq hm).trans_le $ min_le_left ..
  have hSlopeMeas := (IsBoundedMeasurableWeight.asymptoticSlope t).1
  have hgap : Bounded gap 1 := by
    intro m μ hm
    obtain ⟨ha, hc, -⟩ := coe hm m
    erw [NNReal.coe_sub (inter m hm).1.1, ha, hc, ShiftedProfileRecurrence.p, add_sub_cancel_left]
    exact (matrix_defect_le_complement (point hm) m).trans $ sub_le_self _ (point hm).capped_ratio_nonneg
  have havg : Bounded (X - Y) 1 := by
    intro m μ hm
    obtain ⟨hx, hy⟩ := coe_shift_averages_eq_pointwise t lam e om m μ
    erw [NNReal.coe_sub (inter m hm).2.2.2.1, hx, hy]
    linarith [shift_average_gap_le_increment (point hm) m]
  have hc : 0 ≤ c := by positivity
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have bnd {f g z} (hz : 0 ≤ z) (hf : Bounded f z) (hg : Bounded g 1) : P f g ≤ z * M := by
    refine (Finset.sum_le_sum fun m _ ↦ digit_pairing_le_bound_mul_log (p := p) hz (hf m) (hg m)).trans ?_
    simp
    nlinarith
  have err {f g} (hf : f ≤ (fun _ : ℕ ↦ ρ)) (hg : Bounded g 1) :
      4 * n * c * P f g + δ ≤ t * E := by
    have hb := bnd ht0.le (fun m μ _ ↦ hq ▸ NNReal.coe_le_coe.2 ((hf m μ).trans (hSlope μ))) hg
    have hm' : 4 * n * c * P f g ≤ 4 * M * c * (t * M) := by grw [hb, hn]
    dsimp [E]
    nlinarith [hm', mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ht hM2) hδ.le]
  have hDist {f} (hf : Bounded f 1) : c * √(2 * P f f) + δ ≤ E := by
    have hg := bnd zero_le_one hf hf
    have h1 : √(2 * P f f) ≤ 10 * M ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    nlinarith
  have cutoff {a} (ha : IsBoundedDecreasingDigitProfile n a)
      {m μ b} (hb : b < a m μ) : m < n := by
    exact not_le.1 fun hm ↦ by simpa [ha.2.2.2 m hm] using hb
  let G m μ := min (q * (U m μ - L m μ)) $ ρ μ
  have env {m μ} (hm : μ ∈ I) (hlt : C m μ < A m μ) :
      q * L m μ + G m μ = q * U m μ := by
    obtain ⟨ha, hc, hx, -⟩ := coe hm m
    have hi := cutoff hA hlt
    obtain ⟨hu, hl, -⟩ := hx hi
    have hlt' := NNReal.coe_lt_coe.2 hlt
    rw [ha, hc, ShiftedProfileRecurrence.p] at hlt'
    have hLU : L m μ ≤ U m μ := by grind
    have hg : q * (U m μ - L m μ) ≤ ρ μ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hLU, hq, hu, hl, hSlopeEq hm,
        ← short_scale_mul_ratio_eq_min h (pos hm)]
      exact mul_le_mul_of_nonneg_left (local_factor_eq_ratio_of_defect_pos (point hm) m hi (by linarith)).2 ht0.le
    simp only [G, min_eq_left hg, ← mul_add, add_tsub_cancel_of_le hLU]
  let u j := bif j then T else U
  let l j := bif j then R else L
  let a j := q • u j
  let b j := q • l j
  let g j m := bif j then ρ else G m
  obtain ⟨η, hEta, hfix, hdist, hlift, hnon, hneg, hdef, htest⟩ :=
    exists_fourier_kernel_approximation exteriorLabel hw hN' hA hC (fun m μ hm ↦ (inter m hm).1)
      hE hδ a b g (fun j ↦ bounded_decreasing_profile_smul (by cases j <;> assumption) q)
      (fun j ↦ bounded_decreasing_profile_smul (by cases j <;> assumption) q)
      (fun
        | false, m => ⟨(measurable_const.mul ((hU.1 m).sub (hL.1 m))).min hSlopeMeas,
            fun μ hm ↦ by simp [g, G, hSlopeLe μ hm]⟩
        | true, _ => ⟨hSlopeMeas, hSlopeLe⟩)
      (fun j m μ hm hlt ↦ by
        cases j
        · exact (env hm hlt).le
        · have hi := cutoff hA hlt
          obtain ⟨-, -, hx, ha⟩ := coe hm m
          change q * R m μ + ρ μ ≤ q * T m μ
          simp [T, truncatedUpperRawProfile, hi]
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hq,
            (hx hi).2.2.2.2, ha hi.le, hSlopeEq hm, ← short_scale_mul_ratio_eq_min h (pos hm)]
          simp only [a', c', ShiftedProfileRecurrence.p]
          linear_combination t * matrix_defect_le_complement (point hm) m)
      (fun
        | false => Or.inr fun m _ hm ↦
            (inter m hm).2.1.imp (mul_le_mul_right · q) (mul_le_mul_right · q)
        | true => Or.inl ⟨q, fun _ μ hm ↦ ⟨hSlope μ, by
            change q ≤ q * T (n - 1) μ
            apply le_mul_of_one_le_right bot_le
            simp [T, truncatedUpperRawProfile, hn0]
            rw [← NNReal.coe_le_coe, (coe hm _).2.2.2 hn0.le, NNReal.coe_one, a']
            linarith [(point hm).weight_profile_nonneg (n - 1),
              (shift_bounds_interlace (point hm) (n - 1)).1]⟩⟩)
  obtain ⟨ζ, hZeta, hfix', hdist', hlift', hnon', hneg', hdef', htest'⟩ :=
    exists_fourier_kernel_approximation exteriorLabel hw hN' hX hY (fun m μ hm ↦ (inter m hm).2.2.2)
      hE hδ (fun _ : Unit ↦ scaledAugmentedProfile t om n) (fun _ ↦ scaledDigitProfile t om) (fun _ _ ↦ ρ)
      (fun _ ↦ hBt) (fun _ ↦ hOt) (fun _ _ ↦ ⟨hSlopeMeas, hSlopeLe⟩)
      (fun _ m μ _ hlt ↦ by
        simp only [scaledAugmentedProfile, ite_eq_left (cutoff hX hlt), mul_add, mul_one]
        bound)
      (fun _ ↦ Or.inl ⟨q, fun _ μ _ ↦ ⟨hSlope μ, by
        simp only [scaledAugmentedProfile, ite_eq_left hn0]
        nlinarith⟩⟩)
  have smulBox {a b} (ha : IsBoundedDecreasingDigitProfile n a)
      (hb : IsBoundedDecreasingDigitProfile n b) {s l r}
      (hf : IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s l r) :
      assemblePrimePowerDigitFiltration exteriorLabel n (q • a) l ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (q • b) r = q • (assemblePrimePowerDigitFiltration exteriorLabel n a l ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n b r) := by
    have hu := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hf hE
    rw [assemble_prime_power_smul exteriorLabel ha q hu.joint_uniform_fst,
      assemble_prime_power_smul exteriorLabel hb q hu.snd, smul_box_distrib]
  let J (a b : Profile) := ∑ i ∈ Finset.range n, ∫ μ in I, ((a i μ : ℝ) - b i μ) * μ ∂logDigitMeasure p
  have moment {a b : Profile} (hab : ∀ i μ, μ ∈ I → b i μ ≤ a i μ) :
      J a b = P (a - b) (fun _ ↦ positivePartWeight) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [digitWeightPairing, restrictToDigitInterval, NNReal.coe_indicator,
        ← Set.indicator_mul, integral_indicator measurable_set_digit_interval]
      refine setIntegral_congr_fun measurable_set_digit_interval fun μ hμ ↦ ?_
      simp only [positivePartWeight, Real.coe_toNNReal _ (pos hμ).le]
      exact congrArg (· * μ) (NNReal.coe_sub (hab i μ hμ)).symm
  have mom := moment $ fun m μ hm ↦ (inter m hm).1.1
  have sliceScale a b : d (q • a) b = t * d a b := by
    simp only [d, FractionalStepPairings.restrict_digit_interval_smul, digitWeightPairing,
      Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hq, mul_assoc, integral_const_mul]
  have pairScale j : P (a j + b j) C = t * P (u j + l j) C := by
    simp only [P, limitTowerPairing, Finset.mul_sum, a, b, ← smul_add, Pi.smul_apply]
    exact Finset.sum_congr rfl fun m _ ↦ sliceScale ..
  have gapPair j :
      P (b j + g j) gap = t * P (bif j then R else U) gap + (bif j then P (g j) gap else 0) := by
    cases j
    all_goals
      simp only [cond, add_zero, P, limitTowerPairing, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      funext m
      rw [← sliceScale]
    · exact RestrictedDigitIntegrals.restricted_digit_pairing_congr_mul fun μ hm ↦
        mul_eq_mul_right_iff.2 <| or_iff_not_imp_right.2 fun hz ↦
          env hm (tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 hz))
    · change d (q • R m + ρ) _ = _
      simpa only [d, restrict_digit_interval_add] using! digit_weight_pairing_add_left
        (digit_weight_restrict_profile_sub hA hC m) (digit_weight_restrict_profile (bounded_decreasing_profile_smul hR q) m)
        (digit_weight_restrict_of_bounded hSlopeMeas q hSlope)
  let score j := P (a j + b j) C + P (b j + g j) gap - 4 * n * c * P (g j) gap
  have nodes {N : Finset (OnePoint (ZMod p))} {e : _ ↪ _} {z z' : _ → W.M.F} {ξ : FrobeniusFamilyFiltration p W.M} (hz : ∀ v ∈ N, z (e v) = z' (e v)) :
      CompletedFamilyFiltration.divisorDegree (N.map e) z ξ = CompletedFamilyFiltration.divisorDegree (N.map e) z' ξ := by
    simp only [CompletedFamilyFiltration.divisorDegree, Finset.sum_map]
    exact congrArg (· - _) $ Finset.sum_congr rfl fun v hv ↦ by rw [hz v hv]
  have hlong := congrArg (· * E) h.long_scale_eq_count_mul_short
  refine ⟨⟨⟨η, hEta, hfix, fun s ↦ (hdist s).trans (hDist hgap), hlift, hnon, hneg, hdef⟩,
    ⟨ζ, hZeta, hfix', fun s ↦ (hdist' s).trans (hDist havg), hlift', hnon', hneg', hdef'⟩, ?_, ?_, ?_⟩⟩
  · intro s hs l r hf
    have key := htest {s} (by simpa) (fun _ ↦ true) (fun _ ↦ l) (fun _ ↦ r) $ by simpa
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ $ key.trans_eq ?_
    · change t * (P (T + R) C + P R gap) - t * E ≤ score true - J A C - δ
      dsimp only [score]
      rw [pairScale, gapPair, mom]
      linarith! only [err le_rfl hgap, pairing_capped_weight_gap_eq_linear (p := p) hw h]
    · congr 1
      funext
      bound
  all_goals intro N hN hcard l r hf
  · refine le_trans ?_ ((htest N hN (fun _ ↦ false) l r hf).trans_eq ?_)
    · simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      change _ ≤ k * score false - J A C - k * δ
      dsimp only [score]
      rw [pairScale, gapPair, mom]
      simp 
      linarith! only [hlong, envelope_pairing_eq_shift_pairing (p := p) hw h,
        mul_le_mul_of_nonneg_left (err (f := G) (fun _ _ ↦ min_le_right ..) hgap) (Nat.cast_nonneg k)]
    · refine nodes fun v hv ↦ ?_
      simpa only [ProjectiveDigit.invFun_prime_field_point_apply] using! smulBox hU hL (hf v hv)
  · refine le_trans ?_ ((htest' N hN (fun _ ↦ ()) l r hf).trans_eq ?_)
    · simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      change _ ≤ _ - J X Y - _
      rw [moment (a := X) (b := Y) (fun m μ hm ↦ (inter m hm).2.2.2.1)]
      linarith! only [hlong, eventually_le_rank_bound (p := p) hw h,
        mul_le_mul_of_nonneg_left (err le_rfl havg) (Nat.cast_nonneg k)]
    · have hBq : scaledAugmentedProfile t om n = q • augmentedDigitProfile om n := by
        funext i μ
        simp [scaledAugmentedProfile, augmentedDigitProfile, q, mul_ite]
      refine nodes fun v hv ↦ ?_
      simp only [ProjectiveDigit.invFun_prime_field_point_apply, hBq]
      bound



/-- Takes the box sum of the two coordinate filtrations assembled from a common profile. -/
def equalProfilePairFiltration (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  assemblePrimePowerDigitFiltration exteriorLabel n om firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput


/-- Evaluates the scaled error-adjusted node filtration against a Fourier kernel and subtracts the scaled comparison pairing. -/
def nodeFourierScore (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : FrobeniusFamilyFiltration p W.M)
    (s : OnePoint (PrimeFieldClosure p)) (w : FrobeniusFamilyFiltration p W.M) : ℝ :=
  CompletedFamilyFiltration.asymptoticJetPairing s (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput
    (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s)) w - t * conePairing β w

section
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem projective_conv_zero_eq_integer_conv {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    projectiveConv p (Finset.univ.image nd) (fun v ↦ if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = integerNodeProjectiveConv p c z 0 := by
  obtain rfl := funext hnd
  unfold integerNodeProjectiveConv
  simp

end

namespace NodeHeightBounds

theorem moved_support_compl_has_finite_support (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : DigitRenamingGroup) :
    (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (tripleTensorSupport Y N')).scaleFiltration θ).move g.1).HasFiniteFiltrationSupport :=
  isAdmissibleClass_finiteSupport.move (isAdmissibleClass_finiteSupport.scale (digit_complement_input_admissible _) (by simp_all)) g.2
end NodeHeightBounds
end ShuktaAnalysis
end
end
end
