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

set_option maxHeartbeats 800000 in
/-- Derives the field-specific width, size, and error estimates for the short-window triple construction. -/
theorem field_triple_window_numeric_bounds {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S)
    (hc1 : 100 ≤ w.fieldConstant) (hDerivedBoundOrVanishing : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (hWindowBaseLtPrime : Y < P)
    (hPrimeLeShortWindowEnd : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) + 1 ≤ S) ∧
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
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.gridTranslationError Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.fieldSamplingBoxWidth Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.fieldSamplingBoxWidth Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have hFloor : w.fieldSamplingBoxWidth Y S = ⌊w.idealNormRoot Y * S⁻¹ ^ 200⌋₊ := rfl
  have hMismatch : w.fieldTripleMismatchBudget S P n Y N' = 4 * TripleWindowEstimates.originEvaluationDefectSum P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.fieldTripleEntropyRadius S P n Y N' = 2 * Real.sqrt (3 * w.fieldTripleMismatchBudget S P n Y N' ^ ((3 : ℝ) / 4) +
      w.fieldTripleMismatchBudget S P n Y N' * (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N') + 2)) := rfl
  have hGrid : w.gridTranslationError Y S = (Fintype.card w.D : ℝ) * w.fieldConstant * S⁻¹ ^ 300 * w.idealNormRoot Y / w.fieldSamplingBoxWidth Y S := rfl
  have hFiber : w.tripleFiberCard Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have hRoot : w.idealNormRoot Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by
    rw [idealNormRoot, one_div]
  generalize w.fieldTripleEntropyRadius S P n Y N' = η at *
  generalize w.gridTranslationError Y S = ζ at *
  generalize w.fieldTripleMismatchBudget S P n Y N' = τ at *
  generalize w.fieldSamplingBoxWidth Y S = H at *
  generalize w.tripleFiberCard Y N' = M at *
  generalize w.idealNormRoot Y = r at *
  generalize w.fieldConstant = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hDerivedBoundOrVanishing
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' := hSd.trans hk
  have hS300 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hkt1 := one_le_mul_of_one_le_of_one_le hk1 ht1
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ hkt1 (by omega)).trans hY
  have hInv : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hSd
  have hShort : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    hPrimeLeShortWindowEnd.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hY1 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hkt1) hY'
  have hq1 : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have hLog0 : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg hq1
  have hLogq : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left hLog0 hd1) hlq
  obtain ⟨⟨hnS, hnLog, htOne, hkMin, hktP, hYP, -⟩, -, ⟨hY2, hN2, -, hY5⟩, ⟨hPn, hPn1, hDefect0, hDefect8, hDefect20, -, -⟩,
    ⟨hProj, -, hPowSq, hPow⟩, -, -⟩ := TripleWindowEstimates.triple_window_numeric_bounds hS ht' hk' hY' hWindowBaseLtPrime hShort hq hLogq
  generalize hu : S⁻¹ = u at hInv hShort hDefect20 hProj hPowSq hPow hFloor hMismatch hGrid ⊢
  have hSu : S * u = 1 := hu ▸ mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := hu ▸ inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key (a b : ℕ) : S ^ a * u ^ (b + a) = u ^ b := by
    rw [pow_add, mul_left_comm, ← mul_pow, hSu, one_pow, mul_one]
  have small (a e b : ℕ) (h : a + e ≤ b) : u ^ b ≤ u ^ a * (1 / 100) ^ e := by
    refine (pow_le_pow_of_le_one hu0.le (by linarith) h).trans ?_
    rw [pow_add]
    gcongr
  have hc0 : 0 ≤ c := by linarith
  have hcS : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  obtain ⟨⟨hW1, hkW, hWP, hWr, hHouse, hYsq⟩, hH, hkH, hrH, hr0, hSY⟩ :=
    FieldWindowNumericBounds.exists_scale_budget hS hu hc hc1 hDerivedBoundOrVanishing ht hk hY
      hWindowBaseLtPrime hRoot hFloor
  have hH0 : (0 : ℝ) < H := by linarith
  have hk4 : (k : ℝ) ^ 4 ≤ 2 * H * u ^ 800 := by
    have h := mul_le_mul_of_nonneg_right hkH (pow_nonneg hu0.le 800)
    rw [mul_assoc, show S ^ 800 * u ^ 800 = 1 by simpa using key 800 0, mul_one] at h
    exact h
  have hY0 : (0 : ℝ) < Y := by linarith
  have hN0 : (0 : ℝ) < N' := by exact_mod_cast (by omega : 0 < N')
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have h := pow_le_one₀ hu0.le (show u ≤ 1 by linarith) (n := 300)
    simpa [mul_comm (Y : ℝ) 2] using hShort.trans
      (mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith) hY0.le)
  have hpN : (2 * (Y : ℝ)) ^ (n + 1) ≤ N' := by
    apply le_of_mul_le_mul_right _ hY0
    calc
      _ ≤ (2 * (Y : ℝ)) ^ (n + 1) * (2 * Y) := by gcongr; linarith
      _ = (2 * (Y : ℝ)) ^ (n + 2) := (pow_succ _ _).symm
      _ ≤ (2 * (Y : ℝ)) ^ (n + 6) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by simpa [mul_comm] using hq
  have hYu : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have h := mul_le_mul_of_nonneg_right hSY (pow_nonneg hu0.le 1000)
    simpa [show S ^ 1000 * u ^ 1000 = 1 by simpa using key 1000 0] using h
  have hDefect : TripleWindowEstimates.originEvaluationDefectSum P n N' ≤ u ^ 1000 := by
    rw [TripleWindowEstimates.originEvaluationDefectSum, div_le_iff₀ hN0]
    have h : 2 * (P : ℝ) ^ n * Y ≤ N' := calc
      _ = (P : ℝ) ^ n * (2 * Y) := by ring
      _ ≤ (2 * (Y : ℝ)) ^ (n + 1) := by rw [pow_succ]; gcongr
      _ ≤ _ := hpN
    nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hu0.le 1000),
      mul_le_mul_of_nonneg_left hYu (by positivity : 0 ≤ 2 * (P : ℝ) ^ n)]
  have hRatio : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    apply le_trans _ hDefect
    rw [TripleWindowEstimates.originEvaluationDefectSum, div_le_div_iff₀ (by positivity) hN0, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hP2 (by positivity : 0 ≤ (P : ℝ) ^ n * N')]
  have hLog : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      positivity
    · have hYM : Y * M ≤ (Y * N') ^ d := hFiber ▸ Nat.mul_div_le _ _
      exact ((Real.log_le_log hpos (by exact_mod_cast hYM :
        (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d)).trans_eq (Real.log_pow _ _)).trans hlq
  obtain ⟨hτ0, hτ, hη⟩ :=
    FieldWindowNumericBounds.mismatch_and_entropy_radius_bounds hS hu hc hc1 hd hDefect0
      hDefect (by positivity) hRatio hLog hMismatch eη
  have invBound {x : ℝ} (hx : S ^ 300 ≤ x) : x⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]
    exact inv_anti₀ (pow_pos hS0 _) hx
  have hki := invBound hk'
  have hti := invBound ht'
  have hBlock : TripleWindowEstimates.reciprocalBlockError S k ≤ 20 * u ^ 298 := by
    unfold TripleWindowEstimates.reciprocalBlockError
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    linarith only [e, mul_le_mul_of_nonneg_left hki (sq_nonneg S)]
  have hζ0 : 0 ≤ ζ := by rw [hGrid]; positivity
  have hζ : ζ ≤ u ^ 30 := by
    rw [hGrid, div_le_iff₀ hH0]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; gcongr; exact hd.trans hcS
    have hdu : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 :=
      (mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le _)).trans_eq (key 2 98)
    have hsmall : 2 * u ^ 98 ≤ u ^ 30 := by linarith only [small 30 1 98 (by norm_num), pow_pos hu0 30]
    nlinarith only [mul_le_mul hdu hrH (by positivity) (by positivity),
      mul_le_mul_of_nonneg_right hsmall hH0.le]
  have hk3 : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ hH0]
    linarith only [hk4, pow_le_pow_right₀ hk1 (by norm_num : 3 ≤ 4)]
  have hError : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      linarith only [hζ, hki, hti, hk3, small 30 1 300 (by norm_num), small 30 1 800 (by norm_num), pow_pos hu0 30]
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    linarith only [e, small 16 10 26 (by norm_num), pow_pos hu0 16,
      mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 10 ^ 6 * S ^ 4)]
  have hBoundary : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have h : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ hH0]
      linarith only [hk4, pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 4),
        le_self_pow₀ hk1 (by norm_num : 2 ≠ 0)]
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    linarith only [e, small 8 2 798 (by norm_num), pow_pos hu0 8,
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 20 * S ^ 2)]
  refine ⟨⟨hnS, hnLog, htOne, hkMin, hktP, hYP, ?_⟩, ⟨hW1, hkW, hWP, hWr, hHouse, hYsq, hInv⟩, ⟨hY2, hN2, hY5⟩,
    ⟨hPn, hPn1, hDefect0, hDefect8, hDefect20, hτ0, hτ, ?_⟩, ⟨hProj, ?_, hPowSq, hPow⟩, ⟨hζ0, hζ⟩, hError, hBoundary⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith only [hS, hLog, sq_nonneg (S - 2)]⟩
    linarith
  · linarith only [hη, small 70 3 73 (by norm_num), pow_pos hu0 70]
  · linarith only [hη, hBlock, small 60 1 73 (by norm_num),
      small 60 1 298 (by norm_num), pow_pos hu0 60]


end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.TranslatedBoxSums

theorem abs_sum_sub_int_shift_le n {C} s (f : ℤ → ℝ) (hf : ∀ x, |f x| ≤ C) :
    |∑ k ∈ Finset.range n, f k - ∑ k ∈ Finset.range n, f (k + s)| ≤ 2 * C * |(s : ℝ)| := by
  have natShift (m : ℕ) (g : ℤ → ℝ) (hg : ∀ x, |g x| ≤ C) :
      |∑ k ∈ Finset.range n, g k - ∑ k ∈ Finset.range n, g (k + m)| ≤ 2 * C * m := by
    have hm := Finset.sum_range_add (fun k : ℕ ↦ g k) n m
    have hn := Finset.sum_range_add (fun k : ℕ ↦ g k) m n
    rw [Nat.add_comm m n] at hn
    push_cast at hm hn
    simp only [add_comm (n : ℤ), add_comm (m : ℤ)] at hm hn
    rw [show (∑ k ∈ Finset.range n, g k) - (∑ k ∈ Finset.range n, g (k + m)) =
      (∑ k ∈ Finset.range m, g k) - (∑ k ∈ Finset.range m, g (k + n)) by linarith]
    calc
      _ ≤ ∑ k ∈ Finset.range m, |g k - g (k + n)| := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, 2 * C :=
        Finset.sum_le_sum fun k _ ↦ (abs_sub _ _).trans (by linarith [hg k, hg (k + n)])
      _ = _ := by simp [mul_comm]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · simpa using natShift m f hf
  · rw [abs_sub_comm]
    simpa [sub_eq_add_neg] using natShift m (fun x ↦ f (x - m)) (fun x ↦ hf _)

/-- Translation changes a bounded box average by at most twice the bound times the relative shift length. -/
theorem abs_box_sum_sub_translate_le {D : Type} [Fintype D] [DecidableEq D] {H : ℕ} (hH : 0 < H)
    (g : (D → ℤ) → ℝ) {C} (hg : ∀ x, |g x| ≤ C) (t : D → ℤ) :
    |(𝔼 j : D → Fin H, g (fun c ↦ (j c : ℤ))) - (𝔼 j : D → Fin H, g ((fun c ↦ (j c : ℤ)) + t))| ≤
      2 * C * (∑ c, |(t c : ℝ)|) / H := by
  have : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  have single (g : (D → ℤ) → ℝ) (hg : ∀ x, |g x| ≤ C) a s :
      |(𝔼 j : D → Fin H, g (fun c ↦ (j c : ℤ))) -
        (𝔼 j : D → Fin H, g ((fun c ↦ (j c : ℤ)) + Pi.single a s))| ≤ 2 * C * |(s : ℝ)| / H := by
    let E := Equiv.funSplitAt a (Fin H)
    let X (r : {c // c ≠ a} → Fin H) (m : ℤ) (c : D) :=
      if h : c = a then m else (r ⟨c, h⟩ : ℤ)
    have hsplit (k : Fin H) r : (fun c ↦ (E.symm (k, r) c : ℤ)) = X r (k : ℤ) := by
      dsimp [E]
      aesop
    have hX r (m : ℤ) : X r m + Pi.single a s = X r (m + s) := by
      funext c
      by_cases h : c = a <;> simp_all [X]
    have split (F : (D → ℤ) → ℝ) : (𝔼 j : D → Fin H, F (fun c ↦ (j c : ℤ))) =
        𝔼 r : {c // c ≠ a} → Fin H, 𝔼 k : Fin H, F (X r (k : ℤ)) := by
      calc
        _ = (𝔼 z, F (fun c ↦ (E.symm z c : ℤ))) := Fintype.expect_equiv E _ _ (by simp)
        _ = _ := by
          rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
          simp_rw [hsplit]
    rw [split (fun x ↦ g (x + (Pi.single a s : D → ℤ))), split g, ← Finset.expect_sub_distrib]
    simp only [hX]
    refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun r _ ↦ ?_).trans_eq
      (Fintype.expect_const (2 * C * |(s : ℝ)| / H)))
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sub_div, abs_div, Nat.abs_cast]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ g (X r (m : ℤ))),
      Fin.sum_univ_eq_sum_range (fun m ↦ g (X r ((m : ℤ) + s)))]
    exact div_le_div_of_nonneg_right (abs_sum_sub_int_shift_le H s (fun m ↦ g (X r m)) fun _ ↦ hg _) (Nat.cast_nonneg _)
  have key (S : Finset D) : |(𝔼 j : D → Fin H, g (fun c ↦ (j c : ℤ))) -
      (𝔼 j : D → Fin H, g ((fun c ↦ (j c : ℤ)) + ∑ c ∈ S, Pi.single c (t c)))| ≤
        2 * C * (∑ c ∈ S, |(t c : ℝ)|) / H := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h := single (fun x ↦ g (x + ∑ c ∈ S, Pi.single c (t c))) (fun _ ↦ hg _) a (t a)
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

/-- Given enough unused residues, a finite set of the prescribed size exists disjoint from the tagged grid residues. -/
theorem exists_finset_disjoint_grid_residues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.taggedGridResidues β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.taggedGridResidues β P n H') := by
  have hc : k ≤ (Finset.univ \ T.taggedGridResidues β P n H').card := by
    rw [Finset.card_univ_sdiff, ZMod.card]
    omega
  obtain ⟨N', hUnusedResiduesSubset, hUnusedResiduesCard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', hUnusedResiduesCard, Finset.sdiff_disjoint.mono_left hUnusedResiduesSubset⟩

open Classical in
/-- Chooses a residue set of the required size disjoint from the tagged grid when sufficient room is available. -/
def unusedGridResidues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) n H' k :=
  if h : (T.taggedGridResidues β P n H').card + k ≤ (P : ℕ) then (T.exists_finset_disjoint_grid_residues β P n H' k h).choose else ∅

/-- If the prime exceeds the tagged grid size bound by the required amount, the chosen set has the desired cardinality and avoids all grid residues. -/
theorem unused_grid_residues_card_and_avoid (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) n H' k
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.unusedGridResidues β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P) ∉ T.unusedGridResidues β P n H' k := by
  have hcard : (T.taggedGridResidues β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
    exact Finset.card_image_le.trans (by simp)
  have h' := (Nat.add_le_add_right hcard k).trans h
  rw [unusedGridResidues, dite_eq_left h']
  obtain ⟨hc, hd⟩ := (T.exists_finset_disjoint_grid_residues β P n H' k h').choose_spec
  exact ⟨hc, fun θ hθ ↦ Finset.disjoint_left.1 hd hθ (Finset.mem_image_of_mem _ (Finset.mem_univ θ))⟩

/-- Comparing tagged grid samples with their locally shifted versions costs at most the uniform function bound times the grid translation error. -/
theorem expect_tagged_grid_le_shifted_expect (β : L ≃ₐ[ℚ] L) {S} {P : Nat.Primes} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.fieldConstant ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (hParameterLowerBound : 1 ≤ w.fieldSamplingBoxWidth Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S)), f (w.taggedBasisBoxPoint β θ) ≤
      𝔼 j : w.D → Fin (w.fieldSamplingBoxWidth Y S), (f (w.unshiftedBasisBoxPoint β j) + f (T.shiftedBasisBoxPoint β P j)) / 2 + C * w.gridTranslationError Y S := by
  let H := w.fieldSamplingBoxWidth Y S
  have hH : 0 < H := hParameterLowerBound
  let b := w.binaryFormBasisPolynomial β
  let t := b.repr (T.u P)
  let g (x : w.D → ℤ) := f (true, ∑ c, (x c + 1) • b c)
  have e1 (j : w.D → Fin H) : f (true, w.basisSamplingBoxPoint β j) = g (fun c ↦ (j c : ℤ)) := by
    simp [g, b, basisSamplingBoxPoint]
  have e2 (j : w.D → Fin H) : f (T.shiftedBasisBoxPoint β P j) = g (fun c ↦ (j c : ℤ) + t c) := by
    simp only [shiftedBasisBoxPoint, basisSamplingBoxPoint, g]
    conv_lhs => rw [← b.sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    grind
  have ht : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.fieldConstant * (S⁻¹ ^ 300 * w.idealNormRoot Y)) := by
    have hr : 0 ≤ w.idealNormRoot Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hc0 : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
    have hb := mul_le_mul_of_nonneg_left
      ((T.local_perturbation_house_le P hP).trans (mul_le_mul_of_nonneg_right hζ hr)) hc0
    simpa using Finset.sum_le_sum (s := Finset.univ) fun c _ ↦
      ((w.uniform_field_degree_estimates.house β (T.u P)).1 c).trans hb
  have h := (le_abs_self _).trans (TranslatedBoxSums.abs_box_sum_sub_translate_le hH g (fun _ ↦ hf _) t)
  have hC := (abs_nonneg _).trans (hf (true, 0))
  change (𝔼 θ : Bool × (w.D → Fin H), _) ≤ (𝔼 j : w.D → Fin H, _) + _
  apply sub_le_iff_le_add'.1
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm, ← Finset.expect_sub_distrib]
  simp only [Fintype.expect_eq_sum_div_card (ι := Bool), Fintype.sum_bool, Fintype.card_bool,
    Nat.cast_ofNat, taggedBasisBoxPoint, unshiftedBasisBoxPoint]
  simp_rw [e1, e2, ← sub_div, add_comm (f (false, _)), add_sub_add_right_eq_sub, ← Finset.expect_div,
    Finset.expect_sub_distrib]
  refine (div_le_div_of_nonneg_right h (by norm_num)).trans ?_
  have ht' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC) (Nat.cast_nonneg H)
  unfold gridTranslationError
  convert ht' using 1 <;> ring

open Classical in
/-- A residue fiber of the normalized tagged sampling grid occupies at most the reciprocal of the sampling-box width. -/
theorem normalized_grid_residue_fiber_le (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (hParameterLowerBound : 1 ≤ H') (hc : 1 ≤ w.fieldConstant) (hSamplingBoxNormLtPrime : (2 * w.fieldConstant ^ 3 * H') ^ Fintype.card w.D < P) c :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') ↦ ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  let b := w.binaryFormBasisPolynomial β
  let p : (w.D → Fin H') → 𝓞 L := w.basisSamplingBoxPoint β
  let f (θ : Bool × (w.D → Fin H')) : ZMod P :=
    ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P)
  let chart := T.chartTransformedFamily ∘ w.taggedBasisBoxPoint β (H' := H')
  have hd := Fintype.card_pos_iff.2 b.index_nonempty
  have hH : (1 : ℝ) ≤ H' := by exact_mod_cast hParameterLowerBound
  have hc3 : 1 ≤ w.fieldConstant ^ 3 := one_le_pow₀ hc
  have hcc : w.fieldConstant ≤ w.fieldConstant ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.fieldConstant ^ 3 * H' := by nlinarith
  have hpow := le_self_pow₀ hbase (show Fintype.card w.D ≠ 0 by omega)
  have hm : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.fieldConstant ≤ 2 * w.fieldConstant ^ 3 * H' := by nlinarith
    linarith [T.divisor_multiplier_le_field_constant]
  have reprPoint (j : w.D → Fin H') i : b.repr (p j) i = (j i : ℤ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact congrFun (b.repr_sum_self _) i
  have inject (tag : Bool) (j k : w.D → Fin H') (hjk : f (tag, j) = f (tag, k)) : j = k := by
    let ι := w.ι P (hIn hP)
    let δ := p j - p k
    have hι : ι (chart (tag, j)) = ι (chart (tag, k)) := by
      simp only [ι, chart, Function.comp_apply, T.window_coefficient_residue_factor hIn hP hn]
      congr 1
      simpa [f] using congrArg (algebraMap (ZMod (P : ℕ)) (primeFieldAlgClosure P)) hjk
    have hchart : chart (tag, j) - chart (tag, k) = (T.m₀ : 𝓞 L) * δ := by
      cases tag <;> simp [chart, chartTransformedFamily, δ, p, taggedBasisBoxPoint] <;> ring
    have hz : ι ((T.m₀ : 𝓞 L) * δ) = 0 := by rw [← hchart, map_sub, hι, sub_self]
    have hunit : ι (T.m₀ : 𝓞 L) ≠ 0 := by
      intro h
      change w.ι P (hIn hP) _ = 0 at h
      rw [w.residue_embedding_eq_zero_iff_level_one (hIn hP), w.prime_power_residue_natCast (hIn hP),
        ZMod.natCast_eq_zero_iff, pow_one] at h
      exact hm.not_ge (by exact_mod_cast Nat.le_of_dvd T.divisor_multiplier_pos h)
    have hdvd := w.prime_dvd_norm_of_residue_zero (hIn hP)
      ((w.residue_embedding_eq_zero_iff_level_one (hIn hP) _).1
        ((mul_eq_zero.1 (by simpa only [map_mul] using hz)).resolve_left hunit))
    have hrepr i : b.repr δ i = (j i : ℤ) - (k i : ℤ) := by
      dsimp [δ]
      rw [map_sub, Finsupp.sub_apply, reprPoint, reprPoint]
      omega
    by_contra hne
    have hδ : δ ≠ 0 := by
      intro h
      apply hne
      funext i
      apply Fin.ext
      have hi := hrepr i
      rw [h] at hi
      simp at hi
      omega
    have hnorm : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {δ}) := by
      rw [Ideal.absNorm_span_singleton]
      have h := Int.natAbs_le_of_dvd_ne_zero hdvd (Algebra.norm_ne_zero_iff.2 hδ)
      exact_mod_cast (Int.natAbs_natCast _ ▸ h)
    have hcoeff i : |(b.repr δ i : ℝ)| ≤ H' := by
      exact_mod_cast (show |b.repr δ i| ≤ (H' : ℤ) by
        rw [hrepr, abs_le]
        have := (j i).isLt
        have := (k i).isLt
        omega)
    have hsum : ∑ i, |(b.repr δ i : ℝ)| ≤ (Fintype.card w.D : ℝ) * H' := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoeff i
    have hh : NumberField.house (δ : L) ≤ 2 * w.fieldConstant ^ 3 * H' := by
      refine ((w.uniform_field_degree_estimates.house β δ).2.trans
        (mul_le_mul_of_nonneg_left hsum (by linarith))).trans ?_
      have hdeg := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
      calc
        _ ≤ w.fieldConstant ^ 2 * H' := by rw [pow_two, mul_assoc]; gcongr
        _ ≤ _ := by
          have h := pow_le_pow_right₀ hc (show 2 ≤ (3 : ℕ) by decide)
          nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) H')]
    exact (hnorm.trans ((abs_norm_span_singleton_le_house_pow b δ).trans
      (pow_le_pow_left₀ (NumberField.house_nonneg _) hh _))).not_gt hSamplingBoxNormLtPrime
  have hcard : (Finset.univ.filter fun θ ↦ f θ = c).card ≤ 2 := by
    simpa using Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool)) Prod.fst
      (fun _ _ ↦ Finset.mem_univ _) (by
      rintro ⟨tag, j⟩ hj ⟨tag', k⟩ hk h
      change tag = tag' at h
      subst tag'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      rw [inject tag j k (hj.trans hk.symm)])
  have hdeg := le_self_pow₀ hH (show Fintype.card w.D ≠ 0 by omega)
  change ((Finset.univ.filter fun θ ↦ f θ = c).card : ℝ) / _ ≤ _
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith [show ((Finset.univ.filter fun θ ↦ f θ = c).card : ℝ) ≤ 2 by exact_mod_cast hcard]

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
open Shukta Shukta.DigitFiltrations

open DigitProbability in
/-- A conditional map with uniformly bounded event excess has a uniform replacement independent of the side factor and with mismatch at most that excess. -/
theorem exists_uniform_indep_conditional_output {Γ Δ Θ ρ} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W} {X : DigitSampleSpace → Δ} {Z : DigitSampleSpace → Θ} (hW : Loc W) (hX : IsLocallyUniform X) (hi : Indep X W) (integerNodeProjectiveConv : IsDeterminedBy Z W)
    (G : Γ → Δ → ρ) {τ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x ↦ G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : DigitSampleSpace → ρ, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun o ↦ E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have hZ : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h ↦ integerNodeProjectiveConv x y (hI h)⟩
  have hV := loc_map_pair hW hX.1 G
  refine exists_fresh_conditional_sampler hZ hV fun A ↦ ?_
  have splitProb {B : DigitSampleSpace → Prop} (hB : Loc B) :=
    eventProb_eq_sum_of_finite_values hB hW (s := Finset.univ) fun _ ↦ Finset.mem_univ _
  have slice (w : Γ) : uniformEventProb (fun o ↦ (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, uniformEventProb fun o ↦ (Z o, c) ∈ A ∧ W o = w) +
        τ * uniformEventProb (fun o ↦ W o = w) := by
    by_cases hw : ∃ o, W o = w
    · obtain ⟨o, ho⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r ↦ (Z o, r) ∈ A with hS
      have hz x (hx : W x = w) := integerNodeProjectiveConv x o (hx.trans ho.symm)
      have e : uniformEventProb (fun x ↦ (Z x, G (W x) (X x)) ∈ A ∧ W x = w) =
          uniformEventProb (fun x ↦ G w (X x) ∈ S ∧ W x = w) :=
        fin_prob_congr fun x ↦ and_congr_left fun hx ↦ by simp [S, hx, hz x hx]
      have e' (c : ρ) : uniformEventProb (fun x ↦ (Z x, c) ∈ A ∧ W x = w) =
          if c ∈ S then uniformEventProb (fun x ↦ W x = w) else 0 := by
        split_ifs with hc
        · exact fin_prob_congr fun x ↦ ⟨And.right, fun hx ↦ ⟨by simpa [S, hz x hx] using hc, hx⟩⟩
        · exact eventProb_eq_zero_of_forall_not fun x hx ↦ hc (by simpa [S, ← hz x hx.2] using hx.1)
      have hProb : uniformEventProb (fun x ↦ G w (X x) ∈ S) =
          ((Finset.univ.filter fun x ↦ G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [eventProb_uniform_eq_indicator_average hX (fun x ↦ G w x ∈ S), Fintype.expect_eq_sum_div_card]
        simp_all
      rw [e, eventProb_indep_and_value_eq_mul hi (fun x ↦ G w x ∈ S) w, hProb]
      simp_rw [e']
      simp only [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      simpa [add_mul, mul_div_right_comm] using
        mul_le_mul_of_nonneg_right (hG w S) (uniform_event_prob_nonneg fun x ↦ W x = w)
    · simp_all [uniformEventProb]
  rw [splitProb (loc_map_pair hZ hV fun a b ↦ (a, b) ∈ A)]
  refine (Finset.sum_le_sum fun w _ ↦ slice w).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    DigitProbabilityLemmas.sum_fiber_dens_eq_one hW (fun _ ↦ Finset.mem_univ _), mul_one]
  congr 1
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl fun c _ ↦
    (splitProb (loc_map_pair hZ (local_const_variable c) fun a b ↦ (a, b) ∈ A)).symm

open ShuktaAnalysis.Field

/-- A progression with unit step hits a residue set at most its cardinality times one plus the length-to-modulus ratio. -/
private theorem card_affine_residue_event_le {m N' : ℕ} [NeZero m] [NeZero N'] c v (hv : IsUnit v)
    (S : Finset (ZMod m)) :
    ((Finset.univ.filter fun t : ZMod N' ↦ c + ((t.val : ℕ) : ZMod m) * v ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / m + 1) := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  calc
    _ ≤ ∑ _z ∈ S, ((N' : ℝ) / m + 1) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn
        (t := Finset.range (N' / m + 1)) (fun t : ZMod N' ↦ t.val / m) ?_ ?_)).trans ?_
      · intro t _
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt t).le))
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hx hy
        have hr := (ZMod.natCast_eq_natCast_iff' _ _ _).1
          (hv.mul_right_cancel (add_left_cancel (hx.trans hy.symm)))
        apply ZMod.val_injective N'
        change x.val / m = y.val / m at hxy
        exact (Nat.div_add_mod x.val m).symm.trans (by rw [hxy, hr, Nat.div_add_mod])
      · simpa only [Finset.card_range, Nat.cast_add, Nat.cast_one] using
          add_le_add_left (Nat.cast_div_le : ((N' / m : ℕ) : ℝ) ≤ (N' : ℝ) / m) 1
    _ = _ := by simp [nsmul_eq_mul, mul_add]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}

/-- The residue law along a fixed ideal coset has event probability at most uniform mass plus the prime power divided by the auxiliary modulus. -/
theorem window_coset_residue_prob_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    [NeZero (w.tripleFiberCard Y N')] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (hImageMonotone : Y < (P : ℕ))
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] a s (S : Finset (ZMod ((P : ℕ) ^ n))) :
    ((Finset.univ.filter fun t ↦
        w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' (a, t))) - s ∈ S).card : ℝ) / Fintype.card (ZMod (w.tripleFiberCard Y N')) ≤
      (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  let E := T.windowBump β N'
  let b := w.binaryFormBasisPolynomial β
  let f := w.readIndexedCoordinate P n
  let R (x : modularBasisCoordinates w.D (Y * N')) := f (liftModularBasisVector b x) - s ∈ S
  let C := Finset.univ.filter fun x ↦ (E.symm x).1 = a
  have hmem x : x ∈ C ↔ liftModularBasisVector b x - liftModularBasisVector b (E (a, 0)) ∈ T.𝔞 := by
    have h : liftModularBasisVector b (E ((E.symm x).1, (E.symm x).2)) -
        liftModularBasisVector b (E (a, 0)) ∈ T.𝔞 ↔ (E.symm x).1 = a :=
      (T.exists_equiv_ideal_coset_coordinates β N').choose_spec _ _ _ _
    simpa [C] using h.symm
  have count (Q : modularBasisCoordinates w.D (Y * N') → Prop) [DecidablePred Q] :
      (Finset.univ.filter fun t ↦ Q (E (a, t))).card = (C.filter Q).card := by
    refine Finset.card_bij (fun t _ ↦ E (a, t)) ?_ ?_ ?_
    · simp [C]
    · simp
    · intro x hx
      have ha : (E.symm x).1 = a := by simpa [C] using (Finset.mem_filter.1 hx).1
      exact ⟨(E.symm x).2, by simpa [← ha] using (Finset.mem_filter.1 hx).2, by simp [← ha]⟩
  have hC : C.card = w.tripleFiberCard Y N' := by simpa using (count fun _ ↦ True).symm
  obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hP β n
  let e (t : ZMod N') : modularBasisCoordinates w.D (Y * N') := Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N'))
  let q (x : modularBasisCoordinates w.D (Y * N')) := (x j).val / Y
  let r (x : modularBasisCoordinates w.D (Y * N')) := (x j).val % Y
  have liftShift x t : liftModularBasisVector b (x + e t) =
      liftModularBasisVector b x + ((Y : ℤ) * (((t + (q x : ZMod N')).val : ℤ) - q x)) • b j := by
    have hr : r x < Y := Nat.mod_lt _ (NeZero.pos Y)
    have hq : q x < N' := Nat.div_lt_of_lt_mul (ZMod.val_lt _)
    have hx : (x j).val = r x + Y * q x := (Nat.mod_add_div _ _).symm
    have ht : (x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val = r x + Y * (t + (q x : ZMod N')).val := by
      rw [ZMod.val_add (x j), ZMod.val_natCast, Nat.add_mod_mod, ZMod.val_add t, ZMod.val_cast_of_lt hq, hx,
        show r x + Y * q x + t.val * Y = r x + Y * (t.val + q x) by ring, Nat.mod_mul,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (NeZero.pos Y),
        Nat.div_eq_of_lt hr, zero_add]
    unfold e liftModularBasisVector
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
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
    exact T.𝔞.mul_mem_right _ (T.𝔞.mul_mem_right _ hYmem)
  have hshift t : (C.filter fun x ↦ R (x + e t)).card = (C.filter R).card := by
    refine Finset.card_equiv (Equiv.addRight (e t)) fun x ↦ ?_
    change x ∈ C.filter (fun x ↦ R (x + e t)) ↔ x + e t ∈ C.filter R
    simp only [Finset.mem_filter]
    have h : x + e t ∈ C ↔ x ∈ C := by
      rw [hmem, hmem]
      constructor
      · intro hx
        simpa using T.𝔞.sub_mem hx (hinv x t)
      · intro hx
        simpa using T.𝔞.add_mem (hinv x t) hx
    rw [h]
  have hsum : (N' : ℝ) * (C.filter R).card =
      ∑ x ∈ C, ((Finset.univ.filter fun t ↦ R (x + e t)).card : ℝ) := by
    calc
      _ = ∑ t : ZMod N', ((C.filter fun x ↦ R (x + e t)).card : ℝ) := by simp [hshift, nsmul_eq_mul]
      _ = _ := by simp only [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_comm
  let m := (P : ℕ) ^ n
  let v : ZMod m := (Y : ZMod m) * f (b j)
  have hv : IsUnit v := by
    refine ((ZMod.isUnit_iff_coprime Y _).2 (Nat.Coprime.pow_right n ?_)).mul hj
    exact ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt (NeZero.pos Y) hImageMonotone)).symm
  have pointwise x : ((Finset.univ.filter fun t ↦ R (x + e t)).card : ℝ) ≤
      S.card * ((N' : ℝ) / m + 1) := by
    let c := f (liftModularBasisVector b x) - s - ((Y * q x : ℕ) : ZMod m) * f (b j)
    have key (t : ZMod N') : R (x + e t) ↔ c + ((t + (q x : ZMod N')).val : ZMod m) * v ∈ S := by
      unfold R c v
      rw [liftShift, map_add, map_zsmul, zsmul_eq_mul]
      push_cast
      ring_nf
    rw [Finset.filter_congr (fun t _ ↦ key t),
      Finset.card_equiv (Equiv.addRight (q x : ZMod N'))
        (t := Finset.univ.filter fun t : ZMod N' ↦ c + (t.val : ZMod m) * v ∈ S) (by simp)]
    exact card_affine_residue_event_le c v hv S
  change ((Finset.univ.filter fun t ↦ R (E (a, t))).card : ℝ) / _ ≤ _
  rw [count R, ZMod.card, ZMod.card, ← Nat.cast_pow]
  let M : ℝ := w.tripleFiberCard Y N'
  have hM : 0 < M := by dsimp [M]; exact_mod_cast NeZero.pos (w.tripleFiberCard Y N')
  have hm : (0 : ℝ) < m := by dsimp [m]; exact_mod_cast NeZero.pos ((P : ℕ) ^ n)
  have hN' : (0 : ℝ) < N' := by exact_mod_cast NeZero.pos N'
  have hS : (S.card : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card _)
  have bound : (N' : ℝ) * (C.filter R).card ≤ M * (S.card * ((N' : ℝ) / m + 1)) := by
    rw [hsum]
    simpa [hC, nsmul_eq_mul, M, m] using Finset.sum_le_sum (s := C) fun x _ ↦ pointwise x
  rw [← le_div_iff₀' hN'] at bound
  rw [div_le_iff₀ hM]
  calc
    _ ≤ ((S.card : ℝ) / m + S.card / N') * M := by
      convert bound using 1
      field_simp
    _ ≤ _ := by gcongr

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
end
noncomputable section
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
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) :=
    Nat.finite_of_card_ne_zero ((card_residue_homs_eq_finrank P hd).trans_ne Module.finrank_pos.ne')
  have := @Fintype.ofFinite T ((finite_primes_over_int_span (L := L) P).subset fun Q hQ ↦ hQ.1).to_subtype
  have hS : Nat.card S = ∑ Q : T, Q.1.inertiaDeg ℤ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    refine sum_congr rfl fun Q _ ↦ ?_
    have := is_maximal_of_mem_primes_over_prime hP Q.2.1
    have := Q.2.1.2
    obtain ⟨ι₀, h₀⟩ := Field.exists_residue_hom_with_kernel P Q.1
      (by simpa using (mem_of_liesOver Q.1 (span {(P : ℤ)}) (P : ℤ)).1 (mem_span_singleton_self _))
    let e : {ι : S // g ι = Q} ≃ {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | ker ι = ker ι₀} :=
      { toFun ι := ⟨ι.1.1, by aesop⟩
        invFun ι := ⟨⟨ι.1, (residue_frob_iff_is_arith_frob P ι.1 σ).2 (by aesop)⟩, Subtype.ext (by aesop)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr e, residue_homs_same_kernel_eq_frob_orbit,
      Nat.card_range_of_injective (iterate_frobenius_residue_injective P ι₀), Nat.card_fin, h₀]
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
    obtain ⟨z, -, -, hσ, 𝔪, h1, -, h2⟩ := h 𝔓 (ne_bot_of_mem_primes_over_prime hP.1 h𝔓)
    have hn := (abs_norm_eq_and_discr_of_split hP h𝔓).1
    exact ⟨𝔓, 𝔪, z, h𝔓, hn, h1, le_of_dvd h2 (mem_span_singleton_self _), hn ▸ hσ⟩
  set m₀ := Nat.factorial ⌈gBound⌉₊
  have hm : 0 < m₀ := by positivity
  choose! 𝔓 𝔪 z hgen using hgen
  have := @ofFinite _ (finiteQuotientOfFreeOfNeBot (span {(m₀ : 𝓞 L)}) (by simpa using hm.ne'))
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
  have hζ0 := (rpow_pos_of_pos hx0 _).trans_le hζ
  have hY₀ := (rpow_pos_of_pos hx0 _).trans_le hY₀x
  set s := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2
  have hs0 : 0 < s := by positivity
  set N := ⌈gBound * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊
  set T := (Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ completelySplitPrimeSet L) with hT
  have hTm : ∀ P ∈ T, P ∈ completelySplitPrimeSet L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, mem_filter, mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key := fun P : ℕ ↦ (Ideal.Quotient.mk (span {(m₀ : 𝓞 L)}) (z P), infinitePlaceCell s (z P : L),
    ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with hkey
  have hmaps : ∀ P ∈ T, key P ∈ univ ×ˢ (infinitePlaceGrid N ×ˢ range (⌊2 / ζ⌋₊ + 1)) := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    simp only [hkey, mem_product, mem_univ, true_and, mem_range, Nat.lt_succ_iff]
    refine ⟨infinite_place_cell_mem_grid hs0 ((house_le_iff_all_embedding_norms (by positivity)).2
      fun σ ↦ ((hgen P hPs).2.2.2.2 σ).2.trans (by gcongr)), Nat.floor_le_floor ?_⟩
    rw [div_le_div_iff₀ (by positivity) hζ0]
    nlinarith
  set b := c * Y₀ * ζ ^ (d + 1) / K with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨y, -, hy⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ (nonempty_of_sum_ne_zero ((mul_pos hc hY₀).trans_le hsum).ne').choose_spec⟩
    (b := b) (by
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ K / ζ ^ (d + 1)) hb0.le).trans (le_of_eq_of_le ?_ hsum)
      · rw [card_product, card_product, card_univ, card_infinite_place_grid_le,
          Finset.card_range, Nat.cast_mul, hK, mul_div_assoc]
        gcongr
        exact short_interval_box_count_le hd hm hGBound.le hζ0 hζ1 hY₀
      rw [hb]
      field_simp)
  set F := T.filter (key · = y)
  have hFne := nonempty_of_sum_ne_zero (hb0.trans_le hy).ne'
  set Y := F.min' hFne
  have hYF := F.min'_mem hFne
  obtain ⟨hYT, hYy⟩ := mem_filter.1 hYF
  obtain ⟨hYs, hY₀Y, hY2⟩ := hTm Y hYT
  obtain ⟨h𝔓Y, hnY, hspanY, hmemY, hσY⟩ := hgen Y hYs
  have hYx := hY₀x.trans hY₀Y
  have hmY : m₀ < Y := by exact_mod_cast hxm.trans_le hYx
  refine ⟨Y, F.erase Y, 𝔓 Y, z Y, 𝔓, hYx, ?_, hmY, ⟨h𝔓Y.1, hnY, hYs,
    fun x hx ↦ mem_span_singleton.1 (hspanY ▸ mul_mem_mul_rev hx hmemY),
    fun φ ↦ ⟨((le_div_iff₀' hcg).2 (hσY φ).1).trans (by rw [div_eq_inv_mul]; gcongr), (hσY φ).2.trans (by gcongr)⟩,
    fun P hP ↦ ?_⟩, ?_⟩
  · rw [rpow_add_one hx0.ne']
    nlinarith [rpow_nonneg hx0.le B]
  · obtain ⟨hne, hPF⟩ := mem_erase.1 hP
    obtain ⟨hPT, hPy⟩ := mem_filter.1 hPF
    have hPs := (hTm P hPT).1
    obtain ⟨h𝔓P, hnP, hspanP, hmemP, -⟩ := hgen P hPs
    have hYP : Y < P := lt_of_le_of_ne (F.min'_le P hPF) hne.symm
    have hm𝔓 : (m₀ : 𝓞 L) ∉ 𝔓 P := fun h ↦ by
      have := h𝔓P.2
      have := Int.le_of_dvd (by omega)
        (mem_span_singleton.1 ((mem_of_liesOver (𝔓 P) (span {(P : ℤ)}) (m₀ : ℤ)).2 (by simpa)))
      omega
    have hk := hPy.trans hYy.symm
    simp only [hkey, Prod.mk.injEq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨hPs, hYP, ?_, h𝔓P, ?_, ?_⟩
    · have := h3 ▸ Nat.lt_floor_add_one ((P : ℝ) / (ζ * Y₀))
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ Y / (ζ * Y₀))
      have : (P : ℝ) - Y < ζ * Y₀ := by rw [← div_lt_one (by positivity), sub_div]; linarith
      nlinarith
    · rw [← span_singleton_le_iff_mem, hspanY, h𝔓P.1.mul_le]
      rintro (h | h)
      · exact hne (by rw [← hnP, ← hnY, (is_maximal_of_mem_primes_over_prime hYs.1 h𝔓Y).eq_of_le h𝔓P.1.ne_top h])
      · exact hm𝔓 (h hmemY)
    · obtain ⟨w, hw⟩ := mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
      have h4 := house_sub_le_of_same_arch_cell hs0 h2
      norm_cast at h4
      rw [hw, house_le_iff_all_embedding_norms (by positivity)] at h4
      replace hw := eq_add_of_sub_eq' hw
      refine ⟨w, (house_le_iff_all_embedding_norms (by positivity)).2 fun φ ↦ ?_, ?_, ?_⟩
      · have := h4 φ
        push_cast at this
        simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at this
        exact (le_of_mul_le_mul_left (this.trans_eq (by ring : 2 * s = m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d))))
          (by positivity)).trans (by gcongr)
      · rw [← hw, ← span_singleton_le_iff_mem, hspanP]
        exact mul_le_left
      · rw [← hw, ← span_singleton_le_iff_mem, hspanP, ← dvd_iff_le, pow_two,
          mul_dvd_mul_iff_left (ne_bot_of_mem_primes_over_prime hPs.1 h𝔓P), dvd_iff_le]
        exact fun h ↦ hm𝔓 (h hmemP)
  · have hmid : c / K / 2 * Y₀ * ζ ^ (d + 1) = b / 2 := by ring
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 :=
      calc _ ≤ ζ ^ (d + 1) * (2 * Y₀) / (4 * K / c) := by gcongr
        _ = b / 2 := by
          rw [hb]
          field_simp
          ring
    linarith [sum_erase_add _ (fun P : ℕ ↦ log P) hYF,
      log_le_log (hY₀.trans_le hY₀Y) hY2, hlog Y₀ ζ hY₀x hζ]

end ShuktaAnalysis
end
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

end ProjectiveNodeScores
namespace ProjectiveNodeScores
open Polynomial Filter Topology Shukta Shukta.DigitFiltrations
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]






variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)






/-- With at least three nodes and total uniform weight at most two, the uniform limit score is bounded by node count divided by the prime. -/
theorem uniform_limit_score_le_card_div_prime (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (uniformLimitScore N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1p : (1 : ℝ) ≤ p := by aesop
  have hk' : (3 : ℝ) ≤ N.card := by simp_all
  refine UniformWeightBounds.uniform_limit_le_of_score_bound N w (c := 0) fun e f g hc => ?_
  have hq : (0 : ℝ) < (p : ℝ) ^ e := by simp_all
  have hm : 0 ≤ (N.card : ℝ) / p * (p : ℝ) ^ e := by positivity
  rw [add_zero]
  by_cases hD : polynomialPairNatDegree f g = 0
  · have h0 := (Int.cast_le (R := ℝ)).2 (UniformWeightBounds.uniform_score_le_of_degree_zero (UniformWeightBounds.realizeFiltration p w e) N hc hD)
    push_cast at h0
    nlinarith
  obtain ⟨r, f₀, g₀, rfl, rfl, hc₀, hW, hD0, -, -, -⟩ := exists_frobenius_root_pair hc hD
  have hpr := pow_pos hp0 r
  rcases le_or_gt e r with h | h
  · have c2 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_weight_sum (fun _ => UniformWeightBounds.realizeFiltration p w e) N r f₀ g₀)
    push_cast [Finset.sum_const, nsmul_eq_mul] at c2
    have : (1 : ℝ) ≤ polynomialPairNatDegree f₀ g₀ := by simp_all
    linarith [mul_le_mul_of_nonneg_left (UniformWeightBounds.uniform_weight_le_prime_pow_mul p w e) (Nat.cast_nonneg (α := ℝ) N.card), mul_le_mul_of_nonneg_left hw hq.le,
      mul_le_mul_of_nonneg_left this hpr.le, pow_le_pow_right₀ h1p h]
  · have c1 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_card_sub_two (fun _ => UniformWeightBounds.realizeFiltration p w e) N (r := r) hc₀ hW)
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
  complexPlaceFourierKernel p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then indexedStep (x h.choose) else 0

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

open Classical in
/-- An injective class map allows the sum over the image to be written as a sum over the original indices. -/
theorem sum_indexed_steps_over_image {ι : Type} [Fintype ι] {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → DigitFiltration M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (stepAtIndexedClass cls indexedStep y v) = ∑ i, f (cls (y i)) (indexedStep (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp [step_at_indexed_class_eq indexedStep hy i]

open Classical in
theorem dist_indexed_kernel_erase_le {ι : Type} [Fintype ι] [DecidableEq ι] {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (indexedClassFourierKernel p cls indexedStep y) (indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ i₀} => y i) ≤ radialNorm (indexedStep (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → SecondLabelType := fun i => y i
  set N' := Finset.univ.image (cls ∘ y')
  have hnot : cls (y i₀) ∉ N' := fun h => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
                                             exact i.2 (hy hi)
  have hN : Finset.univ.image (cls ∘ y) = insert (cls (y i₀)) N' := by
    ext v
    simp only [N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, h⟩ => if hi : i = i₀ then .inl (hi ▸ h.symm) else .inr ⟨⟨i, hi⟩, h⟩, by aesop⟩
  have h0 : stepAtIndexedClass cls indexedStep y' (cls (y i₀)) = 0 := dif_neg fun ⟨i, h⟩ => i.2 (hy h)
  have e : ∀ ξ : FrobeniusFamilyFiltration p M, CompletedFamilyFiltration.divisorDegree (Finset.univ.image (cls ∘ y)) (stepAtIndexedClass cls indexedStep y') ξ = CompletedFamilyFiltration.divisorDegree N' (stepAtIndexedClass cls indexedStep y') ξ := fun ξ => by
    simp only [CompletedFamilyFiltration.divisorDegree, hN, Finset.sum_insert hnot, h0, CompletedFamilyFiltration.completed_filtration_pairing_zero, zero_add]
  have H' := projective_limit_is_objective_support p N' (stepAtIndexedClass cls indexedStep y')
  refine ((projective_limit_is_objective_support p _ _).dist_le_of_near_minimizers ⟨H'.fin, fun ξ hξ => (e ξ).trans_le (H'.le ξ hξ), (e _).trans H'.eq⟩).trans_eq ?_
  rw [hN, Finset.sum_insert hnot, h0, Finset.sum_eq_zero fun v hv => ?_, add_zero, step_at_indexed_class_eq indexedStep hy]
  · rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact (congrArg₂ dist (step_at_indexed_class_eq indexedStep hy i) (step_at_indexed_class_eq indexedStep (fun a b h => Subtype.ext (hy h)) i)).trans (dist_self _)

theorem expect_update_uniform_eq {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp [Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul] at h1
  simp [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

theorem r3_tuple_eq {k : ℕ} (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (x : Fin k → SecondLabelType) :
    tupleClassFourierKernel p cls indexedStep x = indexedClassFourierKernel p cls indexedStep x := by
  unfold tupleClassFourierKernel indexedClassFourierKernel
  congr
  funext v
  congr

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
  simp [r3_tuple_eq]
  have hℓ := (radial_norm_nonneg _).trans (node_prime_approx (Classical.arbitrary _))
  set T : Fin k → (Fin k → SecondLabelType) → ℝ := fun j x =>
    CompletedFamilyFiltration.asymptoticJetPairing (cls (x j)) (indexedStep (x j)) (indexedClassFourierKernel p cls indexedStep x) - Ψ (cls (x j)) (indexedClassFourierKernel p cls indexedStep x) with hT
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0) ≤ ε + (ℓ ^ 2 + ℓ * localPrime) := fun j => by
    rw [← expect_update_uniform_eq j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Finset.expect_const Finset.univ_nonempty _)
    set w := indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ j} => x i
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
      have hd : dist (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)) w ≤ ℓ := by
        have := (dist_indexed_kernel_erase_le (p := p) indexedStep h.1 j).trans (node_prime_approx _)
        grind
      simp [hT]
      linarith [CompletedFamilyFiltration.completed_pairing_sub_le_family_dist (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)) w (cls θ) (indexedStep θ), hΨ (cls θ) w (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)), mul_le_mul (node_prime_approx θ) hd dist_nonneg hℓ, mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hd) hAuxiliaryConstraint]
    · rw [if_neg h, if_neg (mt (hv θ).2 h), zero_add]
      positivity
  rw [← sub_le_iff_le_add', ← Finset.expect_sub_distrib]
  calc _ = ∑ j, 𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0 := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun x _ => ?_
        by_cases hg : IsValidClassTuple cls A x
        · have H : CompletedFamilyFiltration.IsDegreeRealizingFiltration (Finset.univ.image (cls ∘ x)) (stepAtIndexedClass cls indexedStep x) (indexedClassFourierKernel p cls indexedStep x) :=
            projective_limit_is_objective_support p (Finset.univ.image (cls ∘ x)) (stepAtIndexedClass cls indexedStep x)
          rw [if_pos hg, if_pos hg, ← H.eq, CompletedFamilyFiltration.divisorDegree, sum_indexed_steps_over_image indexedStep hg.1 fun v z => CompletedFamilyFiltration.asymptoticJetPairing v z (indexedClassFourierKernel p cls indexedStep x)]
          simp_all
        simp_all
    _ ≤ ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * localPrime)) := by bound
    _ = _ := by simp 
                ring

end

section

open DigitProbabilityLemmas PrimeLocalFiltrationGeometry.PartitionEntropy in
/-- The coordinate, node, and complementary partition filtrations all satisfy the same logarithmic norm bound. -/
theorem interval_partitions_and_compl_norm_le {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates (tripleTensorSupport Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, radialNorm (kernelPartitionFiltration W (tripleAffineVariable Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      radialNorm (digitSupportComplement W (tripleTensorSupport Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : DigitSampleSpace → ZMod Y × ZMod N' × ZMod N' := fun o => (tensorFunctional Y 0 o, tensorFunctional N' 1 o, tensorFunctional N' 2 o) with hV
  have hEncodingLocal : Loc V := by
    have h0 := (DigitProbability.coordinate_digit_uniform (q := Y) (by omega) 0).1
    have h1 := (DigitProbability.coordinate_digit_uniform (q := N') (by omega) 1).1
    exact h0.commonRefinement (h1.commonRefinement ((DigitProbability.coordinate_digit_uniform (q := N') (by omega) 2).1))
  have hLocalComponentIdentity : (1 : ℝ) ≤ Y := by bound
  have hN1 : (1 : ℝ) ≤ N' := by bound
  have hEncodingEntropyLe : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := entropy_le_log_card_of_local hEncodingLocal
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    rw [(Real.log_mul (by positivity) (by positivity))]
    nlinarith [Real.log_nonneg hLocalComponentIdentity]
  have hCoordinateCompatibility : IsDeterminedBy (restrictDigitCoordinates (tripleTensorSupport Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [tripleTensorSupport, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h0
      simp_all
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h1
      simp_all
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h2
      simp_all
  have hL : ∀ v : ℤ, IsDeterminedBy (tripleAffineVariable Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [tripleAffineVariable, tripleBaseVariable, tripleDifferenceVariable, liftModularBasisVector, h0, h1, h2]
  have hT := (entropy_le_of_fiber_imp hEncodingLocal hCoordinateCompatibility).trans hEncodingEntropyLe
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := norm_sq_partitionFiltration (W := W) (local_restrict_digit_coordinates (tripleTensorSupport Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by simp_all))
  · exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [(norm_sq_partitionFiltration (W := W) (hEncodingLocal.local_of_determined_by (hL v)))]
                                                      exact (entropy_le_of_fiber_imp hEncodingLocal (hL v)).trans hEncodingEntropyLe))
  · have e := (digit_complement_moments_norm_sq (W := W) (tripleTensorSupport Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by simp_all))

section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W)

theorem level_slice_iterated_box_sum (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.levelSliceRel (DigitFiltrations.iteratedBoxSum u N) = DigitFiltrations.iteratedBoxSum (fun i => c.levelSliceRel (u i)) N := by
  induction N with
  | zero => exact c.core_map_zero
  | succ n ih =>
    show c.levelSliceRel (DigitFiltrations.iteratedBoxSum u n ⊞₂ u n) = DigitFiltrations.iteratedBoxSum (fun i => c.levelSliceRel (u i)) n ⊞₂ c.levelSliceRel (u n)
    rw [c.core_map_box, ih]


theorem level_slice_iterated_box_average (u : ℕ → c.W'.M.F) (N : ℕ) : c.levelSliceRel (DigitFiltrations.averageBoxPrefix u N) = averageBoxPrefix (fun i => c.levelSliceRel (u i)) N := by
  unfold DigitFiltrations.averageBoxPrefix
  rw [c.core_map_smul, level_slice_iterated_box_sum]


theorem level_slice_partial_orbit_average {S : Subgroup DigitRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.levelSliceRel (Lift.extendSampledOrbit θ u i) = Lift.extendSampledOrbit θ (c.levelSliceRel u) i := by
  unfold Lift.extendSampledOrbit
  by_cases h : i < N <;> simp [h, c.core_map_action]

theorem level_slice_group_average (S : Subgroup DigitRenamingGroup) [Finite S] (u : c.W'.M.F) : c.levelSliceRel (Lift.projectSubgroupFixedPoints S u) = Lift.projectSubgroupFixedPoints S (c.levelSliceRel u) := by
  haveI := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * radialNorm u ^ 2 / ε ^ 2)
  have hScalarNeZero : 0 < N := by
    have := lt_of_le_of_lt (by positivity) hN
    simp_all
  have h1 := Lift.expected_sq_dist_orbit_mean_le S (u := u) (R := radialNorm u) le_rfl hScalarNeZero
  have h3 := add_le_add h1 (Lift.expected_sq_dist_orbit_mean_le S (u := c.levelSliceRel u) (R := radialNorm u) (le_of_eq (c.core_map_preserves_pairing_norm u u).2) hScalarNeZero)
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) = DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N := by
    rw [level_slice_iterated_box_average]
    congr 1
    funext i
    exact level_slice_partial_orbit_average c θ u i
  have hd : dist (c.levelSliceRel (Lift.projectSubgroupFixedPoints S u)) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) ≤
      dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) (Lift.projectSubgroupFixedPoints S u) +
        dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) := by
    calc _ ≤ dist (c.levelSliceRel (Lift.projectSubgroupFixedPoints S u)) (c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N)) +
          dist (c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N)) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) := by bound
      _ = _ := by rw [c.isometry_core_filtration_map.dist_eq, dist_comm, hm]
  have hb : 4 * radialNorm u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ (by simp_all)]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * radialNorm u ^ 2 / N = 2 * (radialNorm u ^ 2 / N + radialNorm u ^ 2 / N) := by ring
  set a := dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) (Lift.projectSubgroupFixedPoints S u)
  set b := dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u))
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  nlinarith

theorem level_slice_partition_projection {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : c.W'.M.F) : c.levelSliceRel (projFixedOverVariable Z u) = projFixedOverVariable Z (c.levelSliceRel u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv u (half_pos hε)).and (Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv (c.levelSliceRel u) (half_pos hε))).exists
  haveI := Lift.projection_comparison_bound Z I
  have hd := dist_triangle_left (c.levelSliceRel (projFixedOverVariable Z u)) (projFixedOverVariable Z (c.levelSliceRel u)) (c.levelSliceRel (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) u))
  rw [c.isometry_core_filtration_map.dist_eq, level_slice_group_average] at hd
  linarith

theorem level_slice_centering_comm (u : c.W'.M.F) : c.levelSliceRel (projGloballyFixed u) = projGloballyFixed (c.levelSliceRel u) := by
  rw [← proj_over_constant_eq_global_proj () u, ← proj_over_constant_eq_global_proj () (c.levelSliceRel u)]
  exact level_slice_partition_projection c (⟨∅, fun _ _ _ => rfl⟩) u


end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)

theorem level_slice_integer_node_conv {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.levelSliceRel (integerNodeProjectiveConv p e z s) = integerNodeProjectiveConv p e (fun v => c.levelSliceRel (z v)) s := (map_integer_node_projective_conv p he c.φ (c.subspaceRank Unit) z s).symm

end Char

end

namespace FiniteResidueProbabilities
open Shukta.DigitFiltrations.DigitProbabilityLemmas

theorem uniform_event_prob_mono2 {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono fun ω hω => h ω hω

theorem uniform_event_prob_union_le (A B : DigitSampleSpace → Prop) : uniformEventProb (fun ω => A ω ∨ B ω) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem uniform_event_prob_disjoint_union {A B : DigitSampleSpace → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    uniformEventProb (fun ω => A ω ∨ B ω) = uniformEventProb A + uniformEventProb B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurable_set_of_local_event hB)

theorem card_filter_zmod_val_eq_range {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := Finset.card_bij (fun x _ => x.val) (fun x hx => by grind) (fun x _ y _ h => ZMod.val_injective r h) fun v hv => by
    simp at hv
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt hv.1, hv.2], ZMod.val_cast_of_lt hv.1⟩

theorem modular_approximation_bound {r : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (P : ℕ → Prop) [DecidablePred P] :
    uniformEventProb (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [event_prob_of_locally_uniform hX (fun x => P x.val), SharedLabelAssignment.uniformEventProb, ZMod.card]
  congr 2
  convert card_filter_zmod_val_eq_range (r := r) P using 2
  aesop

theorem uniform_prob_zmod_val_lt {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω => (X ω).val < t) = t / r := by
  rw [modular_approximation_bound hX (· < t)]
  rw [show (Finset.range r).filter (· < t) = Finset.range t by grind, Finset.card_range]

theorem uniform_prob_zmod_val_ge {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [modular_approximation_bound hX (t ≤ ·)]
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by aesop, Nat.card_Ico]

theorem card_range_mod_eq_of_mul {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp at hi
      have h2 := Nat.mul_le_mul_left s hi
      simp [Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith
    · aesop
    · intro v statusFlagWeight
      simp at statusFlagWeight
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul statusFlagWeight.1), ?_⟩
      rw [← statusFlagWeight.2]
      exact Nat.mod_add_div v s
  grind

theorem cast_div_le_div_of_nat_cross_mul {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by simp_all) (by simp_all)]
  exact_mod_cast h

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

/-- A pairing lower bound and a comparison kernel norm bound control squared evaluation distance under perturbations of the steps. -/
theorem projective_conv_dist_sq_le_pairing_gap (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree)
    (s : OnePoint K) (x : DigitFiltration M) {D δ ε ε' : ℝ} (hD : D ≤ CompletedFamilyFiltration.divisorDegree N z' ξ) (hn : radialNorm ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.evaluationFiber s) x ≤ ε') :
    dist (projectiveConv p N z s) x ^ 2 ≤
      2 * (radialNorm (complexPlaceFourierKernel p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * radialNorm ξ + 2 * ε' ^ 2 := by
  have hs := (projective_limit_is_objective_support p N z).two_objective_sub_norm_sq_le hξ
  have hW := Finset.sum_le_sum fun v hv => (CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := v) (z := z' v) (z' := z v)).trans (mul_le_mul_of_nonneg_right ((dist_comm _ _).trans_le (hz v hv)) (radial_norm_nonneg ξ))
  simp at hW
  have hF : dist (projectiveConv p N z s) x ≤ dist ξ (complexPlaceFourierKernel p N z) + ε' := by
    rw [← eval_projective_support_eq_section p N z s, dist_comm ξ]
    exact (dist_triangle _ (ξ.evaluationFiber s) _).trans (add_le_add (CompletedFamilyFiltration.dist_triple_fiber_scaled_le _ _ _) hx)
  unfold CompletedFamilyFiltration.divisorDegree at hs hD
  nlinarith [sq_nonneg (dist ξ (complexPlaceFourierKernel p N z) - ε'), pow_le_pow_left₀ dist_nonneg hF 2]

end

section

/-- Computes the triangular slope expression with breakpoint at the scale divided by the node count. -/
def triangularSlopeExpression (k : ℕ) (lam : ℝ) (μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

theorem hundred_mul_pow_four_le_of_log_le {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : 1 + Real.log y ≤ k) : 100 * y ^ 4 ≤ (100 : ℝ) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
    have : (1 : ℝ) ≤ k := by linarith [Real.log_nonneg hy]
    simp_all⟩
  have : y ^ 4 ≤ 100 ^ m := by
    calc y ^ 4 ≤ (Real.exp 1 ^ m) ^ 4 := by
          gcongr
          rw [← Real.exp_nat_mul, mul_one, ← Real.log_le_iff_le_exp (by linarith)]
          grind
      _ = (Real.exp 1 ^ 4) ^ m := by ring
      _ ≤ 100 ^ m := by gcongr
                        exact (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le 4).trans (by norm_num)
  linarith [pow_succ (100 : ℝ) m]

/-- The Gaussian clipping threshold fits within the cubic scale budget after reserving twice the squared scale. -/
theorem gaussian_clip_threshold_le_budget {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (hNormCapLeScaleSq : ν ≤ S ^ 2) :
    20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := by
  have hs : 10 ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (by linarith)
  have hu : 0 ≤ Real.sqrt S - 10 := by linarith
  have h3 := Real.log_le_log (by positivity) (show ν * S ≤ S ^ 3 by nlinarith)
  have h4 := Real.pow_div_factorial_le_exp (3 / 4 * Real.sqrt S) (by positivity) 4
  rw [mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith)] at h4
  have h5 : Real.log S ≤ 3 / 4 * Real.sqrt S := (Real.log_le_iff_le_exp (by linarith)).2 (by nlinarith)
  rw [Real.log_pow] at h3
  push_cast at h3
  have ht : Real.sqrt (1 + Real.log (ν * S)) ≤ Real.sqrt S ^ 2 / 20 - 1 / 10 := (Real.sqrt_le_left (by nlinarith)).2 (by
    nlinarith [mul_nonneg hu hu])
  rw [Real.sq_sqrt (by linarith)] at ht
  nlinarith

/-- Gaussian even moment bounds control the distance to a slope clipping at the stated logarithmic cutoff. -/
theorem dist_slope_clip_le_of_gaussian_moments {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} (hx : HasGaussianEvenMomentBounds x) {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν)
    (hNormCapLeScaleSq : ν ≤ S ^ 2) (hn : radialNorm x ≤ ν) :
    dist x (x.truncateRange (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤ 1 / (3 * S) := by
  have hy : 100 ≤ ν * S := by nlinarith
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 + Real.log (ν * S) ≤ k ∧ (k : ℝ) < 1 + Real.log (ν * S) + 1 :=
    by bound
  have hyk := hundred_mul_pow_four_le_of_log_le (by linarith) hk1
  have h1 : 1 ≤ 1 + Real.log (ν * S) := by bound
  have h2 : 1 + Real.log (ν * S) ≤ ν * S := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < ν * S)]
  generalize 1 + Real.log (ν * S) = Λ at h1 h2 hk1 hk2 ⊢
  have ha0 : 0 < 20 * ν * Real.sqrt Λ := by positivity
  have h := hx.opposite_truncation_dist_eq hn (Real.toNNReal_pos.2 ha0) (k := k) (by exact_mod_cast h1.trans hk1)
  rw [Real.coe_toNNReal _ ha0.le, mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at h
  have hP : (1 / 100 : ℝ) ^ k * 100 ^ k = 1 := by simp
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h.trans ?_)
  rw [show (1 / (3 * S)) ^ 2 = 1 / (3 * S) ^ 2 by ring, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 2 * k * ν ^ 2 / (20 ^ 2 * ν ^ 2 * Λ) ≤ 1 / 100 by
    rw [div_le_iff₀ (by positivity)]
    nlinarith) k) (by positivity : (0 : ℝ) ≤ 20 ^ 2 * ν ^ 2 * Λ * (3 * S) ^ 2),
    mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3600 * ν ^ 2 * S ^ 2 * (1 / 100) ^ k),
    mul_le_mul_of_nonneg_left hyk (by positivity : (0 : ℝ) ≤ (1 / 100) ^ k),
    mul_le_mul_of_nonneg_left (by linarith : 36 ≤ ν * S) (by positivity : (0 : ℝ) ≤ 100 * (ν * S) ^ 3 * (1 / 100) ^ k)]

/-- Two filtrations are related when every step of one lies between oppositely shifted steps of the other. -/
def IsWithinSlopeShift {L : Type*} [NormalizedCompleteValuedLattice L] (r : ℝ) (x y : ValuedFiltration L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem IsWithinSlopeShift.trans {r r' : ℝ} {x y z : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (h' : IsWithinSlopeShift r' y z) : IsWithinSlopeShift (r + r') x z := by grind [IsWithinSlopeShift]

theorem IsWithinSlopeShift.mono {r r' : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (hr : r ≤ r') : IsWithinSlopeShift r' x y := fun a =>
  ⟨(y.anti (by linarith)).trans (h a).1, (h a).2.trans (y.anti (by linarith))⟩

theorem IsWithinSlopeShift.smul_filtration_step {r : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [ValuedFiltration.smul_filtration_step ht]
  exact h (a / t)

end Lat


theorem exists_smul_eq_of_cross_mul_eq {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp at *
  by_cases hd : d = 0
  · have hc : c ≠ 0 := by tauto
    exact ⟨a / c, by simp_all, by field_simp, by simp_all⟩
  · exact ⟨b / d, by aesop, by grind, by field_simp⟩

theorem projective_point_rep_ne_zero {K : Type} [Field K] (s : OnePoint K) : PolynomialFiltrations.toRealCoordinates s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [PolynomialFiltrations.toRealCoordinates]


theorem bounded_slope_range_of_integral_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration z R) :
    HasBoundedSlopeRange z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a, ← le_bot_iff, ← h.2.2]
  exact z.anti (by exact_mod_cast Int.lt_ceil.2 (by simp_all : (R : ℝ) < a))

/-- Projectively proportional representatives give the same frame evaluation when the representative used for the frame is admissible. -/
theorem frame_eval_eq_of_cross_mul_eq {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.IsOffDivisor y) (h : x.1 * y.2 = x.2 * y.1) : D.divisorFiltration.evaluationFiber x = D.evaluationFiber y := by
  obtain ⟨c, hc, rfl⟩ := exists_smul_eq_of_cross_mul_eq hx hy.1 h
  rw [PolynomialFiltrations.generated_fiber_shift_of_embedding D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp 
  exact PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes D hy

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
  rw [matrixDefectLogSum, inv_pow, ← one_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) (by positivity)]
  linarith

theorem nat_le_modulus_of_scale_gap {m q : ℕ} {S : ℝ} (hS : 100 ≤ S) (h : 4 * (m : ℝ) * S ^ 20 ≤ q) : m ≤ q := by
  have := one_le_pow₀ (n := 20) (by linarith : 1 ≤ S)
  exact_mod_cast (by nlinarith : (m : ℝ) ≤ q)

theorem twice_entropy_error_le_inv_pow_six {S t h : ℝ} (hS : 100 ≤ S) (ht₀ : 0 ≤ t) (ht : t ≤ S⁻¹ ^ 19) (hh₀ : 0 ≤ h) (hh : h ≤ S ^ 2) :
    2 * entropyMismatchRadius t h ≤ S⁻¹ ^ 6 := by
  have hu0 : 0 < S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [one_div]
                                 bound
  have hr : t ^ ((3 : ℝ) / 4) ≤ S⁻¹ ^ 14 := (Real.rpow_le_rpow ht₀ ht (by norm_num)).trans (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast]
    bound)
  have : t * h ≤ S⁻¹ ^ 17 := by
    calc t * h ≤ S⁻¹ ^ 19 * S ^ 2 := by gcongr
      _ = S⁻¹ ^ 17 := by field_simp
  unfold entropyMismatchRadius
  rw [← le_div_iff₀' two_pos, Real.sqrt_le_left (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 2) (pow_pos hu0 12).le, mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) hu0.le (by linarith)) (pow_pos hu0 14).le]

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
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · rintro (α | α) <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := (h1 P hP).1 α
    exacts [⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => funext fun μ => by simp_all⟩,
      ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => funext fun μ => by simp_all⟩]
  · rintro (α | α) i μ <;> refine le_trans ?_ ((h1 P hP).2 α i μ) <;> simp
  · rw [Fintype.card_sum, Nat.cast_add]
    linarith

end IsSplitCodimOne
end

section

namespace RoundedConvolutionBounds

theorem integral_slope_bound_of_unit_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : HasSlopeGrid z 1 R) :
    PolynomialFiltrations.IsBoundedIntegralFiltration z R :=
  ⟨fun a => by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem bounded_slope_radius_nonneg_of_mass_one {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1) {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) :
    0 ≤ R := by
  by_contra hR
  rw [totalValuation, ← ((h.2 (-R) (by linarith)).symm.trans h.1), NormalizedCompleteValuedLattice.val_bot] at hm
  simp_all

theorem defect_div_prime_weight_le_third {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have h12 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 12)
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
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  simp

theorem bounded_decreasing_step_profile {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : IsBoundedDecreasingDigitProfile n (initialIndicatorProfile j I) := by
  refine ⟨fun m => ?_, ⟨1, initial_indicator_profile_le_one j I⟩, fun m μ => ?_, fun m hm => ?_⟩ <;> unfold initialIndicatorProfile <;> split_ifs <;>
    first | omega | exact measurable_one.indicator hI | exact measurable_const | simp


namespace IndicatorLiftBounds

def exponentFinsupp (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem one_le_lift_exponent (c : ℕ) : 1 ≤ exponentFinsupp c := by
  unfold exponentFinsupp
  grind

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

theorem star_norm_le_prime_sub_one_mul : S ≤ T ^ (9 * (c + 1)) := by
  have := pow_le_pow_left₀ (by norm_num) h.two_le 7
  rw [h.scale, pow_mul]
  gcongr
  nlinarith

theorem hundred_mul_time_sq_le_lift_scale : 100 * T ^ 2 ≤ S := by
  rw [h.scale]
  exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem one_le_lift_scale : 1 ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem time_le_lift_scale : T ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem upper_mul_scale_le_lambda_pow : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul (h.star_norm_le_prime_sub_one_mul.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.time_le_window_lambda _))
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
    nlinarith [h.star_norm_le_prime_sub_one_mul, h.two_le, pow_nonneg (by linarith [h.two_le] : (0 : ℝ) ≤ T) (9 * (c + 1))]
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
  have h1 := pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 20))
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le (le_refl (9 * (c + 1) * 20 + 1))
  linarith [h.pow_le, le_self_pow₀ (by linarith [h.two_le_window_lambda] : 1 ≤ lam) (by unfold exponentFinsupp
                                                                                        positivity : exponentFinsupp c ≠ 0)]

theorem scale_cube_add_one_le_time_pow : S ^ 3 + 1 ≤ T ^ exponentFinsupp c := by
  linarith [pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 3)),
    one_le_pow₀ (n := 3) h.one_le_lift_scale, two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 3 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                                                      nlinarith)]

theorem base_pow_le_lift_scale : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]
  exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem total_degree_cost_le : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ exponentFinsupp c := by
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 30 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                      nlinarith)
  have h1 := pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 30))
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.base_pow_le_lift_scale.trans (le_self_pow₀ h.one_le_lift_scale (by norm_num))) (by linarith [h.one_le_upper_endpoint])
  have a2 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  nlinarith [h.two_le_window_lambda]

theorem indicator_cost_le_growth : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.base_pow_le_lift_scale (by linarith [h.one_le_upper_endpoint])).trans
    (le_self_pow₀ h.one_le_upper_mul_scale (by norm_num))

theorem log_lambda_le_time : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.two_le_window_lambda])).2 h.lambda_le_exp_time

theorem ten_pow_five_le_time : 10 ^ 5 ≤ T := by
  have h3 : (exponentFinsupp c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) ((pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le)
  have h4 : (10 : ℝ) ^ 6 ≤ exponentFinsupp c := by exact_mod_cast Nat.le_mul_of_pos_right (10 ^ 6) (by positivity : 0 < (c + 1) ^ 2)
  nlinarith [h.log_lambda_le_time, Real.log_two_gt_d9]

theorem log_growth_le_lift_scale : Real.log ((hi * S) ^ 50) ≤ S := by
  have hLargeTComparison := h.ten_pow_five_le_time
  have hS := h.hundred_mul_time_sq_le_lift_scale
  rw [Real.log_pow, Real.log_mul (by linarith [h.one_le_upper_endpoint]) (by nlinarith)]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.one_le_upper_endpoint]) (by linarith [h.hi_lt, h.two_le_window_lambda])
    rw [Real.log_mul (by norm_num) (by linarith [h.two_le_window_lambda])] at e
    linarith [h.log_lambda_le_time, Real.log_two_lt_d9]
  have hSp : 0 < S := by nlinarith
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]
    nlinarith
  have h4 := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith

theorem four_entropy_error_le_half_inv : 4 * entropyMismatchRadius (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have hLargeTComparison := h.ten_pow_five_le_time
  have hTargetNonzero : 0 < T := by linarith
  unfold entropyMismatchRadius
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hTargetNonzero.le]
      norm_num
    rw [e2]
    exact mul_le_mul_of_nonneg_right (by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            by bound
        _ = 2 := by simp) (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hFirstDerivedBound : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have hSecondDerivedBound : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by grind
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by ring
  linarith

theorem matrix_defect_le_complement : matrixDefectLogSum S ≤ (T ^ 4)⁻¹ := by
  unfold matrixDefectLogSum
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (by linarith [h.two_le]) 4) ((pow_le_pow_left₀ (by linarith [h.two_le]) h.time_le_lift_scale 4).trans (pow_le_pow_right₀ h.one_le_lift_scale (by norm_num)))

theorem inv_fourth_pow_le_quarter : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem inv_time_pow_le_inv_scale_pow : (T ^ exponentFinsupp c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.one_le_lift_scale]) c) (pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale])
    h.star_norm_le_prime_sub_one_mul (by unfold exponentFinsupp
                                         nlinarith))

end DivisorFiltrationData

end IndicatorLiftBounds

open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

theorem r5_coe {γ e N i μ} : (geometricIteration γ e N i μ : ℝ) = AdjacentProfileAveraging.geometricIteration (γ μ) e N i :=
  Real.coe_toNNReal _ (AdjacentProfileAveraging.theta_iterate_nonneg _ _ _ _)

namespace IntervalProfileBounds

theorem admissible_const_unit_profile {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) => a) :=
  by simp_all [HasBoundedPrimeDigitProfiles]

theorem theta_iterate_le_count_div_four {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (geometricIteration γ e N i μ : ℝ) ≤ N / 4 :=
  (r5_coe ..).trans_le (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)

/-- A measurable theta profile with the given input bound and vanishing tail is a bounded decreasing digit profile. -/
theorem bounded_theta_profile_of_vanish {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, geometricIteration γ e N i μ = 0) : IsBoundedDecreasingDigitProfile n (geometricIteration γ e N) :=
  ⟨fun i => (AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e N i).real_toNNReal,
    ⟨((N : ℝ) / 4).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (AdjacentProfileAveraging.theta_iterate_antitone he N i.le_succ), fun i hi => funext (hz i hi)⟩

theorem order_mul_log_prime_le_of_shift_data {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : ShiftData ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => by
  rw [← Real.log_pow]
  exact (Real.log_le_log (pow_pos (by exact_mod_cast P.2.pos) n) (by nlinarith [(hq ()).2 P hP, one_le_pow₀ (n := 20) hS])).trans (hq ()).1



theorem bounded_initial_indicator_ioc (j : ℕ) (lo hi : ℝ) : IsBoundedDecreasingDigitProfile j (initialIndicatorProfile j (Set.Ioc lo hi)) :=
  bounded_decreasing_step_profile le_rfl measurableSet_Ioc

end IntervalProfileBounds

namespace ThetaIterationBounds

theorem step_weight_le_one2 {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : adjacentProfileIncrement t lam μ ≤ 1 := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  linarith [min_le_left (1 : ℝ) (max μ 0 / t), div_nonneg (le_max_right μ 0) hl.le]

theorem measurable_step_weight (t lam : ℝ) : Measurable (adjacentProfileIncrement t lam) := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  fun_prop

theorem theta_iterate_bounded_digit_profile {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : IsBoundedDecreasingDigitProfile m (geometricIteration γ (1 / (2 * (B : ℝ))) r) :=
  IntervalProfileBounds.bounded_theta_profile_of_vanish hDigitWeightMeasurable hγ (by positivity) fun i hi μ => by
    simp only [geometricIteration, AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le (hγ μ) hB r (hm.trans hi), Real.toNNReal_zero]

theorem theta_profile_le_quarter_iterations {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ r / 4 :=
  IntervalProfileBounds.theta_iterate_le_count_div_four hγ he r i μ

theorem theta_profile_le_succ_add_pos_part (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ geometricIteration γ e r (i + 1) μ + max (γ μ) 0 :=by
  simp [r5_coe]
  exact AdjacentProfileAveraging.theta_iterate_le_succ_add_shift he r i

/-- The iterated profile is Lipschitz in the logarithmic coordinate with constant half the iteration count. -/
theorem theta_profile_log_lipschitz {t lam : ℝ} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(geometricIteration (adjacentProfileIncrement t lam) e r i μ : ℝ) - geometricIteration (adjacentProfileIncrement t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| :=by
  have hg : ∀ x, 0 < x → adjacentProfileIncrement t lam x = coordinateRenaming.valuationFiltrationPairingSum t lam x := fun x hx => by
    unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio coordinateRenaming.valuationFiltrationPairingSum
    grind
  simp [r5_coe]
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


theorem log_enlarged_window_le {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (hDigitCountMulLogYLe : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (hTwentyLogScaleLeZ : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z :=by
  have h6 : (6 : ℝ) ≤ n := by simp_all
  have l2 := Real.log_two_lt_d9
  have P := mul_nonneg (sub_nonneg.2 h6) (Real.log_nonneg (show (1 : ℝ) ≤ Y by exact_mod_cast hY))
  have hC := Real.log_le_log (by positivity) (show ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 by
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity), one_le_pow₀ (n := 20) hS])
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at hC
  push_cast at hC ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rcases max_cases (q : ℝ) ((2 * Y) ^ (n + 6)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith
  · rw [Real.log_pow, Real.log_mul two_ne_zero (by positivity)]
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
    geometricIteration γ e 1 = singleLevelDigitProfile fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  funext i μ
  cases i <;> simp [geometricIteration, singleLevelDigitProfile, AdjacentProfileAveraging.geometricIteration, AdjacentProfileAveraging.thetaSeries, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.forwardAverageProfile, AdjacentProfileAveraging.finPredSaturating, max_eq_right (neg_nonpos.mpr he)]

theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (hWeightUniformBound : ∀ μ, (g μ : ℝ) ≤ M) (hWeightBoundLeScale : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) => singleLevelDigitProfile g) := by
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simp_all, hP⟩ <;> simp only [singleLevelDigitProfile]
  · split_ifs
    exacts [hg, measurable_const]
  · aesop
  · simp
  · aesop
  · split_ifs
    exacts [(hWeightUniformBound μ).trans hWeightBoundLeScale, by positivity]

/-- The first theta weight is measurable, bounded above by one quarter and bounded below by one sixteenth on the specified window. -/
theorem first_theta_weight_bounds_on_window {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  refine ⟨by unfold triangularSlopeExpression
             fun_prop, fun μ => ?_, fun μ hμ => ?_⟩ <;>
    rw [Real.coe_toNNReal _ (by positivity)]
  · have : triangularSlopeExpression k (8 * l) μ ≤ 1 := by
      have e : μ * k / (8 * l) = μ / (8 * l) * k := by ring
      have e2 : 2 * μ / (8 * l) = 2 * (μ / (8 * l)) := by ring
      unfold triangularSlopeExpression
      rw [e, e2]
      rcases le_or_gt 0 μ with hμ | hμ
      · nlinarith [min_le_left 1 (μ / (8 * l) * k), div_nonneg hμ (by positivity : (0 : ℝ) ≤ 8 * l)]
      · nlinarith [min_le_right 1 (μ / (8 * l) * k), div_neg_of_neg_of_pos hμ (by positivity : (0 : ℝ) < 8 * l)]
    grind
  · obtain ⟨h1, h2⟩ := hμ
    have : min 1 (μ * k / (8 * l)) = 1 := min_eq_left (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
    have : 2 * μ / (8 * l) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]
                                         linarith
    have : 1 / 2 ≤ triangularSlopeExpression k (8 * l) μ := by unfold triangularSlopeExpression
                                                               linarith
    grind

/-- A sufficiently large window scale permits a count satisfying the lower size and step separation requirements. -/
theorem exists_count_of_large_window_scale {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hc : 1 ≤ S ^ c := one_le_pow₀ hS1
  have hk1 : (⌊S ^ (c + 1)⌋₊ : ℝ) ≤ S ^ (c + 1) := Nat.floor_le (by positivity)
  have hk : 99 * S ^ c < ⌊S ^ (c + 1)⌋₊ := by
    linarith [Nat.lt_floor_add_one (S ^ (c + 1)), mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ S ^ c), pow_succ S c]
  refine ⟨⌊S ^ (c + 1)⌋₊, by linarith, by linarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  calc ((⌊S ^ (c + 1)⌋₊ : ℝ) * S) ^ c * ⌊S ^ (c + 1)⌋₊ ≤ (S ^ (c + 1) * S) ^ c * S ^ (c + 1) := by gcongr
    _ = S ^ (c * c + 3 * c + 1) := by ring
    _ ≤ 8 * l := by
      linarith [(pow_le_pow_right₀ hS1 (by nlinarith : c * c + 3 * c + 1 ≤ c * c + 4 * c + 40)).trans hl,
        (by positivity : (0 : ℝ) ≤ S ^ (c * c + 3 * c + 1))]

/-- The amplified single-level construction has degree cost bounded by both the growth parameter and the enlarged logarithmic power. -/
theorem single_level_degree_cost_bounds {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (hDualCompSum : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (hWindowLengthBound : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hp : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ (by linarith) hm).trans hl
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

/-- A common enlarged modulus satisfies the shift conditions through order thirteen, the required separation bounds and a logarithmic size bound. -/
theorem exists_shift_modulus_through_thirteen {ω : PrimeWeightDistribution} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (hIntegralComparisonOrInputBound : Real.log S ≤ L) (hDualCompSum : 100 * L ≤ S) (hLocalComponentIdentity : (1 : ℝ) ≤ Y) (hLogYUpper : Real.log Y ≤ L)
    (hSupportedPrimesLeTwiceY : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (hMismatchOrLogBound : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, ShiftData ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT := Nat.le_ceil S
  have hT2 : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)]
  have hA : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith [one_le_pow₀ (n := 13) hY]
  have hB : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans (pow_le_pow_left₀ (by positivity) hT 40)
  have hPY : ∀ P ∈ ω.S, ∀ m ≤ 13, ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 := fun P hP m hm =>
    (pow_le_pow_left₀ (by positivity) (hSupportedPrimesLeTwiceY P hP) m).trans (pow_le_pow_right₀ hY hm)
  have hlog : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have h8 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.log_le_log (by positivity) hT2
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
    push_cast
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) :=
    ⟨q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40), by push_cast
                                            ring⟩
  have hQ0 : (0 : ℝ) < Q := by rw [hQ]
                               positivity
  refine ⟨Q, (Nat.cast_pos.mp hQ0).ne', fun m hm α => ⟨by rw [hQ]
                                                          linarith, fun P hP => ?_⟩, fun P hP => ?_,
    ?_, by rw [hQ]
           exact hlog⟩ <;> rw [hQ]
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hq)
    bound
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hq)
    bound
  · exact mul_le_mul_of_nonneg_left (hB.trans (le_mul_of_one_le_left (by positivity) hA)) (by positivity)

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- The special fiber single-digit filtration is transported through the core level slice map. -/
def singleDigitFiberSlice (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : DigitSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).levelSliceRel ((w.digits P).specialFiberSingleDigitFiltration γ e)

end ShuktaAnalyticData

/-- The weight is reduced by the nonnegative input divided by the count, with half the original weight as a lower bound. -/
def dampedDigitWeight (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

theorem bounded_grid_mono_range {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R S : ℝ} (h : IsBoundedGridFiltration y δ R) (hRS : R ≤ S) :
    IsBoundedGridFiltration y δ S := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem zero_bounded_grid_filtration {L : Type} [NormalizedCompleteValuedLattice L] {δ : ℝ} (hδ : 0 < δ) : IsBoundedGridFiltration (0 : ValuedFiltration L) δ 0 := by
  refine ⟨fun a => ?_, by simp [ValuedFiltration.zero_filtration_step], fun a ha => by simp [ValuedFiltration.zero_filtration_step, not_le.2 ha]⟩
  simp [ValuedFiltration.zero_filtration_step, mul_nonpos_iff, div_nonpos_iff, Int.ceil_le, hδ.le, not_le.2 hδ]

theorem mean_zero_filtration {L : Type} [NormalizedCompleteValuedLattice L] : (0 : ValuedFiltration L).slopeMoment = 0 := by
  have h := ValuedFiltration.slope_moment_box_add (0 : ValuedFiltration L) 0
  simp_all

/-- The multiplicative grid ratio at an index is the exponential of that index times the logarithmic spacing. -/
def IsScaledIntegral.gridRatioPower (g : IsScaledIntegral) (L : ℕ) : ℝ := Real.exp (L * g.η)

/-- The endpoint at a grid index is the base scale multiplied by the corresponding exponential ratio. -/
def IsScaledIntegral.gridEndpoint (g : IsScaledIntegral) (L : ℕ) : ℝ := g.β * g.gridRatioPower L

end

section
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
  exact_mod_cast (by unfold boxScale stepBandLimit
                     omega)

private lemma one_le_band_capacity (B₁ : ℕ) : (1 : ℝ) ≤ boxScale B₁ := by
  exact_mod_cast (by unfold boxScale
                     omega)

private lemma band_offset_nonneg (B₁ A a : ℕ) : 0 ≤ depthGridThreshold B₁ A a := by
  unfold depthGridThreshold profileHeightBound
  positivity

private lemma band_offset_mono (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    depthGridThreshold B₁ A a ≤ depthGridThreshold B₁ A b := by
  unfold depthGridThreshold profileHeightBound
  gcongr

private lemma level_extension_gadget_antitone_shift (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    exists_level_extension_gadget B₁ c' μ ≤ exists_level_extension_gadget B₁ c μ := by
  unfold exists_level_extension_gadget boxSuperlevelCount
  gcongr

private lemma scaled_exp_mono (g : IsScaledIntegral) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.log_step_pos.le)) g.base_scale_pos.le

private lemma level_gadget_le_initial_height (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y ≤ initialStepBoxHeight m A k a := (level_extension_gadget_antitone_shift _ (band_offset_mono _ _ (Nat.le_succ a)) y).trans
    (padded_count_antitone_mu _ _ hy)

/-- Shows that the step-box height profile is antitone in the grid index. -/
theorem StepBoxProfile.step_box_profile_antitone {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}
    (h : StepBoxUnionParams g L m A k wd r iA tileEnd) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (stepBoxProfile g L m A k wd (r α) (tileEnd α) a) := by
  have hr := mul_pos (by linarith [(h.scale_factor_mem_Icc α hα).1]) h.scale_parameter_pos
  intro i j hij
  simp [stepBoxProfile]
  split_ifs <;> first | omega | exact level_gadget_le_initial_height _ _ _ _ ((h.lower_scale_ratio_ge α hα).trans (div_le_div_of_nonneg_right (scaled_exp_mono g (by exact_mod_cast not_lt.mp ‹¬j < L›)) hr.le)) | exact padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right (scaled_exp_mono g (by simp_all)) hr.le)

/-- Approximates the level-extension gadget by depth divided by y up to an additive error of 6. -/
private lemma level_gadget_approx_depth_div {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) y / y ≤
        exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y ∧
      (exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y : ℝ) ≤
        depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) y / y + 6 := by
  have hB : 2 ≤ stepBandLimit m := by unfold stepBandLimit
                                      omega
  have h1 := depth_le_mul_padded_count hB (band_offset_nonneg (stepBandLimit m) A (a + 1)) hy
  have h2 := mul_padded_count_le_depth_add_six hB (band_offset_nonneg (stepBandLimit m) A (a + 1)) hy
  exact ⟨by rw [div_le_iff₀ hy]
            linarith, by rw [← sub_le_iff_le_add, le_div_iff₀ hy]
                         linarith⟩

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
  have := h.one_le_lower_index
  show stepBoxProfile g L m A k wd (r α) (tileEnd α) a 0 = _
  unfold stepBoxProfile
  aesop

theorem step_box_profile_eq_one_on_tile {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < tileEnd α) :
    stepBoxProfile g L m A k wd (r α) (tileEnd α) a i = 1 := by
  have := h.tiles α hα
  have hr0 : 0 < r α := by linarith [(h.scale_factor_mem_Icc α hα).1]
  have hTransportedMembership := h.scale_parameter_pos
  have hmw := band_capacity_le_mesh h.m_ge
  have := (h.lower_level_le α hα).trans (scaled_exp_mono g (by simp_all : (iA α : ℝ) ≤ i))
  unfold stepBoxProfile
  simp only [show ¬ i < L by omega, hi']
  apply padded_count_eq_one_of_mu_ge (band_offset_nonneg _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 hTransportedMembership)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le hTransportedMembership.le),
    mul_nonneg (sub_nonneg.2 ((h.scale_factor_mem_Icc α hα).2)) (mul_nonneg hTransportedMembership.le (Nat.cast_nonneg (α := ℝ) m))]

theorem initial_step_box_height_le_two_mul (a : ℕ) (ha : a < A) : initialStepBoxHeight m A k a ≤ 2 * m := by
  have := h.k_pos
  have := fiber_step_budget_le_node_budget (B₁ := stepBandLimit m) (band_offset_nonneg (stepBandLimit m) A a)
    (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))
  have := band_capacity_le_mesh h.m_ge
  have : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (initialStepBoxHeight m A k a : ℝ) ≤ 2 * m := by unfold initialStepBoxHeight
                                                          linarith
  exact_mod_cast this

theorem measurable_scaled_depth_ratio (α a : ℕ) : Measurable (scaledDepthRatio m A wd (r α) a) := by
  have hmono : Monotone (depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))) :=
    depth_monotone_mu (by bound) (band_offset_nonneg _ _ _)
  have hWeightedIntegrandEstimate : Measurable fun μ : ℝ => μ / (r α * wd) := by fun_prop
  exact (hmono.measurable.comp hWeightedIntegrandEstimate).div hWeightedIntegrandEstimate

/-- Bounds the scaled depth ratio between zero and min(m, m * wd / mu). -/
theorem scaled_depth_ratio_bounds {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ) :
    0 ≤ scaledDepthRatio m A wd (r α) a μ ∧ scaledDepthRatio m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have hCutoffComparison := (h.scale_factor_mem_Icc α hα).2
  have hTransportedMembership := h.scale_parameter_pos
  have hy := div_pos hμ0 hrw
  have hmw := band_capacity_le_mesh h.m_ge
  have hBandCapGeOne := one_le_band_capacity (stepBandLimit m)
  have hDenominatorCondition : 0 ≤ depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have hDepthIdentity := depth_le_scaled_min_div_eight (m := (boxScale (stepBandLimit m) : ℝ)) (c := depthGridThreshold (stepBandLimit m) A (a + 1))
    (by linarith) hy
  have hMinimizerCondition := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ boxScale (stepBandLimit m))
  have hRankProfileEq := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ boxScale (stepBandLimit m))
  unfold scaledDepthRatio
  generalize depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))
    (μ / (r α * wd)) = D at hDenominatorCondition hDepthIdentity ⊢
  refine ⟨div_nonneg hDenominatorCondition hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_nonneg (Nat.cast_nonneg m) hTransportedMembership.le]

/-- Shows that the scaled depth ratio increases by at most 10 when mu increases. -/
theorem scaled_depth_ratio_almost_antitone {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : scaledDepthRatio m A wd (r α) a μ' ≤ scaledDepthRatio m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have h1 := (level_gadget_approx_depth_div h.m_ge A a (div_pos (hμ0.trans_le hμμ') hrw)).1
  have h2 := (level_gadget_approx_depth_div h.m_ge A a (div_pos hμ0 hrw)).2
  have h3 : (exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold scaledDepthRatio
  linarith

/-- Shows that mu times the scaled depth ratio is monotone increasing above the lower grid endpoint. -/
theorem mul_scaled_depth_ratio_mono {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * scaledDepthRatio m A wd (r α) a μ ≤ μ' * scaledDepthRatio m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * scaledDepthRatio m A wd (r α) a ν =
      r α * wd * depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    unfold scaledDepthRatio
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (depth_monotone_mu (by bound)
    (band_offset_nonneg _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

/-- Bounds the scaled depth ratio above by the equivariant limit profile on the active interval. -/
theorem scaled_depth_ratio_le_limit_profile {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    scaledDepthRatio m A wd (r α) a μ ≤ (stepBoxLimitData h α a hα).limitRankIntegrand μ := by
  classical
  obtain ⟨hrw, hμ0, hLineNormSqIneq⟩ := scaled_ratio_pos_and_ge h hα hμ
  obtain ⟨-, hTileStartLeEnd, hTK⟩ := h.tiles α hα
  have hL := h.one_le_lower_index
  have hF := (level_gadget_approx_depth_div h.m_ge A a (div_pos hμ0 hrw)).1
  have htop := hμ'.trans_eq (h.top_eq α hα)
  have hBetaLtMu := (lt_mul_of_one_lt_right g.base_scale_pos
    (Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast hL) g.log_step_pos))).trans_le hμ
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := by aesop
  have hspec := Nat.find_spec hex
  have hTimeIndexBound := Nat.find_min' hex htop
  have hMinimizerCondition : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := by simp_all
  generalize Nat.find hex = n₀ at hspec hTimeIndexBound hMinimizerCondition
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have hUniformPointwiseBound := not_le.mp (hMinimizerCondition i₀ (by omega))
  have hIndexLtGridTop : i₀ < g.K := by omega
  have hmem : μ ∈ g.encodedInput i₀ := ⟨hUniformPointwiseBound, (by simp_all)⟩
  have hft : (stepBoxLimitData h α a hα).limitRankIntegrand μ = (stepBoxProfile g L m A k wd (r α) (tileEnd α) a i₀ : ℝ) := by
    simp only [EquivariantLimitData.limitRankIntegrand, stepBoxLimitData, not_le.mpr hBetaLtMu, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp_all
    · intro j _ hj
      rw [Set.indicator_of_notMem (Set.disjoint_right.mp (g.disjoint_log_grid_intervals hj) hmem), mul_zero]
    simp_all
  rw [hft]
  refine hF.trans ?_
  exact_mod_cast (by
    have IsEligiblePermMatch : i₀ < tileEnd α := by omega
    unfold stepBoxProfile
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact level_gadget_le_initial_height m A k a hLineNormSqIneq
    · simp only [hi, IsEligiblePermMatch, ↓reduceIte]
      exact padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hUniformPointwiseBound.le hrw.le))

end
end ShuktaAnalysis
end
open scoped NNReal BigOperators
noncomputable section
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
  let d a b := digitWeightPairing p (restrictToDigitInterval p a) (restrictToDigitInterval p b)
  let P (a b : Profile) := ∑ m ∈ Finset.range n, d (a m) (b m)
  let c := (N'.card : ℝ)⁻¹
  let E := 10 * M ^ 2 * (c + δ)
  have ht0 := h.interval_scale_pos
  have hq : ↑q = t := Real.coe_toNNReal _ ht0.le
  have hn0 : n - 1 < n := by
    have := PointwiseShiftProfile.cutoff_le_total_depth (pointwise_shift_conditions_of_profile h one_pos)
    omega
  have point {μ} (hm : μ ∈ I) := pointwise_shift_conditions_of_profile h (projective_grid_center_pos hw hm)
  have coe {μ} (hm : μ ∈ I) m := coe_shift_digit_profiles_eq_pointwise h (projective_grid_center_pos hw hm) m
  have inter m {μ} (hm : μ ∈ I) := digit_profile_pairs_interlace h m (projective_grid_center_pos hw hm)
  obtain ⟨hA, hC, hU, hL⟩ := shift_envelopes_bounded_decreasing h
  obtain ⟨-, -, hR, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨hX, hY⟩ := shift_averages_bounded_decreasing h
  obtain ⟨hBt, hOt, hB, hT⟩ := scaled_and_augmented_profiles_bounded h
  obtain ⟨h1, h2, h3, h4⟩ := h.prefixAggregate
  have hO : IsBoundedDecreasingDigitProfile n om := ⟨h1, h2, h3, fun m hm ↦ h4 m ((cutoff_le_total_depth h).trans hm)⟩
  have hρ μ : ρ μ ≤ q := Real.toNNReal_le_toNNReal (min_le_right _ _)
  have hρeq {μ} (hm : μ ∈ I) : ↑(ρ μ) = min μ t :=
    Real.coe_toNNReal _ (le_min (projective_grid_center_pos hw hm).le ht0.le)
  have hρt : Bounded (fun _ ↦ ρ) t :=
    by aesop
  have hρμ μ (hm : μ ∈ I) : (ρ μ : ℝ) ≤ μ := by simp_all
  have hρm := (IsBoundedMeasurableWeight.asymptoticSlope t).1
  have hgap : Bounded gap 1 := by
    intro m μ hm
    obtain ⟨ha, hc, -⟩ := coe hm m
    erw [NNReal.coe_sub (inter m hm).1.1, ha, hc, ShiftedProfileRecurrence.p, add_sub_cancel_left]
    exact (matrix_defect_le_complement (point hm) m).trans (sub_le_self _ (point hm).capped_ratio_nonneg)
  have havg : Bounded (X - Y) 1 := by
    intro m μ hm
    obtain ⟨hx, hy⟩ := coe_shift_averages_eq_pointwise t lam e om m μ
    erw [NNReal.coe_sub (inter m hm).2.2.2.1, hx, hy]
    linarith [shift_average_gap_le_increment (point hm) m]
  have hc : 0 ≤ c := by positivity
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have bnd {f g z} (hz : 0 ≤ z) (hf : Bounded f z) (hg : Bounded g 1) : P f g ≤ z * M := by
    refine (Finset.sum_le_sum fun m _ ↦ (?_ : d (f m) (g m) ≤ z * Real.log p)).trans (by simp; nlinarith)
    rw [← ProjectiveNodeScores.log_digit_measure_real_univ]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (.of_forall fun μ ↦ ?_))
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, hz]
    nlinarith [hf m μ hμ, hg m μ hμ, (f m μ).2]
  have err {f g} (hf : Bounded f t) (hg : Bounded g 1) :
      4 * n * c * P f g + δ ≤ t * E := by
    have hm' : 4 * n * c * P f g ≤ 4 * M * c * (t * M) := by grw [bnd ht0.le hf hg, hn]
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
    by_contra! hm
    simp [ha.2.2.2 m hm] at hb
  let G m μ := min (q * (U m μ - L m μ)) (ρ μ)
  have env {m μ} (hm : μ ∈ I) (hlt : C m μ < A m μ) :
      q * L m μ + G m μ = q * U m μ := by
    obtain ⟨ha, hc, hx, -⟩ := coe hm m
    have hi := cutoff hA hlt
    obtain ⟨hu, hl, -⟩ := hx hi
    have hlt' := NNReal.coe_lt_coe.2 hlt
    rw [ha, hc, ShiftedProfileRecurrence.p] at hlt'
    have hLU : L m μ ≤ U m μ := by grind
    have hg : q * (U m μ - L m μ) ≤ ρ μ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hLU, hq, hu, hl, hρeq hm,
        ← short_scale_mul_ratio_eq_min h (projective_grid_center_pos hw hm)]
      exact mul_le_mul_of_nonneg_left (local_factor_eq_ratio_of_defect_pos (point hm) m hi (by linarith)).2 ht0.le
    simp only [G, min_eq_left hg, ← mul_add, add_tsub_cancel_of_le hLU]
  let u j := bif j then T else U
  let l j := bif j then R else L
  let a j := q • u j
  let b j := q • l j
  let g j m := bif j then ρ else G m
  obtain ⟨η, hη, hfix, hdist, hlift, hnon, hneg, hdef, htest⟩ :=
    exists_fourier_kernel_approximation exteriorLabel hw hN' hA hC (fun m μ hm ↦ (inter m hm).1)
      hE hδ a b g (fun j ↦ bounded_decreasing_profile_smul (by cases j <;> assumption) q)
      (fun j ↦ bounded_decreasing_profile_smul (by cases j <;> assumption) q)
      (fun
        | false, m => ⟨(measurable_const.mul ((hU.1 m).sub (hL.1 m))).min hρm,
            fun μ hm ↦ by simp [g, G, hρμ μ hm]⟩
        | true, _ => ⟨hρm, hρμ⟩)
      (fun j m μ hm hlt ↦ by
        cases j
        · exact (env hm hlt).le
        · have hi := cutoff hA hlt
          obtain ⟨-, -, hx, ha⟩ := coe hm m
          change q * R m μ + ρ μ ≤ q * T m μ
          simp [T, truncatedUpperRawProfile, hi]
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hq,
            (hx hi).2.2.2.2, ha hi.le, hρeq hm, ← short_scale_mul_ratio_eq_min h (projective_grid_center_pos hw hm)]
          simp only [a', c', ShiftedProfileRecurrence.p]
          linear_combination t * matrix_defect_le_complement (point hm) m)
      (fun
        | false => Or.inr fun m _ hm ↦
            (inter m hm).2.1.imp (mul_le_mul_right · q) (mul_le_mul_right · q)
        | true => Or.inl ⟨q, fun _ μ hm ↦ ⟨hρ μ, by
            change q ≤ q * T (n - 1) μ
            apply le_mul_of_one_le_right bot_le
            simp [T, truncatedUpperRawProfile, hn0]
            rw [← NNReal.coe_le_coe, (coe hm _).2.2.2 hn0.le, NNReal.coe_one, a']
            linarith [(point hm).weight_profile_nonneg (n - 1),
              (shift_bounds_interlace (point hm) (n - 1)).1]⟩⟩)
  obtain ⟨ζ, hζ, hfix', hdist', hlift', hnon', hneg', hdef', htest'⟩ :=
    exists_fourier_kernel_approximation exteriorLabel hw hN' hX hY (fun m μ hm ↦ (inter m hm).2.2.2)
      hE hδ (fun _ : Unit => scaledAugmentedProfile t om n) (fun _ ↦ scaledDigitProfile t om) (fun _ _ ↦ ρ)
      (fun _ ↦ hBt) (fun _ ↦ hOt) (fun _ _ ↦ ⟨hρm, hρμ⟩)
      (fun _ m μ _ hlt ↦ by
        simp only [scaledAugmentedProfile, ite_eq_left (cutoff hX hlt), mul_add, mul_one]
        bound)
      (fun _ ↦ Or.inl ⟨q, fun _ μ _ ↦ ⟨hρ μ, by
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
      simp only [I, d, digitWeightPairing, ← integral_indicator measurable_set_digit_interval]
      congr 1
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp [restrictToDigitInterval, hμ, positivePartWeight, (projective_grid_center_pos hw hμ).le]
        exact .inl (NNReal.coe_sub (hab i μ hμ)).symm
      · simp [restrictToDigitInterval, hμ]
  have mom := moment (fun m μ hm ↦ (inter m hm).1.1)
  have sliceScale a b : d (q • a) b = t * d a b := by
    simp only [d, digitWeightPairing, ← hq, ← integral_const_mul]
    congr 1
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, mul_assoc]
  have pairScale j : P (a j + b j) C = t * P (u j + l j) C := by
    simp only [P, Finset.mul_sum, ← sliceScale, a, b, ← smul_add, Pi.smul_apply]
  have gapPair j :
      P (b j + g j) gap = t * P (bif j then R else U) gap + (bif j then P (g j) gap else 0) := by
    cases j
    all_goals
      simp only [cond, add_zero, P, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      funext m
      rw [← sliceScale]
    · simp only [d, digitWeightPairing]
      congr 1
      funext μ
      by_cases hm : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem hm, ← NNReal.coe_mul]
        congr 1
        exact mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun hz ↦ env hm (tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 hz)))
      · simp [restrictToDigitInterval, hm]
    · change d (q • R m + ρ) _ = _
      simpa only [d, restrict_digit_interval_add] using! digit_weight_pairing_add_left
        (digit_weight_restrict_profile_sub hA hC m) (digit_weight_restrict_profile (bounded_decreasing_profile_smul hR q) m)
        (digit_weight_restrict_of_bounded hρm q hρ)
  let score j := P (a j + b j) C + P (b j + g j) gap - 4 * n * c * P (g j) gap
  have nodes {N : Finset (OnePoint (ZMod p))} {e : _ ↪ _} {z z' : _ → W.M.F} {ξ : FrobeniusFamilyFiltration p W.M} (hz : ∀ v ∈ N, z (e v) = z' (e v)) :
      CompletedFamilyFiltration.divisorDegree (N.map e) z ξ = CompletedFamilyFiltration.divisorDegree (N.map e) z' ξ := by
    simp only [CompletedFamilyFiltration.divisorDegree, Finset.sum_map]
    exact congrArg (· - _) (Finset.sum_congr rfl fun v hv ↦ by rw [hz v hv])
  have hlong := congrArg (· * E) h.long_scale_eq_count_mul_short
  refine ⟨⟨⟨η, hη, hfix, fun s ↦ (hdist s).trans (hDist hgap), hlift, hnon, hneg, hdef⟩,
    ⟨ζ, hζ, hfix', fun s ↦ (hdist' s).trans (hDist havg), hlift', hnon', hneg', hdef'⟩, ?_, ?_, ?_⟩⟩
  · intro s hs l r hf
    have key := htest {s} (by simpa) (fun _ ↦ true) (fun _ ↦ l) (fun _ ↦ r) (by simpa)
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · change t * (P (T + R) C + P R gap) - t * E ≤ score true - J A C - δ
      dsimp only [score]
      rw [pairScale, gapPair, mom]
      linarith! only [err hρt hgap, pairing_capped_weight_gap_eq_linear (p := p) hw h]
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
        mul_le_mul_of_nonneg_left (err (f := G)
          (fun _ μ _ ↦ hq ▸ NNReal.coe_le_coe.2 ((min_le_right _ _).trans (hρ μ))) hgap) (Nat.cast_nonneg k)]
    · refine nodes fun v hv ↦ ?_
      simpa only [ProjectiveDigit.invFun_prime_field_point_apply] using! smulBox hU hL (hf v hv)
  · refine le_trans ?_ ((htest' N hN (fun _ ↦ ()) l r hf).trans_eq ?_)
    · simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      change _ ≤ _ - J X Y - _
      rw [moment (a := X) (b := Y) (fun m μ hm ↦ (inter m hm).2.2.2.1)]
      linarith! only [hlong, eventually_le_rank_bound (p := p) hw h,
        mul_le_mul_of_nonneg_left (err hρt havg) (Nat.cast_nonneg k)]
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
    projectiveConv p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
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
