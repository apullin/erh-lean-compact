module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Windows.InterpolationScales
public import Mathlib

/-! Controls residue probabilities and entropy errors for shifted integral basis sampling boxes in the short-window triple construction. -/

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
end
end
