module

public import Mathlib

/-! Shifted profile recurrences, theta iterations and adjacent profile averaging: the real-analytic estimates behind quartic smoothing of digit profiles. -/

section
@[expose] public section

namespace ShuktaAnalysis




open Real MeasureTheory Filter



end ShuktaAnalysis
namespace ShuktaAnalysis.LaplaceTails

open Real MeasureTheory Filter Topology










end ShuktaAnalysis.LaplaceTails
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology LaplaceTails







open Real MeasureTheory Filter Topology





open Real MeasureTheory Filter

section WeightedPrimeEstimates

variable {Γ} [Fintype Γ]





end WeightedPrimeEstimates

section Frobenius





end Frobenius

section Weighted




end Weighted

open Filter Ideal Topology Asymptotics










end ShuktaAnalysis
namespace ShuktaAnalysis

open Filter Ideal UniqueFactorizationMonoid


















end ShuktaAnalysis
namespace ShuktaAnalysis

open Filter Ideal












open Real MeasureTheory Filter Topology Set


















end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.AdjacentProfileAveraging

def finPredSaturating (γ : ℝ) (om : ℕ → ℝ) i := if i = 0 then om 0 + max γ 0 else om (i - 1)

/-- Takes a clipped average with the preceding profile value, using the boundary increment at index zero. -/
def backwardAverageProfile (γ e : ℝ) (om : ℕ → ℝ) i := max ((finPredSaturating γ om i + om i) / 2 - e) 0

/-- Takes the positive part of the mean of each profile value and its successor after subtracting the error. -/
def forwardAverageProfile (e : ℝ) (om : ℕ → ℝ) i := max ((om i + om (i + 1)) / 2 - e) 0

def thetaSeries (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i ↦ (backwardAverageProfile γ e om i + forwardAverageProfile e om i) / 2

def geometricIteration (γ e : ℝ) N := (thetaSeries γ e)^[N] 0

end ShuktaAnalysis.AdjacentProfileAveraging
namespace ShuktaAnalysis






namespace TripleWindowEstimates







open Real


end TripleWindowEstimates
end ShuktaAnalysis
namespace ShuktaAnalysis.ShiftedProfileRecurrence

variable (e al longScaleRatio : ℝ) (ω : ℕ → ℝ) (n : ℕ)

/-- Shifts one half by the prescribed error. -/
def halfPlusError := 1 / 2 + e

def restrictedIdentityWeight := 2 * al - 1 - 2 * longScaleRatio

/-- Caps one minus the capped ratio plus the positive scale ratio at one half. -/
def initialShiftCap := min (1 / 2) (1 - al + longScaleRatio)

def T : ℕ → ℝ
  | 0 => min (initialShiftCap al longScaleRatio) (ω 0 + 1 - halfPlusError e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - halfPlusError e)) (T i + ω i + ω (i + 1) - 2 * e))

def localScaleFactor i := if al - longScaleRatio < T e al longScaleRatio ω i then T e al longScaleRatio ω i else min (T e al longScaleRatio ω i) longScaleRatio

def matrixDefectLogSum i := T e al longScaleRatio ω i - localScaleFactor e al longScaleRatio ω i

def q i := localScaleFactor e al longScaleRatio ω i + ∑ l ∈ Finset.Ioo i n, (T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l)

def p i := q e al longScaleRatio ω n i + matrixDefectLogSum e al longScaleRatio ω i

def a' i := ω i + 1 + q e al longScaleRatio ω n i

def c' i := ω i + p e al longScaleRatio ω n i

def slopeMoment i := (a' e al longScaleRatio ω n (i + 1) + c' e al longScaleRatio ω n i) / 2

/-- Keeps the initial upper profile value and clips subsequent values at the preceding interlacing midpoint. -/
def upperInterlacedProfile : ℕ → ℝ
  | 0 => a' e al longScaleRatio ω n 0
  | i + 1 => min (a' e al longScaleRatio ω n (i + 1)) (slopeMoment e al longScaleRatio ω n i)

/-- Takes the maximum of the lower profile and its interlacing midpoint at each index. -/
def lowerInterlacedProfile i := max (c' e al longScaleRatio ω n i) (slopeMoment e al longScaleRatio ω n i)

/-- Evaluates the backward clipped average with the increment from the two scale ratios. -/
def backwardShiftAverage (i : ℕ) := AdjacentProfileAveraging.backwardAverageProfile (restrictedIdentityWeight al longScaleRatio) e ω i

/-- Evaluates the forward clipped average at the given index. -/
def forwardShiftAverage (i : ℕ) := AdjacentProfileAveraging.forwardAverageProfile e ω i

/-- Adds the upper shift, backward clipped average, and selected local scale factor. -/
def upperShiftEnvelope (i : ℕ) := p e al longScaleRatio ω n i + backwardShiftAverage e al longScaleRatio ω i + localScaleFactor e al longScaleRatio ω i

/-- Adds the lower shift and forward clipped average and subtracts the selected local scale factor. -/
def lowerShiftEnvelope (i : ℕ) := q e al longScaleRatio ω n i + forwardShiftAverage e ω i - localScaleFactor e al longScaleRatio ω i

def d i := upperShiftEnvelope e al longScaleRatio ω n i - lowerShiftEnvelope e al longScaleRatio ω n i

structure IsAdmissible (i₀ : ℕ) : Prop where
  entropy_drop_pos : 0 < e
  error_le_scale_bound : e ≤ 1 / 4
  capped_ratio_nonneg : 0 ≤ al
  capped_ratio_le_one : al ≤ 1
  scale_ratio_pos : 0 < longScaleRatio
  weight_profile_nonneg : ∀ i, 0 ≤ ω i
  weight_profile_antitone : Antitone ω
  weight_profile_zero_tail : ∀ i, i₀ ≤ i → ω i = 0
  profile_le_succ_add_increment : ∀ i, ω i ≤ ω (i + 1) + max (restrictedIdentityWeight al longScaleRatio) 0
  depth_ge_cutoff_add_error_margin : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n

variable {e al longScaleRatio : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ}

section
open AdjacentProfileAveraging

theorem sq_max_zero_eq_mul (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  grind

theorem cutoff_add_three_le_depth (h : IsAdmissible e al longScaleRatio ω n i₀) : i₀ + 3 ≤ n := by
  exact_mod_cast (by linarith [h.depth_ge_cutoff_add_error_margin, one_div_pos.2 (mul_pos two_pos h.entropy_drop_pos)] : (i₀ : ℝ) + 3 ≤ n)


theorem shift_budget_nonneg (h : IsAdmissible e al longScaleRatio ω n i₀) i : 0 ≤ T e al longScaleRatio ω i := by
  cases i with
  | zero => exact le_min (le_min one_half_pos.le (by linarith [h.capped_ratio_le_one, h.scale_ratio_pos])) (by unfold halfPlusError
                                                                                                               linarith [h.weight_profile_nonneg 0, h.error_le_scale_bound])
  | succ i => exact le_max_left _ _

theorem shift_budget_succ_le (h : IsAdmissible e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω (i + 1) ≤ T e al longScaleRatio ω i :=
  max_le (shift_budget_nonneg h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem shift_budget_le_initial_cap (h : IsAdmissible e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ initialShiftCap al longScaleRatio :=
  (antitone_nat_of_succ_le (shift_budget_succ_le h) i.zero_le).trans (min_le_left _ _)

/-- The shift budget is decreasing and vanishes at and beyond one less than the depth. -/
theorem shift_budget_antitone_and_zero_tail (h : IsAdmissible e al longScaleRatio ω n i₀) :
    Antitone (T e al longScaleRatio ω) ∧ ∀ i, n - 1 ≤ i → T e al longScaleRatio ω i = 0 := by
  refine ⟨antitone_nat_of_succ_le (shift_budget_succ_le h), fun i hi ↦ ?_⟩
  have he := h.entropy_drop_pos
  have hT : ∀ k, T e al longScaleRatio ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
    intro k
    induction k with
    | zero => exact (shift_budget_le_initial_cap h _).trans ((min_le_left _ _).trans (by simp))
    | succ k ih =>
      have := h.weight_profile_zero_tail (i₀ + k) (by omega)
      have := h.weight_profile_zero_tail (i₀ + k + 1) (by omega)
      grind [T]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i₀ ≤ i by have := cutoff_add_three_le_depth h
                                                             omega)
  have : (n : ℝ) ≤ i₀ + k + 1 := by norm_cast
                                    omega
  have := (div_le_iff₀ (mul_pos two_pos he)).1 (by linarith [h.depth_ge_cutoff_add_error_margin] : 1 / (2 * e) ≤ k)
  exact le_antisymm ((hT k).trans (max_le le_rfl (by linarith))) (shift_budget_nonneg h _)

theorem local_scale_factor_nonneg (h : IsAdmissible e al longScaleRatio ω n i₀) i : 0 ≤ localScaleFactor e al longScaleRatio ω i := by
  unfold localScaleFactor
  split_ifs <;> simp [shift_budget_nonneg h i, h.scale_ratio_pos.le]

theorem local_scale_factor_le_shift_budget i : localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  unfold localScaleFactor
  aesop

theorem lower_shift_eq_factor_add_succ (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    q e al longScaleRatio ω n i = localScaleFactor e al longScaleRatio ω i + T e al longScaleRatio ω (i + 1) + q e al longScaleRatio ω n (i + 1) := by
  simp [q, ← Finset.Ico_add_one_left_eq_Ioo]
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    ring
  · have := (shift_budget_antitone_and_zero_tail h).2 (i + 1) (by omega)
    have := local_scale_factor_nonneg h (i + 1)
    have := @local_scale_factor_le_shift_budget e al longScaleRatio ω (i + 1)
    rw [Finset.Ico_eq_empty_of_le hi, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    linarith

/-- The boundary-adjusted predecessor is above the following weight and differs from the current weight by at most the positive increment. -/
theorem predecessor_weight_bounds (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    ω (i + 1) ≤ finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i ∧
      finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 := by
  unfold finPredSaturating
  split_ifs with hi
  · subst hi
    constructor <;> linarith [h.weight_profile_antitone (0 + 1).zero_le, le_max_right (restrictedIdentityWeight al longScaleRatio) 0]
  · have := h.profile_le_succ_add_increment (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact ⟨h.weight_profile_antitone (by omega), by linarith⟩

theorem matrix_defect_le_complement (h : IsAdmissible e al longScaleRatio ω n i₀) i : matrixDefectLogSum e al longScaleRatio ω i ≤ 1 - al := by
  have := (shift_budget_le_initial_cap h i).trans (min_le_right _ _)
  have := h.capped_ratio_le_one
  unfold matrixDefectLogSum localScaleFactor
  grind

theorem forward_shift_average_interlaces (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    forwardShiftAverage e ω i ≤ backwardShiftAverage e al longScaleRatio ω i ∧ backwardShiftAverage e al longScaleRatio ω (i + 1) ≤ forwardShiftAverage e ω i :=
  ⟨max_le_max (by linarith [(predecessor_weight_bounds h i).1]) le_rfl, le_rfl⟩

theorem shift_average_gap_le_increment (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 ∧ max (restrictedIdentityWeight al longScaleRatio) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold restrictedIdentityWeight
                         linarith [h.capped_ratio_le_one, h.scale_ratio_pos]) zero_le_one⟩
  have := (predecessor_weight_bounds h i).2
  have := h.profile_le_succ_add_increment i
  exact (max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) (by simp))

/-- The lower and upper shifts are ordered between zero and the depth and interlace at successive indices. -/
theorem shift_bounds_interlace (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    0 ≤ q e al longScaleRatio ω n i ∧ q e al longScaleRatio ω n i ≤ p e al longScaleRatio ω n i ∧ p e al longScaleRatio ω n i ≤ n ∧
      p e al longScaleRatio ω n (i + 1) ≤ q e al longScaleRatio ω n i := by
  have hL := local_scale_factor_nonneg h
  have hLT := @local_scale_factor_le_shift_budget e al longScaleRatio ω
  have hT l := (shift_budget_le_initial_cap h l).trans (min_le_left _ _)
  refine ⟨add_nonneg (hL i) (Finset.sum_nonneg fun m _ ↦ add_nonneg (shift_budget_nonneg h m) (hL m)), by unfold p matrixDefectLogSum
                                                                                                          simp_all, ?_, by rw [lower_shift_eq_factor_add_succ h i]
                                                                                                                           unfold p matrixDefectLogSum
                                                                                                                           grind⟩
  have := (Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l ↦ T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) 1 fun l _ ↦ by grind).trans_eq (nsmul_one _)
  have : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by have := cutoff_add_three_le_depth h
                                                   norm_cast
                                                   rw [Nat.card_Ioo]
                                                   omega
  unfold p q matrixDefectLogSum
  grind

/-- The sum pairing the clipped averages with the original weights and boundary terms equals the sum of their squares. -/
theorem sum_shift_average_pairings_eq_squares (h : IsAdmissible e al longScaleRatio ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * halfPlusError e) * forwardShiftAverage e ω i +
        (ω i + al - longScaleRatio - halfPlusError e) * (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i)) =
      ∑ i ∈ Finset.range n, (backwardShiftAverage e al longScaleRatio ω i ^ 2 + forwardShiftAverage e ω i ^ 2) := by
  have he := h.entropy_drop_pos
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i, g i = backwardShiftAverage e al longScaleRatio ω i * ((finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i - restrictedIdentityWeight al longScaleRatio) / 2) := by aesop
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  trans g n - g 0
  · rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hg, backwardShiftAverage, forwardShiftAverage, backwardAverageProfile, forwardAverageProfile, sq_max_zero_eq_mul, finPredSaturating, halfPlusError, restrictedIdentityWeight]
    ring
  have hn := cutoff_add_three_le_depth h
  have : backwardShiftAverage e al longScaleRatio ω n = 0 := max_eq_right (by simp [finPredSaturating, show n ≠ 0 by omega, h.weight_profile_zero_tail n (by omega), h.weight_profile_zero_tail (n - 1) (by omega)]
                                                                              linarith)
  rw [hg, hg, this, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero]
  rcases le_or_gt 0 (restrictedIdentityWeight al longScaleRatio) with hr | hr
  · simp [finPredSaturating, max_eq_left hr]
  have := (monotone_nat_of_le_succ (fun j ↦ by linarith [h.profile_le_succ_add_increment j, max_eq_right hr.le]) i₀.zero_le).trans_eq (h.weight_profile_zero_tail i₀ le_rfl)
  exact .inl (max_eq_right (by simp [finPredSaturating, max_eq_right hr.le]
                               linarith))

end
namespace InterlacingIdentities

theorem scale_le_size_bound (h : IsAdmissible e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ (1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2 :=
  ((shift_budget_antitone_and_zero_tail h).1 i.zero_le).trans <| (min_le_left _ _).trans <| by
    simp [initialShiftCap, restrictedIdentityWeight, max_def]
    bound

theorem shift_budget_succ (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    T e al longScaleRatio ω (i + 1) = max 0 (min (T e al longScaleRatio ω i) (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e)) := by
  have := scale_le_size_bound h i
  have := h.profile_le_succ_add_increment i
  simp only [T, halfPlusError]
  grind

theorem local_scale_factor_mem_Icc (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    0 ≤ localScaleFactor e al longScaleRatio ω i ∧ localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  unfold localScaleFactor
  split_ifs <;> simp [shift_budget_nonneg h i, h.scale_ratio_pos.le]

theorem lower_shift_zero_of_budget_zero (h : IsAdmissible e al longScaleRatio ω n i₀) {j} (hj : T e al longScaleRatio ω j = 0) : q e al longScaleRatio ω n j = 0 := by
  have hz := fun l (hl : j ≤ l) ↦ ((shift_budget_antitone_and_zero_tail h).1 hl).trans hj.le
  refine le_antisymm (add_nonpos ((local_scale_factor_le_shift_budget j).trans hj.le) (Finset.sum_nonpos fun l hl ↦ ?_)) (shift_bounds_interlace h j).1
  have := hz l (Finset.mem_Ioo.1 hl).1.le
  exact add_nonpos this ((local_scale_factor_le_shift_budget l).trans this)

theorem degree_realization_endpoint_identity (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    slopeMoment e al longScaleRatio ω n i = q e al longScaleRatio ω n (i + 1) + T e al longScaleRatio ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al longScaleRatio ω i - T e al longScaleRatio ω (i + 1)) / 2 := by
  unfold slopeMoment a' c' p matrixDefectLogSum
  rw [lower_shift_eq_factor_add_succ h i]
  ring

theorem lower_interlaced_eq_midpoint (h : IsAdmissible e al longScaleRatio ω n i₀) i : lowerInterlacedProfile e al longScaleRatio ω n i = slopeMoment e al longScaleRatio ω n i ∧ upperInterlacedProfile e al longScaleRatio ω n (i + 1) = slopeMoment e al longScaleRatio ω n i := by
  have := scale_le_size_bound h i
  have := scale_le_size_bound h (i + 1)
  have := h.profile_le_succ_add_increment i
  have := lower_shift_eq_factor_add_succ h i
  simp [lowerInterlacedProfile, upperInterlacedProfile, slopeMoment, a', c', p, matrixDefectLogSum]
  grind

theorem midpoint_sub_half_error_eq_lower (h : IsAdmissible e al longScaleRatio ω n i₀) (i : ℕ) :
    max (slopeMoment e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  have := shift_budget_succ h i
  have := shift_budget_nonneg h i
  have := (shift_bounds_interlace h (i + 1)).1
  rw [degree_realization_endpoint_identity h i]
  unfold lowerShiftEnvelope forwardShiftAverage AdjacentProfileAveraging.forwardAverageProfile halfPlusError
  rw [lower_shift_eq_factor_add_succ h i]
  rcases (shift_budget_nonneg h (i + 1)).eq_or_lt with h0 | h0
  on_goal 1 => rw [lower_shift_zero_of_budget_zero h h0.symm]
  all_goals simp only [max_def, min_def] at *
            split_ifs at * <;> linarith

/-- The clipped profile gap equals the sum of the defect and average increment, with the selected scale determined whenever the defect is positive. -/
theorem profile_gap_clipping_identity (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    max (2 * min (d e al longScaleRatio ω n i) al - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
        matrixDefectLogSum e al longScaleRatio ω i + (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i) ∧
      (0 < matrixDefectLogSum e al longScaleRatio ω i → localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al) := by
  have := scale_le_size_bound h i
  have := (shift_average_gap_le_increment h i).1
  have := h.capped_ratio_le_one
  rcases (sub_nonneg.mpr (forward_shift_average_interlaces h i).1).eq_or_lt with h0 | h0
  on_goal 2 =>
    have : T e al longScaleRatio ω i = 1 - al + longScaleRatio := by
      have hw : restrictedIdentityWeight al longScaleRatio = 2 * al - 1 - 2 * longScaleRatio := rfl
      have hP := (lt_max_iff.1 ((le_max_right _ _).trans_lt (sub_pos.1 h0))).resolve_right (lt_irrefl 0)
      have hg : 0 < restrictedIdentityWeight al longScaleRatio := by
        grind
      have key : ∀ l ≤ i, T e al longScaleRatio ω l = 1 - al + longScaleRatio := by
        intro l hl
        induction l with
        | zero =>
          have : initialShiftCap al longScaleRatio = 1 - al + longScaleRatio := min_eq_right (by linarith)
          simp only [T, this, halfPlusError]
          refine min_eq_left ?_
          rcases i with _ | j
          · simp [AdjacentProfileAveraging.finPredSaturating, max_eq_left hg.le] at hP
            linarith
          · simp [AdjacentProfileAveraging.finPredSaturating] at hP
            linarith [h.weight_profile_antitone j.zero_le, h.weight_profile_antitone (j + 1).zero_le]
        | succ l ih =>
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp [AdjacentProfileAveraging.finPredSaturating] at hP
          rw [shift_budget_succ h l, ih (by omega), min_eq_left (by linarith [h.weight_profile_antitone (show l ≤ j by omega), h.weight_profile_antitone (show l + 1 ≤ j + 1 by omega)]), max_eq_right (by linarith [h.scale_ratio_pos])]
      simp_all
  all_goals simp only [d, upperShiftEnvelope, lowerShiftEnvelope, p, matrixDefectLogSum, localScaleFactor, restrictedIdentityWeight, min_def, max_def] at *
            split_ifs at * <;> exact ⟨by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

end InterlacingIdentities

open InterlacingIdentities

/-- Above one half, the lower interlaced profile lies between the current and following upper profile values. -/
theorem interlaced_profiles_order (h : IsAdmissible e al longScaleRatio ω n i₀) i (hi : i < n) :
    1 / 2 ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧ 1 / 2 ≤ lowerInterlacedProfile e al longScaleRatio ω n i ∧ lowerInterlacedProfile e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧
      upperInterlacedProfile e al longScaleRatio ω n (i + 1) ≤ lowerInterlacedProfile e al longScaleRatio ω n i := by
  obtain ⟨hL, hU⟩ := lower_interlaced_eq_midpoint h i
  have hm : 1 / 2 ≤ slopeMoment e al longScaleRatio ω n i := by
    rw [degree_realization_endpoint_identity h i]
    linarith [(shift_bounds_interlace h (i + 1)).1, shift_budget_nonneg h (i + 1), shift_budget_succ_le h i, h.weight_profile_nonneg i, h.weight_profile_nonneg (i + 1)]
  have hXY : slopeMoment e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i := by
    rcases i with _ | j
    · show _ ≤ ω 0 + 1 + q e al longScaleRatio ω n 0
      rw [degree_realization_endpoint_identity h 0, lower_shift_eq_factor_add_succ h 0]
      linarith [(local_scale_factor_mem_Icc h 0).1, shift_budget_nonneg h (0 + 1), scale_le_size_bound h 0, le_max_right (restrictedIdentityWeight al longScaleRatio) 0, h.weight_profile_antitone (Nat.zero_le (0 + 1))]
    · rw [(lower_interlaced_eq_midpoint h j).2, degree_realization_endpoint_identity h j, degree_realization_endpoint_identity h (j + 1), lower_shift_eq_factor_add_succ h (j + 1)]
      linarith [(local_scale_factor_mem_Icc h (j + 1)).1, shift_budget_nonneg h j, shift_budget_nonneg h (j + 1 + 1), h.weight_profile_antitone (show j ≤ j + 1 + 1 by omega)]
  grind

theorem upper_interlaced_at_depth (h : IsAdmissible e al longScaleRatio ω n i₀) : upperInterlacedProfile e al longScaleRatio ω n n = 1 / 2 := by
  have := cutoff_add_three_le_depth h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz := (shift_budget_antitone_and_zero_tail h).2
  have hT := hz (m + 1) (by omega)
  rw [(lower_interlaced_eq_midpoint h m).2, degree_realization_endpoint_identity h m, hz m (by omega), hT, lower_shift_zero_of_budget_zero h hT, h.weight_profile_zero_tail m (by omega),
    h.weight_profile_zero_tail (m + 1) (by omega)]
  norm_num

/-- Subtracting the shifted half and taking the positive part recovers the upper and lower shift envelopes. -/
theorem interlaced_sub_error_eq_envelopes (h : IsAdmissible e al longScaleRatio ω n i₀) i (hi : i < n) :
    max (upperInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = upperShiftEnvelope e al longScaleRatio ω n i ∧ max (lowerInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  refine ⟨?_, by rw [(lower_interlaced_eq_midpoint h i).1]
                 exact midpoint_sub_half_error_eq_lower h i⟩
  rcases i with _ | j
  · have := (shift_bounds_interlace h 0).1
    have := h.weight_profile_nonneg 0
    have := h.error_le_scale_bound
    simp only [upperInterlacedProfile, upperShiftEnvelope, p, matrixDefectLogSum, backwardShiftAverage, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.finPredSaturating, a', halfPlusError, T, initialShiftCap, restrictedIdentityWeight, min_def]
    grind
  · rw [(lower_interlaced_eq_midpoint h j).2, midpoint_sub_half_error_eq_lower h j]
    unfold upperShiftEnvelope lowerShiftEnvelope p matrixDefectLogSum backwardShiftAverage forwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.forwardAverageProfile AdjacentProfileAveraging.finPredSaturating
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel, lower_shift_eq_factor_add_succ h j]
    ring

theorem shift_envelope_gap_mem_unit_interval (h : IsAdmissible e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al longScaleRatio ω n i ∧ d e al longScaleRatio ω n i ≤ 1 := by
  obtain ⟨h0, h1⟩ := local_scale_factor_mem_Icc h i
  unfold d upperShiftEnvelope lowerShiftEnvelope p matrixDefectLogSum
  constructor <;> linarith [scale_le_size_bound h i, (forward_shift_average_interlaces h i).1, (shift_average_gap_le_increment h i).1]

/-- Replacing the capped ratio by its nonnegative source leaves the clipped gap formula unchanged. -/
theorem clipped_gap_eq_of_capped_ratio (h : IsAdmissible e al longScaleRatio ω n i₀) i (hi : i < n) {r} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al longScaleRatio ω n i) r - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
      matrixDefectLogSum e al longScaleRatio ω i + backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i := by
  have := (shift_envelope_gap_mem_unit_interval h i hi).2
  have := (profile_gap_clipping_identity h i).1
  grind

theorem local_factor_eq_ratio_of_defect_pos (h : IsAdmissible e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < matrixDefectLogSum e al longScaleRatio ω i) :
    localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al :=
  (profile_gap_clipping_identity h i).2 ht

end ShuktaAnalysis.ShiftedProfileRecurrence
open scoped BigOperators
namespace ShuktaAnalysis.NodeProfiles


end ShuktaAnalysis.NodeProfiles
end
namespace ShuktaAnalysis









end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.AdjacentProfileAveraging
namespace SupportShiftBounds

theorem theta_iterate_zero (γ e : ℝ) : geometricIteration γ e 0 = 0 := rfl

theorem theta_iterate_succ (γ e : ℝ) N : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' _ _ _



end SupportShiftBounds
open SupportShiftBounds

theorem theta_iterate_nonneg (γ e : ℝ) N i : 0 ≤ geometricIteration γ e N i := by
  cases N
  · aesop
  · rw [theta_iterate_succ]
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    positivity

theorem theta_iterate_antitone {γ e : ℝ} (he : 0 ≤ e) N : Antitone (geometricIteration γ e N) := by
  induction N with
  | zero => exact antitone_const
  | succ N ih =>
    rw [theta_iterate_succ]
    refine antitone_nat_of_succ_le fun i ↦ ?_
    have hp : finPredSaturating γ (geometricIteration γ e N) (i + 1) ≤ finPredSaturating γ (geometricIteration γ e N) i := by
      cases i <;> simp [finPredSaturating, ih (Nat.le_succ _)]
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    bound


theorem theta_iterate_eq_zero_of_shift_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [theta_iterate_succ, ih]
    funext i
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, max_eq_right hγ, he]

theorem measurable_theta_iterate {γ : ℝ → ℝ} (hγ : Measurable γ) e N i :
    Measurable fun μ ↦ geometricIteration (γ μ) e N i := by
  induction N generalizing i with
  | zero => exact measurable_const
  | succ N ih =>
    simp [theta_iterate_succ, thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating]
    split_ifs <;> fun_prop

namespace SupportShiftBounds


theorem abs_theta_series_sub_le {γ γ' e e' D : ℝ} {om otherProfile : ℕ → ℝ} (h : ∀ i, |om i - otherProfile i| ≤ D) i :
    |thetaSeries γ e om i - thetaSeries γ' e' otherProfile i| ≤ D + |max γ 0 - max γ' 0| / 4 + |e - e'| := by
  have := abs_le.1 (h 0)
  have := abs_le.1 (h (i - 1))
  have := abs_le.1 (h i)
  have := abs_le.1 (h (i + 1))
  have := abs_le.1 (le_refl |e - e'|)
  have := abs_le.1 (le_refl |max γ 0 - max γ' 0|)
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, abs_le,
    max_def (_ - _) (0 : ℝ)]
  constructor <;> split_ifs <;> linarith

theorem theta_iterate_zero_sub_total_error_le (γ γ' e e' : ℝ) (N i : ℕ) :
    |geometricIteration γ e N i - geometricIteration γ' e' N i| ≤ N / 4 * |max γ 0 - max γ' 0| + N * |e - e'| := by
  induction N generalizing i with
  | zero => simp [theta_iterate_zero]
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ]
    refine (abs_theta_series_sub_le ih i).trans (le_of_eq ?_)
    grind

end SupportShiftBounds


theorem abs_theta_iterate_sub_le_shift {γ γ' e : ℝ} (he : 0 ≤ e) N i :
    |geometricIteration γ e N i - geometricIteration γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  simpa using theta_iterate_zero_sub_total_error_le γ γ' e e N i

theorem theta_iterate_le_count_div_four {γ e} (hγ : γ ≤ 1) (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ N / 4 := by
  have h := abs_theta_iterate_sub_le_shift (γ := γ) (γ' := 0) he N i
  simp [theta_iterate_eq_zero_of_shift_nonpos le_rfl he, sub_zero, max_self, abs_of_nonneg (le_max_right γ 0)] at h
  exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right (by positivity) (max_le hγ zero_le_one)))

namespace SupportShiftBounds












end SupportShiftBounds


namespace QuadraticBarrier






end QuadraticBarrier


end ShuktaAnalysis.AdjacentProfileAveraging
open MeasureTheory
namespace ShuktaAnalysis.coordinateRenaming

















end ShuktaAnalysis.coordinateRenaming
end
noncomputable section
namespace ShuktaAnalysis.coordinateRenaming

end ShuktaAnalysis.coordinateRenaming
end
end
end
