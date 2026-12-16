module

public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.ProfileOrder
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Amplification.Theta.ProfileInterlacing

/-! Shows that finite weighted profile sums assemble to the corresponding convolution sums of prime-power and special-fiber filtrations. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

theorem IsBoundedDecreasingDigitProfile.add {n : ℕ} {a b} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) := by
  unfold IsBoundedDecreasingDigitProfile at *
  obtain ⟨hLiftValueMemClosure, ⟨profileUpperBound, hCellCircuitBounds⟩, hUpperProfileAntitone, hProfileVanishes⟩ := ha
  obtain ⟨hMatchedBarycenterFamily, ⟨hDominatingBound, hUniformEstimate⟩, first_second_ne, hRightVanishesAfterOrder⟩ := hb
  refine ⟨fun m ↦ (hLiftValueMemClosure m).add (hMatchedBarycenterFamily m), ⟨profileUpperBound + hDominatingBound, fun m μ ↦ add_le_add (hCellCircuitBounds m μ) (hUniformEstimate m μ)⟩,
    fun m μ ↦ add_le_add (hUpperProfileAntitone m μ) (first_second_ne m μ), fun m hm ↦ ?_⟩
  show a m + b m = 0
  rw [hProfileVanishes m hm, hRightVanishesAfterOrder m hm, add_zero]

theorem IsBoundedDecreasingDigitProfile.smul {n : ℕ} {a} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) := by
  unfold IsBoundedDecreasingDigitProfile at *
  obtain ⟨hLiftValueMemClosure, ⟨profileUpperBound, hCellCircuitBounds⟩, hUpperProfileAntitone, hProfileVanishes⟩ := ha
  refine ⟨fun m ↦ (hLiftValueMemClosure m).const_smul t, ⟨t * profileUpperBound, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · show t * a m μ ≤ t * profileUpperBound
    exact mul_le_mul_of_nonneg_left (hCellCircuitBounds m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (hUpperProfileAntitone m μ) (by positivity)
  · show t • a m = 0
    rw [hProfileVanishes m hm, _root_.smul_zero]

private theorem bounded_decreasing_digit_profile_zero n : IsBoundedDecreasingDigitProfile n 0 := by
  unfold IsBoundedDecreasingDigitProfile
  exact ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

open List in
theorem bounded_decreasing_profile_list_sum {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, IsBoundedDecreasingDigitProfile n (f i)) :
    IsBoundedDecreasingDigitProfile n (l.map f).sum := by
  induction l with
  | nil => exact bounded_decreasing_digit_profile_zero n
  | cons i l ih =>
    rw [map_cons, sum_cons]
    exact (hl i mem_cons_self).add (ih fun j hj ↦ hl j (mem_cons_of_mem _ hj))

theorem fold_box_map_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {ι : Type} (l : List ι) :
    (l.map fun _ ↦ (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, box_zero_right]

open List in
theorem Core.level_slice_list_box_fold {K} [Field K] {W : FilteredSubspaceSystem K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.levelSliceRel ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i ↦ c.levelSliceRel (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.core_map_zero
  | cons i l ih => rw [map_cons, foldr_cons, c.core_map_box, ih, map_cons, foldr_cons]

open List in
/-- Assembling a list sum of digit profiles gives the iterated convolution of the individually assembled prime power filtrations. -/
theorem assemble_digit_filtration_list_sum {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
    (S : DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ} {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, IsBoundedDecreasingDigitProfile n (f i)) :
    assemblePrimePowerDigitFiltration S n (l.map f).sum E = (l.map fun i ↦ assemblePrimePowerDigitFiltration S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.assemble_prime_power_zero_profile S hE
  | cons i l ih =>
    rw [map_cons, sum_cons, Cone.assemble_prime_power_add S (hl i mem_cons_self)
      (bounded_decreasing_profile_list_sum f l fun j hj ↦ hl j (mem_cons_of_mem _ hj)) hE,
      ih fun j hj ↦ hl j (mem_cons_of_mem _ hj), map_cons, foldr_cons]

variable (w : ShuktaAnalyticData)

/-- The special fiber filtration of a weighted profile sum equals the convolution sum of the weighted special fiber filtrations. -/
theorem ShuktaAnalyticData.fiber_digit_filtration_weighted_sum (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, IsBoundedDecreasingDigitProfile n (a i)) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) :
    w.specialFiberDigitFiltration P n (fun m μ ↦ ∑ i ∈ s, c i * a i m μ) E = finsetBoxFold s fun i ↦ c i • w.specialFiberDigitFiltration P n (a i) E := by
  have hFunctionEquality : (fun m μ ↦ ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i ↦ c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [hFunctionEquality, assemble_digit_filtration_list_sum (w.sys P h7) hE _ _ fun i hi ↦ (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.level_slice_list_box_fold]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [Cone.assemble_prime_power_smul (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.core_map_smul]
  · simp only [dif_neg h7, smul_cone_origin]
    exact (fold_box_map_zero s.toList).symm


end ShuktaAnalysis
