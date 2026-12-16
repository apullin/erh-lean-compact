module

public import Amplification.Windows.InterpolationScales
public import Mathlib
public import PrimeEstimate.TiledWindowSums
public import Amplification.Lifts.ResidueTowerPairings
public import PrimeEstimate.DepthIntegrals

/-! Bounds the sums of prime logarithms and logarithm-weighted reciprocals over a finite prime interval. -/

@[expose] public section

open scoped BigOperators
namespace ShuktaAnalysis.LimitThresholdEstimates
open Shukta

open Real

variable {g : IsScaledIntegral}

private theorem sm : StrictMono fun s ↦ g.β * exp (s * g.η) :=
  fun a b h ↦ by beta_reduce; cases g; gcongr

private theorem limit_threshold_eq_on_grid_cell {L} (t : EquivariantLimitData g L) x :
    t.limitRankIntegrand x = t.rankProfile (⌈log (max x g.β / g.β) / g.η⌉₊ - 1) := by
  have c := g.base_scale_pos
  unfold EquivariantLimitData.limitRankIntegrand
  split_ifs with h
  · simp [h, c.ne']
  push_neg at h
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos (log_pos ((one_lt_div c).2 h)) g.log_step_pos))
  have e j : x ∈ g.encodedInput j ↔ j = i := by
    rw [IsScaledIntegral.encodedInput, Set.mem_Ioc, ← mul_div_cancel₀ x c.ne', ← exp_log (div_pos (c.trans h) c),
      ← div_mul_cancel₀ (log _) g.log_step_pos.ne', sm.lt_iff_lt, sm.le_iff_le, ← Nat.lt_ceil, ← Nat.cast_add_one, ← Nat.ceil_le]
    omega
  simp +contextual [Set.indicator, e, t.zero, h.le, hi]

theorem limit_threshold_antitone {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) : Antitone t.limitRankIntegrand := by
  intro a b h
  simp [limit_threshold_eq_on_grid_cell]
  exact t.anti (by cases g; gcongr)

theorem limit_threshold_nonneg_and_le_rank {g : IsScaledIntegral} {L} (t : EquivariantLimitData g L) μ :
    0 ≤ t.limitRankIntegrand μ ∧ t.limitRankIntegrand μ ≤ t.n := by
  simp [limit_threshold_eq_on_grid_cell]; exact t.anti bot_le

open Real in
theorem limit_threshold_eq_zero_above_grid {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {tileEnd : ℕ} (htA : tileEnd < g.K)
    (h0 : ∀ i, tileEnd ≤ i → t.rankProfile i = 0) {μ} (hμ : g.β * exp (g.K * g.η) ≤ μ) : t.limitRankIntegrand μ = 0 := by
  rw [limit_threshold_eq_on_grid_cell, h0, Nat.cast_zero]
  have c := g.base_scale_pos
  apply Nat.le_sub_one_of_lt
  rw [Nat.lt_ceil, lt_div_iff₀ g.log_step_pos, lt_log_iff_exp_lt (by positivity), lt_div_iff₀' c]
  exact lt_max_of_lt_left ((sm (by exact_mod_cast htA)).trans_le hμ)

open Finset Real in
/-- On a finite prime interval, both the logarithmic sum and the logarithmic reciprocal sum have explicit upper bounds. -/
theorem sum_log_prime_interval_bounds N {Z} (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ P ∈ (Icc N ⌊Z⌋₊).subtype Nat.Prime, log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Icc N ⌊Z⌋₊).subtype Nat.Prime, log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * log Z + 2 := by
  refine ⟨le_trans ?_ (sum_log_prime_le_twice_cutoff (by linarith)), le_trans ?_ (sum_log_prime_div_le_two_log_add_two integerNodeProjectiveConv)⟩ <;>
    rw [← sum_subtype_eq_sum_filter] <;> exact sum_mono_set_of_nonneg (fun p ↦ by positivity) fun p ↦ by simp [p.2.pos]

end ShuktaAnalysis.LimitThresholdEstimates
