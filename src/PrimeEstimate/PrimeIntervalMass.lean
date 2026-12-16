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

open Real in
private theorem grid_index_le_of_argument_le {g : IsScaledIntegral} {i j} {μ μ'} (hμ : μ ∈ g.encodedInput i) (hμ' : μ' ∈ g.encodedInput j)
    (h : μ ≤ μ') : i ≤ j := by
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hμ hμ'
  have h1 : g.β * exp (i * g.η) < g.β * exp ((j + 1) * g.η) := by linarith [hμ.1, hμ'.2]
  have h2 := lt_of_mul_lt_mul_left h1 g.base_scale_pos.le
  rw [exp_lt_exp] at h2
  have h3 := lt_of_mul_lt_mul_right h2 g.log_step_pos.le
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

open Real Nat in
private theorem exists_mem_exponential_grid_cell {g : IsScaledIntegral} {μ} (hμ : g.β < μ) : ∃ i : ℕ, μ ∈ g.encodedInput i := by
  have hpos :=
    div_pos (log_pos ((one_lt_div g.base_scale_pos).mpr hμ)) g.log_step_pos
  set x := log (μ / g.β) / g.η with hx
  have hn : 1 ≤ ⌈x⌉₊ := one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⌈x⌉₊ - 1, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [cast_sub hn, cast_one]
  have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [ceil_lt_add_one hpos.le]
  have hle := le_ceil x
  have log_node_abs_le_sq : log (μ / g.β) = x * g.η := by rw [hx]; field_simp [g.log_step_pos.ne']
  have hMuFormula : μ = g.β * exp (x * g.η) := by
    rw [← log_node_abs_le_sq, exp_log (div_pos (g.base_scale_pos.trans hμ) g.base_scale_pos)]; field_simp [g.base_scale_pos.ne']
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc, hcast]
  constructor
  · rw [hMuFormula]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt g.log_step_pos)) g.base_scale_pos
  · rw [hMuFormula]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ g.log_step_pos.le))
      g.base_scale_pos.le
    linarith

open Finset Set in
private theorem limit_threshold_eq_on_grid_cell {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {i} {μ} (hβ : g.β < μ)
    (hμ : μ ∈ g.encodedInput i) : t.limitRankIntegrand μ = t.rankProfile i := by
  unfold EquivariantLimitData.limitRankIntegrand
  simp only [show ¬μ ≤ g.β from not_le.mpr hβ, ↓reduceIte]
  by_cases hi : i < g.K
  · rw [sum_eq_single i]
    · simp [indicator_of_mem hμ]
    · intro j _ hji
      have := fun hj ↦
        hji (le_antisymm (grid_index_le_of_argument_le hj hμ le_rfl) (grid_index_le_of_argument_le hμ hj le_rfl))
      simp [indicator_of_notMem this]
    · intro h; exact absurd (mem_range.mpr hi) h
  · rw [t.zero i (not_lt.mp hi), Nat.cast_zero]
    refine sum_eq_zero fun j hj ↦ ?_
    have : μ ∉ g.encodedInput j := fun hmem ↦ by
      have := le_antisymm (grid_index_le_of_argument_le hmem hμ le_rfl) (grid_index_le_of_argument_le hμ hmem le_rfl)
      exact hi (this ▸ mem_range.mp hj)
    simp [indicator_of_notMem this]

private theorem exists_grid_index_for_threshold {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) (μ : ℝ) :
    ∃ i : ℕ, t.limitRankIntegrand μ = t.rankProfile i ∧ (g.β < μ → μ ∈ g.encodedInput i) := by
  by_cases hβ : μ ≤ g.β
  · exact ⟨0, by simp [EquivariantLimitData.limitRankIntegrand, hβ], fun h ↦ absurd hβ (not_le.mpr h)⟩
  · obtain ⟨i, hi⟩ := exists_mem_exponential_grid_cell (not_le.mp hβ)
    exact ⟨i, limit_threshold_eq_on_grid_cell t (not_le.mp hβ) hi, fun _ ↦ hi⟩

theorem limit_threshold_antitone {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) : Antitone t.limitRankIntegrand := by
  intro μ μ' h
  obtain ⟨j, hj, hj'⟩ := exists_grid_index_for_threshold t μ'
  rw [hj]
  by_cases hβ : μ ≤ g.β
  · rw [show t.limitRankIntegrand μ = t.rankProfile 0 by simp [EquivariantLimitData.limitRankIntegrand, hβ]]
    exact_mod_cast t.anti (Nat.zero_le j)
  · have hβ' := not_le.mp hβ
    obtain ⟨i, hi⟩ := exists_mem_exponential_grid_cell hβ'
    rw [limit_threshold_eq_on_grid_cell t hβ' hi]
    exact_mod_cast t.anti (grid_index_le_of_argument_le hi (hj' (hβ'.trans_le h)) h)

theorem limit_threshold_nonneg_and_le_rank {g : IsScaledIntegral} {L} (t : EquivariantLimitData g L) μ :
    0 ≤ t.limitRankIntegrand μ ∧ t.limitRankIntegrand μ ≤ t.n := by
  obtain ⟨i, hi, -⟩ := exists_grid_index_for_threshold t μ
  rw [hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast t.anti (Nat.zero_le i)⟩

open Real in
theorem limit_threshold_eq_zero_above_grid {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {tileEnd : ℕ} (htA : tileEnd < g.K)
    (h0 : ∀ i, tileEnd ≤ i → t.rankProfile i = 0) {μ} (hμ : g.β * exp (g.K * g.η) ≤ μ) : t.limitRankIntegrand μ = 0 := by
  have hK : 1 ≤ g.K := by omega
  have hβ : g.β < μ := by
    refine lt_of_lt_of_le ?_ hμ
    have : 1 < exp (g.K * g.η) :=
      by
        rw [← exp_zero]; exact exp_lt_exp.mpr (mul_pos (by exact_mod_cast hK) g.log_step_pos)
    nlinarith [g.base_scale_pos]
  obtain ⟨i, hi⟩ := exists_mem_exponential_grid_cell hβ
  rw [limit_threshold_eq_on_grid_cell t hβ hi]
  have hSecondIndexCondition := hi.2
  have h2 := hμ.trans hSecondIndexCondition
  have h3 := le_of_mul_le_mul_left h2 g.base_scale_pos
  rw [exp_le_exp] at h3
  have h4 := le_of_mul_le_mul_right h3 g.log_step_pos
  have h5 : g.K ≤ i + 1 := by exact_mod_cast h4
  rw [h0 i (by omega), Nat.cast_zero]


open Finset Real in
/-- On a finite prime interval, both the logarithmic sum and the logarithmic reciprocal sum have explicit upper bounds. -/
theorem sum_log_prime_interval_bounds N {Z} (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ P ∈ (Icc N ⌊Z⌋₊).subtype Nat.Prime, log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Icc N ⌊Z⌋₊).subtype Nat.Prime, log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * log Z + 2 := by
  have hsub : ((Icc N ⌊Z⌋₊).filter Nat.Prime) ⊆ (Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  rw [sum_subtype_eq_sum_filter (f := fun p : ℕ ↦ log (p : ℝ)),
    sum_subtype_eq_sum_filter (f := fun p : ℕ ↦ log (p : ℝ) / (p : ℝ))]
  constructor
  · refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_log_prime_le_twice_cutoff (by linarith))
    intro p hp _
    exact log_natCast_nonneg p
  · refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_log_prime_div_le_two_log_add_two integerNodeProjectiveConv)
    intro p hp _
    exact div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)



end ShuktaAnalysis.LimitThresholdEstimates
