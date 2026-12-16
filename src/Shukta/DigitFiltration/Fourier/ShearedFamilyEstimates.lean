module

public import Shukta.DigitFiltration.Fourier.ShiftEnergy
public import Shukta.DigitFiltration.Fourier.PiecewiseDecomposition
public import Shukta.DigitFiltration.Analysis.CenteredComparisons
public import Shukta.DigitFiltration.Analysis.ResidueTowerPairings
public import Shukta.DigitFiltration.Analysis.ShiftedStepProfiles
public import Shukta.DigitFiltration.Analysis.PairedProfileSymmetry
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticTiles
public import Shukta.DigitFiltration.Analysis.TrimmedWeights
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Establishes norm and approximation estimates for the Fourier kernel of a sheared family of digit filtrations. -/

@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ProfileShiftEnergy

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Fintype ProjectiveDigit Int in
/-- Establishes the norm and approximation estimates for the Fourier kernel of a sheared digit-filtration family. -/
theorem sheared_family_fourierKernel_estimate (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ exclSet)
    (E : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    let x := shearedDigitFiltration S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radialNorm (x s) ^ 2 = sumConeSelfPairing p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairing p n b - 2 * N.card * restrictedProfileDiffSum p n (b none) (b (some (.inr j))) ≤
      radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2) ∧
    ∀ s : ℤ, dist (realPlaceFourierKernel p N (extendFamilyToOnePoint x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * exclSet * T := open Function Cone Finset DigitProbability ShiftedLatticeFiltration WeightedDigitAssembly DigitFiltrationSynthesis in by
  generalize hk' : some (Sum.inr j) = k at hint profile_gap_bounds ⊢
  intro x
  have hik : none ≠ k := hk' ▸ nofun
  have hxs (s) : x s = assembleDigitBox S n b (fun ω α ↦ update (fun α ↦ E α ω) none (E none ω + s * E k ω) α) := by
    simp [x, shearedDigitFiltration, shearResidueTuple, update_apply, ite_apply]
  have hU (c) : IsLocallyUniform fun ω α ↦ update (fun α ↦ E α ω) none (E none ω + c * E k ω) α := by
    simpa [update_apply, ite_apply] using uniform_of_fiberwise_coordinate_update hE hik 1 c
  have hper (s s') (h : s ≡ s' [ZMOD p]) : x s = x s' := by
    obtain ⟨t, rfl⟩ := modEq_iff_add_fac.1 h
    rw [hxs, hxs, ← digit_box_eq_of_dominated_shear S hb hik 1 (fun m μ _ ↦ (hint m μ).2) 1 t (hU _)]
    simp [update_of_ne hik.symm, add_mul, add_assoc]
  have hIndexPos := three_pos.trans_le hk
  have hM := fun v (hv : v ∈ N) ↦ ne_of_mem_of_not_mem hv hInftyNotMemN
  have hI := indep_const_of_local hE.1
  have hd := fun m μ (_ : μ ∈ openDigitInterval p) ↦ or_iff_not_imp_left.2 fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))).2
  refine ⟨hper, fun s ↦ by rw [hxs, ← cone_pairing_self, pairing_digit_box_eq_sum S hb hb (hU _)]; rfl, fun r ↦ ?_, fun s ↦ ?_⟩ <;> rw [fiber_congr_on_finset N _ ?_]
  · rw [norm_fiber_eq_of_coordinate N r (0 : ZMod p), radialNorm_sq_fourierKernel_multiDigit S hW hb hik (fun i μ _ ↦ hint i μ) hk hd hM hE hI (fun _ _ ↦ zero_fixed_by_stabilizer _), fiber_zero_family]
    conv_rhs => rw [← sub_add_cancel (∑ β, _) (sumConeSelfPairing p n b), sumConeSelfPairing, ← sum_sub_distrib, Fintype.sum_eq_add none k hik (by simp +contextual)]
    have hg := shift_energy_le_of_mismatch (p := p) hW hIndexPos hlo (hb none) (hb k) hint profile_gap_bounds
    field_simp at hg
    simp [update_of_ne hik, sumConeSelfPairing]
    nlinarith [mul_le_mul_of_nonneg_left hg N.card.cast_nonneg]
  rotate_left
  · rw [hper s (s : ZMod p).val (by simp [← ZMod.intCast_eq_intCast_iff]), fourierKernel_multiDigit_eq_shifted S hW hb hik (fun i μ _ ↦ hint i μ) hk hd hM hE hI (fun _ _ ↦ zero_fixed_by_stabilizer _), fiber_zero_family, box_zero_right, hxs, cast_natCast, dist_scale_cone_points, ← le_div_iff₀' (by positivity)]
    simp only [projectiveLinearDigit]
    have hst := isBoundedDecreasing_profileShift_pair hIndexPos hlo hlh (hb none) (hb k) hint profile_gap_bounds
    have he : 0 ≤ exclSet := by linarith
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [dist_sq_digit_box_eq_sum S ?_ hb (hU _)] <;> simp only [update_apply]
    · refine (sum_le_sum fun β _ ↦ profile_dist_sq_le_of_pointwise_bound (C := hi / N.card) fun m μ ↦ ?_).trans ?_
      · have h := profileShift_bounds_and_mul_gap hIndexPos hlo hlh profile_gap_bounds m μ
        apply h.2.1.trans'
        have := NNReal.coe_sub (NNReal.coe_le_coe.1 ((le_add_of_nonneg_right (b k m μ).2).trans h.1))
        split_ifs <;> subst_vars <;> simp [this]
      · simp at hcard ⊢
        field_simp
        nlinarith [mul_le_mul hcard hn (by positivity) (by positivity), pow_le_pow_left₀ (by linarith) hhi 2]
    · intro β
      split_ifs
      exacts [hst.2, hst.1, hb β]
  all_goals
    intro v hv
    cases v using OnePoint.rec
    · cases hInftyNotMemN hv
    · simp [extendFamilyToOnePoint, hxs, projectiveLinearDigit]
end ShuktaAnalysis
