module

public import Shukta.DigitFiltration.Fourier.ShearedFamilyEstimates
public import Shukta.DigitFiltration.Analysis.DerivativeLowerBounds
public import ERH.Amplification.Lifts.CenteredComparisons
public import ERH.Amplification.Lifts.ResidueTowerPairings
public import ERH.Amplification.Lifts.ShiftedStepProfiles
public import ERH.Amplification.Theta.PairedProfileSymmetry
public import ERH.Amplification.Theta.ProfileInterlacing
public import ERH.Amplification.Theta.QuadraticContraction
public import ERH.Amplification.Windows.InterpolationScales
public import ERH.Amplification.Windows.ModulusBootstrap
public import ERH.Amplification.Windows.QuarticTiles
public import ERH.Amplification.Windows.TrimmedWeights
public import ERH.PrimeEstimate.DepthIntegrals
public import ERH.PrimeEstimate.PrimeIntervalMass
public import ERH.PrimeEstimate.QuarticSmoothing
public import ERH.PrimeEstimate.StepBoxEntropy
public import ERH.PrimeEstimate.TiledWindowSums

/-! Transfers energy and distance estimates to projective pairing and derivative lower bounds with explicit interpolation and entropy errors. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations


/-- Accumulates the total error budget for global projective convolution lower bounds across k nodes. -/
def globalProjectiveErrorTerm (exclSet T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  projectiveFanoErrorTerm exclSet T τ card k + 100 * k ^ 2 * (e₁ + 3) * exclSet * T + 10 * exclSet ^ 2 * T + 1

/-- Computes the integer rank-cutoff parameter ⌈M² T²⌉₊ for finitely generated filtration approximations. -/
def filtrationRankCutoff (exclSet T : ℝ) : ℕ := ⌈exclSet ^ 2 * T ^ 2⌉₊


end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveDerivativeLowerBound
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}










private theorem integrable_scaledDiagonalScore {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Integrable (fun μ => (restrictToDigitInterval p (scaledDiagonalScore N d m) μ : ℝ)) (logDigitMeasure p) := by
  simp only [restrictToDigitInterval, NNReal.coe_indicator]
  refine (integrable_indicator_iff measurable_set_digit_interval).2
    (FourierProfileStability.integrable_weighted_tail_of_eventually_le (p := p) ?_ (N.card * p) ?_)
  · unfold scaledDiagonalScore
    fun_prop
  intro μ hμ
  rw [NNReal.abs_eq]
  rw [scaledDiagonalScore, Real.coe_toNNReal', ← nsmul_eq_mul, ← Finset.sum_const]
  refine max_le ((sub_le_self _ (by linarith [hμ.1])).trans (Finset.sum_le_sum fun w _ => ?_)) (by positivity)
  linarith [min_le_left (d w m μ : ℝ) μ, min_le_right (d w m μ : ℝ) μ, hμ.2]

private theorem sum_pairing_le_of_pointwise {f g : ℕ → ℝ → ℝ≥0} {w : ℝ → ℝ≥0}
    (hg : ∀ m, Integrable (fun μ => (ShuktaAnalysis.restrictToDigitInterval p (g m) μ : ℝ)) (logDigitMeasure p))
    (hw : Measurable w) {B D : ℝ} (hB : ∀ μ, (w μ : ℝ) ≤ B) (hD : 0 ≤ D)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, (f m μ : ℝ) ≤ g m μ + D) :
    ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f m)) w ≤
      (∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (g m)) w) +
        n * (D * B * (logDigitMeasure p).real Set.univ) := by
  conv =>
    rhs
    arg 2
    rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hi := (hg m).mul_bdd hw.coe_nnreal_real.aestronglyMeasurable (.of_forall fun μ => by simpa using hB μ)
  unfold digitWeightPairing
  rw [mul_comm (D * B), ← smul_eq_mul, ← integral_const, ← integral_add hi (integrable_const _)]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity) (hi.add (integrable_const _)) (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]
    calc _ ≤ ((g m μ : ℝ) + D) * w μ := mul_le_mul_of_nonneg_right (h m μ hμ) (w μ).2
      _ ≤ _ := by rw [add_mul]; gcongr; exact hB μ
  · simp [ShuktaAnalysis.restrictToDigitInterval, hμ, mul_nonneg hD ((w μ).2.trans (hB μ))]

section PiecewiseExcessIntegrals

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

private theorem restrict_eq_of_eqOn {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, f μ = g μ)
    (hg : ∀ μ ∉ openDigitInterval p, g μ = 0) :
    ShuktaAnalysis.restrictToDigitInterval p f = g :=
  (Set.indicator_congr h).trans (Set.indicator_eq_self.2 fun μ hμ => by_contra fun h => hμ (hg μ h))

private theorem restrict_eq_smul_cell (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ openDigitInterval p, c * cellWeightedDigitProfile U γ m μ = g μ) :
    ShuktaAnalysis.restrictToDigitInterval p g = c • cellWeightedDigitProfile U γ m :=
  restrict_eq_of_eqOn (fun μ hμ => (hg μ hμ).symm) fun μ hμ => by
    simp [PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ m (fun i h => hμ (hUI i h))]

open ProjectiveProfileDecomposition in
private theorem pairing_cellWeighted (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i))) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {w : ℝ → ℝ≥0} (hw : IsDigitWeight p w) :
    digitWeightPairing p (c • cellWeightedDigitProfile U γ m) w =
      c * ∑ i, (γ m i : ℝ) * digitWeightPairing p (restrictedIdentityWeight (U i)) w := by
  rw [digit_weight_pairing_symm, digit_weight_pairing_smul_right,
    show cellWeightedDigitProfile U γ m = ∑ i, γ m i • restrictedIdentityWeight (U i) by ext μ; simp [cellWeightedDigitProfile]]
  rw [digitWeightPairing_sum_smul _ _ _ (fun i _ => hU i) hw]
  simp only [digit_weight_pairing_symm w]


end PiecewiseExcessIntegrals



end ShuktaAnalysis.ProjectiveDerivativeLowerBound
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]

/-- Shows that pairwise rebalancing preserves the bounded decreasing digit profile condition on all coordinates. -/
theorem rebalanced_profile_family_is_bounded (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, IsBoundedDecreasingDigitProfile n ((Function.update (Function.update A α (A α - Cone.uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + Cone.uniformDigitTransfer k (A α) (A γ))) β) := by
  set t := Cone.uniformDigitTransfer k (A α) (A γ)
  have G m μ : A γ m μ + t m μ + t m μ ≤ A α m μ ∧ A α (m + 1) μ ≤ A γ m μ := by
    by_cases hμ : 1 < μ ∧ μ < p
    · refine ⟨?_, (hac m μ hμ).2⟩
      simp [t, Cone.uniformDigitTransfer]
      split_ifs with h
      · simp_all
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ (zero_le_one.trans hμ.1.le)]
      linarith [((hd m μ hμ).resolve_left h).1, mul_div_assoc (2 : ℝ) μ k]
    · simp [t, Cone.uniformDigitTransfer, not_imp_comm.1 (hsupp _ _ μ) hμ]
  have M : ∀ m, Measurable (t m) := fun m =>
    Measurable.ite (measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)) measurable_const (by fun_prop)
  obtain ⟨B, hB⟩ := (hA α).2.1
  have bounded {f} (hf : ∀ m, Measurable (f m)) (h : ∀ m μ, A γ m μ ≤ f m μ ∧ f m μ ≤ A α m μ) :
      IsBoundedDecreasingDigitProfile n f :=
    ⟨hf, ⟨B, fun m μ => (h m μ).2.trans (hB m μ)⟩, fun m μ => ((h (m + 1) μ).2.trans (G m μ).2).trans (h m μ).1,
      fun m hm => funext fun μ => by simpa [(hA α).2.2.2 m hm] using (h m μ).2⟩
  intro β
  simp [Function.update_apply]
  split_ifs
  · exact bounded (fun m => ((hA γ).1 m).add (M m)) fun m μ => ⟨le_self_add, le_self_add.trans (G m μ).1⟩
  · exact bounded (fun m => ((hA α).1 m).sub (M m)) fun m μ =>
      ⟨le_tsub_of_add_le_right (le_self_add.trans (G m μ).1), tsub_le_self⟩
  exact hA β

/-- Bounds the scaled L2 distance after transferring mass between two interlaced digit profiles. -/
theorem rebalanced_profile_family_l2_le (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {T exclSet lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ exclSet)
    (hac : ∀ i, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (profile_gap_bounds : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.submoduleDimensionGap p n ((Function.update (Function.update A α (A α - Cone.uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + Cone.uniformDigitTransfer k (A α) (A γ))) β) (A β)) ≤ 2 * exclSet * T := by
  set s := Cone.uniformDigitTransfer k (A α) (A γ)
  have hE : 0 < exclSet := by linarith
  have hs : ∀ m μ, (s m μ : ℝ) ≤ exclSet / k := by
    intro m μ
    simp only [s, Cone.uniformDigitTransfer]
    split_ifs with h
    · positivity
    have hμ := (profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))).1
    push_cast [Real.coe_toNNReal _ (hlo.le.trans hμ.1)]
    gcongr
    exact hμ.2.trans hhi
  have hg {c d : ℕ → ℝ → ℝ≥0} (h : ∀ m μ, |(c m μ : ℝ) - d m μ| ≤ s m μ) :
      Cone.submoduleDimensionGap p n c d ≤ (exclSet / k) ^ 2 * T :=
    (ProfileShiftEnergy.profile_dist_sq_le_of_pointwise_bound fun m μ => (h m μ).trans (hs m μ)).trans (by
      linear_combination (exclSet / k) ^ 2 * hn)
  rw [← le_div_iff₀' (by positivity), Real.sqrt_le_left (by positivity), Fintype.sum_eq_add α γ hαγ fun β h => by
    simp [h, Cone.submoduleDimensionGap, DigitFiltrationSynthesis.digitWeightDistSq],
    Function.update_self, Function.update_of_ne hαγ, Function.update_self]
  have h₁ := hg (c := A α - s) (d := A α) fun i μ => by
    simpa using Cone.FourierProfileStability.abs_nnreal_tsub_sub_le (A α i μ) 0 (A α i μ) (s i μ)
  have h₂ := hg (c := A γ + s) (d := A γ) fun i μ => by simp
  calc _ ≤ 2 * ((exclSet / k) ^ 2 * T) := by linarith
    _ = (exclSet / k) ^ 2 * (2 * T) := by ring
    _ ≤ (exclSet / k) ^ 2 * (2 * T) ^ 2 := by
      gcongr
      nlinarith [mul_nonneg (by linarith : 0 ≤ T) (sub_nonneg.mpr hT)]
    _ = _ := by ring

namespace ScaleParamBounds

/-- The interpolation error is bounded by beta squared times T to the thirtieth, and eight times the cardinality times the input error is at most one half. -/
theorem interpolation_and_entropy_error_bounds {T β tauCap : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (hTauCapNonneg : 0 ≤ tauCap) (tau_le_tau_cap : tauCap ≤ (T ^ 900)⁻¹) :
    globalProjectiveErrorTerm (β * T ^ 2) T tauCap (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * tauCap ≤ 1 / 2 := by
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have p : ∀ n, 100 ≤ T * T ^ n := fun n => by nlinarith [one_le_pow₀ h1 (n := n)]
  have hb : 100 ≤ β := by linarith [p 999]
  have hx : 8 * card * tauCap * T ^ 899 ≤ 8 := by
    linarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ tauCap * T ^ 899),
      mul_le_mul_of_nonneg_right tau_le_tau_cap (pow_nonneg h0 900), inv_mul_cancel₀ (by positivity : T ^ 900 ≠ 0)]
  have hk2 := pow_le_pow_left₀ (by positivity) hk 2
  have hF : ∀ x, 0 ≤ x → x * T ^ 899 ≤ 8 → k ^ 2 * fanoBound x (3 * T ^ 2) ≤ 1 := by
    intro x hx0 hx
    have hs : √x * T ^ 300 ≤ 1 := by
      rw [← Real.sqrt_sq (pow_nonneg h0 300), ← Real.sqrt_mul hx0, Real.sqrt_le_one]
      nlinarith [p 298]
    refine (mul_le_mul_of_nonneg_right hk2 (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_sq (sq_nonneg (T ^ 61)), ← Real.sqrt_mul (by positivity), Real.sqrt_le_one]
    linarith [mul_le_mul_of_nonneg_left (BinEntropyHelpers.binEntropy_le_two_sqrt_add hx0 (by nlinarith [p 898])) (sq_nonneg ((T ^ 61) ^ 2)),
      mul_le_mul_of_nonneg_left (p 55) (by positivity : 0 ≤ √x * T ^ 244),
      mul_le_mul_of_nonneg_left (p 652) (by positivity : 0 ≤ x * T ^ 246),
      mul_le_mul_of_nonneg_left (p 654) (by positivity : 0 ≤ x * T ^ 244)]
  refine ⟨?_, by nlinarith [p 898]⟩
  have hc := mul_le_mul_of_nonneg_right hk2 (pow_nonneg h0 3)
  have hw : k ^ 2 * T ^ 3 * (T ^ 190)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith [pow_le_pow_right₀ h1 (by norm_num : 125 ≤ 190)]
  have hS : 0 ≤ β ^ 2 * T ^ 8 := by positivity
  unfold globalProjectiveErrorTerm projectiveFanoErrorTerm
  linarith [mul_le_mul_of_nonneg_left (hF _ (by positivity) hx) hS, mul_le_mul_of_nonneg_left hw (sq_nonneg β),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ β),
    mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 (by norm_num : 125 ≤ 1000)).trans hβ) (by positivity : 0 ≤ β),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hT 22) hS,
    mul_le_mul_of_nonneg_left (p 2) (by positivity : 0 ≤ β ^ 2 * T ^ 5),
    mul_le_mul_of_nonneg_left (p 7) (sq_nonneg β), pow_le_pow_left₀ (by norm_num) hb 2]

end ScaleParamBounds

open Classical in
theorem node_conv_eq_fourier_kernel {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    integerNodeProjectiveConv p c z u = realPlaceFourierKernel p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (extendFamilyToOnePoint x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have hcast : ∀ n : ℤ, primePointEmbedding p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    aesop
  unfold integerNodeProjectiveConv realPlaceFourierKernel
  simp only [Finset.map_eq_image, Finset.image_image]
  apply projective_conv_congr_nodes
  simp only [Finset.mem_image]
  rintro _ ⟨i, -, rfl⟩
  split_ifs with h
  rw [show h.choose = i from hc ((algebraMap _ (PrimeFieldClosure p)).injective (by simpa using OnePoint.coe_injective h.choose_spec)), hz i, ← hcast (c i), Function.leftInverse_invFun (primePointEmbedding p).injective _]
  apply hx
  simp [← ZMod.intCast_eq_intCast_iff]
  simp_all


end ShuktaAnalysis
end
end
end
