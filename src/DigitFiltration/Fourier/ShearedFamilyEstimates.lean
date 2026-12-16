module

public import DigitFiltration.Fourier.ShiftEnergy
public import DigitFiltration.Assembly.FlatDigitBoxes
public import DigitFiltration.Fourier.PiecewiseDecomposition
import DigitFiltration.Profiles.WeightedLines
import DigitFiltration.Equivariance.PrimePowerActions
import DigitFiltration.Windows.StandardFrames
import DigitFiltration.Windows.AnalyticSetup

/-! Establishes norm and approximation estimates for the Fourier kernel of a sheared family of digit filtrations. -/

@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ProfileShiftEnergy

section RenamingActionSection

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}

private theorem shearedDigitFiltration_eq_update {σ} [Fintype σ] [DecidableEq σ] b
    E (i j : σ) s :
    shearedDigitFiltration S n b E i j s =
      Cone.assembleDigitBox S n b (fun ω ↦ Function.update (fun α ↦ E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold shearedDigitFiltration shearResidueTuple
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem joint_uniform_add_left_of_isLocallyUniform {σ} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) {i j} (hij : i ≠ j) c :
    IsLocallyUniform fun ω ↦ Function.update (fun α ↦ E α ω) i (E i ω + c * E j ω) := by
  have h := WeightedDigitAssembly.uniform_of_fiberwise_coordinate_update hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

open Function Finset in
private theorem sum_update_update_eq {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j} (hij : i ≠ j)
    u v (g : X → ℝ) :
    ∑ β, g (update (update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (update (update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

end RenamingActionSection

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
      2 * exclSet * T := by
  intro x
  have hSideCondition : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.assembleDigitBox S n b (fun ω ↦ Function.update (fun α ↦ E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s ↦ shearedDigitFiltration_eq_update S b E _ _ s
  have hU :=
    joint_uniform_add_left_of_isLocallyUniform hE hSideCondition
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.digit_box_eq_of_dominated_shear S hb hSideCondition 1 (fun m μ _ ↦ by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne hSideCondition.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have hIndexPos : 0 < N.card := by omega
  have hne' := hSideCondition.symm
  have hac : ∀ i, ∀ μ ∈ DigitFiltrationSynthesis.openDigitInterval p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ ↦ hint i μ
  have hd : ∀ m, ∀ μ ∈ DigitFiltrationSynthesis.openDigitInterval p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (profile_gap_bounds m μ h0).2
  have hMemNeInfty : ∀ v ∈ N, v ≠ OnePoint.infty := fun v statusFlagWeight h ↦ hInftyNotMemN (h ▸ statusFlagWeight)
  have integerNodeProjectiveConv := DigitProbability.indep_const_of_local hE.1
  have hy : ∀ v ∈ N, IsFixedOverVariable (fun _ : DigitSampleSpace ↦ ()) ((fun _ : OnePoint (ZMod p) ↦ (0 : W.M.F)) v) :=
    fun _ _ ↦ ShiftedLatticeFiltration.zero_fixed_by_stabilizer _
  have hL : ∀ r, realPlaceFourierKernel p N (extendFamilyToOnePoint x) r = realPlaceFourierKernel p N (fun v ↦ Cone.assembleDigitBox S n b (fun ω ↦ Function.update
      (fun α ↦ E α ω) none (projectiveLinearDigit (fun ω' ↦ E none ω') (fun ω' ↦ E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) ↦ (0 : W.M.F)) v) r := by
    intro r
    refine fiber_congr_on_finset N r fun v statusFlagWeight ↦ ?_
    induction v using OnePoint.rec with
    | infty => exact absurd statusFlagWeight hInftyNotMemN
    | coe w =>
      rw [MetricCone.box_zero_right]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [cast_natCast]
      rfl
  set t := Cone.uniformDigitTransfer N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have hSupportHomIdentity : ∀ w : ZMod p, realPlaceFourierKernel p N (extendFamilyToOnePoint x) w = (N.card : ℝ≥0) • Cone.assembleDigitBox S n A' (fun ω ↦
      Function.update (fun α ↦ E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.fourierKernel_multiDigit_eq_shifted S hW hb hSideCondition hac hk hd hMemNeInfty hE integerNodeProjectiveConv hy w).trans ?_
    rw [fiber_zero_family, MetricCone.box_zero_right]
    simp only [cast_natCast]
    rfl
  have hIndexScalePositive : (0 : ℝ) < N.card := by exact_mod_cast hIndexPos
  have log_node_abs_le_sq : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
  · rw [hxs, ← MetricCone.cone_pairing_self, Cone.pairing_digit_box_eq_sum S hb hb (hU _)]
    rfl
  · rw [norm_fiber_eq_of_coordinate N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.radialNorm_sq_fourierKernel_multiDigit S hW hb hSideCondition hac hk hd hMemNeInfty hE integerNodeProjectiveConv hy 0).symm
    rw [fiber_zero_family]
    have h0 : radialNorm (0 : W.M.F) = 0 := by simp [radialNorm]
    have hs := sum_update_update_eq b hSideCondition (b none - t) (b (some (.inr j)) + t) (fun a ↦ Cone.limitTowerPairing p n a a)
    rw [h0, hs]
    have hg := shift_energy_le_of_mismatch (p := p) (n := n) hW hIndexPos hlo (hb none) (hb _) (fun m μ ↦ hint m μ) profile_gap_bounds
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * restrictedProfileDiffSum p n (b none) (b (some (.inr j)))) =
        2 * N.card * restrictedProfileDiffSum p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold sumConeSelfPairing
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have rayClassCharacterData : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (mod_modEq s p).symm
    rw [hper s _ rayClassCharacterData, hSupportHomIdentity, hxs, MetricCone.dist_scale_cone_points, NNReal.coe_natCast]
    have hst := isBoundedDecreasing_profileShift_pair hIndexPos hlo hlh (hb none) (hb _) (fun m μ ↦ hint m μ) profile_gap_bounds
    have hA : ∀ β, IsBoundedDecreasingDigitProfile n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne hSideCondition] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have hPointwiseRewrite : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := profileShift_bounds_and_mul_gap (a := b none) (c := b (some (.inr j))) hIndexPos hlo hlh profile_gap_bounds m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have hPositiveOrNonneg := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg hPositiveOrNonneg]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne hSideCondition, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg hPositiveOrNonneg]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) hIndexScalePositive.le
    have hsum : ∑ β, Cone.submoduleDimensionGap p n (A' β) (b β) ≤
        card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.submoduleDimensionGap p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ ↦ profile_dist_sq_le_of_pointwise_bound (hPointwiseRewrite β)
        _ = _ := by simp
    have key := (Cone.dist_sq_digit_box_eq_sum S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.assembleDigitBox S n A' (fun ω ↦ Function.update (fun α ↦ E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.assembleDigitBox S n b (fun ω ↦ Function.update (fun α ↦ E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have hQuantityNonneg : 0 ≤ X := dist_nonneg
    have hTermLowerNonneg : 0 ≤ exclSet := by linarith
    have e : (N.card : ℝ) ^ 2 * (card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have hHiBound := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * exclSet) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * exclSet ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) hHiBound (sq_nonneg _) (by positivity)
        _ = (T * exclSet) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end ShuktaAnalysis
