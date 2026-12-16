module

public import Amplification.Windows.TrimmedWeights
public import Amplification.Windows.InterpolationScales
public import PrimeEstimate.TiledWindowSums
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Filtration.Valued.MeasuredCells
public import PolynomialFiltration.DivisorGeneration
public import PolynomialFiltration.GradedSaturation
public import ShuktaDegree.LatticeDegrees
public import Amplification.Theta.ProfileInterlacing
public import Mathlib

/-! Establishes grid scale and degree budgets and bounds sums of tile profiles above and below by the quartic smoothing kernel. -/

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.GridWindowSetup

theorem admissible_shift_modulus_mono {κ idxType : ℕ} {ω : PrimeWeightDistribution} {m : ℕ} {ℓ S wd : ℝ} {q : ℕ} (hS : 1 ≤ S)
    (hw : 1 ≤ wd) (hm : 1 ≤ (m : ℝ)) (hκ : idxType ≤ κ) (h : IsAdmissibleShiftModulus κ ω m ℓ S wd 1 q) :
    IsAdmissibleShiftModulus idxType ω m ℓ S wd 1 q := ⟨fun P hP ↦ le_trans (by gcongr; bound) (h.1 P hP), h.2⟩

/-- Derives basic scale, split-count, and modulus inequalities from the grid-window parameter structure. -/
theorem grid_params_basic_bounds {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    1 ≤ S ∧ 1 ≤ wd ∧ (1 : ℝ) ≤ m ∧ 1 ≤ 200 * ℓ ∧ (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((m : ℝ) ^ 30)⁻¹ ≤ 1 ∧
      10 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ≤ S ^ 3 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ G → (x + S ^ 31) ^ 2 ≤ ω.Λ) ∧
      ∀ q : ℕ, IsAdmissibleShiftModulus κ ω m ℓ S wd 1 q → Real.log q ≤ (m : ℝ) * ℓ ^ 2 ∧ 0 ≤ Real.log q ∧ Real.log q ≤ S ∧
        ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
  push_cast
  set M := (m : ℝ)
  rcases hR.weight_regularity with ⟨hS, hG, -, hΛ⟩
  have hm := hR.m_ge
  have hm1 : 1 ≤ M := by linarith
  have hs : 1 ≤ S := by linarith
  have hsA : 10 * ((2 : ℝ) ^ h) ^ 2 ≤ S := by
    grw [hR.two_pow_channels_le, ← hR.mesh_pow_le_scale,
      ← pow_le_pow_right₀ hm1 (show 13 ≤ 40 * κ by omega)]
    linear_combination M ^ 12 * (by linarith : 40 ≤ M)
  refine ⟨hs, by grw [← RegimeBounds.scale_pow_ten_le_width hR]; bound, hm1,
    by linarith [hR.log_bound_ge_two_hundred], by nlinarith,
    (RegimeBounds.channel_error_budget_bounds hR le_rfl (by positivity)).1, by bound,
    by grw [← le_self_pow₀ hs (by decide)]; linarith, ?_, fun q hq ↦
      ⟨hq.2, by positivity, (RegimeBounds.shift_data_of_admissible_modulus hR hq Unit).1 ()⟩⟩
  · intro x hx hxG
    have hSG : S ^ 31 ≤ G := (pow_le_pow_right₀ hs (by decide)).trans hG
    have := (le_self_pow₀ hs (by decide)).trans hG
    calc
      _ ≤ (G ^ 2) ^ 2 := by gcongr; nlinarith
      _ ≤ _ := le_trans (by rw [← pow_mul]; bound) hΛ

/-- Extracts scale, height, step-size, and width inequalities from the grid-window parameter structure. -/
theorem grid_params_scale_bounds {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    (10 : ℝ) ^ 6 ≤ m ∧ 0 ≤ ℓ ∧ 200 * ℓ ≤ m ∧ 1 ≤ 200 * ℓ ∧ (m : ℝ) ^ 6 ≤ ((2 ^ h : ℕ) : ℝ) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 ∧ (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 2 * wd ∧
      (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G ∧ S ^ 31 ≤ (m : ℝ) ^ 2 * wd ∧ 0 < g.η ∧
      g.η ≤ ((m : ℝ) ^ 40)⁻¹ ∧ (m : ℝ) ^ 30 ≤ S ∧ 1 ≤ S := by
  rcases grid_params_basic_bounds hR hκ with ⟨hs, hw, h1, hℓ, -⟩
  push_cast
  have hr : 1 ≤ g.gridRatioPower L := Real.one_le_exp (by have := g.log_step_pos; positivity)
  have H := (mul_le_mul_of_nonneg_right
    (((pow_le_pow_right₀ hs hκ).trans (le_trans (by bound) hR.scale_grid_span_pow_le_beta)).trans
      (le_mul_of_one_le_right g.base_scale_pos.le hr)) (by positivity)).trans
    (hR.half_width_le_window_log_width.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := 2) h1)))
  refine ⟨hR.m_ge, by linarith, (le_self_pow₀ hℓ (by omega)).trans hR.log_bound_pow_le_mesh,
    hℓ, hR.mesh_pow_six_le_two_pow, hR.two_pow_channels_le, ?_,
    hR.window_top_pow_four_le_budget, le_trans (by bound) H, g.log_step_pos, hR.log_step_le_one_fiftieth,
    (pow_le_pow_right₀ h1 (by omega)).trans hR.mesh_pow_le_scale, hs⟩
  grw [← H, ← one_mul ((m : ℝ) ^ 5)]
  gcongr <;> bound

/-- Shows that m^4 times the split-window L2 error expression is at most the squared split count. -/
theorem grid_l2_error_mul_pow_four_le {m A η c s e ℓ : ℝ} (hm : 10 ^ 6 ≤ m) (hMPow6LeSplit : m ^ 6 ≤ A) (hSplitCountLe : A ≤ 2 * m ^ 6)
    (hEtaPos : 0 ≤ η) (hη : η * m ^ 40 ≤ 1) (hc0 : 0 ≤ c) (hc : c * m ^ 30 = 1) (hs : s ≤ c)
    (he : e ≤ c) (hBasePos : 0 ≤ ℓ) (hℓ : ℓ ≤ m) :
    (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 ≤ A ^ 2 := by
  have hm1 : 1 ≤ m := by linarith
  have hA : 1 ≤ A := (one_le_pow₀ hm1).trans hMPow6LeSplit
  have h7 : 720000 ≤ m ^ 7 := le_trans (by linarith) (le_self_pow₀ hm1 (by decide))
  grw [hs, he, hℓ]
  linear_combination A / 3 * (hMPow6LeSplit + m ^ 4 * (by nlinarith : 6 ≤ m ^ 2)) + A ^ 2 / 3 *
    (hη + η * m ^ 4 * le_trans (by linarith : 12 ≤ m ^ 7) (by bound : m ^ 7 ≤ m ^ 36)) +
    A ^ 2 * ((hc + c * m ^ 23 * h7) / 3 + 30000 * c * m ^ 5 * pow_le_pow_left₀ (by positivity) hSplitCountLe 3) +
    20000 * A ^ 4 * c * m ^ 5 * hA

/-- Establishes nonnegativity and the global upper bound G for the split tiled-window degree sum. -/
theorem grid_degree_sum_nonneg_and_le_G {κ idxType : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (hKappaSubLe : idxType ≤ κ) {U : ℝ} (hDistinguishedDigitCondition : 0 ≤ U)
    (hU : U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η)) :
    0 ≤ (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ idxType ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ idxType) ≤ G := by
  rcases grid_params_scale_bounds hR hκ with ⟨hm, hl, hL, hX, -, hA, hB, hG, -⟩
  set M := (m : ℝ)
  set B := M ^ 2 * wd
  have hm1 : 1 ≤ M := by linarith
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  constructor
  · positivity
  grw [← hG, hU, Real.exp_monotone (show g.η ≤ 1 by linarith [g.log_step_le_one_fiftieth]),
    Real.exp_one_lt_three.le, (pow_le_pow_right₀ hX hKappaSubLe).trans hR.log_bound_pow_le_mesh,
    show ℓ ≤ M by linarith, hA, hA]
  have H (n) : n ≤ 15 → _ := pow_le_pow_right₀ hm1
  linear_combination 4 * B * H 9 (by decide) + 16 * B * H 13 (by decide) +
    35.6 * B * pow_le_pow_left₀ (by positivity) hB 3 + 220.4 * pow_nonneg hB0 4

/-- Bounds the combined split-window degree budget plus S^31 by a single polynomial factor in 200 times ell. -/
theorem grid_degree_budget_le_pow {κ idxType : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (hKappaSubLe : idxType ≤ κ) {t : ℝ}
    (ht : t ≤ 4 * ((m : ℝ) ^ 2 * wd)) :
    ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) +
        ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ idxType)) + S ^ 31 ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3) := by
  rcases grid_params_scale_bounds hR hκ with ⟨hm, hl, hL, hX, hA, -, hB, -, hS, -⟩
  set M := (m : ℝ)
  set A := ((2 ^ h : ℕ) : ℝ)
  set B := M ^ 2 * wd
  have hm1 : 1 ≤ M := by linarith
  have : 0 ≤ B := le_trans (by positivity) hB
  have hY : 2 + 4 * (200 * ℓ) ^ idxType ≤ 4 * (200 * ℓ) ^ (κ + 3) := by
    grw [← pow_le_pow_right₀ hX (show idxType + 1 ≤ κ + 3 by omega)]
    rw [pow_succ]
    nlinarith [one_le_pow₀ (n := idxType) hX, hR.log_bound_ge_two_hundred]
  grw [ht, hS]
  linear_combination A * B * (M * (by nlinarith : ℓ * (2 * ℓ) ≤ M * M) + pow_le_pow_right₀ hm1 (by decide : 3 ≤ 6) + hA) +
    B * (A + 1) * (by bound : 1 ≤ A) + A ^ 2 * B * hY

/-- Bounds the square-root total approximation error for split tiled windows by m^-2 times the split count. -/
theorem sqrt_grid_l2_error_le_inv_sq {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) {e₁ : ℝ}
    (he₁ : e₁ ≤ ((m : ℝ) ^ 30)⁻¹) :
    Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η) +
        10 ^ 4 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ^ 2 *
          (((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S + e₁) * ℓ) ≤
      ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by
  rcases grid_params_scale_bounds hR hκ with ⟨hm, hl, hL, -, hA, hA', -, -, -, hη, hη', hS, -⟩
  rw [Real.sqrt_mul_self (by positivity), Real.sqrt_le_left (by positivity), inv_mul_eq_div,
    div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
  refine grid_l2_error_mul_pow_four_le hm hA hA' hη.le ?_ (by positivity) (inv_mul_cancel₀ (by positivity))
    ?_ he₁ hl (by linarith)
  · grw [hη']; bound
  · simpa [one_div] using inv_anti₀ (by positivity) hS

end ShuktaAnalysis.GridWindowSetup
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
namespace IntervalIndicatorTelescoping

theorem sum_Ioc_indicator_eq_Ioc_indicator {M : Type*} [AddCommMonoid M] {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b)
    (f : ℝ → M) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator f μ = (Set.Ioc (x a) (x b)).indicator f μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end IntervalIndicatorTelescoping

namespace TiledWindowSupport

/-- Collapses the sum of consecutive exponential grid-cell indicators into the indicator of a single half-open interval. -/
theorem sum_grid_cell_indicator_eq_Ioc (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ∑ i ∈ Finset.Ico i₀ i₁, (g.encodedInput i).indicator (fun _ => (1 : ℝ)) μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  have := IntervalIndicatorTelescoping.sum_Ioc_indicator_eq_Ioc_indicator (x := fun i : ℕ => g.β * Real.exp (i * g.η))
    (fun i j hij => by have := g.log_step_pos; have := g.base_scale_pos; dsimp only; gcongr) h (fun _ => (1 : ℝ)) μ
  simpa [IsScaledIntegral.encodedInput] using this

theorem step_profile_zero_eq_indicator_Ioc (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ((g.intervalBlockDigitProfile i₀ i₁ 0 μ : ℝ≥0) : ℝ) =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  rw [← sum_grid_cell_indicator_eq_Ioc g h]
  simp only [IsScaledIntegral.intervalBlockDigitProfile, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.encodedInput i <;> simp [Set.indicator, hi]


theorem measurable_tiled_window (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (tiledWindowProfile e η h β j₁ j₂) := by
  unfold tiledWindowProfile
  exact Measurable.ite measurableSet_Ioi ((measurable_of_countable (discreteTiledWindow e η h j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))) measurable_const



end TiledWindowSupport
end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, DigitSampleSpace → Λ α}

open Classical in
theorem jointly_indep_of_factors (hT : IsIndependentDigitFamily T) {Δ : σ → Type} {A : ∀ α, DigitSampleSpace → Δ α}
    (hA : ∀ α, IsDeterminedBy (A α) (T α)) : IsIndependentDigitFamily A := by
  refine ⟨fun α => (hT.1 α).local_of_determined_by (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := fun α ω => ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩,
    fun h => by obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2; exact (hA α ω' ω h1).symm.trans h2⟩
  rw [Finset.prod_congr rfl fun α _ => (fin_prob_congr fun ω => hS α ω).trans
      (uniform_event_prob_comp_equiv (hT.1 α) (· ∈ S α) (s := Finset.univ) fun _ => Finset.mem_univ _),
    fin_prob_congr fun ω => (forall_congr' fun α => hS α ω).trans Fintype.mem_piFinset.symm,
    uniform_event_prob_comp_equiv (Loc.indexedSubspaceProduct hT.1) (· ∈ Fintype.piFinset S) (s := Finset.univ) fun _ => Finset.mem_univ _]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun v _ => (fin_prob_congr fun ω => funext_iff).trans (hT.2 v)

/-- Lifts coordinatewise independence of factors of a jointly independent family to independence of the full product variables. -/
theorem indep_pi_of_jointly_indep_factors (hT : IsIndependentDigitFamily T) {Δ Δ' : σ → Type} {A : ∀ α, DigitSampleSpace → Δ α} {B : ∀ α, DigitSampleSpace → Δ' α}
    (hA : ∀ α, IsDeterminedBy (A α) (T α)) (hB : ∀ α, IsDeterminedBy (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, IsDeterminedBy (commonRefinement (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := jointly_indep_of_factors hT hA
  have iB := jointly_indep_of_factors hT hB
  refine ⟨Loc.indexedSubspaceProduct iA.1, Loc.indexedSubspaceProduct iB.1, fun a b => ?_⟩
  have e1 : uniformEventProb (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      uniformEventProb (fun ω => ∀ α, commonRefinement (A α) (B α) ω = (a α, b α)) := by
    refine fin_prob_congr fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, commonRefinement]
    exact forall_and.symm
  rw [e1]
  simp only [funext_iff]
  rw [(jointly_indep_of_factors hT hAB).2, iA.2, iB.2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => (fin_prob_congr fun ω => by simp only [commonRefinement, Prod.mk.injEq]).trans ((hi α).2.2 _ _)



/-- Splits a jointly independent family of independent pairs into a jointly independent sum-indexed family. -/
theorem jointly_indep_sum_of_pairs {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j} {Z' : ∀ j, DigitSampleSpace → Δ j}
    (hP : IsIndependentDigitFamily fun j => commonRefinement (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    IsIndependentDigitFamily (fun x : ι ⊕ ι => Sum.rec (motive := fun x => DigitSampleSpace → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · rcases x with j | j
    exacts [(hi j).1, (hi j).2.1]
  · have e1 : uniformEventProb (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => DigitSampleSpace → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        uniformEventProb (fun ω => ∀ j, commonRefinement (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine fin_prob_congr fun ω => ?_
      simp only [Sum.forall, commonRefinement]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    refine e1.trans ((hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))).trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (fin_prob_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end ShuktaAnalysis
end
end
end

section
@[expose] public section

namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas



theorem jointly_indep_comp {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z)
    (f : ∀ α, Γ α → Δ α) : IsIndependentDigitFamily fun α => f α ∘ Z α := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_support_realization
  have hloc : ∀ α, Loc (f α ∘ Z α) := fun α => (h.1 α).comp (f α)
  refine ⟨hloc, fun c => ?_⟩
  have key := (independent_family_of_disjoint_support (I := I) (fun α x y hxy => congrArg (f α) (hI α hxy)) hd :
    IsIndependentDigitFamily fun α => renameDigits g (f α ∘ Z α)).2 c
  rw [show (fun ω => ∀ α, renameDigits g (f α ∘ Z α) ω = c α) = renameDigits g (fun ω => ∀ α, (f α ∘ Z α) ω = c α) from rfl,
    digit_event_prob_rename g (show Loc fun ω => ∀ α, (f α ∘ Z α) ω = c α from
      (Loc.indexedSubspaceProduct hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α))] at key
  rw [key]
  exact Finset.prod_congr rfl fun α _ => digit_event_prob_rename g ((hloc α).comp (fun y => y = c α))

end ShuktaAnalysis
end
end

section
@[expose] public section

open scoped BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations

theorem uniformEventProb_exists_le_sum {ι : Type} (s : Finset ι) (A : ι → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, uniformEventProb (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [DigitProbability.eventProb_eq_zero_of_forall_not fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (DigitProbability.eventProb_le_add_of_covered (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC ⟨i, hi, hA⟩ =>
      (Finset.mem_insert.mp hi).elim (fun h => hB (h ▸ hA)) fun hi => hC ⟨i, hi, hA⟩).trans (add_le_add le_rfl ih)
end ShuktaAnalysis
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

section Line
variable {K : Type} [Field K]

theorem onePoint_eq_of_linear_annihilation {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {x y : OnePoint K}
    (hx : a * (PolynomialFiltrations.toRealCoordinates x).1 + b * (PolynomialFiltrations.toRealCoordinates x).2 = 0) (hy : a * (PolynomialFiltrations.toRealCoordinates y).1 + b * (PolynomialFiltrations.toRealCoordinates y).2 = 0) : x = y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp [PolynomialFiltrations.toRealCoordinates] at hx hy ⊢
  · rcases hab with h | h
    · exact h hx
    · exact h (by simpa [hx] using hy)
  · rcases hab with h | h
    · exact h hy
    · exact h (by simpa [hy] using hx)
  · exact mul_left_cancel₀ (fun h0 => hab.elim (· h0) (· (by simpa [h0] using hx))) (by linear_combination hx - hy)



theorem projective_eval_eq_affine_eval [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) {q : K × K} (hq : D.IsOffDivisor q) :
    D.divisorFiltration.evaluationFiber q = D.evaluationFiber q := by
  apply ValuedFiltration.ext
  funext a
  simp only [PolynomialFiltrations.FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2, D.divisor_evaluation_filtration_step hq]
  exact D.divisor_generated_eval_off_divisor _ hq

end Line


end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis

open ShuktaAnalysis.StepBoxUnion

theorem blockScaleFactor_pos (B : ℕ) : 0 < boxIntercept B := by
  unfold boxIntercept
  positivity

theorem one_le_blockScaleFactor (B : ℕ) : 1 ≤ boxIntercept B := by
  unfold boxIntercept
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem blockScaleFactor_le_seven_thirds {B : ℕ} (hB : 2 ≤ B) : boxIntercept B ≤ 7 / 3 := by
  unfold boxIntercept
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem scaledStepWidth_pos (B : ℕ) : 0 < boxStep B := by
  unfold boxStep
  positivity

theorem blockScaleFactor_mul_inv_eq_stepWidth (B : ℕ) : boxIntercept B * (1 / (2 * ((B : ℝ) + 5))) = boxStep B := by
  unfold boxIntercept boxStep
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem blockHeight_cast_pos (B₁ : ℕ) : (0 : ℝ) < boxScale B₁ := by
  unfold boxScale
  positivity

theorem blockCutoffScale_pos (m : ℕ) {wd r : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < bandNormalizedScale m wd r B := by
  have := blockScaleFactor_pos B
  have := blockHeight_cast_pos (stepBandLimit m)
  have : (1 : ℝ) ≤ B := by exact_mod_cast hB
  unfold bandNormalizedScale
  positivity

theorem blockScaleFactor_mul_two_div_cutoff_eq (m : ℕ) {wd r : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    boxIntercept B * (2 * μ / bandNormalizedScale m wd r B) = 4 * B * (μ / (r * wd)) / boxScale (stepBandLimit m) := by
  unfold bandNormalizedScale
  have hg := (blockScaleFactor_pos B).ne'
  have hW := (blockHeight_cast_pos (stepBandLimit m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem stepDigitProfile_max_zero_eq (γ e : ℝ) (N : ℕ) : AdjacentProfileAveraging.geometricIteration (max γ 0) e N = AdjacentProfileAveraging.geometricIteration γ e N := by
  unfold AdjacentProfileAveraging.geometricIteration
  rw [show AdjacentProfileAveraging.thetaSeries (max γ 0) e = AdjacentProfileAveraging.thetaSeries γ e from funext (theta_series_max_zero γ e)]

theorem blockScaleFactor_mul_stepDigitProfile (γ : ℝ) (B N i : ℕ) :
    boxIntercept B * AdjacentProfileAveraging.geometricIteration γ (1 / (2 * ((B : ℝ) + 5))) N i = AdjacentProfileAveraging.geometricIteration (boxIntercept B * γ) (boxStep B) N i := by
  rw [← blockScaleFactor_mul_inv_eq_stepWidth B, theta_iterate_zero_error_scale (blockScaleFactor_pos B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem log_one_add_inv_mul_stepWidth_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) :=
  mul_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by linarith [scaledStepWidth_pos B])

theorem cutoffKernel_le_one_sub_two_div (k : ℕ) (lam μ : ℝ) : triangularSlopeExpression k lam μ ≤ 1 - 2 * μ / lam := by
  unfold triangularSlopeExpression
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem remainderBoxProfile_le_targetProfile (m k : ℕ) {wd r : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    bandLogReductionSum m k wd r μ i ≤ weightedBoxProfile (stepBandLimit m) (μ / (r * wd)) i := by
  unfold bandLogReductionSum weightedBoxProfile
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, blockScaleFactor_mul_stepDigitProfile]
  apply mul_le_mul_of_nonneg_left _ (log_one_add_inv_mul_stepWidth_nonneg B)
  apply theta_iterate_monotone_gamma _ _ _ i
  unfold boxGamma
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (cutoffKernel_le_one_sub_two_div k (bandNormalizedScale m wd r B) μ) (blockScaleFactor_pos B).le
  rw [mul_sub, mul_one, blockScaleFactor_mul_two_div_cutoff_eq m hTransportedMembership hr hB1] at h1
  exact h1

theorem remainderBoxProfile_eq_of_threshold_le {m k : ℕ} {wd r j₀ μ : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) (hCutoffComparison : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    bandLogReductionSum m k wd r μ i = weightedBoxProfile (stepBandLimit m) (μ / (r * wd)) i := by
  unfold bandLogReductionSum weightedBoxProfile
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨h2, hBm⟩ := Finset.mem_Icc.1 hB
  have hC := blockCutoffScale_pos m hTransportedMembership hr (by omega : 1 ≤ B)
  have : bandNormalizedScale m wd r B ≤ μ * k := by
    have := blockScaleFactor_le_seven_thirds h2
    have := blockScaleFactor_pos B
    have : (2:ℝ) ≤ B := by exact_mod_cast h2
    have h3 : boxScale (stepBandLimit m) ≤ m := by unfold boxScale; unfold stepBandLimit at hBm ⊢; omega
    have : (boxScale (stepBandLimit m) : ℝ) ≤ m := by exact_mod_cast h3
    unfold bandNormalizedScale
    rw [div_le_iff₀ (by positivity)]
    calc boxIntercept B * boxScale (stepBandLimit m) * r * wd ≤ 7 / 3 * m * 2 * wd := by gcongr
      _ ≤ μ * k * (2 * B) := by nlinarith [mul_le_mul_of_nonneg_left hμ (by positivity : (0:ℝ) ≤ k), (by positivity : 0 ≤ (m:ℝ) * wd)]
  rw [mul_assoc, blockScaleFactor_mul_stepDigitProfile, ← stepDigitProfile_max_zero_eq]
  unfold boxGamma triangularSlopeExpression
  rw [min_eq_left ((one_le_div hC).2 this), show 2 * (1:ℝ) - 1 - 2 * μ / bandNormalizedScale m wd r B = 1 - 2 * μ / bandNormalizedScale m wd r B by ring,
    mul_sub, mul_one, blockScaleFactor_mul_two_div_cutoff_eq m hTransportedMembership hr (by omega)]

theorem remainderBoxProfile_eq_zero_of_le {m k : ℕ} {wd r μ : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : bandLogReductionSum m k wd r μ i = 0 := by
  unfold bandLogReductionSum
  refine Finset.sum_eq_zero fun B hB => ?_
  obtain ⟨h2, hBm⟩ := Finset.mem_Icc.1 hB
  have hC := blockCutoffScale_pos m hTransportedMembership hr (by omega : 1 ≤ B)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hU : 2 * (r * wd) ≤ bandNormalizedScale m wd r B := by
    unfold bandNormalizedScale
    rw [le_div_iff₀ (by positivity)]
    have : (B : ℝ) ≤ stepBandLimit m := by exact_mod_cast hBm
    have : (2:ℝ) ≤ B := by exact_mod_cast h2
    have := one_le_blockScaleFactor B
    have : 4 * ((B : ℝ) + 1) ≤ boxScale (stepBandLimit m) := by unfold boxScale; push_cast; linarith
    have : 4 * ((B : ℝ) + 1) ≤ boxIntercept B * boxScale (stepBandLimit m) := by
      nlinarith [(blockHeight_cast_pos (stepBandLimit m)).le]
    nlinarith [mul_pos hr hTransportedMembership]
  have hneg : triangularSlopeExpression k (bandNormalizedScale m wd r B) μ ≤ 0 := by
    unfold triangularSlopeExpression
    have := min_le_right 1 (μ * k / bandNormalizedScale m wd r B)
    rw [le_div_iff₀ (by positivity)] at hμ
    have : μ * k - μ ≤ 1 / 2 * bandNormalizedScale m wd r B := by rcases le_or_gt μ 0 with h0 | h0 <;> nlinarith
    have : 2 * (μ * k / bandNormalizedScale m wd r B) - 2 * μ / bandNormalizedScale m wd r B ≤ 1 := by
      rw [mul_div_assoc', ← sub_div, div_le_iff₀ hC]; linarith
    linarith
  rw [mul_assoc, blockScaleFactor_mul_stepDigitProfile, theta_iterate_eq_zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (blockScaleFactor_pos B).le hneg) (scaledStepWidth_pos B).le]
  simp

theorem remainderBoxProfile_nonneg (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ bandLogReductionSum m k wd r μ i := by
  unfold bandLogReductionSum
  exact Finset.sum_nonneg fun B _ => mul_nonneg (mul_nonneg (log_one_add_inv_mul_stepWidth_nonneg B) (blockScaleFactor_pos B).le) (geometric_iteration_nonneg _ _ _ i)

theorem antitone_remainderBoxProfile (m k : ℕ) (wd r μ : ℝ) : Antitone (bandLogReductionSum m k wd r μ) := fun i j hij => by
  unfold bandLogReductionSum
  exact Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (theta_iterate_antitone_index _ _ _ hij) (mul_nonneg (log_one_add_inv_mul_stepWidth_nonneg B) (blockScaleFactor_pos B).le)

theorem measurable_remainderBoxProfile (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => bandLogReductionSum m k wd r μ i := by
  unfold bandLogReductionSum
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (continuous_theta_iterate_gamma _ _ _).comp
  unfold triangularSlopeExpression
  fun_prop

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis


namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)

theorem stepHeight_mono_of_lt {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.binomialLayer i ≤ t.binomialLayer j := by
  unfold binomialLayer
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem stepHeight_le_levelCount (i : ℕ) : t.binomialLayer i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem exists_threshold_index_lt_stepHeight (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.binomialLayer i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.binomialLayer i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.stepHeight_mono_of_lt hai hi)

end EquivariantLimitData

/-- Represents the lower equivariant limit profile as a sum of interval indicator digit profiles. -/
theorem EquivariantLimitData.exists_endpoints_eq_sum_indicator {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.gridEndpoint L ∧
      t.prefixRankDropProfile L = ∑ d ∈ Finset.range n', initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a ha0 ha using t.exists_threshold_index_lt_stepHeight
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with hScalarArgumentDef
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.log_step_pos.le)) g.base_scale_pos.le
  have hm : Monotone a := fun d d' hdd' => by
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (ha0 d).trans (not_lt.mp h)
  have htop : a n' = L := le_antisymm (ha0 n') (not_lt.mp fun h => by
    have := (ha n' (a n') h).mpr le_rfl; have := t.stepHeight_le_levelCount (a n'); omega)
  have hGridCellMem : ∀ i, g.encodedInput i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [IsScaledIntegral.encodedInput, x]
  have hxa : Monotone fun d => x (a d) := hx.comp hm
  refine ⟨fun d => x (a d), hxa, fun d => by simpa [x] using hx (Nat.zero_le (a d)), fun d => ⟨a d, ha0 d, rfl⟩, ?_, ?_⟩
  · show x (a n') = _
    rw [htop]
    rfl
  funext m μ
  have hs : (Finset.range L).filter (fun i => m < t.binomialLayer i) = Finset.Ico (a m) L := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h => ⟨(ha m i h.1).mp h.2, h.1⟩, fun h => ⟨h.2, (ha m i h.2).mpr h.1⟩⟩
  have hs' : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  simp only [EquivariantLimitData.prefixRankDropProfile]
  rw [← Finset.sum_filter, hs]
  simp only [hGridCellMem, Finset.sum_apply, initialIndicatorProfile, ite_apply, Pi.zero_apply]
  rw [IntervalIndicatorTelescoping.sum_Ioc_indicator_eq_Ioc_indicator hx (ha0 m) _ μ, ← Finset.sum_filter, hs']
  by_cases hmn : m ≤ n'
  · rw [IntervalIndicatorTelescoping.sum_Ioc_indicator_eq_Ioc_indicator hxa hmn _ μ, htop]
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, le_antisymm (ha0 m) (htop ▸ hm (by omega))]
    simp

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory

noncomputable section
namespace ShuktaAnalysis.StepGadgetThresholdLemmas

open ShuktaAnalysis.StepBoxUnion

theorem scaleBin_index_eq_of_mem {g : ShuktaAnalysis.IsScaledIntegral} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.encodedInput i) (hj : μ ∈ g.encodedInput j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.encodedInput p → μ ∈ g.encodedInput q → False := fun p q hpq hp hq => by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hpq : (p:ℝ) + 1 ≤ q) g.log_step_pos.le)) g.base_scale_pos.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  exacts [(key i j h hi hj).elim, h, (key j i h hj hi).elim]

theorem linearSliceRamp_nonneg_and_le_one (A a : ℕ) (x : ℝ) : 0 ≤ ShuktaAnalysis.basePoint A a x ∧ ShuktaAnalysis.basePoint A a x ≤ 1 := by
  unfold ShuktaAnalysis.basePoint
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem lt_levelExtensionGadget_of_lt_profile {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < weightedBoxProfile B y d) : d < exists_level_extension_gadget B c y := by
  have : d < boxScale B := by
    by_contra! hd
    have : (boxScale B : ℝ) ≤ d := by exact_mod_cast hd
    have : (12 : ℝ) ≤ boxScale B := by exact_mod_cast (by unfold boxScale; omega : 12 ≤ boxScale B)
    have : (boxScale B : ℝ) / 8 + 2 ≤ d := by linarith
    rw [box_profile_eq_zero_of_index_ge hy this] at h
    linarith
  have := Finset.card_le_card (show Finset.range (d + 1) ⊆ (Finset.range (boxScale B)).filter fun i => c < weightedBoxProfile B y i from
    fun i hi => by
      simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢
      exact ⟨by omega, h.trans_le (box_profile_antitone_index B y (by omega))⟩)
  rw [Finset.card_range] at this
  unfold exists_level_extension_gadget boxSuperlevelCount
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (this.trans (le_max_right _ _))

theorem lt_targetProfile_of_lt_levelGadget {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < exists_level_extension_gadget B c y) :
    c < weightedBoxProfile B y d := by
  by_contra! hW
  have := Finset.card_le_card (show ((Finset.range (boxScale B)).filter fun i => c < weightedBoxProfile B y i) ⊆ Finset.range d from
    fun i hi => Finset.mem_range.2 (by by_contra! h'; linarith [(Finset.mem_filter.1 hi).2, box_profile_antitone_index B y h']))
  unfold exists_level_extension_gadget boxSuperlevelCount at h
  rw [Finset.card_range] at this
  rcases lt_max_iff.1 h with h | h <;> omega

end ShuktaAnalysis.StepGadgetThresholdLemmas
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis

/-- Constructs scaled analytic regime parameters and modulus admissibility bounds from scale and integral hypotheses. -/
theorem exists_scaled_regime_and_modulus_bounds (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → HasAccurateScaledWindow c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        PrimeWindowRegime κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ matrixDefectLogSum S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ commonModulus : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ commonModulus → Real.log commonModulus ≤ m * ℓ ^ 2 →
          IsAdmissibleShiftModulus κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) commonModulus) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          IsAdmissibleShiftModulus κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  have k2 : 10 * κ ≤ κ ^ 2 := by nlinarith
  have k3 : 10 * κ ^ 2 ≤ κ ^ 3 := by nlinarith
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  rintro m ℓ sc g L hm hℓ - - ⟨⟨he, -⟩, -, hKT, hTβ, hlo, hΛ, hfl, hsh, -⟩ hY hℓm hℓc hη hL htop hT
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (sc.ω.prime_weights_sum_one ▸ one_ne_zero)
  have hb := sc.has_bounded_filtration_support
  have hβ := g.base_scale_pos
  have hE0 := mul_pos hβ (Real.exp_pos (L * g.η))
  have hm6 : (10 : ℝ) ^ 6 ≤ m := by norm_cast; linarith
  have m1 : (1 : ℝ) ≤ m := by linarith
  have T1 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_scale
  have mc : (m : ℝ) ≤ m ^ (10 ^ 7 * κ ^ 3) := le_self_pow₀ m1 (by positivity)
  have mT := mc.trans hT
  have Q := fun (p q : ℕ) (h : p ≤ q) =>
    (pow_le_pow_left₀ (by positivity) mT p).trans (pow_le_pow_right₀ T1 h)
  have TB : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by positivity) ((one_le_pow₀ T1).trans hTβ)
  have mB := mT.trans TB
  have hB := T1.trans TB
  have hlB := fun p (hp : p ≤ 10 ^ 7 * κ ^ 3) =>
    (Real.log_le_log (by positivity) (((pow_le_pow_right₀ hB hp).trans hlo).trans ((hb P₀ hP₀).1.trans (hb P₀ hP₀).2))).trans hY
  have h200 : 200 ≤ ℓ := by
    have := hlB 200 (by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at this
    linarith [(Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_d9, sc.hundred_le_scale] : Real.exp 1 ≤ g.β * sc.T)]
  have evT : Real.exp (L * g.η) ≤ sc.T := by nlinarith [(one_le_mul_of_one_le_of_one_le (one_le_pow₀ m1) (one_le_pow₀ m1) : (1 : ℝ) ≤ m ^ 2 * m ^ (40 * κ + 2))]
  have h4 := htop.trans (mul_le_mul_of_nonneg_left hKT hβ.le)
  have hX : _ ≤ (g.β * sc.T) ^ (10 ^ 7 * κ ^ 3) := (pow_le_pow_left₀ (by positivity) (mul_le_mul h4 (pow_le_pow_left₀ (by positivity) mB (40 * κ)) (by positivity) (by positivity)) κ).trans (by rw [← pow_succ', ← pow_mul]; exact pow_le_pow_right₀ hB (by linarith))
  have hSG : _ ≤ g.β := (pow_le_pow_left₀ (by positivity) (mul_le_mul (Q (40 * κ) _ le_rfl) evT (by positivity) (by positivity)) κ).trans (by rw [← pow_succ, ← pow_mul]; exact (pow_le_pow_right₀ T1 (by linarith)).trans hTβ)
  have hPY := fun P hP n => mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hb P hP).2 n) hX (by positivity) (pow_nonneg ((Nat.cast_nonneg _).trans (hb P hP).2) n)
  have hM : ∀ p q, p < q → ∀ c ≤ 8, c * (m : ℝ) ^ p ≤ m ^ q := fun p q h c hc =>
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((pow_succ' (m : ℝ) p).symm.le.trans (pow_le_pow_right₀ m1 h))
  refine ⟨Nat.log 2 (m ^ 6) + 1, m ^ (50 * κ ^ 2), (m : ℝ) ^ (40 * κ), (g.β * sc.T) ^ (2000 * κ),
    ⟨⟨le_trans (by linarith) (le_self_pow₀ m1 (by omega)), (pow_le_pow_left₀ (by positivity) mB _).trans_eq' (by ring),
      (hlB _ (by linarith)).trans (hℓm.trans (le_self_pow₀ m1 (by omega))), by rw [← pow_mul]; exact (pow_le_pow_right₀ hB (by linarith)).trans hΛ⟩,
    hm6, h200, (pow_le_pow_left₀ (by positivity) (by nlinarith : 200 * ℓ ≤ ℓ ^ 2) κ).trans (by rw [← pow_mul]; exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hℓc),
    hκ, le_rfl, (Real.log_le_log (by positivity) (pow_le_pow_left₀ (by positivity) mB _)).trans (hlB _ (by linarith)),
    hlB _ (by linarith), fun P hP => (Real.log_le_log (Nat.cast_pos.2 P.2.pos) (hb P hP).2).trans hY,
    fun P hP => (hsh P hP).imp_right (·.trans (by gcongr; rw [← pow_mul]; exact Q _ _ (by linarith))),
    (hX.trans hlo).trans hfl.le, hX.trans hΛ, (pow_le_pow_left₀ (by positivity) h4 4).trans (pow_le_pow_right₀ hB (by omega)),
    hSG, by push_cast; rw [← pow_mul]; exact pow_le_pow_right₀ m1 (by linarith),
    by push_cast; exact (mul_le_mul_of_nonneg_right (hM (40 * κ + 3) _ (by linarith) 2 (by norm_num)) hE0.le).trans_eq' (by ring),
    by push_cast; rw [mul_assoc, ← pow_add]; exact (hM _ _ (by linarith) 8 le_rfl).trans hL,
    (mul_le_mul_of_nonneg_right ((hM (40 * κ + 4) _ (by linarith) 6 (by norm_num)).trans hL) hE0.le).trans_eq' (by ring),
    by push_cast; rw [← pow_add, ← pow_mul, ← pow_add]; exact (Q _ _ (by linarith)).trans hTβ,
    le_rfl, htop, hη.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ m1 (by linarith))),
    by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) _).le,
    by norm_cast; rw [pow_succ]; linarith [Nat.pow_log_le_self 2 (pow_ne_zero 6 (by omega : m ≠ 0))],
    Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.cast_zero, zero_mul, Real.exp_zero] at hL; linarith)⟩,
    by rw [← pow_mul]; exact pow_le_pow_right₀ m1 (by linarith), ?_,
    he.trans (inv_anti₀ (by positivity) (Q _ _ (by linarith))),
    fun q hq hlq => ⟨fun P hP => (hPY P hP _).trans hq, hlq⟩, fun q hq hlq => ⟨fun P hP => (hPY P hP 1).trans (by rwa [pow_one]), hlq⟩⟩
  have := sc.entropy_drop_pos
  rw [matrixDefectLogSum, inv_pow, ← pow_mul]
  grw [sc.mismatch_le_error_ratio_pow, div_le_self this.le T1, he, inv_pow, ← pow_mul]
  exact inv_anti₀ (by positivity) (Q _ _ (by linarith))


end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open ShuktaAnalysis.StepBoxUnion

/-- Normalized step-box weight factor scaling the quartic smoothing kernel at level parameter m. -/
def quarticTileWeight (m : ℕ) : ℝ := boxScale (stepBandLimit m) / (96 * profileHeightBound (stepBandLimit m))

private theorem quarticTile_bounds {m : ℕ} (hm : 12 ≤ m) :
    2 ≤ stepBandLimit m ∧ (12 : ℝ) ≤ boxScale (stepBandLimit m) ∧ (boxScale (stepBandLimit m) : ℝ) ≤ m ∧
      3 * (m : ℝ) ≤ 4 * boxScale (stepBandLimit m) ∧ 1 ≤ profileHeightBound (stepBandLimit m) := by
  have h12 : (12 : ℝ) ≤ boxScale (stepBandLimit m) := by norm_cast; unfold boxScale stepBandLimit; omega
  refine ⟨?_, h12, ?_, ?_, ?_⟩ <;> try (norm_cast; simp only [boxScale, stepBandLimit]; omega)
  unfold profileHeightBound
  linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (h12.trans' (by norm_num))]

private theorem sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem quarticTile_gadget_sum_le {m A : ℕ} (hm : 12 ≤ m) (hA : m ≤ A) {y : ℝ} (hy : 0 < y) :
    ∑ a ∈ Finset.range A, (exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y : ℝ) ≤
      A * quarticTileWeight m * quarticSmoothingKernel y + 8 * A := by
  obtain ⟨hB, -, -, -, hΩ⟩ := quarticTile_bounds hm
  have := (abs_le.1 (padded_count_sum_approx_quartic_kernel (A := A) hB (by unfold boxScale stepBandLimit; omega) hy)).2
  rw [← sum_range_succ_eq_sum_Icc] at this
  have hA0 : (0 : ℝ) < A := Nat.cast_pos.2 (by omega)
  unfold quarticTileWeight
  field_simp at this ⊢
  nlinarith

variable {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ} (h : StepBoxUnionParams g L m A k wd r iA tileEnd)
include h

/-- Establishes two-sided bounds comparing the quartic tile weight with m over log m and m. -/
theorem div_log_le_quarticTileWeight_and_le : (m : ℝ) / (2000 * Real.log m) ≤ quarticTileWeight m ∧ quarticTileWeight m ≤ m := by
  obtain ⟨-, h12, hM, h3, hΩ⟩ := quarticTile_bounds h.m_ge
  have := Real.log_le_log (by positivity) hM
  simp only [quarticTileWeight, profileHeightBound] at *
  have hl : 0 < Real.log m := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m), mul_le_mul_of_nonneg_right h3 hl.le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hΩ (Nat.cast_nonneg m)]

/-- Bounds the sum of tiled step-slice profiles below by the scaled quartic smoothing kernel. -/
theorem quarticSmoothing_le_sum_stepSlice {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.gridEndpoint L ≤ μ) :
    A * quarticTileWeight m * quarticSmoothingKernel (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, scaledDepthRatio m A wd (r α) a (r α * μ) := by
  obtain ⟨hB, h12, hM, -, hΩ⟩ := quarticTile_bounds h.m_ge
  have hA : (m : ℝ) ≤ A := by exact_mod_cast h.mesh_le_tile_count
  have hy : 0 < μ / wd :=
    div_pos (by linarith [show 0 < g.gridEndpoint L from mul_pos g.base_scale_pos (Real.exp_pos _)]) h.scale_parameter_pos
  simp_rw [scaledDepthRatio, mul_div_mul_left μ wd (by linarith [(h.scale_factor_mem_Icc α hα).1] : (0 : ℝ) < r α).ne']
  have := (abs_le.1 ((depth_sum_approx_quartic_kernel hB h.one_le_tile_count hy).trans
    (mul_le_of_le_one_right (by positivity) (min_le_left _ _)))).1
  rw [← sum_range_succ_eq_sum_Icc] at this
  have hA0 : (0 : ℝ) < A := by linarith
  unfold quarticTileWeight
  field_simp at this ⊢
  nlinarith

/-- Bounds the sum of tiled equivariant limit slices above by the scaled quartic smoothing kernel. -/
theorem sum_limitSlice_le_quarticSmoothing {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.gridEndpoint L ≤ μ) :
    ∑ a ∈ Finset.range A, (stepBoxLimitData h α a hα).limitRankIntegrand (r α * μ) ≤
      A * quarticTileWeight m * quarticSmoothingKernel (μ / wd) + 100 * A := by
  obtain ⟨-, -, hM, -, hΩ⟩ := quarticTile_bounds h.m_ge
  obtain ⟨hr, -⟩ := h.scale_factor_mem_Icc α hα
  have hr0 : 0 < r α := by linarith
  have hw := h.scale_parameter_pos
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  have hj : g.β ≤ g.gridEndpoint L := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  have hμ0 : 0 < μ := by linarith
  have hx : g.gridEndpoint L < r α * μ := by nlinarith
  have hy : 0 < μ / wd := by positivity
  have hQ := quartic_smoothing_kernel_nonneg hy
  have hK : 0 ≤ quarticTileWeight m := by unfold quarticTileWeight; positivity
  have hC : 0 ≤ A * quarticTileWeight m * quarticSmoothingKernel (μ / wd) + 100 * A := by positivity
  simp only [EquivariantLimitData.limitRankIntegrand, show ¬ r α * μ ≤ g.β by linarith, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  by_cases hex : ∃ i ∈ Finset.range g.K, r α * μ ∈ g.encodedInput i
  swap
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi => by rw [Set.indicator_of_notMem (hex i hi), mul_zero]]
    exact hC
  obtain ⟨i, hi, hxi⟩ := hex
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => by
    rw [Set.indicator_of_notMem fun hxj => hji (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem hxj hxi), mul_zero],
    Set.indicator_of_mem hxi, Pi.one_apply, mul_one]
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hxi
  have hLi : L < i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left (hx.trans_le hxi.2) hβ.le)) hη.le
  simp only [stepBoxLimitData, stepBoxProfile, show ¬ i < L by omega, ↓reduceIte]
  split_ifs
  · simp only [add_mul, one_mul, Real.exp_add] at hxi
    have hD : 0 < r α * wd := by positivity
    have hst := (div_le_div_of_nonneg_right hxi.1.le hD.le).trans_eq (mul_div_mul_left μ wd hr0.ne')
    have hts : μ / wd ≤ Real.exp g.η * (g.β * Real.exp (i * g.η) / (r α * wd)) := by
      rw [mul_div_assoc', ← mul_div_mul_left μ wd hr0.ne']
      exact div_le_div_of_nonneg_right (by linarith [hxi.2]) hD.le
    refine (quarticTile_gadget_sum_le h.m_ge h.mesh_le_tile_count (by positivity)).trans ?_
    generalize g.β * Real.exp (i * g.η) / (r α * wd) = s at hst hts ⊢
    have hs : 0 < s := by nlinarith [Real.exp_pos g.η]
    have hε := Real.exp_bound' hη.le (by linarith [g.log_step_le_one_fiftieth]) one_pos
    norm_num at hε
    have h2 : quarticSmoothingKernel s ≤ Real.exp g.η * quarticSmoothingKernel (μ / wd) :=
      le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hts hQ, monotone_mul_quartic_kernel hst]) hs
    replace h2 : quarticSmoothingKernel s ≤ quarticSmoothingKernel (μ / wd) + 8 * g.η := by
      nlinarith [mul_le_mul_of_nonneg_right hε hQ, quartic_smoothing_kernel_le_four hy]
    have h3 : quarticTileWeight m * (8 * g.η) ≤ 1 := by
      unfold quarticTileWeight
      field_simp
      nlinarith [h.mesh_mul_step_le_one]
    linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg A) hK), mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) A)]
  · simpa using hC

/-- Bounds the sum of initial tiled step levels in terms of the quartic tile weight. -/
theorem sum_initialTileLevel_le_quarticWeight : ∑ a ∈ Finset.range A, (initialStepBoxHeight m A k a : ℝ) ≤ 4 * A * quarticTileWeight m + 100 * A := by
  obtain ⟨-, -, -, -, hΩ⟩ := quarticTile_bounds h.m_ge
  have hA : (m : ℝ) ≤ A := by exact_mod_cast h.mesh_le_tile_count
  have hy : (0 : ℝ) < 1 / (2 * k) := by have := h.k_pos; positivity
  have hK : 0 ≤ quarticTileWeight m := by unfold quarticTileWeight; positivity
  have h0 : (initialStepBoxHeight m A k 0 : ℝ) ≤ 2 * m := by exact_mod_cast initial_step_box_height_le_two_mul h 0 h.one_le_tile_count
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (A.le_add_right 1)) fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_range_succ']
  unfold initialStepBoxHeight at h0 ⊢
  linarith [quarticTile_gadget_sum_le h.m_ge h.mesh_le_tile_count hy,
    mul_le_mul_of_nonneg_left (quartic_smoothing_kernel_le_four hy) (mul_nonneg (by positivity : (0 : ℝ) ≤ A) hK)]

end ShuktaAnalysis
end
end
end


section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis

theorem IsAdmissibleShiftModulus.mono {κ κ' : ℕ} {ω : PrimeWeightDistribution} {m : ℕ} {ℓ S wd : ℝ} {n q : ℕ}
    (hB : IsAdmissibleShiftModulus κ' ω m ℓ S wd n q) (hκ : κ ≤ κ') (h1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S) :
    IsAdmissibleShiftModulus κ ω m ℓ S wd n q :=
  ⟨fun P hP => le_trans (by gcongr) (hB.1 P hP), hB.2⟩

theorem exp_eta_le_fifty_div_fortyNine (g : IsScaledIntegral) : Real.exp g.η ≤ 50 / 49 := by
  have h := Real.exp_bound_div_one_sub_of_interval' g.log_step_pos (by linarith [g.log_step_le_one_fiftieth])
  have : 1 / (1 - g.η) ≤ 50 / 49 := by
    rw [div_le_div_iff₀ (by linarith [g.log_step_le_one_fiftieth]) (by norm_num)]; linarith [g.log_step_le_one_fiftieth]
  linarith

theorem sum_finProdFinEquiv_symm_eq {A : ℕ} (f : Fin A × Fin A → ℝ) :
    ∑ x : Fin (A * A), f (finProdFinEquiv.symm x) = ∑ α : Fin A, ∑ a : Fin A, f (α, a) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

namespace PrimeWindowRegime
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem ten_pow_six_le_cast_m (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : (10 : ℝ) ^ 6 ≤ m := hR.m_ge

theorem stepCutoff_pos (g : IsScaledIntegral) (L : ℕ) : 0 < g.gridEndpoint L :=
  mul_pos g.base_scale_pos (Real.exp_pos _)

theorem one_le_scaleS (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : 1 ≤ S := by
  linarith [hR.weight_regularity.1]

theorem one_le_cast_k (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : (1 : ℝ) ≤ k :=
  le_trans (one_le_pow₀ hR.one_le_scaleS) hR.scale_pow_le_arity


theorem widthParam_pos (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : 0 < wd :=
  zero_lt_one.trans_le ((one_le_pow₀ hR.one_le_scaleS).trans (RegimeBounds.scale_pow_ten_le_width hR))

theorem eight_mul_stepCutoff_le_m_mul_wd (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : 8 * g.gridEndpoint L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := by linarith [hR.m_ge]
  have := hR.widthParam_pos
  have : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := le_trans (by linarith [hR.m_ge]) (le_self_pow₀ hm (by omega))
  nlinarith [hR.half_width_le_window_log_width, stepCutoff_pos g L]

theorem eight_mul_m_mul_wd_le_sq (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  have := hR.widthParam_pos
  nlinarith [hR.m_ge, mul_pos (by linarith [hR.m_ge] : (0:ℝ) < m) this]


theorem scaledExp_div_m_sq_wd_mem_Icc (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {t : ℕ}
    (h1 : 0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (t * g.η))
    (h2 : g.β * Real.exp (t * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    g.β * Real.exp (t * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := by
  have := hR.widthParam_pos
  have : (1:ℝ) ≤ m := by linarith [hR.m_ge]
  have ha : 0 < (m:ℝ) ^ 2 * wd := by positivity
  have := exp_eta_le_fifty_div_fortyNine g
  constructor
  · rw [le_div_iff₀ ha]; linarith
  · rw [div_le_iff₀ ha]; nlinarith

/-- Constructs tiled step-extension data from exponential endpoint bounds in a scaled analytic regime. -/
theorem tiled_extension_data_of_exp_bounds (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {iA tileEnd : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tileEnd α * g.η) ∧
      g.β * Real.exp (tileEnd α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    StepBoxUnionParams g L m (2 ^ h) k wd (fun α => g.β * Real.exp (tileEnd α * g.η) / ((m : ℝ) ^ 2 * wd)) iA tileEnd where
  m_ge := by have := hR.m_ge; exact_mod_cast (show (12 : ℝ) ≤ m by linarith)
  one_le_tile_count := Nat.one_le_two_pow
  mesh_le_tile_count := by
    exact_mod_cast (le_self_pow₀ (by linarith [hR.m_ge] : (1:ℝ) ≤ m) (by norm_num : 6 ≠ 0)).trans hR.mesh_pow_six_le_two_pow
  one_le_lower_index := hR.one_le_lower_index
  mesh_mul_step_le_one := by
    have : (1:ℝ) ≤ m := by linarith [hR.m_ge]
    grw [hR.log_step_le_one_fiftieth]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ this (by norm_num)
  k_pos := by exact_mod_cast hR.one_le_cast_k
  scale_parameter_pos := hR.widthParam_pos
  scale_factor_mem_Icc := fun α hα => hR.scaledExp_div_m_sq_wd_mem_Icc (hE α hα).2.2.2.2.1 (hE α hα).2.2.2.2.2
  tiles α hα := by
    obtain ⟨h0, h1, h2, -⟩ := hE α hα
    have : g.gridEndpoint L = g.β * Real.exp (L * g.η) := rfl
    have := lt_of_mul_lt_mul_left (by linarith [hR.eight_mul_stepCutoff_le_m_mul_wd, stepCutoff_pos g L] :
      g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η)) g.base_scale_pos.le
    exact ⟨by exact_mod_cast (lt_of_mul_lt_mul_right (Real.exp_lt_exp.1 this) g.log_step_pos.le).le, h0, h1⟩
  lower_scale_ratio_ge α hα := by
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    have hr := hR.scaledExp_div_m_sq_wd_mem_Icc h1 h2
    have := hR.widthParam_pos
    have := hR.one_le_cast_k
    have : (1 : ℝ) ≤ m := by linarith [hR.m_ge]
    rw [div_le_div_iff₀ (by positivity) (by nlinarith [hr.1])]
    nlinarith [hR.two_mul_band_le_arity_grid, stepCutoff_pos g L, hr.2]
  top_eq _ _ := div_mul_cancel₀ _ (by have := hR.widthParam_pos; have : (1:ℝ) ≤ m := (by linarith [hR.m_ge]); positivity)
  lower_level_le α hα := by linarith [(hE α hα).2.2.1, hR.eight_mul_stepCutoff_le_m_mul_wd, stepCutoff_pos g L]


theorem beta_le_stepCutoff_div_three (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.gridEndpoint L / 3 := by
  have := one_le_mul_of_one_le_of_one_le hR.one_le_cast_k (one_le_pow₀ (n := 2) (by linarith [hR.m_ge] : (1:ℝ) ≤ m))
  have := g.base_scale_pos
  show g.β ≤ g.β * g.gridRatioPower L / 3
  nlinarith [hR.arity_mul_mesh_sq_le_grid_span]

theorem one_le_four_mul_m_sq_wd_mul_S (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
  one_le_mul_of_one_le_of_one_le (by nlinarith [one_le_pow₀ (n := 2) (by linarith [hR.m_ge] : (1:ℝ) ≤ m),
    (one_le_pow₀ hR.one_le_scaleS).trans (RegimeBounds.scale_pow_ten_le_width hR)]) hR.one_le_scaleS

theorem twoThousand_mul_log_m_le_ell_pow (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {c : ℕ} (hc : 2 ≤ c) :
    2000 * Real.log m ≤ ℓ ^ c := by
  have hm : (1 : ℝ) ≤ m := by linarith [hR.m_ge]
  have := Real.log_le_log (by positivity) hR.mesh_pow_le_scale
  rw [Real.log_pow] at this
  push_cast at this
  have : (10:ℝ) ≤ κ := by exact_mod_cast hR.exponent_ge_ten
  nlinarith [Real.log_nonneg hm, hR.log_scale_le_log_bound, hR.log_bound_ge_two_hundred,
    pow_le_pow_right₀ (by linarith [hR.log_bound_ge_two_hundred] : (1:ℝ) ≤ ℓ) hc]

theorem two_pow_h_mul_self_le_S_cube (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  push_cast
  grw [hR.two_pow_channels_le, hR.two_pow_channels_le, ← le_self_pow₀ hR.one_le_scaleS (by norm_num : 3 ≠ 0), ← hR.mesh_pow_le_scale,
    ← pow_le_pow_right₀ (by linarith [hR.m_ge] : (1:ℝ) ≤ m) (show 13 ≤ 40 * κ by have := hR.exponent_ge_ten; omega)]
  linear_combination (m:ℝ) ^ 12 * (by linarith [hR.m_ge] : 4 ≤ (m:ℝ))

end PrimeWindowRegime

theorem four_mul_twoHundred_ell_pow_le {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (hAuxiliaryNumericBound : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) := by gcongr <;> nlinarith
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := pow_le_pow_right₀ (by linarith) (by omega)

end ShuktaAnalysis
end
end
end


section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.TwoStageScaleEstimates
open NNReal Real Finset PrimeWeightDistribution

theorem card_mul_le_cubic_budget {T : ℝ} (hT : 100 ≤ T) : T ≤ T ^ 3 := by bound

theorem two_mul_and_cube_le_beta_mul_pow {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (c : ℕ) :
    2 * T ≤ (β * T) ^ (c + 3) ∧ T ^ 3 ≤ (β * T) ^ (c + 3) := by
  grw [← hβ, one_mul, show 2 ≤ T by bound, ← pow_two]
  bound

theorem inv_pow_three_cS_add_three_le {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) : (T ^ (3 * cS + 3))⁻¹ ≤ 1 / T ^ 3 := by
  rw [one_div]
  bound

theorem inv_pow_four_mul_le_div_cube_pow {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) :
    (T ^ (4 * (3 * cS + 30) + 4))⁻¹ ≤ ((T ^ (3 * cS + 3))⁻¹ / T ^ 3) ^ 4 := by
  rw [inv_div_left, inv_pow, ← pow_add, ← pow_mul]
  gcongr
  all_goals linarith

theorem inv_pow_thirty_and_twelve_cS_le {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) :
    (T ^ 30)⁻¹ ≤ 1 / (2 * T) ∧ (T ^ (12 * cS + 130))⁻¹ ≤ ((T ^ 30)⁻¹ / (2 * T)) ^ 4 := by
  grw [one_div, inv_div_left, inv_pow, show 2 ≤ T by bound, ← pow_two, ← pow_add, ← pow_mul]
  and_intros
  all_goals gcongr
  all_goals linarith

theorem scaleGrowth_mono_exp {c c' : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} (h : HasScaledPrimeWindow c sc g sc.T) (hc : c' ≤ c) :
    HasScaledPrimeWindow c' sc g sc.T := by
  have := sc.hundred_le_scale
  revert h
  unfold HasScaledPrimeWindow HasShortIntervalPrimeSupport
  gcongr
  all_goals bound [show 1 ≤ sc.T ^ c by bound]

theorem scaleGrowth_cube_of_three_mul_le {c c' : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} (h : HasScaledPrimeWindow c sc g sc.T) (hc : 3 * c' ≤ c) :
    HasScaledPrimeWindow c' sc g (sc.T ^ 3) := by
  have := sc.hundred_le_scale
  revert h
  simp only [HasScaledPrimeWindow, HasShortIntervalPrimeSupport, mul_pow, ← pow_mul]
  gcongr
  all_goals bound [show 1 ≤ sc.T ^ c by bound]

theorem support_mem_Ioo_of_stepProfile {g : IsScaledIntegral} {a : ℕ → ℝ → ℝ≥0} {T lo : ℝ} (ha : g.IsLogGridStepProfile a) (hβ : 1 ≤ g.β)
    (hK : Real.exp (g.K * g.η) ≤ T) (hlo : g.β * T < lo) : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo := by
  intro m μ h
  by_contra hn
  apply h
  apply ha.2
  rintro i hi ⟨l, u⟩
  apply hn
  have := g.log_step_pos
  grw [← l, u, ← hβ, one_mul, one_le_exp_iff, ← hlo, ← hK]
  constructor
  · positivity
  gcongr
  norm_cast

theorem scaleT_le_upperY_of_growth {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} (h : HasScaledPrimeWindow c sc g sc.T) (hc : 1 ≤ c) : sc.T ≤ sc.Y := by
  rcases nonempty_of_sum_ne_zero $ sc.ω.prime_weights_sum_one ▸ one_ne_zero with ⟨p, hp⟩
  nlinarith [(scaleGrowth_mono_exp h hc).2, sc.hundred_le_scale, sc.has_bounded_filtration_support p hp]

theorem mul_K_mul_eta_le_log_modulus {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} (h : HasScaledPrimeWindow c sc g sc.T) (hc : 1 ≤ c) {q : ℕ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) : sc.n * g.K * g.η ≤ Real.log q := by
  grw [mul_assoc, ← log_exp (_ * _), exp_nat_mul, h.2.1, scaleT_le_upperY_of_growth h hc, ← hq]
  all_goals bound [sc.hundred_le_scale, (scaleGrowth_mono_exp h hc).2, scaleT_le_upperY_of_growth h hc]

theorem sum_add_le_cube_of_card_le {σ : Type} [Fintype σ] {T : ℝ} (hT : 100 ≤ T) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (f g : σ → ℝ) (hf : ∀ α, f α ≤ T) (hg : ∀ α, g α ≤ T) : ∑ α, (f α + g α) ≤ T ^ 3 := by
  grw [hf, hg]
  simp
  nlinarith [sq_nonneg T]

theorem rescaled_G_div_error_pow_twenty_le {T β Λ : ℝ} {ch cS : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ) :
    ((β * T) ^ (2 * ch + 3 * cS + 40) / (T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ Λ := by
  nth_grw 2 [show T ≤ β * T by nlinarith]
  grw [div_inv_eq_mul, ← pow_add, ← pow_mul, ← hΛ]
  gcongr
  bound
  omega

theorem max_G_div_inv_pow_twenty_le {T β Λ G e : ℝ} {ch cS : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ)
    (hRepresentationEq : (G / e) ^ 20 ≤ Λ) (he0 : 0 < e) (he : e ≤ (T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000))⁻¹) (hG : 0 ≤ G) :
    (max G ((β * T) ^ (2 * ch + 3 * cS + 40)) / (T ^ 30)⁻¹) ^ 20 ≤ Λ := by
  rw [max_def]
  split
  · nth_grw 2 [show T ≤ β * T by nlinarith]
    grw [div_inv_eq_mul, ← pow_add, ← pow_mul, ← hΛ]
    gcongr
    bound
    omega
  · grw [← hRepresentationEq, he]
    gcongr
    all_goals linarith

theorem boxLift_lambda_and_error_bounds {T β Λ : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) :
    8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
        Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * ch + 3 * cS + 40) ∧
    N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
      ≤ (β * T) ^ (2 * ch + 3 * cS + 40) := by
  grw +useKAbstract [div_inv_eq_mul, log_le_self,
    hN, inv_div_left, inv_pow, div_inv_eq_mul, ← hΛ, pow_add _ _ 27]
  swap
  · positivity
  generalize hX : β * T = X
  have h : T ≤ X := by nlinarith
  have := pow_le_pow_left₀ (by norm_num) hT 26
  have := hT.trans h
  and_intros
  rotate_left
  · field_simp
    nlinarith [show T ≤ T ^ (3 * cS + 3) by bound]
  · field_simp
    linarith
  all_goals
    grw +useKAbstract [h]
    try grw [show β ≤ X by nlinarith]
    ring_nf
  -- Give each summand half the remaining bound.
  repeat'
    apply le_of_le_of_eq _ $ add_halves _
    gcongr
  all_goals
    repeat rw [le_div_iff₀ zero_lt_two]
    ring_nf
    -- Six powers of X cover every coefficient after clearing the halves.
    apply le_trans (b := _ * X ^ 6)
    · gcongr
      grw [← this]
      norm_num
    simp [← pow_add, ← pow_succ']
    apply pow_le_pow_right₀
    linarith
    omega

end ShuktaAnalysis.TwoStageScaleEstimates
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

theorem HasAccurateScaledWindow.mono {c c' : ℕ} (hcc : c ≤ c') {sc : DigitApproximationScales} {g : IsScaledIntegral} (h : HasAccurateScaledWindow c' sc g) : HasAccurateScaledWindow c sc g := by
  obtain ⟨⟨he, hτ⟩, h⟩ := h
  have := sc.hundred_le_scale
  exact ⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hcc)), hτ⟩,
    TwoStageScaleEstimates.scaleGrowth_mono_exp h hcc⟩

end ShuktaAnalysis
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.TwoStageScaleEstimates
open Shukta MetricCone Shukta.DigitFiltrations


theorem factor_mul_pow_bounds_of_large_exp {T β B τ baseFactorW X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (hOneLeScale : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (hYPowLower : 1 ≤ baseFactorW) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (hScaledPowerMono : baseFactorW * B ^ E ≤ X) :
    baseFactorW * (β * T ^ 3) ^ cS ≤ X ∧ baseFactorW * B ^ ch ≤ X ∧
      4 * baseFactorW ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  subst hB
  have h1 : 1 ≤ β * T := by nlinarith
  have hW : ∀ a ≤ E, ∀ y, y ≤ (β * T) ^ a → baseFactorW * y ≤ X := fun a ha y hy =>
    hScaledPowerMono.trans' (mul_le_mul_of_nonneg_left (hy.trans (pow_le_pow_right₀ h1 ha)) (by positivity))
  have hk : ∀ a y, y ≤ (β * T) ^ a → 0 ≤ y → 10 * y ≤ (β * T) ^ (a + 1) := fun a y hy h0 => by
    rw [pow_succ']; exact mul_le_mul (by nlinarith) hy h0 (by positivity)
  have hTB : ∀ a, T ^ a ≤ (β * T) ^ a := fun a => pow_le_pow_left₀ (by positivity) (by nlinarith) a
  have hX : 0 ≤ X := le_trans (by linarith) (hW 0 (by omega) 1 (by simp))
  refine ⟨hW (3 * cS) (by omega) _ ?_, hW ch (by omega) _ le_rfl, ?_, ?_⟩
  · rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeScale (by norm_num)) (by positivity)) cS
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [hW _ (by omega) _ (hk _ _ (hTB (4 * (3 * cS + 30) + 4)) (by positivity)), pow_nonneg (by positivity : (0:ℝ) ≤ T) (4 * (3 * cS + 30) + 4)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_min ((inv_anti₀ (by positivity)
      ((show β ≤ β * T by nlinarith).trans (le_self_pow₀ h1 (by omega)))).trans hτ) (inv_anti₀ (by positivity) (hTB _))) hX)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [hW _ (by omega) _ (hk _ _ le_rfl (by positivity : (0:ℝ) ≤ (β * T) ^ (12 * cS + 130)))]




end ShuktaAnalysis.TwoStageScaleEstimates
end
end
end
