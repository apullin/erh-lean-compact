module

public import ERH.Amplification.NodePairingErrorBounds
public import Mathlib
public import Shukta.DigitFiltration.QuarticDigitBoxEstimates
public import Shukta.DigitFiltration.OrthogonalDigitDecompositions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ERH.PrimeEstimate.QuarticDepthIntegrals

/-! Bounds tiled profiles by the quartic kernel and uses centered filtration comparisons and integral Vandermonde constructions to bound truncated depth integrals by prime-place pairings. -/

section
section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.GridWindowSetup

theorem admissible_shift_modulus_mono {κ idxType : ℕ} {ω : PrimeWeightDistribution} {m : ℕ} {ℓ S wd : ℝ} {q : ℕ} (hS : 1 ≤ S)
    (hw : 1 ≤ wd) (hm : 1 ≤ (m : ℝ)) (hκ : idxType ≤ κ) (h : IsAdmissibleShiftModulus κ ω m ℓ S wd 1 q) :
    IsAdmissibleShiftModulus idxType ω m ℓ S wd 1 q := ⟨fun P hP ↦ le_trans (by bound) (h.1 P hP), h.2⟩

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
    nlinarith
  refine ⟨hs, by grw [← RegimeBounds.scale_pow_ten_le_width hR]
                 bound, hm1,
    by linarith [hR.log_bound_ge_two_hundred], by nlinarith,
    (RegimeBounds.channel_error_budget_bounds hR le_rfl (by positivity)).1, by bound,
    by grw [← le_self_pow₀ hs (by decide)]
       linarith, ?_, fun q hq ↦
      ⟨hq.2, by positivity, (RegimeBounds.shift_data_of_admissible_modulus hR hq Unit).1 ()⟩⟩
  · intro x hx hxG
    have hSG : S ^ 31 ≤ G := (pow_le_pow_right₀ hs (by decide)).trans hG
    have := (le_self_pow₀ hs (by decide)).trans hG
    calc
      _ ≤ (G ^ 2) ^ 2 := by gcongr
                            nlinarith
      _ ≤ _ := le_trans (by rw [← pow_mul]
                            bound) hΛ

/-- Extracts scale, height, step-size, and width inequalities from the grid-window parameter structure. -/
theorem grid_params_scale_bounds {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    (10 : ℝ) ^ 6 ≤ m ∧ 0 ≤ ℓ ∧ 200 * ℓ ≤ m ∧ 1 ≤ 200 * ℓ ∧ (m : ℝ) ^ 6 ≤ ((2 ^ h : ℕ) : ℝ) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 ∧ (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 2 * wd ∧
      S ^ 31 ≤ (m : ℝ) ^ 2 * wd ∧ (m : ℝ) ^ 30 ≤ S := by
  rcases grid_params_basic_bounds hR hκ with ⟨hs, hw, h1, hℓ, -⟩
  push_cast
  have hr : 1 ≤ g.gridRatioPower L := Real.one_le_exp (by have := g.log_step_pos
                                                          positivity)
  have H := (mul_le_mul_of_nonneg_right
    (((pow_le_pow_right₀ hs hκ).trans (le_trans (by bound) hR.scale_grid_span_pow_le_beta)).trans
      (le_mul_of_one_le_right g.base_scale_pos.le hr)) (by positivity)).trans
    (hR.half_width_le_window_log_width.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := 2) h1)))
  refine ⟨hR.m_ge, by linarith, (le_self_pow₀ hℓ (by omega)).trans hR.log_bound_pow_le_mesh,
    hℓ, hR.mesh_pow_six_le_two_pow, hR.two_pow_channels_le, ?_, le_trans (by bound) H,
    (pow_le_pow_right₀ h1 (by omega)).trans hR.mesh_pow_le_scale⟩
  grw [← H, ← one_mul ((m : ℝ) ^ 5)]
  bound

/-- Establishes nonnegativity and the global upper bound G for the split tiled-window degree sum. -/
theorem grid_degree_sum_nonneg_and_le_G {κ idxType : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (hKappaSubLe : idxType ≤ κ) {U : ℝ} (hDistinguishedDigitCondition : 0 ≤ U)
    (hU : U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η)) :
    0 ≤ (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ idxType ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ idxType) ≤ G := by
  rcases grid_params_scale_bounds hR hκ with ⟨hm, hl, hL, hX, -, hA, hB, -⟩
  set M := (m : ℝ)
  set B := M ^ 2 * wd
  have hm1 : 1 ≤ M := by linarith
  have hB0 : 0 ≤ B := by nlinarith
  constructor
  · positivity
  grw [← hR.window_top_pow_four_le_budget, hU, Real.exp_monotone (show g.η ≤ 1 by linarith [g.log_step_le_one_fiftieth]),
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
  rcases grid_params_scale_bounds hR hκ with ⟨hm, hl, hL, hX, hA, -, hB, hS, -⟩
  set M := (m : ℝ)
  set A := ((2 ^ h : ℕ) : ℝ)
  set B := M ^ 2 * wd
  have hm1 : 1 ≤ M := by linarith
  have := le_trans (by positivity) hB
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
  rcases grid_params_scale_bounds hR hκ with ⟨hm, hl, hL, -, hA, hA', -, -, hS⟩
  rw [Real.sqrt_mul_self (by positivity), Real.sqrt_le_left (by positivity), inv_mul_eq_div,
    div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
  have hc : ((m : ℝ) ^ 30)⁻¹ * m ^ 30 = 1 := inv_mul_cancel₀ (by positivity)
  have h40 : g.η * m ^ 40 ≤ 1 := by
    grw [hR.log_step_le_one_fiftieth]
    bound
  grw [show 1 / S ≤ ((m : ℝ) ^ 30)⁻¹ by simpa using inv_anti₀ (by positivity) hS, he₁, show ℓ ≤ m by linarith]
  set M := (m : ℝ)
  set A := ((2 ^ h : ℕ) : ℝ)
  set c := (M ^ 30)⁻¹
  have := g.log_step_pos
  have hm1 : 1 ≤ M := by linarith
  have h1 : 1 ≤ A := (one_le_pow₀ hm1).trans hA
  have h7 : 720000 ≤ M ^ 7 := le_trans (by linarith) (le_self_pow₀ hm1 (by decide))
  linear_combination A / 3 * (hA + M ^ 4 * (by nlinarith : 6 ≤ M ^ 2)) + A ^ 2 / 3 *
    (h40 + g.η * M ^ 4 * le_trans (by linarith : 12 ≤ M ^ 7) (by bound : M ^ 7 ≤ M ^ 36)) +
    A ^ 2 * ((hc + c * M ^ 23 * h7) / 3 + 30000 * c * M ^ 5 * pow_le_pow_left₀ (by positivity) hA' 3) +
    20000 * A ^ 4 * c * M ^ 5 * h1

end ShuktaAnalysis.GridWindowSetup

open MeasureTheory
open scoped NNReal BigOperators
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
    (fun i j hij => by have := g.log_step_pos
                       have := g.base_scale_pos
                       simp_all) h (fun _ => (1 : ℝ)) μ
  simpa

theorem step_profile_zero_eq_indicator_Ioc (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ((g.intervalBlockDigitProfile i₀ i₁ 0 μ : ℝ≥0) : ℝ) =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  rw [← sum_grid_cell_indicator_eq_Ioc g h]
  simp only [IsScaledIntegral.intervalBlockDigitProfile, ite_true]
  simp


theorem measurable_tiled_window (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (tiledWindowProfile e η h β j₁ j₂) := Measurable.ite measurableSet_Ioi ((measurable_of_countable (discreteTiledWindow e η h j₁ j₂)).comp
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

theorem jointly_indep_comp {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z)
    (f : ∀ α, Γ α → Δ α) : IsIndependentDigitFamily fun α => f α ∘ Z α := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_support_realization
  have hloc := fun α => (h.1 α).comp (f α)
  refine ⟨hloc, fun c => ?_⟩
  have key := (independent_family_of_disjoint_support (I := I) (fun α x y hxy => congrArg (f α) (hI α hxy)) hd :
    IsIndependentDigitFamily fun α => renameDigits g (f α ∘ Z α)).2 c
  rw [show (fun ω => ∀ α, renameDigits g (f α ∘ Z α) ω = c α) = renameDigits g (fun ω => ∀ α, (f α ∘ Z α) ω = c α) from rfl,
    digit_event_prob_rename g (show Loc fun ω => ∀ α, (f α ∘ Z α) ω = c α from
      (Loc.indexedSubspaceProduct hloc).comp (fun y => ∀ α, y α = c α))] at key
  rw [key]
  exact Finset.prod_congr rfl fun α _ => digit_event_prob_rename g ((hloc α).comp (fun y => y = c α))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, DigitSampleSpace → Λ α}

open Classical in
theorem jointly_indep_of_factors (hT : IsIndependentDigitFamily T) {Δ : σ → Type} {A : ∀ α, DigitSampleSpace → Δ α}
    (hA : ∀ α, IsDeterminedBy (A α) (T α)) : IsIndependentDigitFamily A := by
  refine ⟨fun α => (hT.1 α).local_of_determined_by (hA α), fun c => ?_⟩
  obtain ⟨-, h⟩ := jointly_indep_comp hT fun α v => if h : ∃ ω, T α ω = v then A α h.choose else c α
  have key : ∀ α ω, (if h : ∃ ω', T α ω' = T α ω then A α h.choose else c α) = A α ω := fun α ω => by
    have h : ∃ ω', T α ω' = T α ω := ⟨ω, rfl⟩
    rw [dif_pos h]
    exact hA α _ _ h.choose_spec
  simpa only [Function.comp_apply, key] using h c

/-- Lifts coordinatewise independence of factors of a jointly independent family to independence of the full product variables. -/
theorem indep_pi_of_jointly_indep_factors (hT : IsIndependentDigitFamily T) {Δ Δ' : σ → Type} {A : ∀ α, DigitSampleSpace → Δ α} {B : ∀ α, DigitSampleSpace → Δ' α}
    (hA : ∀ α, IsDeterminedBy (A α) (T α)) (hB : ∀ α, IsDeterminedBy (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have iA := jointly_indep_of_factors hT hA
  have iB := jointly_indep_of_factors hT hB
  refine ⟨Loc.indexedSubspaceProduct iA.1, Loc.indexedSubspaceProduct iB.1, fun a b => ?_⟩
  have e1 : uniformEventProb (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      uniformEventProb (fun ω => ∀ α, commonRefinement (A α) (B α) ω = (a α, b α)) := by
    grind
  rw [e1]
  simp only [funext_iff]
  rw [(jointly_indep_of_factors hT (fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h))).2, iA.2, iB.2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => (fin_prob_congr fun ω => by simp).trans ((hi α).2.2 _ _)



/-- Splits a jointly independent family of independent pairs into a jointly independent sum-indexed family. -/
theorem jointly_indep_sum_of_pairs {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j} {Z' : ∀ j, DigitSampleSpace → Δ j}
    (hP : IsIndependentDigitFamily fun j => commonRefinement (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    IsIndependentDigitFamily (fun x => Sum.rec (motive := fun x => DigitSampleSpace → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨Sum.rec (fun j => (hi j).1) (fun j => (hi j).2.1), fun c => (fin_prob_congr fun ω => ?_).trans
    ((hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))).trans ?_)⟩
  · simp
    grind
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (fin_prob_congr fun ω => Prod.ext_iff).trans ((hi j).2.2 _ _)

theorem uniformEventProb_exists_le_sum {ι : Type} (s : Finset ι) (A : ι → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, uniformEventProb (A i) := by
  unfold uniformEventProb
  convert MeasureTheory.measureReal_biUnion_finset_le s fun i => {ω | A i ω} using 2
  ext
  simp

open MetricCone

section Line
variable {K : Type} [Field K]

theorem onePoint_eq_of_linear_annihilation {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {x y : OnePoint K}
    (hx : a * (PolynomialFiltrations.toRealCoordinates x).1 + b * (PolynomialFiltrations.toRealCoordinates x).2 = 0) (hy : a * (PolynomialFiltrations.toRealCoordinates y).1 + b * (PolynomialFiltrations.toRealCoordinates y).2 = 0) : x = y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp [PolynomialFiltrations.toRealCoordinates] at hx hy ⊢
  · simp_all
  · simp_all
  grind



theorem projective_eval_eq_affine_eval [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) {q : K × K} (hq : D.IsOffDivisor q) :
    D.divisorFiltration.evaluationFiber q = D.evaluationFiber q := by
  apply ValuedFiltration.ext
  funext a
  simp only [D.divisor_evaluation_filtration_step hq]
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

theorem blockCutoffScale_pos (m : ℕ) {wd r : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < bandNormalizedScale m wd r B := by
  have := blockScaleFactor_pos B
  have : (0 : ℝ) < boxScale (stepBandLimit m) := by bound
  unfold bandNormalizedScale
  positivity

theorem blockScaleFactor_mul_two_div_cutoff_eq (m : ℕ) {wd r : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    boxIntercept B * (2 * μ / bandNormalizedScale m wd r B) = 4 * B * (μ / (r * wd)) / boxScale (stepBandLimit m) := by
  unfold bandNormalizedScale
  have hg := (blockScaleFactor_pos B).ne'
  grind

theorem stepDigitProfile_max_zero_eq (γ e : ℝ) (N : ℕ) : AdjacentProfileAveraging.geometricIteration (max γ 0) e N = AdjacentProfileAveraging.geometricIteration γ e N := by
  unfold AdjacentProfileAveraging.geometricIteration
  rw [show AdjacentProfileAveraging.thetaSeries (max γ 0) e = AdjacentProfileAveraging.thetaSeries γ e from funext (theta_series_max_zero γ e)]

theorem blockScaleFactor_mul_stepDigitProfile (γ : ℝ) (B N i : ℕ) :
    boxIntercept B * AdjacentProfileAveraging.geometricIteration γ (1 / (2 * ((B : ℝ) + 5))) N i = AdjacentProfileAveraging.geometricIteration (boxIntercept B * γ) (boxStep B) N i := by
  rw [← show boxIntercept B * (1 / (2 * ((B : ℝ) + 5))) = boxStep B by unfold boxIntercept boxStep; field_simp, theta_iterate_zero_error_scale (blockScaleFactor_pos B)]
  simp

theorem log_one_add_inv_mul_stepWidth_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) :=
  mul_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by unfold boxStep; positivity)

theorem remainderBoxProfile_le_targetProfile (m k : ℕ) {wd r : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    bandLogReductionSum m k wd r μ i ≤ weightedBoxProfile (stepBandLimit m) (μ / (r * wd)) i := by
  apply Finset.sum_le_sum
  intro B hB
  rw [mul_assoc, blockScaleFactor_mul_stepDigitProfile]
  apply mul_le_mul_of_nonneg_left _ (log_one_add_inv_mul_stepWidth_nonneg B)
  apply theta_iterate_monotone_gamma _ _ _ i
  unfold boxGamma
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (show triangularSlopeExpression k (bandNormalizedScale m wd r B) μ ≤ 1 - 2 * μ / bandNormalizedScale m wd r B by unfold triangularSlopeExpression; norm_num) (blockScaleFactor_pos B).le
  rw [mul_sub, mul_one, blockScaleFactor_mul_two_div_cutoff_eq m hTransportedMembership hr (by grind)] at h1
  simp_all

theorem remainderBoxProfile_eq_of_threshold_le {m k : ℕ} {wd r j₀ μ : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) (hCutoffComparison : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    bandLogReductionSum m k wd r μ i = weightedBoxProfile (stepBandLimit m) (μ / (r * wd)) i := by
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨h2, hBm⟩ := Finset.mem_Icc.1 hB
  have hC := blockCutoffScale_pos m hTransportedMembership hr (by omega : 1 ≤ B)
  rw [mul_assoc, blockScaleFactor_mul_stepDigitProfile, ← stepDigitProfile_max_zero_eq]
  unfold boxGamma triangularSlopeExpression
  rw [min_eq_left ((one_le_div hC).2 (by
    have := blockScaleFactor_pos B
    have : (2:ℝ) ≤ B := mod_cast h2
    have : boxIntercept B ≤ 7 / 3 := by
      unfold boxIntercept
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : boxScale (stepBandLimit m) ≤ m := by unfold boxScale
                                                   unfold stepBandLimit at hBm ⊢
                                                   omega
    unfold bandNormalizedScale
    rw [div_le_iff₀ (by positivity)]
    calc boxIntercept B * boxScale (stepBandLimit m) * r * wd ≤ 7 / 3 * m * 2 * wd := by gcongr
      _ ≤ μ * k * (2 * B) := by nlinarith [mul_le_mul_of_nonneg_left hμ (by positivity : (0:ℝ) ≤ k), (by positivity : 0 ≤ (m:ℝ) * wd)])), show 2 * (1:ℝ) - 1 - 2 * μ / bandNormalizedScale m wd r B = 1 - 2 * μ / bandNormalizedScale m wd r B by ring,
    mul_sub, mul_one, blockScaleFactor_mul_two_div_cutoff_eq m hTransportedMembership hr (by omega)]

theorem remainderBoxProfile_eq_zero_of_le {m k : ℕ} {wd r μ : ℝ} (hTransportedMembership : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : bandLogReductionSum m k wd r μ i = 0 := by
  refine Finset.sum_eq_zero fun B hB => ?_
  obtain ⟨h2, hBm⟩ := Finset.mem_Icc.1 hB
  have hC := blockCutoffScale_pos m hTransportedMembership hr (by omega : 1 ≤ B)
  have hk' : (1 : ℝ) ≤ k := by simp_all
  have hU : 2 * (r * wd) ≤ bandNormalizedScale m wd r B := by
    unfold bandNormalizedScale
    rw [le_div_iff₀ (by positivity)]
    have : 1 ≤ boxIntercept B := by
      unfold boxIntercept
      rw [le_div_iff₀ (by positivity)]
      linarith
    have : 4 * ((B : ℝ) + 1) ≤ boxScale (stepBandLimit m) := by unfold boxScale
                                                                simp_all
    have : 4 * ((B : ℝ) + 1) ≤ boxIntercept B * boxScale (stepBandLimit m) := by
      nlinarith
    nlinarith [mul_pos hr hTransportedMembership]
  rw [mul_assoc, blockScaleFactor_mul_stepDigitProfile, theta_iterate_eq_zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (blockScaleFactor_pos B).le (by
    unfold triangularSlopeExpression
    have := min_le_right 1 (μ * k / bandNormalizedScale m wd r B)
    rw [le_div_iff₀ (by positivity)] at hμ
    have : μ * k - μ ≤ 1 / 2 * bandNormalizedScale m wd r B := by nlinarith
    have : 2 * (μ * k / bandNormalizedScale m wd r B) - 2 * μ / bandNormalizedScale m wd r B ≤ 1 := by
      rw [mul_div_assoc', ← sub_div, div_le_iff₀ hC]
      linarith
    linarith)) (by unfold boxStep; positivity)]
  simp

theorem remainderBoxProfile_nonneg (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ bandLogReductionSum m k wd r μ i := Finset.sum_nonneg fun B _ => mul_nonneg (mul_nonneg (log_one_add_inv_mul_stepWidth_nonneg B) (blockScaleFactor_pos B).le) (geometric_iteration_nonneg _ _ _ i)

theorem antitone_remainderBoxProfile (m k : ℕ) (wd r μ : ℝ) : Antitone (bandLogReductionSum m k wd r μ) := fun i j hij => Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (theta_iterate_antitone_index _ _ _ hij) (mul_nonneg (log_one_add_inv_mul_stepWidth_nonneg B) (blockScaleFactor_pos B).le)

theorem measurable_remainderBoxProfile (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => bandLogReductionSum m k wd r μ i := by
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (continuous_theta_iterate_gamma _ _ _).comp
  unfold triangularSlopeExpression
  fun_prop

open scoped NNReal BigOperators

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
  have h : ∃ i, L ≤ i ∨ d < t.binomialLayer i := by aesop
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
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η)
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.log_step_pos.le)) g.base_scale_pos.le
  have hm : Monotone a := fun d d' hdd' => by
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    grind
  have htop := le_antisymm (ha0 n') (not_lt.mp fun h => by
    have := (ha n' (a n') h).mpr le_rfl
    have := t.stepHeight_le_levelCount (a n')
    omega)
  have hGridCellMem : ∀ i, g.encodedInput i = Set.Ioc (x i) (x (i + 1)) := by aesop
  have hxa : Monotone fun d => x (a d) := hx.comp hm
  refine ⟨fun d => x (a d), hxa, fun d => by simpa [x] using hx (Nat.zero_le (a d)), fun d => ⟨a d, ha0 d, rfl⟩, ?_, ?_⟩
  · aesop
  funext m μ
  have hs : (Finset.range L).filter (fun i => m < t.binomialLayer i) = Finset.Ico (a m) L := by
    grind
  have hs' : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
    aesop
  simp [EquivariantLimitData.prefixRankDropProfile]
  rw [← Finset.sum_filter, hs]
  simp only [hGridCellMem, initialIndicatorProfile, ite_apply, Pi.zero_apply]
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
  have hm6 : (10 : ℝ) ^ 6 ≤ m := by norm_cast
                                    linarith
  have m1 : (1 : ℝ) ≤ m := by linarith
  have T1 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_scale
  have mc : (m : ℝ) ≤ m ^ (10 ^ 7 * κ ^ 3) := by bound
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
    linarith [(Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ g.β * sc.T)]
  have evT : Real.exp (L * g.η) ≤ sc.T := by nlinarith [(one_le_mul_of_one_le_of_one_le (one_le_pow₀ m1) (one_le_pow₀ m1) : (1 : ℝ) ≤ m ^ 2 * m ^ (40 * κ + 2))]
  have h4 := htop.trans (mul_le_mul_of_nonneg_left hKT hβ.le)
  have hX : _ ≤ (g.β * sc.T) ^ (10 ^ 7 * κ ^ 3) := (pow_le_pow_left₀ (by positivity) (mul_le_mul h4 (pow_le_pow_left₀ (by positivity) mB (40 * κ)) (by positivity) (by positivity)) κ).trans (by rw [← pow_succ', ← pow_mul]
                                                                                                                                                                                                 exact pow_le_pow_right₀ hB (by linarith))
  have hSG : _ ≤ g.β := (pow_le_pow_left₀ (by positivity) (mul_le_mul (Q (40 * κ) _ le_rfl) evT (by positivity) (by positivity)) κ).trans (by rw [← pow_succ, ← pow_mul]
                                                                                                                                              exact (pow_le_pow_right₀ T1 (by linarith)).trans hTβ)
  have hPY := fun P hP n => mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hb P hP).2 n) hX (by positivity) (pow_nonneg ((Nat.cast_nonneg _).trans (hb P hP).2) n)
  have hM : ∀ p q, p < q → ∀ c ≤ 8, c * (m : ℝ) ^ p ≤ m ^ q := fun p q h c hc =>
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((pow_succ' (m : ℝ) p).symm.le.trans (pow_le_pow_right₀ m1 h))
  refine ⟨Nat.log 2 (m ^ 6) + 1, m ^ (50 * κ ^ 2), (m : ℝ) ^ (40 * κ), (g.β * sc.T) ^ (2000 * κ),
    ⟨⟨le_trans (by linarith) (le_self_pow₀ m1 (by omega)), (pow_le_pow_left₀ (by positivity) mB _).trans_eq' (by ring),
      (hlB _ (by linarith)).trans (hℓm.trans (le_self_pow₀ m1 (by omega))), by rw [← pow_mul]
                                                                               exact (pow_le_pow_right₀ hB (by linarith)).trans hΛ⟩,
    hm6, h200, (pow_le_pow_left₀ (by positivity) (by nlinarith : 200 * ℓ ≤ ℓ ^ 2) κ).trans (by rw [← pow_mul]
                                                                                               exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hℓc),
    hκ, le_rfl, (Real.log_le_log (by positivity) (pow_le_pow_left₀ (by positivity) mB _)).trans (hlB _ (by linarith)),
    hlB _ (by linarith), fun P hP => (Real.log_le_log (Nat.cast_pos.2 P.2.pos) (hb P hP).2).trans hY,
    fun P hP => (hsh P hP).imp_right (·.trans (by gcongr
                                                  rw [← pow_mul]
                                                  grind)),
    (hX.trans hlo).trans hfl.le, hX.trans hΛ, (pow_le_pow_left₀ (by positivity) h4 4).trans (pow_le_pow_right₀ hB (by omega)),
    hSG, by push_cast
            rw [← pow_mul]
            exact pow_le_pow_right₀ m1 (by linarith),
    by push_cast
       exact (mul_le_mul_of_nonneg_right (hM (40 * κ + 3) _ (by linarith) 2 (by norm_num)) hE0.le).trans_eq' (by ring),
    by push_cast
       rw [mul_assoc, ← pow_add]
       exact (hM _ _ (by linarith) 8 le_rfl).trans hL,
    (mul_le_mul_of_nonneg_right ((hM (40 * κ + 4) _ (by linarith) 6 (by norm_num)).trans hL) hE0.le).trans_eq' (by ring),
    by push_cast
       rw [← pow_add, ← pow_mul, ← pow_add]
       exact (Q _ _ (by linarith)).trans hTβ,
    le_rfl, htop, hη.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ m1 (by linarith))),
    mod_cast (Nat.lt_pow_succ_log_self (by norm_num) _).le,
    by norm_cast
       rw [pow_succ]
       linarith [Nat.pow_log_le_self 2 (pow_ne_zero 6 (by omega : m ≠ 0))],
    Nat.pos_of_ne_zero (by rintro rfl
                           rw [Nat.cast_zero, zero_mul, Real.exp_zero] at hL
                           linarith)⟩,
    by rw [← pow_mul]
       exact pow_le_pow_right₀ m1 (by linarith), ?_,
    he.trans (inv_anti₀ (by positivity) (Q _ _ (by linarith))),
    fun q hq hlq => ⟨fun P hP => (hPY P hP _).trans hq, hlq⟩, fun q hq hlq => ⟨fun P hP => (hPY P hP 1).trans (by simpa), hlq⟩⟩
  have := sc.entropy_drop_pos
  rw [matrixDefectLogSum, inv_pow, ← pow_mul]
  grw [sc.mismatch_le_error_ratio_pow, div_le_self this.le T1, he, inv_pow, ← pow_mul]
  exact inv_anti₀ (by positivity) (Q _ _ (by linarith))


end ShuktaAnalysis

open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open ShuktaAnalysis.StepBoxUnion

namespace StepGadgetThresholdLemmas


theorem linearSliceRamp_nonneg_and_le_one (A a : ℕ) (x : ℝ) : 0 ≤ ShuktaAnalysis.basePoint A a x ∧ ShuktaAnalysis.basePoint A a x ≤ 1 := by
  unfold ShuktaAnalysis.basePoint
  simp



end StepGadgetThresholdLemmas

/-- Normalized step-box weight factor scaling the quartic smoothing kernel at level parameter m. -/
def quarticTileWeight (m : ℕ) : ℝ := boxScale (stepBandLimit m) / (96 * profileHeightBound (stepBandLimit m))

private theorem quarticTile_bounds {m : ℕ} (hm : 12 ≤ m) :
    2 ≤ stepBandLimit m ∧ (12 : ℝ) ≤ boxScale (stepBandLimit m) ∧ (boxScale (stepBandLimit m) : ℝ) ≤ m ∧
      3 * (m : ℝ) ≤ 4 * boxScale (stepBandLimit m) ∧ 1 ≤ profileHeightBound (stepBandLimit m) := by
  have h12 : (12 : ℝ) ≤ boxScale (stepBandLimit m) := by norm_cast
                                                         unfold boxScale stepBandLimit
                                                         omega
  refine ⟨?_, h12, ?_, ?_, ?_⟩ <;> try (norm_cast
                                        simp only [boxScale, stepBandLimit]
                                        omega)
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
  have := (abs_le.1 (padded_count_sum_approx_quartic_kernel (A := A) hB (by unfold boxScale stepBandLimit
                                                                            omega) hy)).2
  rw [← sum_range_succ_eq_sum_Icc] at this
  have hA0 : (0 : ℝ) < A := by bound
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
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Bounds the sum of tiled step-slice profiles below by the scaled quartic smoothing kernel. -/
theorem quarticSmoothing_le_sum_stepSlice {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.gridEndpoint L ≤ μ) :
    A * quarticTileWeight m * quarticSmoothingKernel (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, scaledDepthRatio m A wd (r α) a (r α * μ) := by
  obtain ⟨hB, h12, hM, -, hΩ⟩ := quarticTile_bounds h.m_ge
  have hA : (m : ℝ) ≤ A := mod_cast h.mesh_le_tile_count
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
  have hK : 0 ≤ quarticTileWeight m := by unfold quarticTileWeight
                                          positivity
  have hC : 0 ≤ A * quarticTileWeight m * quarticSmoothingKernel (μ / wd) + 100 * A := by positivity
  simp only [EquivariantLimitData.limitRankIntegrand, show ¬ r α * μ ≤ g.β by linarith, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  by_cases hex : ∃ i ∈ Finset.range g.K, r α * μ ∈ g.encodedInput i
  swap
  · rw [Finset.sum_eq_zero fun i hi => by simp_all]
    simp_all
  obtain ⟨i, hi, hxi⟩ := hex
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => by
    rw [Set.indicator_of_notMem fun hxj => hji (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem hxj hxi), mul_zero],
    Set.indicator_of_mem hxi, Pi.one_apply, mul_one]
  simp [IsScaledIntegral.encodedInput] at hxi
  have hLi : L < i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left (hx.trans_le hxi.2) hβ.le)) hη.le
  simp only [stepBoxLimitData, stepBoxProfile, show ¬ i < L by omega, ↓reduceIte]
  split_ifs
  · simp [add_mul, Real.exp_add] at hxi
    have hD : 0 < r α * wd := by positivity
    have hst := (div_le_div_of_nonneg_right hxi.1.le hD.le).trans_eq (mul_div_mul_left μ wd hr0.ne')
    have hts : μ / wd ≤ Real.exp g.η * (g.β * Real.exp (i * g.η) / (r α * wd)) := by
      rw [mul_div_assoc', ← mul_div_mul_left μ wd hr0.ne']
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    refine (quarticTile_gadget_sum_le h.m_ge h.mesh_le_tile_count (by positivity)).trans ?_
    generalize g.β * Real.exp (i * g.η) / (r α * wd) = s at hst hts ⊢
    have hs : 0 < s := by nlinarith [Real.exp_pos g.η]
    have hε := Real.exp_bound' hη.le (by linarith [g.log_step_le_one_fiftieth]) one_pos
    norm_num at hε
    have h2 : quarticSmoothingKernel s ≤ Real.exp g.η * quarticSmoothingKernel (μ / wd) :=
      le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hts hQ, monotone_mul_quartic_kernel hst]) hs
    replace h2 : quarticSmoothingKernel s ≤ quarticSmoothingKernel (μ / wd) + 8 * g.η := by
      nlinarith [quartic_smoothing_kernel_le_four hy]
    have h3 : quarticTileWeight m * (8 * g.η) ≤ 1 := by
      unfold quarticTileWeight
      field_simp
      nlinarith [h.mesh_mul_step_le_one]
    linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg A) hK), mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) A)]
  simp_all

/-- Bounds the sum of initial tiled step levels in terms of the quartic tile weight. -/
theorem sum_initialTileLevel_le_quarticWeight : ∑ a ∈ Finset.range A, (initialStepBoxHeight m A k a : ℝ) ≤ 4 * A * quarticTileWeight m + 100 * A := by
  obtain ⟨-, -, -, -, hΩ⟩ := quarticTile_bounds h.m_ge
  have hA : (m : ℝ) ≤ A := mod_cast h.mesh_le_tile_count
  have hy : (0 : ℝ) < 1 / (2 * k) := by have := h.k_pos
                                        positivity
  have hK : 0 ≤ quarticTileWeight m := by unfold quarticTileWeight
                                          positivity
  have h0 : (initialStepBoxHeight m A k 0 : ℝ) ≤ 2 * m := mod_cast initial_step_box_height_le_two_mul h 0 h.one_le_tile_count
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
  have := g.log_step_le_one_fiftieth
  grw [(Real.exp_bound_div_one_sub_of_interval' g.log_step_pos (by linarith)).le, div_le_div_iff₀ (by linarith) (by norm_num)]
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


theorem widthParam_pos (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : 0 < wd :=
  zero_lt_one.trans_le ((one_le_pow₀ hR.one_le_scaleS).trans (RegimeBounds.scale_pow_ten_le_width hR))

theorem eight_mul_stepCutoff_le_m_mul_wd (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : 8 * g.gridEndpoint L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := by linarith [hR.m_ge]
  have := hR.widthParam_pos
  have : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := le_trans (by linarith [hR.m_ge]) (le_self_pow₀ hm (by omega))
  nlinarith [hR.half_width_le_window_log_width, stepCutoff_pos g L]

theorem eight_mul_m_mul_wd_le_sq (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  nlinarith [hR.m_ge, mul_pos (by linarith [hR.m_ge] : (0:ℝ) < m) hR.widthParam_pos]


/-- Constructs tiled step-extension data from exponential endpoint bounds in a scaled analytic regime. -/
theorem tiled_extension_data_of_exp_bounds (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {iA tileEnd : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tileEnd α * g.η) ∧
      g.β * Real.exp (tileEnd α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    StepBoxUnionParams g L m (2 ^ h) k wd (fun α => g.β * Real.exp (tileEnd α * g.η) / ((m : ℝ) ^ 2 * wd)) iA tileEnd := by
  have m1 : (1 : ℝ) ≤ m := by linarith [hR.m_ge]
  have := hR.widthParam_pos
  have ha : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have := exp_eta_le_fifty_div_fortyNine g
  have hr : ∀ α < 2 ^ h, g.β * Real.exp (tileEnd α * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := fun α hα => by
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    constructor
    · rw [le_div_iff₀ ha]
      linarith
    · rw [div_le_iff₀ ha]
      nlinarith
  have := le_trans (one_le_pow₀ hR.one_le_scaleS) hR.scale_pow_le_arity
  exact {
    m_ge := by exact_mod_cast (show (12 : ℝ) ≤ m by linarith [hR.m_ge])
    one_le_tile_count := Nat.one_le_two_pow
    mesh_le_tile_count := by exact_mod_cast (le_self_pow₀ m1 (by norm_num : 6 ≠ 0)).trans hR.mesh_pow_six_le_two_pow
    one_le_lower_index := hR.one_le_lower_index
    mesh_mul_step_le_one := by
      grw [hR.log_step_le_one_fiftieth]
      bound
    k_pos := by exact_mod_cast this
    scale_parameter_pos := hR.widthParam_pos
    scale_factor_mem_Icc := hr
    tiles α hα := by
      obtain ⟨h0, h1, h2, -⟩ := hE α hα
      have : g.gridEndpoint L = g.β * Real.exp (L * g.η) := rfl
      exact ⟨by exact_mod_cast (lt_of_mul_lt_mul_right (Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left (by linarith [hR.eight_mul_stepCutoff_le_m_mul_wd, stepCutoff_pos g L] :
        g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η)) g.base_scale_pos.le)) g.log_step_pos.le).le, h0, h1⟩
    lower_scale_ratio_ge α hα := by
      rw [div_le_div_iff₀ (by positivity) (by nlinarith [(hr α hα).1])]
      nlinarith [hR.two_mul_band_le_arity_grid, (hr α hα).2]
    top_eq _ _ := div_mul_cancel₀ _ (by positivity)
    lower_level_le α hα := by linarith [(hE α hα).2.2.1, hR.eight_mul_stepCutoff_le_m_mul_wd, stepCutoff_pos g L] }


theorem beta_le_stepCutoff_div_three (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.gridEndpoint L / 3 := by
  have := one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ hR.one_le_scaleS) hR.scale_pow_le_arity) (one_le_pow₀ (n := 2) (by linarith [hR.m_ge] : (1:ℝ) ≤ m))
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
  have : (10:ℝ) ≤ κ := mod_cast hR.exponent_ge_ten
  nlinarith [hR.log_scale_le_log_bound, hR.log_bound_ge_two_hundred, pow_le_pow_right₀ (by linarith [hR.log_bound_ge_two_hundred] : (1:ℝ) ≤ ℓ) hc]

theorem two_pow_h_mul_self_le_S_cube (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  push_cast
  grw [hR.two_pow_channels_le, hR.two_pow_channels_le, ← le_self_pow₀ hR.one_le_scaleS (by norm_num : 3 ≠ 0), ← hR.mesh_pow_le_scale,
    ← pow_le_pow_right₀ (by linarith [hR.m_ge] : (1:ℝ) ≤ m) (show 13 ≤ 40 * κ by have := hR.exponent_ge_ten
                                                                                 omega)]
  linear_combination (m:ℝ) ^ 12 * (by linarith [hR.m_ge] : 4 ≤ (m:ℝ))

end PrimeWindowRegime

theorem four_mul_twoHundred_ell_pow_le {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (hAuxiliaryNumericBound : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) := by gcongr <;> nlinarith
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := by bound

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

namespace TwoStageScaleEstimates


theorem factor_mul_pow_bounds_of_large_exp {T β B τ baseFactorW X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (hOneLeScale : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (hYPowLower : 1 ≤ baseFactorW) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (hScaledPowerMono : baseFactorW * B ^ E ≤ X) :
    baseFactorW * (β * T ^ 3) ^ cS ≤ X ∧ baseFactorW * B ^ ch ≤ X ∧
      4 * baseFactorW ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  subst hB
  have h1 : 1 ≤ β * T := by nlinarith
  have hW : ∀ a ≤ E, ∀ y, y ≤ (β * T) ^ a → baseFactorW * y ≤ X := fun a ha y hy =>
    hScaledPowerMono.trans' (mul_le_mul_of_nonneg_left (hy.trans (pow_le_pow_right₀ h1 ha)) (by positivity))
  have hk : ∀ a y, y ≤ (β * T) ^ a → 0 ≤ y → 10 * y ≤ (β * T) ^ (a + 1) := fun a y hy h0 => by
    rw [pow_succ']
    exact mul_le_mul (by nlinarith) hy h0 (by positivity)
  have hTB : ∀ a, T ^ a ≤ (β * T) ^ a := fun a => pow_le_pow_left₀ (by positivity) (by nlinarith) a
  have hX : 0 ≤ X := le_trans (by linarith) (hW 0 (by omega) 1 (by simp))
  refine ⟨hW (3 * cS) (by omega) _ ?_, hW ch (by omega) _ le_rfl, ?_, ?_⟩
  · rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [mul_pow]
                                               bound) cS
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [hW _ (by omega) _ (hk _ _ (hTB (4 * (3 * cS + 30) + 4)) (by positivity))]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_min ((inv_anti₀ (by positivity)
      ((show β ≤ β * T by nlinarith).trans (le_self_pow₀ h1 (by omega)))).trans hτ) (inv_anti₀ (by positivity) (hTB _))) hX)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [hW _ (by omega) _ (hk _ _ le_rfl (by positivity : (0:ℝ) ≤ (β * T) ^ (12 * cS + 130)))]




end TwoStageScaleEstimates
end ShuktaAnalysis
end
end
section
@[expose] public section

open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K)

open Real Set in
/-- Bounds the distance between two local partition filtrations by twice the Fano bound on disagreement probability. -/
theorem dist_partitionFiltration2_le_two_fano {Γ} [Fintype Γ] {Z Z' : DigitSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {τ T}
    (hτ : uniformEventProb (fun ω ↦ Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : log (Fintype.card Γ) ≤ T) :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ 2 * fanoBound τ T := by
  have hc : ∀ Y : DigitSampleSpace → Γ, (range Y).ncard ≤ Fintype.card Γ := fun Y ↦
    (ncard_le_card _).trans_eq Nat.card_eq_fintype_card
  have e : ∀ {A B : DigitSampleSpace → Γ}, Loc A → Loc B → uniformEventProb (fun ω ↦ A ω ≠ B ω) ≤ τ →
      H (commonRefinement A B) - H B ≤ binEntropy τ + τ * T := fun {A B} hA hB hAB ↦ by
    have h0 : 0 ≤ uniformEventProb (fun ω ↦ A ω ≠ B ω) := DigitProbabilityLemmas.uniform_event_prob_nonneg _
    linarith [joint_sub_entropy_le_error_bound hA hB (hc A), binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hAB, by linarith⟩ hAB,
      mul_le_mul hAB hT (log_natCast_nonneg _) (h0.trans hAB)]
  have hs : H (commonRefinement Z' Z) = H (commonRefinement Z Z') :=
    le_antisymm (entropy_le_of_fiber_imp (h.commonRefinement h') fun _ _ e ↦ congrArg Prod.swap e)
      (entropy_le_of_fiber_imp (h'.commonRefinement h) fun _ _ e ↦ congrArg Prod.swap e)
  refine (dist_partition_le_joint_entropy h h').trans ?_
  rw [two_mul]
  exact add_le_add (sqrt_le_sqrt (e h h' hτ)) (sqrt_le_sqrt (hs ▸ e h' h ((DigitProbabilityLemmas.fin_prob_congr fun _ ↦ ne_comm).trans_le hτ)))

section Box

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type}

theorem smul_box_fold_finset (c : ℝ≥0) s (u : σ → X) : c • finsetBoxFold s u = finsetBoxFold s fun i ↦ c • u i :=
  DigitFiltrations.smul_box_fold_finset c s u

open List in
theorem finset_box_eq_single_of_zero [DecidableEq σ] s (u : σ → X) {j} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : finsetBoxFold s u = u j := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hnd hz
      rw [nodup_cons] at hnd
      simp only [map_cons, foldr_cons, ih hnd.2 fun i hi ↦ hz i (mem_cons_of_mem a hi)]
      rcases eq_or_ne a j with rfl | ha
      · simp [hnd.1]
      · simp [hz a (by simp) ha, MetricCone.box_zero_left, Ne.symm ha]
  simpa [hj] using key _ s.nodup_toList fun i hi ↦ h0 i (Finset.mem_toList.1 hi)

theorem finset_box_fold_mem_cone {𝒦} (h : IsFlatSubcone 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold s u ∈ 𝒦 :=
  h.finset_box_fold_mem_cone fun i _ ↦ hu i

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}

open Finset in
omit [Fintype ι] in
theorem partitionFiltration2_subtype_eq_foldr {I : ι → Finset RichIndex} (hRenamedCoordinateSupport : ∀ j, DependsOn (Z j) (I j : Set RichIndex))
    (hd : Pairwise fun j k ↦ Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    kernelPartitionFiltration W (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j ↦ kernelPartitionFiltration W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← partitionFiltration_const (W := W) ()]
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ _ ↦ funext fun j ↦ absurd j.2 (by simp)) fun _ _ _ ↦ rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) (l.toFinset.biUnion I : Set RichIndex) := fun x y hxy ↦
      funext fun j ↦ hRenamedCoordinateSupport j.1 fun i hi ↦ hxy i (mem_biUnion.2 ⟨j.1, List.mem_toFinset.2 j.2, hi⟩)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (partition_joint_eq_box_of_indep (W := W) (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport a) hdl
      ((disjoint_biUnion_right ..).2 fun j hj ↦ hd fun h ↦ hl.1 (h ▸ List.mem_toFinset.1 hj)))).1]
    apply partitionFiltration_eq_of_mutual_factor
    · intro ω ω' e
      simp only [commonRefinement, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · exact fun ω ω' e ↦ Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j ↦ congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

open Finset in
theorem partitionFiltration2_pi_eq_finset_box {I : ι → Finset RichIndex} (hRenamedCoordinateSupport : ∀ j, DependsOn (Z j) (I j : Set RichIndex))
    (hd : Pairwise fun j k ↦ Disjoint (I j) (I k)) :
    kernelPartitionFiltration W (fun ω j ↦ Z j ω) = finsetBoxFold univ fun j ↦ kernelPartitionFiltration W (Z j) := by
  unfold finsetBoxFold
  rw [← partitionFiltration2_subtype_eq_foldr W hRenamedCoordinateSupport hd _ (nodup_toList _)]
  exact partitionFiltration_eq_of_mutual_factor (fun _ _ e ↦ funext fun j ↦ congrFun e ⟨j, mem_toList.2 (mem_univ j)⟩) fun _ _ e ↦ funext fun j ↦ congrFun e j.1

open Finset in
theorem loc_pi_of_forall_loc (hL : ∀ j, Loc (Z j)) : Loc fun ω j ↦ Z j ω := by
  classical
  choose I hI using hL
  exact ⟨univ.biUnion I, fun x y hxy ↦ funext fun j ↦ hI j fun i hi ↦ hxy i (mem_biUnion.2 ⟨j, mem_univ j, hi⟩)⟩

open List in
private theorem levelSliceRel_finsetBoxFold (c : Core W) {σ} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i ↦ c.levelSliceRel (u i) := by
  unfold finsetBoxFold
  generalize s.toList = l
  induction l with
  | nil => exact c.core_map_zero
  | cons a l ih => simp only [map_cons, foldr_cons, c.core_map_box, ih]

theorem levelSliceRel_spliceConfig (c : Core W) (hL : ∀ j, Loc (Z j)) t : c.levelSliceRel (spliceConfig c.W' Z t) = spliceConfig W Z t := by
  simp only [spliceConfig, levelSliceRel_finsetBoxFold, c.core_map_smul, c.core_map_partitionFiltration (hL _)]

/-- Constructs a flat subcone in the core filtration space containing all partition filtrations of an independent family. -/
theorem exists_flatSubcone_of_indep_partition (c : Core W) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, IsFlatSubcone 𝒦 ∧ ∀ j, kernelPartitionFiltration c.W' (Z j) ∈ 𝒦 :=
  (exists_flat_cone_of_indep_family (W := c.W') integerNodeProjectiveConv (x := fun j ↦ kernelPartitionFiltration c.W' (Z j))
    fun j ↦ ⟨partitionFiltration_replication_bound (hL j), partitionFiltration_fixed_by_stabilizer (hL j)⟩).imp fun _ h ↦ ⟨h.1, h.2.1⟩

theorem conePairing_spliceConfig_eq_sum {𝒦 : Set W.M.F} (hCone : IsFlatSubcone 𝒦) (hmem : ∀ j, kernelPartitionFiltration W (Z j) ∈ 𝒦) {z} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : conePairing z (spliceConfig W Z s) = ∑ j, (s j : ℝ) * conePairing z (kernelPartitionFiltration W (Z j)) := by
  simp only [spliceConfig, hCone.pairing_finset_box_fold hz fun i _ ↦ hCone.smul _ _ (hmem i), MetricCone.cone_pairing_smul_right]

theorem spliceConfig_smul (c : ℝ≥0) t : spliceConfig W Z (c • t) = c • spliceConfig W Z t := by
  simp only [spliceConfig, smul_box_fold_finset, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem spliceConfig_single_eq_smul [DecidableEq ι] j c : spliceConfig W Z (Pi.single j c) = c • kernelPartitionFiltration W (Z j) := by
  unfold spliceConfig
  rw [finset_box_eq_single_of_zero _ _ (Finset.mem_univ j) fun i _ hij ↦ by simp [hij]]
  simp

theorem discrete_window_support_bound (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    spliceConfig W Z (t + t') = spliceConfig W Z t ⊞₂ spliceConfig W Z t' := by
  obtain ⟨c⟩ := nonempty_core_of_nontrivial_field hK W
  obtain ⟨𝒦, hCone, hmem⟩ := exists_flatSubcone_of_indep_partition W c integerNodeProjectiveConv hL
  simp only [← levelSliceRel_spliceConfig W c hL, ← c.core_map_box]
  unfold spliceConfig
  rw [← hCone.finset_box_fold_pointwise_box (fun i _ ↦ hCone.smul _ _ (hmem i)) fun i _ ↦ hCone.smul _ _ (hmem i)]
  simp only [Pi.add_apply, MetricCone.smul_box_smul_same]

open Finset in
theorem fourier_convolution_restriction (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    conePairing (spliceConfig W Z t) (spliceConfig W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := nonempty_core_of_nontrivial_field hK W
  obtain ⟨𝒦, hCone, hmem⟩ := exists_flatSubcone_of_indep_partition W c integerNodeProjectiveConv hL
  simp only [← levelSliceRel_spliceConfig W c hL, (c.core_map_preserves_pairing_norm _ _).1]
  have hm : spliceConfig c.W' Z t ∈ 𝒦 := finset_box_fold_mem_cone hCone _ fun i ↦ hCone.smul _ _ (hmem i)
  rw [conePairing_spliceConfig_eq_sum c.W' hCone hmem hm]
  refine sum_congr rfl fun k _ ↦ ?_
  obtain ⟨g, I, hd, hI⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  rw [MetricCone.cone_pairing_comm, conePairing_spliceConfig_eq_sum c.W' hCone hmem (hmem k), sum_eq_single k, MetricCone.cone_pairing_self,
    norm_sq_partitionFiltration (hL k)]
  · ring
  · intro j _ hjk
    rw [← pairing_smul_eq g, smul_partitionFiltration g (hL j), smul_partitionFiltration g (hL k),
      (partition_joint_eq_box_of_indep (indep_of_disjoint_coordinate_support (hI k) (hI j) (hd hjk.symm))).2, mul_zero]
  · simp

theorem spliceConfig_one_eq_partitionFiltration (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) : spliceConfig W Z 1 = kernelPartitionFiltration W (fun ω j ↦ Z j ω) := by
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  apply MulAction.injective g
  simp only [spliceConfig, smul_finset_box_fold, Pi.one_apply, one_smul, smul_partitionFiltration g (loc_pi_of_forall_loc hL), smul_partitionFiltration g (hL _)]
  exact (partitionFiltration2_pi_eq_finset_box W (Z := fun j ↦ renameDigits g (Z j)) hRenamedCoordinateSupport hd).symm

end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas











theorem IsIndependentDigitFamily.of_coordwise_factors {σ} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} {Y : ∀ α, DigitSampleSpace → Δ α}
    (h : IsIndependentDigitFamily Z) (hY : ∀ α, IsDeterminedBy (Y α) (Z α)) : IsIndependentDigitFamily Y := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_support_realization
  have hloc := fun α ↦ (h.1 α).local_of_determined_by (hY α)
  refine ⟨hloc, fun c ↦ ?_⟩
  have key := (show IsIndependentDigitFamily fun α ↦ renameDigits g (Y α) from
    independent_family_of_disjoint_support (I := I) (fun α ↦ depends_on_of_determined_by (hI α) fun ω ω' hω ↦ hY α _ _ hω) hd).2 c
  rw [show (fun ω ↦ ∀ α, renameDigits g (Y α) ω = c α) = renameDigits g (fun ω ↦ ∀ α, Y α ω = c α) from rfl,
    digit_event_prob_rename g (show Loc fun ω ↦ ∀ α, Y α ω = c α from (Loc.indexedSubspaceProduct hloc).comp fun y : ∀ α, Δ α ↦ ∀ α, y α = c α)] at key
  exact key.trans (Finset.prod_congr rfl fun α _ ↦ digit_event_prob_rename g ((hloc α).comp (fun y ↦ y = c α) : Loc fun ω ↦ Y α ω = c α))

theorem entropy_le_log_fintype_card {Γ} [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) :=
  let ⟨_, hI⟩ := h; (entropy_eq_finite_coordinate_entropy hI).trans_le (SharedLabelAssignment.entropy_le_log_fintype_card _)


end ShuktaAnalysis
end
end
@[expose] public section

namespace ShuktaAnalysis
open Shukta

namespace DigitApproximationScales
variable (sc : DigitApproximationScales)

theorem primeSupport_nonempty : sc.ω.S.Nonempty :=
  Finset.nonempty_iff_ne_empty.2 fun h ↦ by simpa [h] using sc.ω.prime_weights_sum_one

theorem seven_le_upperY : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.primeSupport_nonempty
  exact (Nat.ofNat_le_cast.2 (sc.ω.seven_le_supported_prime P hP)).trans (sc.has_bounded_filtration_support P hP).2


open Real in
theorem one_le_log_upperY : 1 ≤ log sc.Y := by
  rw [le_log_iff_exp_le (by linarith [sc.seven_le_upperY])]
  linarith [sc.seven_le_upperY, exp_one_lt_d9]

theorem log_upperY_le_scaleT : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_digit_depth
  nlinarith [sc.depth_mul_log_endpoint_le, sc.one_le_log_upperY]

theorem cast_levels_le_scaleT : (sc.n : ℝ) ≤ sc.T := by
  nlinarith [sc.depth_mul_log_endpoint_le, sc.one_le_log_upperY, (sc.n.cast_nonneg : (0 : ℝ) ≤ sc.n)]

open Real Finset Nat in
theorem lambda_le_upperY_sq : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have hY := sc.seven_le_upperY
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.prime_weights_sum_one, sum_div]
    exact sum_le_sum fun P hP ↦ sc.ω.prime_weight_le_log_ratio P hP
  rw [le_div_iff₀ sc.ω.prime_weight_normalizer_pos] at h1
  have h3 : ∑ P ∈ sc.ω.S, log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * log sc.Y := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun P hP ↦ log_le_log (by exact_mod_cast P.2.pos) (sc.has_bounded_filtration_support P hP).2
  have hc : sc.ω.S.card ≤ (range (⌊sc.Y⌋₊ + 1)).card :=
    card_le_card_of_injOn (fun P : Primes ↦ (P : ℕ)) (fun P hP ↦ by
      simpa using lt_succ_of_le (le_floor (sc.has_bounded_filtration_support P hP).2)) fun P _ Q _ h ↦ Subtype.val_injective h
  rw [card_range] at hc
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have := floor_le (show (0 : ℝ) ≤ sc.Y by linarith)
    have : (sc.ω.S.card : ℝ) ≤ ⌊sc.Y⌋₊ + 1 := by exact_mod_cast hc
    linarith
  nlinarith [mul_le_mul h4 (log_le_sub_one_of_pos (by linarith : 0 < sc.Y)) (by linarith [sc.one_le_log_upperY]) (by linarith)]

open Real in
theorem twenty_mul_log_G_div_e_le : 20 * log (sc.G / sc.e) ≤ 2 * sc.T := by
  have h2 := log_le_log (pow_pos (div_pos (by linarith [sc.hundred_le_scale, sc.scale_le_size_bound]) sc.entropy_drop_pos) 20)
    (sc.weight_normalizer_ge_error_ratio.trans sc.lambda_le_upperY_sq)
  rw [log_pow, log_pow] at h2
  push_cast at h2
  linarith [sc.log_upperY_le_scaleT]

theorem log_G_div_e_le_scaleT : Real.log (sc.G / sc.e) ≤ sc.T := by
  linarith [sc.twenty_mul_log_G_div_e_le, sc.hundred_le_scale]

end DigitApproximationScales


end ShuktaAnalysis
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

def integratedDegreeDefect u x := v.b u (v.centeredFiltrationLift x) - conePairing u x

theorem center_eq_self_of_slope_moment_zero {x : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) : x.centerBySlopeMoment = x := by
  simp [ValuedFiltration.centerBySlopeMoment, hx]

private theorem dz (x : ValuedFiltration 𝔏) : v.integerMatrixDegreeDefect (v.centeredFiltrationLift x) = 0 :=
  (v.centered_lift_metric_and_slope x x).2.1

private theorem sm {u : ValuedFiltration 𝔏} (hu : u.slopeMoment = 0) (t : ℝ≥0) : (t • u).slopeMoment = 0 := by
  rw [ValuedFiltration.slope_moment_smul, hu, mul_zero]

private theorem pb {y z : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hz : z.slopeMoment = 0) :
    conePairing y z ≤ v.b y (v.centeredFiltrationLift z) := by
  simpa only [center_eq_self_of_slope_moment_zero, hy, hz] using (v.centered_lift_pairing_and_dist_bounds y z).1

private theorem bs (t : ℝ≥0) (y : ValuedFiltration 𝔏) (n) : v.b (t • y) n = t * v.b y n := by
  simpa only [ValuedFiltration.translate_levels_zero] using v.busemann_scale_translate t 0 y n

theorem reduction_rank_gain_nonneg {u x : ValuedFiltration 𝔏} (hu : u.slopeMoment = 0) (hx : x.slopeMoment = 0) : 0 ≤ integratedDegreeDefect v u x :=
  sub_nonneg.2 (pb v hu hx)

/-- The distance between centered filtrations bounds the change in the lifted pairing. -/
theorem centered_lift_pairing_error_le {y y' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hy' : y'.slopeMoment = 0) {n}
    (hn : v.integerMatrixDegreeDefect n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n ShiftedLatticeFiltration.o := by
  simpa only [v.filtration_busemann_slope_at_origin, sub_zero, center_eq_self_of_slope_moment_zero, hy, hy'] using
    (v.centered_lift_metric_and_slope y y').2.2.2.2 n _ hn v.defect_base_pow_eq_zero

theorem abs_lift_pairing_error_le {y : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) {n n'} (hn : v.integerMatrixDegreeDefect n = 0)
    (hn' : v.integerMatrixDegreeDefect n' = 0) : |v.b y n - v.b y n'| ≤ radialNorm y * dist n n' := by
  simpa [v.lift_filtration_bound_of_rank_control, center_eq_self_of_slope_moment_zero hy,
    center_eq_self_of_slope_moment_zero ValuedFiltration.slope_moment_zero, radialNorm] using (v.centered_lift_metric_and_slope y 0).2.2.2.2 n n' hn hn'

theorem centered_lift_dist_le_cone_dist {y y' x x' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hy' : y'.slopeMoment = 0) (hx : x.slopeMoment = 0)
    (hx' : x'.slopeMoment = 0) :
    |v.b y (v.centeredFiltrationLift x) - v.b y' (v.centeredFiltrationLift x')| ≤ radialNorm y * dist x x' + dist y y' * radialNorm x' := by
  have h := centered_lift_pairing_error_le v hy hy' (dz v x')
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx'] at h
  linarith [abs_sub_le (v.b y (v.centeredFiltrationLift x)) (v.b y (v.centeredFiltrationLift x')) (v.b y' (v.centeredFiltrationLift x')),
    abs_lift_pairing_error_le v hy (dz v x) (dz v x'), mul_le_mul_of_nonneg_left (v.dist_place_map_le x x') (radial_norm_nonneg y)]

theorem interSupportStabilizer {x x' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hx' : x'.slopeMoment = 0) :
    dist x x' ^ 2 - 2 * (integratedDegreeDefect v x' x + integratedDegreeDefect v x x') ≤ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') ^ 2 := by
  have hl := (v.centered_lift_metric_and_slope x x').2.2.2.2 _ _ (dz v x) (dz v x')
  simp only [center_eq_self_of_slope_moment_zero, hx, hx'] at hl
  unfold integratedDegreeDefect
  nlinarith [(abs_le.1 hl).2, dist_sq_eq_norm_sq_sub_pairing x x', cone_pairing_comm x x', pb v hx hx, pb v hx' hx', cone_pairing_self x, cone_pairing_self x',
    sq_nonneg (dist x x' - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x'))]

private theorem gap {x u : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) {s : ℝ} (hs' : s ∈ Set.Ioo 0 1) :
    dist (v.centeredFiltrationLift (x ⊞₂ u)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (s.toNNReal⁻¹ • u)) s) ≤
      s * radialNorm x + √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x) := by
  have hs := Set.Ioo_subset_Icc_self hs'
  obtain ⟨hs0, hs1⟩ := hs'
  have ht : ((s.toNNReal⁻¹ : ℝ≥0) : ℝ) * s = 1 := by rw [NNReal.coe_inv, Real.coe_toNNReal _ hs0.le, inv_mul_cancel₀ hs0.ne']
  have ht' : s.toNNReal * s.toNNReal⁻¹ = 1 := mul_inv_cancel₀ (Real.toNNReal_pos.2 hs0).ne'
  set t := s.toNNReal⁻¹
  have hD := reduction_rank_gain_nonneg v hu hx
  have hc := pb v hu (sm hu t)
  rw [cone_pairing_smul_right, cone_pairing_self] at hc
  have hd := dist_sq_eq_norm_sq_sub_pairing x (t • u)
  rw [radial_norm_smul, cone_pairing_smul_right, cone_pairing_comm] at hd
  have hgap : dist x (t • u) ^ 2 - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) ^ 2 ≤
      radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x := by
    have hE := (abs_le.1 (abs_lift_pairing_error_le v hu (dz v x) (dz v (t • u)))).1
    unfold integratedDegreeDefect
    nlinarith [sq_nonneg (dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) - t * radialNorm u),
      mul_le_mul_of_nonneg_left hE t.coe_nonneg, mul_le_mul_of_nonneg_left hc t.coe_nonneg]
  have h1 := v.dist_place_map_le (geodesicInterpolate x (t • u) s) x
  rw [dist_comm _ x, dist_left_geodesic_interpolate _ _ hs] at h1
  have h2 := v.dist_place_map_le (geodesicInterpolate x (t • u) s) (t • u)
  rw [dist_geodesic_interpolate_right _ _ hs] at h2
  have h3 := dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (geodesicInterpolate x (t • u) s)) hs
  rw [geodesic_interpolate_eq_box x (t • u) hs, smul_smul, ht', one_smul] at h1 h2 h3
  refine (dist_triangle _ (v.centeredFiltrationLift ((1 - s).toNNReal • x ⊞₂ u)) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
  · refine (v.dist_place_map_le _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_)
    have := dist_smul_same_eq_abs_sub_mul 1 (1 - s).toNNReal x
    rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (by linarith), sub_sub_cancel, abs_of_pos hs0] at this
    rw [dist_self, add_zero, this]
    exact le_rfl
  have h4 : (t : ℝ) * s * integratedDegreeDefect v u x = integratedDegreeDefect v u x := by rw [ht, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h1 2) (sub_nonneg.2 hs1.le),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h2 2) hs0.le, mul_le_mul_of_nonneg_left hgap (mul_nonneg hs0.le (sub_nonneg.2 hs1.le)),
    mul_nonneg (mul_nonneg hs0.le hs0.le) (add_nonneg (sq_nonneg (radialNorm x)) (mul_nonneg (mul_nonneg zero_le_two t.coe_nonneg) hD))]

/-- The radial norm and integrated degree defect bound the deviation from the interpolating geodesic. -/
theorem dist_lift_geodesic_le_of_defect {y x u} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) :
    v.b y (v.centeredFiltrationLift x) + conePairing y u - radialNorm y * √(2 * integratedDegreeDefect v u x) ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
  refine (le_of_tendsto (((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * v.b y (v.centeredFiltrationLift x) + conePairing y u -
      radialNorm y * (s * radialNorm x + √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_).trans_eq' (by simp)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have hs' := Set.Ioo_subset_Icc_self hs
  have hc := pb v hy (sm hu s.toNNReal⁻¹)
  rw [cone_pairing_smul_right] at hc
  have hvp := (v.is_convex_nonempty_degree_fiber.convex _ ⟨v.centered_lift_mem_target x, dz v x⟩
    _ ⟨v.centered_lift_mem_target (s.toNNReal⁻¹ • u), dz v _⟩ s hs').2
  have h4 : ((s.toNNReal⁻¹ : ℝ≥0) : ℝ) * s * conePairing y u = conePairing y u := by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hs.1.le, inv_mul_cancel₀ hs.1.ne', one_mul]
  linarith [mul_le_mul_of_nonneg_left (gap v hx hu hs) (radial_norm_nonneg y), mul_le_mul_of_nonneg_left hc hs.1.le,
    (abs_le.1 (abs_lift_pairing_error_le v hy (dz v (x ⊞₂ u)) hvp)).1,
    v.filtration_busemann_slope_geodesic_concave y (v.centeredFiltrationLift x) (v.centeredFiltrationLift (s.toNNReal⁻¹ • u)) s hs']

theorem centered_lift_ray_pairing_bound (y u : ValuedFiltration 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, radial_norm_smul, cone_pairing_smul_smul, mul_pow, mul_pow, radial_norm_sq_box,
    dist_sq_eq_norm_sq_sub_pairing y u, cone_pairing_comm (y ⊞₂ u) y]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg t.coe_nonneg t.coe_nonneg) (sub_nonneg.mpr (pairing_sum_le_pairing_box y y u)), cone_pairing_self y]

theorem centered_lift_pairing_of_ray_bounds {y u : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hu : u.slopeMoment = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • y)) (v.centeredFiltrationLift (t • u)) = t * dist y u) {n : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  have key : ∀ T : ℝ≥0, 2 * T * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n ShiftedLatticeFiltration.o ^ 2 := fun T ↦ by
    have hw : (y ⊞₂ u).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_box_add, hy, hu, add_zero]
    have H := fun z ↦ dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift ((2 * T) • y)) (v.centeredFiltrationLift ((2 * T) • u)) z
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    have h3 := hiso (2 * T)
    push_cast at h3
    have h4 := H (v.centeredFiltrationLift (T • (y ⊞₂ u)))
    rw [h3] at h4
    have Q := centered_lift_ray_pairing_bound u y T
    rw [cone_box_comm u y, dist_comm u y] at Q
    have hmp := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((h4.trans (by
      linarith [(pow_le_pow_left₀ dist_nonneg (v.dist_place_map_le (T • (y ⊞₂ u)) ((2 * T) • y)) 2).trans (centered_lift_ray_pairing_bound y u T),
        (pow_le_pow_left₀ dist_nonneg (v.dist_place_map_le (T • (y ⊞₂ u)) ((2 * T) • u)) 2).trans Q])).antisymm (sq_nonneg _)))
    have h5 := H n
    rw [← hmp, h3, mul_pow, dist_sq_eq_norm_sq_sub_pairing y u] at h5
    have h6 := (v.centered_lift_pairing_and_dist_bounds ((2 * T) • y) y).2 n hn
    have h7 := (v.centered_lift_pairing_and_dist_bounds ((2 * T) • u) u).2 n hn
    simp only [center_eq_self_of_slope_moment_zero, sm hy, sm hu, radial_norm_smul, bs v] at h6 h7
    push_cast at h6 h7
    have h8 := pb v hw (sm hw T)
    rw [cone_pairing_smul_right, cone_pairing_self] at h8
    have h9 := (abs_le.1 (abs_lift_pairing_error_le v hw (dz v (T • (y ⊞₂ u))) hn)).2
    rw [dist_comm] at h9
    have hT : (0 : ℝ) ≤ 2 * T := by positivity
    nlinarith [congrArg (HMul.hMul ((T : ℝ) ^ 2)) (radial_norm_sq_box y u), mul_le_mul_of_nonneg_left h8 hT, mul_le_mul_of_nonneg_left h9 hT,
      sq_nonneg (T * radialNorm (y ⊞₂ u) - dist n (v.centeredFiltrationLift (T • (y ⊞₂ u))))]
  by_contra h
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hd
  have hδ : 0 < δ := by linarith
  have := key ((dist n ShiftedLatticeFiltration.o ^ 2 + 1) / δ).toNNReal
  rw [Real.coe_toNNReal _ (div_pos (by positivity) hδ).le, mul_assoc, div_mul_cancel₀ _ hδ.ne'] at this
  linarith [sq_nonneg (dist n ShiftedLatticeFiltration.o)]

open ShiftedLatticeFiltration in
/-- The centered lift agrees with geodesic interpolation on the scaled segment under the stated bounds. -/
theorem centered_lift_eq_on_scaled_segment {x u u' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') = dist u u') (hip : conePairing x u + conePairing x u' = 0) :
    integratedDegreeDefect v u x = 0 ∧ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) = dist x u := by
  have e1 := pairing_sum_le_pairing_box u u u'
  have e2 := pairing_sum_le_pairing_box u' u u'
  have e3 := radial_norm_sq_box u u'
  simp only [hsum, cone_pairing_zero_right, cone_pairing_self, radial_norm_zero, cone_pairing_comm u' u] at e1 e2 e3
  have hD := dist_sq_eq_norm_sq_sub_pairing u u'
  have hxu := dist_sq_eq_norm_sq_sub_pairing x u
  have H := fun z ↦ dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') z (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  have h := H o
  have hg := H (v.centeredFiltrationLift x)
  rw [dist_comm o (v.centeredFiltrationLift u), dist_comm o (v.centeredFiltrationLift u'), v.dist_centered_lift_origin, v.dist_centered_lift_origin,
    center_eq_self_of_slope_moment_zero hu, center_eq_self_of_slope_moment_zero hu', hiso] at h
  have hpo := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((h.trans (by nlinarith)).antisymm (sq_nonneg _)))
  rw [← hpo, v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx, hiso] at hg
  have heq := (v.dist_place_map_le x u).antisymm (le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (by
    nlinarith [pow_le_pow_left₀ dist_nonneg (v.dist_place_map_le x u') 2, dist_sq_eq_norm_sq_sub_pairing x u']))
  refine ⟨le_antisymm ?_ (reduction_rank_gain_nonneg v hu hx), heq⟩
  have hb := (v.centered_lift_pairing_and_dist_bounds u u).2 _ (dz v x)
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hu, heq] at hb
  unfold integratedDegreeDefect
  linarith [cone_pairing_comm x u]

open ValuedFiltration in
/-- Zero slope moments allow a comparison of the lifts of convolved filtrations. -/
theorem centered_box_lift_comparison {x u u' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) {n} (hn : v.integerMatrixDegreeDefect n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine centered_lift_pairing_of_ray_bounds v hx hu (fun t ↦ ?_) hn
  rw [(centered_lift_eq_on_scaled_segment v (sm hx t) (sm hu t) (sm hu' t) (by rw [← smul_box_distrib, hsum, smul_cone_origin])
    (by rw [hiso t, dist_scale_cone_points]) (by rw [cone_pairing_smul_smul, cone_pairing_smul_smul, ← mul_add, hip, mul_zero])).2, dist_scale_cone_points]

/-- The centered lift gives a pairing bound for filtrations with zero slope moment. -/
theorem centered_lift_pairing_bound {x u u' y : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0) (hy : y.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) :
    v.b y (v.centeredFiltrationLift x) + conePairing y u ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
  simpa [(centered_lift_eq_on_scaled_segment v hx hu hu' hsum (by simpa using hiso 1) hip).1] using dist_lift_geodesic_le_of_defect v hy hx hu

open ValuedFiltration in
/-- Pairing estimates bound the distance in the centered convolution comparison. -/
theorem centered_box_dist_le_of_pairing_bounds {p p' u : ValuedFiltration 𝔏} (hp : p.slopeMoment = 0) (hp' : p'.slopeMoment = 0) (hu : u.slopeMoment = 0)
    (h : integratedDegreeDefect v u p = 0) (h' : integratedDegreeDefect v u p' = 0) :
    dist (v.centeredFiltrationLift (p ⊞₂ u)) (v.centeredFiltrationLift (p' ⊞₂ u)) ≤ dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') := by
  refine (ge_of_tendsto (((by fun_prop : Continuous fun s : ℝ ↦ s * radialNorm p + √(radialNorm p ^ 2 * s + 2 * integratedDegreeDefect v u p) +
      (1 - s) * dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') + (s * radialNorm p' + √(radialNorm p' ^ 2 * s + 2 * integratedDegreeDefect v u p'))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_).trans_eq (by simp [h, h'])
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  exact (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add (gap v hp hu hs) ((dist_geodesic_interpolate_le _ _ _ _ (Set.Ioo_subset_Icc_self hs)).trans_eq
    (by rw [dist_self, mul_zero, add_zero]))) ((dist_comm _ _).trans_le (gap v hp' hu hs)))

open Shukta.DigitFiltrations

open Finset in
theorem norm_move_eq_of_disjoint_support {p : IndexedPartitionFiltration RichIndex} {I} (hp : p.IsSupportedFiltration I) J B (hIB : I ⊆ B) :
    ∃ (g : DigitRenamingGroup) (J' : Finset RichIndex), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).IsSupportedFiltration ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := RenamingPerm.exists_disjoint_label_involution J B
  have hs := fun n ↦ by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have hR := RenamingPerm.renaming_coordPermAction hs hfix
  refine ⟨⟨RenamingPerm.coordPermAction σ hs, ⟨_, hR⟩⟩, J.image σ, hd, hR,
    (hp.move (RenamingPerm.coordPartition_move_coordPerm hs I) (RenamingPerm.complCoord_move_coordPerm hs I)).isSupported_subset_mono ?_⟩
  intro m hm
  obtain ⟨n, hnI, rfl⟩ := mem_image.1 hm
  by_cases hJ : n ∈ J
  · exact mem_union_right _ (mem_image_of_mem σ hJ)
  · have hn' : n ∉ J.image σ := fun h ↦ disjoint_left.mp hd h (mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [hJ, hn'])]
    exact mem_union_left _ (mem_sdiff.mpr ⟨hnI, hJ⟩)

end ShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone














theorem IsBoundedGridFiltration.mono' {L} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R R' : ℝ} (h : IsBoundedGridFiltration y δ R) (hR : R ≤ R') :
    IsBoundedGridFiltration y δ R' :=
  ⟨h.1, HasBoundedSlopeRange.mono h.2 hR⟩




end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}

open List in
/-- Collapses a nodup list box-convolution to a pair when the summand vanishes outside two indices. -/
theorem foldr_box_eq_pair_of_support_two {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha := (nodup_cons.1 hl).1
    simp only [map_cons, foldr_cons, mem_cons, foldr_box_eq_pair_of_support_two u hij hu t (nodup_cons.1 hl).2]
    by_cases hai : a = i
    · subst hai
      simp [ha, Ne.symm hij]
    · by_cases haj : a = j
      · subst haj
        simp only [ha, Ne.symm hai, false_or, if_false, true_or, if_true, box_zero_right]
        exact cone_box_comm _ _
      · simp [hu a hai haj, Ne.symm hai, Ne.symm haj]

open List in
/-- Shows that finite box convolution of splice configurations sums their weight vectors. -/
theorem finsetBox_spliceConfig_eq_sum (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {κ} s (τ : κ → ι → ℝ≥0) :
    finsetBoxFold s (fun i ↦ spliceConfig W Z (τ i)) = spliceConfig W Z (∑ i ∈ s, τ i) := by
  have h0 : spliceConfig W Z 0 = 0 := by simpa using spliceConfig_smul W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i ↦ spliceConfig W Z (τ i)).foldr (· ⊞₂ ·) 0 = spliceConfig W Z (l.map τ).sum := by
    intro l
    induction l <;> simp [*, discrete_window_support_bound W hK integerNodeProjectiveConv hL]
  rw [finsetBoxFold, key, Finset.sum_map_toList]

/-- Expresses the joint partition filtration of two distinct independent variables as a two-point splice configuration. -/
theorem partFiltration2_pair_eq_spliceConfig [DecidableEq ι] (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {i j} (hij : i ≠ j) :
    kernelPartitionFiltration W (commonRefinement (Z i) (Z j)) = spliceConfig W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : spliceConfig W Z (Pi.single i 1 + Pi.single j 1) = kernelPartitionFiltration W (Z i) ⊞₂ kernelPartitionFiltration W (Z j) := by
    unfold spliceConfig finsetBoxFold
    rw [foldr_box_eq_pair_of_support_two _ hij (fun k hki hkj ↦ by simp [hki, hkj]) _ (Finset.nodup_toList _)]
    simp [hij, Ne.symm hij]
  rw [hR]
  obtain ⟨g, I, hd, hI⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have key := (partition_joint_eq_box_of_indep (W := W) (indep_of_disjoint_coordinate_support (hI i) (hI j) (hd hij))).1
  rw [show commonRefinement (renameDigits g (Z i)) (renameDigits g (Z j)) = renameDigits g (commonRefinement (Z i) (Z j)) from rfl,
    ← smul_partitionFiltration g ((hL i).commonRefinement (hL j)), ← smul_partitionFiltration g (hL i), ← smul_partitionFiltration g (hL j), ← smul_box_eq] at key
  exact MulAction.injective g key

/-- Expresses the partition filtration of an injective subfamily of independent variables as a unit-weighted splice configuration. -/
theorem partFiltration2_comp_eq_spliceConfig [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {κ} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    kernelPartitionFiltration W (fun ω k ↦ Z (e k) ω) = spliceConfig W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, hI⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have hR := fun j ↦ (hL j).renameDigits g
  have hS : ∀ t : ι → ℝ≥0, g • spliceConfig W Z t = spliceConfig W (fun j ↦ renameDigits g (Z j)) t := fun t ↦ by
    simp only [spliceConfig, smul_finset_box_fold, smul_comm g, smul_partitionFiltration g (hL _)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [hS, smul_partitionFiltration g (Loc.indexedSubspaceProduct fun k ↦ hL (e k))]
  show kernelPartitionFiltration W (fun ω k ↦ renameDigits g (Z (e k)) ω) = _
  rw [(spliceConfig_one_eq_partitionFiltration W (DigitProbabilityLemmas.independent_family_of_disjoint_support (fun k ↦ hI (e k)) fun a b hab ↦ hd (he.ne hab))
    fun k ↦ hR (e k)).symm, ← finsetBox_spliceConfig_eq_sum W hK (DigitProbabilityLemmas.independent_family_of_disjoint_support hI hd) hR Finset.univ]
  simp only [spliceConfig_single_eq_smul]
  unfold spliceConfig
  simp


end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone


/-- Shows that the partition filtration of any local random variable has zero mean. -/
theorem partitionFiltration2_mean_eq_zero {K} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type} {Z : DigitSampleSpace → Γ} (h : Loc Z) :
    (kernelPartitionFiltration W Z).slopeMoment = 0 :=
  (W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local h)).1




end ShuktaAnalysis
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations

section Vars
variable {Γ Δ Θ : Type}

theorem residue_comparison_bound {Λ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} {Z₃ : DigitSampleSpace → Λ} (h : IsDeterminedBy Z₁ Z₂) (h' : IsDeterminedBy Z₂ Z₃) :
    IsDeterminedBy Z₁ Z₃ := fun ω ω' e ↦ h ω ω' (h' ω ω' e)

/-- Derives independence of Z from (B, D) from independence of Z from B and of (Z, B) from D. -/
theorem indep_pair_right_of_indep_pair_left {Z : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ} {D : DigitSampleSpace → Θ} (h : Indep Z B) (h' : Indep (commonRefinement Z B) D) :
    Indep Z (commonRefinement B D) :=
  (Indep.box_assoc_on_compatible_points (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (DigitProbabilityLemmas.determined_by_refl Z)
    fun _ _ e ↦ congrArg Prod.swap e

theorem indep_coordinate_digits_of_ne {σ} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, DigitSampleSpace → Γ α} {G : DigitSampleSpace → Θ} (h : IsLocallyUniform (commonRefinement (fun ω α ↦ T α ω) G)) α :
    Indep (T α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G) := by
  obtain ⟨hT, -, hTopPowFourLeG⟩ := locally_uniform_pair_iff.1 h
  refine indep_pair_right_of_indep_pair_left (locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv hT (Equiv.piSplitAt α Γ))).2.2
    (hTopPowFourLeG.mono (fun ω ω' e ↦ Prod.ext (congrFun e α) (funext fun β ↦ congrFun e β)) (DigitProbabilityLemmas.determined_by_refl G))

end Vars

theorem joint_coords_factors_through_union {Γ Δ Θ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} {Z : DigitSampleSpace → Θ} (h₁ : IsDeterminedBy Z₁ Z) (h₂ : IsDeterminedBy Z₂ Z) :
    IsDeterminedBy (commonRefinement Z₁ Z₂) Z := fun ω ω' e ↦ Prod.ext (h₁ ω ω' e) (h₂ ω ω' e)


/-- Telescopes coordinatewise update lower bounds over a finite index set to bound ψ x₁ - ψ x₀. -/
theorem sum_increment_le_of_coord_update {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β ↦ if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β ↦ if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β ↦ if β ∈ S then x₁ β else x₀ β) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      rw [show Function.update (fun β ↦ if β ∈ S then x₁ β else x₀ β) α (x₁ α) = fun β ↦ if β ∈ insert α S then x₁ β else x₀ β from
        funext fun β ↦ by by_cases hb : β = α <;> simp [hb]] at step
      linarith
  simpa using key Finset.univ










end ShuktaAnalysis
namespace ShuktaAnalysis
namespace ScalarQuotientBox
open Shukta Shukta.DigitFiltrations MeasureTheory













theorem uniformEventProb_mono {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono h

theorem event_prob_or_le_add A B : uniformEventProb (fun ω ↦ A ω ∨ B ω) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le _ _


end ScalarQuotientBox
open scoped NNReal
open Shukta MetricCone Shukta.DigitFiltrations


open Shukta Shukta.DigitFiltrations

open Classical Finset Equiv Fintype in
/-- Constructs a bijection between equinumerous finite types achieving maximal fiber overlap on every label. -/
theorem exists_equiv_maximal_fiber_overlap {α β L : Type} [Fintype α] [Fintype β] [Fintype L] (hc : card α = card β)
    (a : α → L) (b : β → L) : ∃ g : α ≃ β,
      ∑ l, min (univ.filter fun x ↦ a x = l).card (univ.filter fun y ↦ b y = l).card ≤ (univ.filter fun x ↦ b (g x) = a x).card := by
  obtain ⟨g, -, hg⟩ := (univ : Finset (α ≃ β)).exists_max_image
    (fun g ↦ (univ.filter fun x ↦ b (g x) = a x).card) ⟨equivOfCardEq hc, mem_univ _⟩
  refine ⟨g, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := a) (t := univ) fun _ _ ↦ mem_univ _]
  refine sum_le_sum fun l _ ↦ ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hxl, hxb⟩ : ∃ x, a x = l ∧ b (g x) ≠ l := by
    by_contra h
    push_neg at h
    exact absurd (card_le_card fun z hz ↦ by simp at hz; simp [hz, h z hz]) (not_le.2 (hlt.trans_le (min_le_left _ _)))
  obtain ⟨y, hyl, hya⟩ : ∃ y, b y = l ∧ a (g.symm y) ≠ l := by
    by_contra h
    push_neg at h
    exact absurd (card_le_card_of_injOn g.symm (fun z hz ↦ by simp at hz; simp [hz, h z hz]) fun _ _ _ _ e ↦ g.symm.injective e) (not_le.2 (hlt.trans_le (min_le_right _ _)))
  refine absurd (card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).2 ⟨x, ?_, ?_⟩)) (not_lt.2 (hg ((swap x (g.symm y)).trans g) (mem_univ _)))
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [trans_apply, swap_apply_of_ne_of_ne (by rintro rfl; exact hxb (hz.trans hxl)) (by rintro rfl; rw [apply_symm_apply, hyl] at hz; exact hya hz.symm)]
    exact hz
  · rw [mem_filter, trans_apply, swap_apply_left, apply_symm_apply, hyl, hxl]; exact ⟨mem_univ _, rfl⟩
  · simp [hxl, hxb]

theorem uniformEventProb_not {A} (hA : Loc A) : uniformEventProb (fun ω ↦ ¬ A ω) = 1 - uniformEventProb A := by
  unfold uniformEventProb
  have hs := DigitProbabilityLemmas.measurable_set_of_local_event hA
  rw [show {ω | ¬ A ω} = {ω | A ω}ᶜ from rfl, MeasureTheory.measureReal_compl hs, MeasureTheory.probReal_univ]

open DigitProbabilityLemmas Nat Finset Fintype in
/-- Constructs a uniform coupling measurable with respect to an independent pair (T, R) preserving a mismatch probability bound. -/
theorem exists_coupled_uniform_approx {Γ₁ Γ} [Fintype Γ₁] [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ}
    (hT : IsLocallyUniform T) (hR : IsLocallyUniform R) (hi : Indep T R) (κ : Γ₁ → Γ) {E' : DigitSampleSpace → Γ} (hE : IsLocallyUniform E') {τ}
    (hτ : uniformEventProb (fun ω ↦ E' ω ≠ κ (T ω)) ≤ τ) :
    ∃ (E'' : DigitSampleSpace → Γ) (Z : DigitSampleSpace → Γ₁), IsLocallyUniform (commonRefinement E'' Z) ∧ IsDeterminedBy (commonRefinement E'' Z) (commonRefinement T R) ∧
      IsDeterminedBy (commonRefinement T R) (commonRefinement E'' Z) ∧ uniformEventProb (fun ω ↦ E'' ω ≠ κ (T ω)) ≤ τ := by
  classical
  obtain ⟨ω₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure digitProductMeasure
  have : Nonempty Γ₁ := ⟨T ω₀⟩
  have : Nonempty Γ := ⟨R ω₀⟩
  obtain ⟨g, hsum⟩ := exists_equiv_maximal_fiber_overlap (by rw [Fintype.card_prod, Fintype.card_prod, mul_comm]) (fun p : Γ₁ × Γ ↦ κ p.1) (fun q : Γ × Γ₁ ↦ q.1)
  have hTR := locally_uniform_pair_iff.mpr ⟨hT, hR, hi⟩
  refine ⟨fun ω ↦ (g (T ω, R ω)).1, fun ω ↦ (g (T ω, R ω)).2, locally_uniform_comp_equiv hTR g, fun _ _ h ↦ congrArg (fun p ↦ ((g p).1, (g p).2)) h,
    fun _ _ h ↦ g.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)), ?_⟩
  have hA : Loc (fun ω ↦ E' ω = κ (T ω)) := (hE.1.commonRefinement hT.1).comp (fun p : Γ × Γ₁ ↦ p.1 = κ p.2)
  have hN₁ : (0 : ℝ) < card Γ₁ := by positivity
  have hN₂ : (0 : ℝ) < card Γ := by positivity
  have h1 : ∀ e, (univ.filter fun p : Γ₁ × Γ ↦ κ p.1 = e).card = (univ.filter fun t ↦ κ t = e).card * card Γ := fun e ↦ by
    rw [← univ_product_univ, filter_product_left fun a ↦ κ a = e, card_product, Finset.card_univ]
  have h2 : ∀ e, (univ.filter fun q : Γ × Γ₁ ↦ q.1 = e).card = card Γ₁ := fun e ↦ by
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp [apply_ite]
  simp_rw [h1, h2] at hsum
  have hle : uniformEventProb (fun ω ↦ E' ω = κ (T ω)) * (card Γ₁ * card Γ) ≤
      (univ.filter fun x : Γ₁ × Γ ↦ (g x).1 = κ x.1).card := by
    refine le_trans ?_ (Nat.cast_le.2 hsum)
    rw [← sum_joint_atom_prob_eq_event hE.1 hA (s := univ) fun _ _ ↦ mem_univ _, sum_mul]
    simp only [Nat.cast_sum, Nat.cast_min, Nat.cast_mul]
    refine sum_le_sum fun e _ ↦ le_min ?_ ?_
    · have := (ScalarQuotientBox.uniformEventProb_mono fun ω (h : E' ω = e ∧ E' ω = κ (T ω)) ↦ h.2.symm.trans h.1).trans_eq
        (event_prob_of_locally_uniform hT fun t ↦ κ t = e)
      simp only [SharedLabelAssignment.uniformEventProb] at this
      rw [le_div_iff₀ hN₁] at this
      linarith [mul_le_mul_of_nonneg_right this hN₂.le]
    · have := (ScalarQuotientBox.uniformEventProb_mono fun ω (h : E' ω = e ∧ E' ω = κ (T ω)) ↦ h.1).trans_eq (hE.2 e)
      rw [le_div_iff₀ hN₂] at this
      linarith [mul_le_mul_of_nonneg_left this hN₁.le]
  have hsplit := card_filter_add_card_filter_not (s := univ) fun x : Γ₁ × Γ ↦ (g x).1 = κ x.1
  rw [Finset.card_univ, Fintype.card_prod] at hsplit
  have := congrArg (fun n : ℕ ↦ (n : ℝ)) hsplit
  push_cast at this
  rw [uniformEventProb_not hA] at hτ
  refine (event_prob_of_locally_uniform hTR fun p : Γ₁ × Γ ↦ (g p).1 ≠ κ p.1).trans_le ?_
  simp only [SharedLabelAssignment.uniformEventProb, Fintype.card_prod, cast_mul]
  convert (div_le_iff₀ (by positivity)).2 (show ((univ.filter fun x : Γ₁ × Γ ↦ ¬ (g x).1 = κ x.1).card : ℝ) ≤ τ * (card Γ₁ * card Γ) by
    linarith [mul_le_mul_of_nonneg_right hτ (by positivity : (0 : ℝ) ≤ card Γ₁ * card Γ)])

end ShuktaAnalysis
end
end
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta

section
open MetricCone Shukta.PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

theorem proj_kernel_ext_step {c c' : FiniteGradedFamilyFiltration M} (h : c.step = c'.step) : c = c' := by
  cases c
  simp_all

/-- Lower-bounds the projective node pairing by half the squared-norm increment minus the squared norm of the added node. -/
theorem half_norm_sq_increment_sub_le_pairing (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (radialNorm (D'.divisorFiltration.evaluationFiber p) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber p) ^ 2) / 2 - radialNorm (D'.z (Fin.last k)) ^ 2 ≤
      D.divisorFiltration.finiteJetPairing (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let first_value_bound_pos : DivisorFiltrationData M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        split_ifs
        exacts [IsBoundedIntegralFiltration.inducedConstruction.mono (Nat.zero_le _), D'.int v] }
  have hD0 :=
    proj_kernel_ext_step <| funext fun a => by
      simpa using generated_step_shift_of_embedding D first_value_bound_pos Fin.castSuccEmb 0
        (fun v => ⟨1, by aesop⟩) (fun v => by aesop) (fun w hw => by
          obtain rfl := Classical.byContradiction fun h => hw ⟨w.castPred h, by simp⟩
          aesop) a
  let nd : Fin (k + 1) → OnePoint K := fun v => if D'.g v 0 0 = 0 then OnePoint.infty else OnePoint.some (-(D'.g v 0 1) / D'.g v 0 0)
  have hExtKernelZero : ∀ v, D'.windowLogLinearForm v (toRealCoordinates (nd v)) = 0 := fun v => by
    simp only [DivisorFiltrationData.windowLogLinearForm, nd]
    split_ifs with h <;> simp [toRealCoordinates, h] <;> field_simp <;> ring
  have hinj := FiltrationDegreeObjectives.node_injective_of_factor_zero D' hExtKernelZero
  let N := Finset.univ.image nd
  let z' := Function.extend nd D'.z 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by aesop
  have hConvDiffIneq := ((first_value_bound_pos.is_filtration_degree_support (IsAdmissibleReindexing.trivialObject K) N z0 nd (fun s => by aesop) hExtKernelZero (fun v => by simp [first_value_bound_pos, z0, hz', hinj.eq_iff])).objective_support_variation_bound
    (D'.is_filtration_degree_support _ N z' nd (fun s => by aesop) hExtKernelZero hz')).2
  have hElementBoundOrMem : nd (Fin.last k) ∈ N := by grind
  unfold CompletedFamilyFiltration.divisorDegree at hConvDiffIneq
  rw [hD0, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem _ hElementBoundOrMem, Finset.sum_eq_single_of_mem _ hElementBoundOrMem,
    show z0 (nd (Fin.last k)) = 0 from if_pos rfl, ← hz', CompletedFamilyFiltration.completed_filtration_pairing_zero, sub_zero, FiniteGradedFamilyFiltration.pairing_to_completed_filtration,
    ← cone_pairing_self, ← cone_pairing_self, FiniteGradedFamilyFiltration.inner_to_completed_filtration, FiniteGradedFamilyFiltration.inner_to_completed_filtration,
    FiniteGradedFamilyFiltration.generic_self_pairing_eq_fiber_norm_sq _ hp, FiniteGradedFamilyFiltration.generic_self_pairing_eq_fiber_norm_sq _ hp, dist_comm (0 : M.F)] at hConvDiffIneq
  · rw [← FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff (D'.det _) D.divisorFiltration (D'.int _)]
    simp [FiniteGradedFamilyFiltration.asymptoticJetPairing, radialNorm, SaturatedGradedFamily.slope_pairing_eq_of_row_smul (by simp [projective_chart_det_eq_one]) _ (D'.det _)
        (FiltrationDegreeObjectives.exists_smul_first_row_of_point_root D' (hExtKernelZero (Fin.last k))).choose_spec] at hConvDiffIneq ⊢
    linarith
  all_goals intro s _ hs
            simp [z0, hs]

/-- Upper-bounds the projective convolution energy by half the deficit between the node norm bound and the squared norm. -/
theorem node_conv_energy_le_half_norm_sq_diff (D : DivisorFiltrationData M k) {ζ : ℝ} (hζ : ∀ v, radialNorm (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.divisorFiltration.degreeDefect ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber p) ^ 2) / 2 := by
  have h := D.generated_integral_self_eq_pairing
  rw [DivisorFiltrationData.divisorDegree, D.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hp] at h
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ (ζ * radialNorm (D.divisorFiltration.evaluationFiber p)) fun v _ =>
    have hp' : firstRowKernelVector (D.g v) ≠ 0 := fun h => D.det v (by simp [firstRowKernelVector] at h
                                                                        simp [Matrix.det_fin_two, h])
    have h2 : radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (D.g v))) ≤ radialNorm (D.divisorFiltration.evaluationFiber p) := by
      nlinarith [radial_norm_nonneg (D.divisorFiltration.evaluationFiber p), D.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hp', D.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hp]
    (slope_pairing_cutoff_bounds (D.det v) D.divisorFiltration (D.z v) (D.R v) (D.int v)).2.trans ((le_abs_self _).trans
      ((abs_cone_pairing_le_mul_norm _ _).trans (mul_le_mul (hζ v) h2 (radial_norm_nonneg _) ((radial_norm_nonneg _).trans (hζ v)))))
  simp at hsum
  nlinarith [sq_nonneg ((k : ℝ) * ζ - radialNorm (D.divisorFiltration.evaluationFiber p))]

/-- Rectangular Vandermonde matrix evaluated along the arithmetic progression v + P * i. -/
def arithProgVandermonde (P : ℕ) (v : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := fun i j => (v + P * (i : ℕ)) ^ (j : ℕ)

section
open Polynomial

def scaledLagrangeNumPoly (P q i : ℕ) : Polynomial ℤ := ∏ j ∈ (Finset.range q).erase i, (X - C ((P : ℤ) * j))

def scaledNodalPoly (P q : ℕ) : Polynomial ℤ := ∏ j ∈ Finset.range q, (X - C ((P : ℤ) * j))

def signedBinomWeight (q i : ℕ) : ℤ := (-1) ^ (q - 1 - i) * ((q - 1).choose i : ℤ)

theorem prod_range_sub_eq_factorial (i : ℕ) : ∏ j ∈ Finset.range i, ((i : ℤ) - j) = i.factorial := by
  induction i <;> simp [Finset.prod_range_succ', Nat.factorial_succ, *, mul_comm]

theorem prod_erase_range_sub_eq_factorial (i n : ℕ) :
    (∏ j ∈ (Finset.range (i + n + 1)).erase i, ((i : ℤ) - j)) * (-1) ^ n = i.factorial * n.factorial := by
  induction n with
  | zero => simp [Finset.range_add_one, prod_range_sub_eq_factorial]
  | succ n ih =>
    rw [← add_assoc, Finset.range_add_one, Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), Nat.factorial_succ]
    grind

theorem lagrange_num_eval_mul_binom_eq (P : ℕ) {q i : ℕ} (hi : i < q) :
    (scaledLagrangeNumPoly P q i).eval ((P : ℤ) * i) * signedBinomWeight q i = (P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hi
  simp [scaledLagrangeNumPoly, signedBinomWeight, eval_prod, eval_sub, eval_X, ← mul_sub, Finset.prod_mul_distrib,
  Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range,
  add_tsub_cancel_right, add_tsub_cancel_left, ← (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i n)), Nat.cast_mul]
  linear_combination (P : ℤ) ^ (i + n) * ((i + n).choose i : ℤ) * prod_erase_range_sub_eq_factorial i n

theorem scaled_monomial_lagrange_expansion (P : ℕ) (hP : P ≠ 0) {q m : ℕ} (hm : m < q) :
    C ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) * X ^ m =
      ∑ i : Fin q, C (signedBinomWeight q i) * scaledLagrangeNumPoly P q i * C (((P : ℤ) * i) ^ m) := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin q => (P : ℤ) * i) (fun a b h => Fin.ext (by simp_all))
    (fun k => ?_) ?_
  · rw [eval_finset_sum, Fintype.sum_eq_single k]
    · simp only [eval_mul, eval_C, eval_pow, eval_X]
      linear_combination ((P : ℤ) * k) ^ m * (lagrange_num_eval_mul_binom_eq P k.2).symm
    intro i hik
    rw [eval_mul, eval_mul, scaledLagrangeNumPoly, eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h => hik (Fin.ext h).symm, Finset.mem_range.2 k.2⟩) (by simp)]
    simp
  rw [Fintype.card_fin]
  exact max_lt ((natDegree_C_mul_X_pow_le _ _).trans_lt hm) ((natDegree_sum_le_of_forall_le (n := q - 1) _ _ fun i _ =>
    (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans ((natDegree_finsetProd_X_sub_C_eq_card _ _).trans_le
      (by simp)))).trans_lt (by omega))

theorem trunc_mul_unipotent_sym_eq_coeff (v : ℤ) {q e : ℕ} (i : Fin q) (j : Fin e) :
    (trunc ℤ q e * homogeneousSubstitutionMatrix !![(1 : ℤ), v; 0, 1] e) i j = ((X + C v) ^ (j : ℕ)).coeff i := by
  simp only [Matrix.mul_apply, trunc]
  by_cases h : (i : ℕ) < e
  · rw [Fintype.sum_eq_single ⟨i, h⟩]
    · simp [homogeneousSubstitutionMatrix, rowLinearPolynomial]
    aesop
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt]
    · rw [natDegree_pow, natDegree_X_add_C]
      omega
    grind

/-- Factors the arithmetic-progression Vandermonde matrix over Z with controlled P-adic determinant valuation and explicit reduction mod P. -/
theorem exists_arith_prog_vandermonde_factor (P : ℕ) (hP : P.Prime) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    ∃ (reducedVandermonde : Matrix (Fin q) (Fin e) ℤ) (V L : Matrix (Fin q) (Fin q) ℤ),
      arithProgVandermonde P v q e = V * reducedVandermonde ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : ℤ) ∣ reducedVandermonde i j - (trunc ℤ q e * homogeneousSubstitutionMatrix !![(1 : ℤ), v; 0, 1] e) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  have := Fact.mk hP
  have hMinRatioMono : (scaledNodalPoly P q).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hNodalNatDegree : (scaledNodalPoly P q).natDegree = q := by
    rw [scaledNodalPoly, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  have hr (j : ℕ) : ((X + C v) ^ j %ₘ scaledNodalPoly P q).natDegree < q :=
    (natDegree_modByMonic_lt _ hMinRatioMono fun h => by aesop).trans_eq hNodalNatDegree
  refine ⟨Matrix.of fun i j => ((X + C v) ^ (j : ℕ) %ₘ scaledNodalPoly P q).coeff i,
    Matrix.of fun i k => ((P : ℤ) * i) ^ (k : ℕ), Matrix.of fun k i => signedBinomWeight q i * (scaledLagrangeNumPoly P q i).coeff k,
    ?_, ?_, fun i j => ?_, ?_⟩
  · ext i j
    have h : eval ((P : ℤ) * i) ((X + C v) ^ (j : ℕ) %ₘ scaledNodalPoly P q) = eval ((P : ℤ) * i) ((X + C v) ^ (j : ℕ)) :=
      eval₂_modByMonic_eq_self_of_root (by
        rw [scaledNodalPoly, eval₂_finset_prod]
        exact Finset.prod_eq_zero (Finset.mem_range.2 i.2) (by simp))
    rw [eval_eq_sum_range' (hr j), Finset.sum_range] at h
    simpa [Matrix.mul_apply, arithProgVandermonde, mul_comm, add_comm] using h.symm
  · ext k m
    have h := congrArg (coeff · k) (scaled_monomial_lagrange_expansion P hP.ne_zero m.2)
    simp only [finset_sum_coeff, coeff_C_mul, coeff_mul_C] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h.symm
  · rw [trunc_mul_unipotent_sym_eq_coeff, Matrix.of_apply, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hd := congrArg (coeff · i) (modByMonic_add_div (((X + C v) ^ (j : ℕ)).map (Int.castRingHom (ZMod P))) (X ^ q))
    simp only [coeff_add, coeff_X_pow_mul', if_neg (not_le.2 i.2), add_zero] at hd
    rw [← show (scaledNodalPoly P q).map (Int.castRingHom (ZMod P)) = X ^ q by simp [scaledNodalPoly, Polynomial.map_prod],
      ← map_modByMonic _ hMinRatioMono] at hd
    simpa only [coeff_map, eq_intCast] using hd.symm
  · rw [padicValNat.mul (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _), padicValNat.prime_pow]
    have := sub_one_mul_padicValNat_factorial (p := P) (q - 1)
    have := Nat.le_mul_of_pos_left (padicValNat P (q - 1).factorial) (Nat.sub_pos_of_lt hP.one_lt)
    omega

end
/-- Shows that nonzero nonnegative scaling commutes with the centered filtration projection. -/
theorem centered_proj_smul_of_ne_zero {L : Type*} [NormalizedCompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : ValuedFiltration L) : (t • x).centerBySlopeMoment = t • x.centerBySlopeMoment := by
  apply ValuedFiltration.ext
  funext a
  simp [ValuedFiltration.centerBySlopeMoment, ValuedFiltration.smul_filtration_step ht, ValuedFiltration.slope_moment_smul]
  field_simp

end

section
open MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

/-- Proves approximate concavity of the place-embedding pairing along a geodesic segment between mean-zero filtrations. -/
theorem place_pairing_geodesic_almost_concave {y x x' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) (hx' : x'.slopeMoment = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.centeredFiltrationLift x) + t * v.b y (v.centeredFiltrationLift x') - radialNorm y * √((integratedDegreeDefect v x' x + integratedDegreeDefect v x x') / 2) ≤
      v.b y (v.centeredFiltrationLift (geodesicInterpolate x x' t)) := by
  have hvol := fun z => (v.centered_lift_metric_and_slope z z).2.1
  have hgx := pow_le_pow_left₀ dist_nonneg ((v.centered_lift_metric_and_slope (geodesicInterpolate x x' t) x).1.trans (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one _ x)) 2
  have hgx' := pow_le_pow_left₀ dist_nonneg ((v.centered_lift_metric_and_slope (geodesicInterpolate x x' t) x').1.trans (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one _ x')) 2
  have h1 := dist_sq_geodesic_interpolate_le x x' x ht
  have h2 := dist_sq_geodesic_interpolate_le x x' x' ht
  rw [dist_comm (geodesicInterpolate x x' t)] at hgx hgx'
  simp [dist_self, dist_comm x' x] at h1 h2
  have hd : dist (v.centeredFiltrationLift (geodesicInterpolate x x' t)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') t) ≤
      √((integratedDegreeDefect v x' x + integratedDegreeDefect v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by
      nlinarith [dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') (v.centeredFiltrationLift (geodesicInterpolate x x' t)) ht,
        mul_le_mul_of_nonneg_left (hgx.trans h1) (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left (hgx'.trans h2) ht.1,
        mul_le_mul_of_nonneg_left (interSupportStabilizer v hx hx') (mul_nonneg ht.1 (sub_nonneg.2 ht.2)),
        mul_nonneg (add_nonneg (reduction_rank_gain_nonneg v hx' hx) (reduction_rank_gain_nonneg v hx hx')) (sq_nonneg (t - 1 / 2))]))
  linarith [(abs_le.1 (abs_lift_pairing_error_le v hy (hvol (geodesicInterpolate x x' t))
    (v.is_convex_nonempty_degree_fiber.convex _ ⟨v.centered_lift_mem_target x, hvol x⟩ _ ⟨v.centered_lift_mem_target x', hvol x'⟩ t ht).2)).1, v.filtration_busemann_slope_geodesic_concave y (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') t ht,
    mul_le_mul_of_nonneg_left hd (radial_norm_nonneg y)]

/-- Shows sub-homogeneity of the place-embedding pairing under scaling by a parameter in the unit interval. -/
theorem place_pairing_smul_ge_of_le_one {y x : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.centeredFiltrationLift x) ≤ v.b y (v.centeredFiltrationLift (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp_all
  have key := place_pairing_geodesic_almost_concave v hy ValuedFiltration.slope_moment_zero hx ht'
  rw [geodesic_interpolate_eq_box _ _ ht'] at key
  simpa [integratedDegreeDefect, (fun m => by simpa using v.busemann_scale_translate 0 0 x m), v.centered_filtration_lift_zero, v.filtration_busemann_slope_at_origin, conePairing, radialNorm,
    dist_comm (0 : ValuedFiltration 𝔏) x] using key

end

section
open MetricCone Shukta.DigitFiltrations

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {K : Set X}

/-- Each finite coordinate block can be renamed into a fresh block, with all fresh blocks pairwise disjoint and avoiding the forbidden coordinates. -/
theorem exists_disjoint_fresh_renamings {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset RichIndex) (V : Finset RichIndex) :
    ∃ (g : σ → DigitRenamingGroup) (J : σ → Finset RichIndex), (∀ i ∈ s, IsDigitBlockSwap (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨g, J, h1, h2⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := exists_fresh_digit_block_swap (E a) (V ∪ s.biUnion J)
    simp [Finset.disjoint_biUnion_right] at hJ'
    have key := fun i hi => (hJ'.2.2 i hi).symm
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩ <;> intros <;>
      simp only [Function.update_apply] <;> split_ifs <;> simp_all
theorem box_fold_mem_of_is_cone {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {K : Set X} (hK : IsBoxCone K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l <;> simp_all [hK.zero, hK.box]
theorem indep_coord_partitions_of_disjoint {K M : Finset RichIndex} (h : Disjoint K M) : Indep (restrictDigitCoordinates K) (restrictDigitCoordinates M) :=
  indep_of_disjoint_coordinate_support (DigitProjectionLemmas.depends_on_restrict_digit_coordinates K) (DigitProjectionLemmas.depends_on_restrict_digit_coordinates M) h

/-- On a flat subcone, the finite box sum over a product equals the iterated box sum. -/
theorem flat_box_sum_prod_eq_nested (h : IsFlatSubcone K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    finsetBoxFold Finset.univ u = finsetBoxFold Finset.univ fun i => finsetBoxFold Finset.univ fun α => u (α, i) :=
  by refine h.ext ?_ ?_ fun z hz => ?_ <;> simp [h.pairing_finset_box_fold, h.finset_box_fold_mem_cone, Fintype.sum_prod_type_right, *]

theorem digit_iterated_box_sum_eq_metric {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (u : ℕ → X) :
    ∀ N, DigitFiltrations.iteratedBoxSum u N = MetricCone.iteratedBoxSum u N
  | 0 => rfl
  | N + 1 => by rw [DigitFiltrations.iteratedBoxSum, MetricCone.iteratedBoxSum, digit_iterated_box_sum_eq_metric u N]

namespace IntegerPrimePowerResidueTower

/-- The local pairing variation between two points of zero degree defect is bounded by radial norm times distance. -/
theorem abs_sub_b_le_norm_mul_dist {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) (y : ValuedFiltration 𝔏) {n n' : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) (hn' : v.integerMatrixDegreeDefect n' = 0) : |v.b y n - v.b y n'| ≤ radialNorm y.centerBySlopeMoment * dist n n' := by
  have h0 m : v.b 0 m = 0 := by simpa using v.busemann_scale_translate 0 0 y m
  simpa [h0, ValuedFiltration.centered_filtration_zero, MetricCone.radialNorm] using (v.centered_lift_metric_and_slope y 0).2.2.2.2 n n' hn hn'

/-- The local pairing variation in its filtration argument is bounded by the filtration distance times the distance from the origin. -/
theorem abs_sub_b_le_dist_mul_dist_origin {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) (y y' : ValuedFiltration 𝔏) {n : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) : |v.b y n - v.b y' n| ≤ dist y.centerBySlopeMoment y'.centerBySlopeMoment * dist n ShiftedLatticeFiltration.o := by
  simpa [v.filtration_busemann_slope_at_origin] using (v.centered_lift_metric_and_slope y y').2.2.2.2 n ShiftedLatticeFiltration.o hn v.defect_base_pow_eq_zero

theorem entropy_le_log_two_add_log_card {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  inhabit Γ
  nlinarith [entropy_le_of_prob_ne_constant integerNodeProjectiveConv default, DigitProbabilityLemmas.finite_entropy_formula fun ω => Z ω ≠ default,
    Real.binEntropy_le_log_two (p := uniformEventProb fun ω => Z ω ≠ default), Real.log_natCast_nonneg (Fintype.card Γ)]

end IntegerPrimePowerResidueTower

theorem box_sum_const_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} (s : Finset σ) :
    finsetBoxFold s (fun _ => (0 : X)) = 0 :=
  finset_box_fold_eq_zero fun _ _ => rfl

end

namespace ResidueTowerConstruction

theorem lower_le_Y_and_seven_le_Y (sc : DigitApproximationScales) : sc.lo ≤ sc.Y ∧ 7 ≤ sc.Y := by
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (sc.ω.prime_weights_sum_one.trans_ne one_ne_zero)
  obtain ⟨h1, h2⟩ := sc.has_bounded_filtration_support P hP
  exact ⟨h1.trans h2, le_trans (by exact_mod_cast sc.ω.seven_le_supported_prime P hP) h2⟩

theorem cast_levels_le_scaleT (sc : DigitApproximationScales) : (sc.n : ℝ) ≤ sc.T := by
  have hY := lower_le_Y_and_seven_le_Y sc
  nlinarith [sc.depth_mul_log_endpoint_le, (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ sc.Y)]

theorem const_mul_pow_le_of_gap_bound {β T : ℝ} (hβ : 1 ≤ β) (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    β * T ^ m ≤ (β * T) ^ m := by
  rw [mul_pow]
  bound

theorem short_interval_prime_support_mono {ω : PrimeWeightDistribution} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.HasShortIntervalPrimeSupport Y ζ) (hζ : ζ ≤ ζ') : ω.HasShortIntervalPrimeSupport Y ζ' :=
  fun P hP => (h P hP).imp_right (·.trans (by gcongr))

end ResidueTowerConstruction

theorem DigitApproximationScales.parameter_nonneg (sc : DigitApproximationScales) : 0 ≤ sc.Y := by
  linarith [ResidueTowerConstruction.lower_le_Y_and_seven_le_Y sc]

theorem mul_log_inv_le_two_sqrt {x : ℝ} (h0 : 0 ≤ x) : x * Real.log x⁻¹ ≤ 2 * √x := by
  have h1 := Real.log_le_self (inv_nonneg.2 (Real.sqrt_nonneg x))
  simp [Real.log_sqrt h0] at h1 ⊢
  nlinarith [(div_eq_mul_inv x √x).symm.trans Real.div_sqrt]

theorem one_sub_mul_log_inv_le_self {x : ℝ} (h1 : x < 1) : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
  have hp : 0 < 1 - x := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hp)) hp.le, mul_inv_cancel₀ hp.ne']
/-- Three amplified grid cost terms are bounded by one power of the scale when each input factor satisfies its scale bound. -/
theorem amplified_grid_cost_le_scale_pow {c c' gridPrecisionExponent : ℕ} {u T E queryKeyBits ℓ : ℝ} (hu0 : 0 ≤ u) (hTimeScaleRelation : u ≤ T) (hT : 4 ≤ T)
    (hLeadingTermCondition : 0 ≤ E) (hExpFactorLeScale : E ≤ T) (hLogModulusFactorNonneg : 0 ≤ queryKeyBits) (hLogCommonModulusLeScale : queryKeyBits ≤ T) (hBasePos : 0 ≤ ℓ) (hLogBudgetPowLeScale : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ gridPrecisionExponent * E * u ^ c)) * queryKeyBits + u ^ c' * (u ^ 2 * (T ^ gridPrecisionExponent * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ gridPrecisionExponent * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + gridPrecisionExponent + c + 5) := by
  calc _ = (2 * queryKeyBits + 2 * ℓ ^ c) * (u ^ (c' + c + 2) * T ^ gridPrecisionExponent * E) := by ring
    _ ≤ T * T * (T ^ (c' + c + 2) * T ^ gridPrecisionExponent * T) := by gcongr
                                                                         nlinarith
    _ = _ := by ring

theorem depth_cost_le_beta_mul_scale {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (hLeadingTermCondition : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  rw [pow_succ] at hT
  calc _ ≤ c * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (u ^ (a + c + 1) * (2 * c)) := by ring
    _ ≤ _ := by gcongr
                nlinarith [pow_pos hu0 (a + c + 1)]

/-- Constructs scale data from a supported prime weight distribution and bounds on its mass, dimension, and scale parameters. -/
theorem exists_prime_weight_scale_data (ω : PrimeWeightDistribution) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.HasPrimeSupportInClosedInterval lo Y) (hn : 1 ≤ n)
    (hDigitCountMulLogYLe : n * Real.log Y ≤ T) (hT : 100 ≤ T) (hTopPowFourLeG : T ≤ G) (he : 0 < e) (hTimeErrorComparison : e ≤ 1 / T) (hτ : 0 < τ)
    (hMismatchToleranceLeError : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : DigitApproximationScales, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, hDigitCountMulLogYLe, hT, hTopPowFourLeG, he, hTimeErrorComparison, hτ, hMismatchToleranceLeError, hΛ⟩, by simp⟩

open MeasureTheory

theorem IsScaledIntegral.measurableSet_scaleBin (g : IsScaledIntegral) (i : ℕ) : MeasurableSet (g.encodedInput i) := measurableSet_Ioc

theorem IsScaledIntegral.scaled_grid_endpoint_succ (g : IsScaledIntegral) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]
  ring_nf



theorem StepBoxUnion.fourier_integrand_eq_place_product {g : IsScaledIntegral} (S : StepBoxUnion g) (s μ : ℝ) :
    S.stepWeightIntegrand μ * min (S.centeredRankIntegrand μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.encodedInput i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.2 hi₀) fun i _ hi => by
      simp [Set.indicator_of_notMem fun h => hi (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hμ)]]
    simp [S.eq_on_cell hi₀ hμ, Set.indicator_of_mem hμ]
  · push_neg at h
    rw [(S.eq_zero_off h).1, zero_mul, zero_div]
    exact (Finset.sum_eq_zero fun i hi => by simp_all).symm

theorem IsScaledIntegral.exp_mesh_le_and_sub_one_le (g : IsScaledIntegral) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have := g.log_step_le_one_fiftieth
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.log_step_pos]
                                                                          linarith))
  rw [abs_of_pos g.log_step_pos] at h
  grind

theorem StepBoxUnion.integrableOn_div_scaleBin {g : IsScaledIntegral} (S : StepBoxUnion g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.encodedInput i) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
  exact ContinuousOn.div (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    continuousOn_id fun x hx => ((mul_pos g.base_scale_pos (Real.exp_pos _)).trans_le hx.1).ne'

/-- The truncated pairing integral is bounded by the grid pairing sum plus the accumulated mesh error. -/
theorem StepBoxUnion.truncated_integral_le_pairing_sum {g : IsScaledIntegral} (S : StepBoxUnion g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s)
    (hhi : 0 ≤ hi) {c d : ℝ} (hc : 4 * hi / P ≤ c) {φ : ℝ → ℝ}
    (hφ : ∀ μ ∈ Set.Ioc c d, S.stepWeightIntegrand μ * min (S.centeredRankIntegrand μ * μ) s / μ = φ μ) :
    (∫ μ in Set.Ioc c d, φ μ) - 2 * g.η * s * (g.K * g.η) ≤ S.valuationFiltrationPairingSum hi s P := by
  rw [← setIntegral_congr_fun measurableSet_Ioc hφ]
  have hη := g.log_step_pos
  have he1 := Real.one_le_exp hη.le
  simp only [S.fourier_integrand_eq_place_product]
  rw [integral_finsetSum _ fun i _ => ((S.integrableOn_div_scaleBin s i).integrable_indicator measurableSet_Ioc).integrableOn,
    sub_le_iff_le_add, StepBoxUnion.valuationFiltrationPairingSum, Finset.sum_filter,
    show 2 * g.η * s * (g.K * g.η) = ∑ i ∈ Finset.range g.K, 2 * g.η ^ 2 * s by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring, ← Finset.sum_add_distrib]
  gcongr with i
  rw [integral_indicator (g.measurableSet_scaleBin i), Measure.restrict_restrict (g.measurableSet_scaleBin i)]
  split_ifs with h
  · have hint := S.integrableOn_div_scaleBin s i
    refine (setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_)
      Set.inter_subset_left.eventuallyLE).trans ?_
    · have hμ0 := (mul_pos g.base_scale_pos (Real.exp_pos _)).trans hμ.1
      positivity
    have hc := g.scaled_grid_endpoint_succ i
    set lo := g.β * Real.exp (i * g.η)
    have hlo : 0 < lo := mul_pos g.base_scale_pos (Real.exp_pos _)
    have hle := le_mul_of_one_le_right hlo.le he1
    rw [show g.encodedInput i = Set.Ioc lo (lo * Real.exp g.η) by rw [← hc]
                                                                  rfl] at hint ⊢
    have hm := mul_le_mul ((mul_le_of_le_one_left (le_min (mul_nonneg (Nat.cast_nonneg (S.f i)) hlo.le) hs)
      (show (S.φ i : ℝ) ≤ 1 by exact_mod_cast S.step_weight_le_one i)).trans (min_le_right _ s)) g.exp_mesh_le_and_sub_one_le.1 (by linarith) hs
    calc _ ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * (Real.exp g.η * min ((S.f i : ℝ) * lo) s) * μ⁻¹ := by
          refine setIntegral_mono_on hint ((ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun μ hμ => ?_
          · exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
          have := inv_nonneg.2 (hlo.trans hμ.1).le
          rw [div_eq_mul_inv]
          gcongr
          exact (min_le_min (by linarith [mul_le_mul_of_nonneg_left hμ.2 (Nat.cast_nonneg (α := ℝ) (S.f i))])
            (le_mul_of_one_le_left hs he1)).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
      _ = (S.φ i : ℝ) * (Real.exp g.η * min ((S.f i : ℝ) * lo) s) * g.η := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
            integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
      _ ≤ _ := by nlinarith
  · have : g.encodedInput i ∩ Set.Ioc c d = ∅ := Set.eq_empty_iff_forall_notMem.2 fun μ ⟨⟨_, hμ⟩, hμ'⟩ => by
      rw [g.scaled_grid_endpoint_succ i] at hμ
      have h3 : 0 ≤ 3 * hi / P := by positivity
      have : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [mul_lt_mul_of_pos_right (not_le.1 h) (Real.exp_pos g.η), mul_le_mul_of_nonneg_left g.exp_mesh_le_and_sub_one_le.2 h3, hc.trans_lt hμ'.1]
    simp_all

private theorem grid_base_lt_of_mem_cell {g : IsScaledIntegral} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.encodedInput i) : g.β < μ :=
  (le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.log_step_pos.le))).trans_lt hμ.1

private theorem exists_mem_exponential_grid_cell (g : IsScaledIntegral) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.encodedInput i := by
  let e (j : ℕ) := g.β * Real.exp ((a + j : ℕ) * g.η)
  have := g.base_scale_pos
  have := g.log_step_pos
  have hab : a ≤ b := by
    by_contra! h
    exact (h1.trans_le h2).not_ge (by gcongr)
  have hh := Ioc_subset_biUnion_Ioc (b - a) e (by
    aesop)
  simp only [Set.mem_iUnion, Finset.mem_range] at hh
  obtain ⟨j, hj, hc⟩ := hh
  refine ⟨a + j, by omega, by omega, ?_⟩
  simpa [e, IsScaledIntegral.encodedInput, add_assoc] using hc

private theorem exp_smul_mem_shifted_grid_cell {g : IsScaledIntegral} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) :
    Real.exp (L * g.η) * μ ∈ g.encodedInput (i + L) := by
  obtain ⟨h₁, h₂⟩ := hμ
  rw [g.scaled_grid_endpoint_succ i] at h₂
  have h := Real.exp_pos (L * g.η)
  simp only [IsScaledIntegral.encodedInput]
  rw [g.scaled_grid_endpoint_succ (i + L), Nat.cast_add, add_mul, Real.exp_add]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem StepBoxUnion.measurable_centered_rank_integrand {g : IsScaledIntegral} (S : StepBoxUnion g) : Measurable S.centeredRankIntegrand :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem StepBoxUnion.box_mask_mul_truncated_rank_eq {g : IsScaledIntegral} (S : StepBoxUnion g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.stepWeightIntegrand μ * min (S.centeredRankIntegrand μ * μ) s = min (S.centeredRankIntegrand μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i, hi, hμ⟩ := h
    simp [S.eq_on_cell hi hμ, hφ]
  · push Not at h
    simp [S.eq_zero_off h, min_eq_left hs]

private theorem EquivariantLimitData.limit_threshold_eq_on_grid_cell {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.encodedInput j) :
    t.limitRankIntegrand μ = t.rankProfile j := by
  rw [EquivariantLimitData.limitRankIntegrand, if_neg (grid_base_lt_of_mem_cell hμ).not_ge]
  by_cases hj : j < g.K
  · exact grid_indicator_sum_eq_of_mem g _ hj hμ
  · rw [grid_indicator_sum_eq_zero g _ (fun i hi h => hj (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hμ ▸ hi)),
      t.zero j (by omega), Nat.cast_zero]

/-- Combines normalized depth estimates with valuation pairing bounds over a family of equivariant limits and a finite prime set. -/
theorem kernel_diff_le_sum_valuation_pairings {σ : Type} [Fintype σ] {g : IsScaledIntegral} {L : ℕ} (rankProfile : σ → EquivariantLimitData g L) (iA tileEnd : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < tileEnd α → (rankProfile α).rankProfile i = 1) (h0 : ∀ α i, tileEnd α ≤ i → (rankProfile α).rankProfile i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a idxType B top ϑ : ℝ}
    (hD : ∀ α, DepthProfileBounds (r α) (rankProfile α).n (F α) (rankProfile α).limitRankIntegrand m c M j₀ vr a top)
    (hCoordinateRealization : vr = Real.exp (L * g.η)) (hBeyondThreshold : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (tileEnd α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (hKappaSubLe : 0 ≤ idxType) (hIndexTimesStartDivWidthLe : idxType * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (rankProfile α).limitRankIntegrand (r α * μ) ≤
      (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((rankProfile α).n : ℝ) ≤ 4 * (∑ α, r α) * idxType + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (hStepNonneg : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (rankProfile α).limitRankIntegrand j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (rankProfile α).limitRankIntegrand j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * idxType * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (integratedQuarticKernel (m ^ 2 / (P : ℕ)) / m ^ 2 -
          integratedQuarticKernel (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (rankProfile α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.intervalBlockBox (iA α) (tileEnd α)).valuationFiltrationPairingSum (r α * a) (s α P) (P : ℕ) +
      ((rankProfile α).rankDropPrefixBox (iA α)).valuationFiltrationPairingSum (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  gcongr with P hPs
  rw [mul_left_comm, ← mul_sub]
  gcongr
  rw [sub_le_iff_le_add]
  refine (sub_le_iff_le_add.1 (kernel_integral_le_sum_depth hD hw hm ha hKappaSubLe hIndexTimesStartDivWidthLe hB hF ht hn
    (Nat.cast_pos.2 P.2.pos))).trans ?_
  rw [← add_assoc, add_le_add_iff_right, ← Finset.sum_add_distrib]
  gcongr with α
  obtain ⟨hL, hAuxiliaryWitnessSpec, htA⟩ := hL α
  have hSamplingBoxNormLtPrime := hP P hPs α
  have hP : 2 ≤ (P : ℕ) := P.2.two_le
  specialize hs α P hPs
  specialize hD α
  specialize hH α
  specialize h1 α
  specialize h0 α
  set s := s α P
  set rankProfile := rankProfile α
  set iA := iA α
  set tileEnd := tileEnd α
  set r := r α
  set F := F α
  set P := (P : ℕ)
  let B := rankProfile.rankDropPrefixBox iA
  let T := g.intervalBlockBox iA tileEnd
  let b := B.centeredRankIntegrand
  let t := T.centeredRankIntegrand
  let f μ := b μ + t μ
  let E (i : ℕ) := g.β * Real.exp (i * g.η)
  let x := E iA
  let H := r * a
  let D := depth F rankProfile.limitRankIntegrand j₀ vr
  change H = E tileEnd at hH
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  have em : Monotone E := fun i j hij => by dsimp [E]
                                            gcongr
  have e0 : E 0 = g.β := by simp [E]
  have hx : 0 < x := by positivity
  have xH : x ≤ H := hH ▸ em hAuxiliaryWitnessSpec
  have hH0 := hx.trans_le xH
  have hs0 : 0 ≤ s := hs.elim (fun h => h ▸ (depth_nonneg_and_le_min hD (div_pos hH0 (by positivity))).1) fun h => h.1.ge
  have cell {i μ} (hi : i < g.K) (hm : μ ∈ g.encodedInput i) :
      b μ = (if i < iA then (rankProfile.binomialLayer i : ℝ) else 0) ∧
      t μ = (if iA ≤ i ∧ i < tileEnd then 1 else 0) := by
    change B.centeredRankIntegrand μ = _ ∧ T.centeredRankIntegrand μ = _
    rw [(B.eq_on_cell hi hm).2, (T.eq_on_cell hi hm).2]
    simp only [B, T, EquivariantLimitData.rankDropPrefixBox, IsScaledIntegral.intervalBlockBox,
      Nat.cast_ite, Nat.cast_zero, Nat.cast_one, and_self]
  have off {μ} (h : ∀ i < g.K, μ ∉ g.encodedInput i) : b μ = 0 ∧ t μ = 0 :=
    ⟨(B.eq_zero_off h).2, (T.eq_zero_off h).2⟩
  have fn μ : 0 ≤ f μ :=
    by grind
  have fr (i : ℕ) : (rankProfile.rankProfile i : ℝ) ≤ rankProfile.n :=
    Nat.cast_le.mpr (rankProfile.anti (Nat.zero_le i))
  have fb μ : f μ ≤ rankProfile.n := by
    change b μ + t μ ≤ _
    by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
    · obtain ⟨i, hi, hm⟩ := h
      obtain ⟨hb, ht⟩ := cell hi hm
      rw [hb, ht]
      by_cases h : i < iA
      · have hn : (rankProfile.binomialLayer i : ℝ) ≤ rankProfile.rankProfile i :=
          Nat.cast_le.mpr (Nat.sub_le _ _)
        grind
      · by_cases h' : iA ≤ i ∧ i < tileEnd
        · simpa [h, h', h1 i h'.1 h'.2] using fr i
        grind
    simp_all
  have t0 μ (hm : μ ≤ x) : t μ = 0 := by
    by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
    · obtain ⟨i, hi, hc⟩ := h
      have hn : ¬ iA ≤ i := fun h => (hm.trans (em h)).not_gt hc.1
      grind
    simp_all
  have bt {μ} (hm : μ ∈ Set.Ioc x H) : b μ = 0 ∧ t μ = 1 := by
    obtain ⟨i, hi, hj, hc⟩ := exists_mem_exponential_grid_cell g hm.1 (hm.2.trans_eq hH)
    grind
  have limit {μ} (hm : μ ≤ E L) : rankProfile.limitRankIntegrand μ = rankProfile.n := by
    by_cases h : μ ≤ g.β
    · simp [EquivariantLimitData.limitRankIntegrand, EquivariantLimitData.n, h]
    · obtain ⟨i, -, hi, hc⟩ := exists_mem_exponential_grid_cell g (a := 0)
        (by simp_all) hm
      rw [rankProfile.limit_threshold_eq_on_grid_cell hc, rankProfile.flat i hi]
      rfl
  have db μ (hm : μ ∈ Set.Ioc 0 H) : 0 ≤ D μ ∧ D μ ≤ μ * f μ := by
    refine ⟨(depth_nonneg_and_le_min hD hm.1).1,
      (depth_le_mul_threshold_sub hD hm).trans (mul_le_mul_of_nonneg_left ?_ hm.1.le)⟩
    by_cases h : μ ≤ g.β
    · rw [limit (h.trans (e0 ▸ em (Nat.zero_le L))), limit (show vr * μ ≤ E L by
        rw [hCoordinateRealization]
        simpa only [E, mul_comm g.β] using mul_le_mul_of_nonneg_left h (Real.exp_nonneg (L * g.η))), sub_self]
      exact fn μ
    · obtain ⟨i, -, hi, hc⟩ := exists_mem_exponential_grid_cell g (a := 0)
        (by simp_all) (hm.2.trans_eq hH)
      obtain ⟨hb, ht⟩ := cell (hi.trans_le htA) hc
      change _ ≤ b μ + t μ
      rw [rankProfile.limit_threshold_eq_on_grid_cell hc, hCoordinateRealization,
        rankProfile.limit_threshold_eq_on_grid_cell (exp_smul_mem_shifted_grid_cell L hc), hb, ht]
      by_cases h : i < iA
      · have hn : ¬ iA ≤ i := by omega
        simp [h, hn, EquivariantLimitData.binomialLayer,
          Nat.cast_sub (rankProfile.anti (Nat.le_add_right i L))]
      · have hh : iA ≤ i := by omega
        simp [h, hh, hi, h1 i hh hi, h0 (i + L) (by omega)]
  have main := depth_integral_le_truncated_integrals fn fb
    (B.measurable_centered_rank_integrand.add T.measurable_centered_rank_integrand)
    (fun μ hm => by simp [f, off fun i _ hc => hm.not_gt (grid_base_lt_of_mem_cell hc)])
    (fun μ hm => by grind)
    (depth_monotoneOn_pos hD) db hβ
    (e0 ▸ (em (Nat.zero_le iA)).trans xH) hx xH (by exact_mod_cast hP)
    hSamplingBoxNormLtPrime hStepNonneg hs
  have G₁ := B.truncated_integral_le_pairing_sum (P := P) hs0 hx.le le_rfl (d := x) (φ := fun μ => min (μ * f μ) s / μ) fun μ hμ => by
    simp only [f, t0 μ hμ.2, add_zero, B.box_mask_mul_truncated_rank_eq (fun _ => rfl) hs0, mul_comm μ (b μ), b]
  have G₂ := T.truncated_integral_le_pairing_sum hs0 hH0.le hSamplingBoxNormLtPrime (d := H) (φ := fun μ => min μ s / μ) fun μ hμ => by
    rw [T.box_mask_mul_truncated_rank_eq (fun _ => rfl) hs0, show T.centeredRankIntegrand μ = 1 from (bt hμ).2, one_mul]
  linarith

end ShuktaAnalysis
end
end
end
end
