module

public import Amplification.Galois.ShearPaths
public import Amplification.Galois.IndicatorLiftBootstrap
public import DigitFiltration.Replication.IndependentCones
public import Filtration.Valued.OppositePairings
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Scalars.StableBlockRanks
public import Amplification.Lifts.CenteredComparisons
public import NumberFieldTransfer.Frobenius.RoundedModuli
public import NumberFieldTransfer.Nodes.DivisorReduction
public import Amplification.Galois.StepTruncationTransfer
public import Amplification.Windows.InterpolationScales
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import DigitFiltration.Lifts.PlaneWindowEstimates
import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Windows.AnalyticSetup
public import Amplification.Windows.QuarticTiles
public import DigitFiltration.Probability.SampleSpaces
public import Filtration.Partition.GaussianPairLaws
public import DigitFiltration.Probability.FreshBlockSampling
public import Amplification.Galois.TwistedCarryCoupling
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Probability.PartitionComplements
import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Lifts.FiniteComparisonFrames
public import DigitFiltration.Assembly.FlatDigitBoxes
public import DigitFiltration.Assembly.ProfileOrder
public import Amplification.Galois.FiniteProbeComparisons
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Galois.TiledProfileAssembly
public import Amplification.Lifts.ShiftedStepProfiles
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import DigitFiltration.Fourier.ShiftEnergy
public import Amplification.Lifts.ResidueTowerPairings
import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Profiles.CombinationCores

/-! Constructs compatible Frobenius stage realizations at selected primes and bounds pairing contributions from independent side samples. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.AdmissibleBoxSums
open Shukta Shukta.DigitFiltrations MetricCone

theorem admissible_finset_box_sum (w : ShuktaAnalyticData L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, IsNonpositiveOnFixedPoints (u i)) : IsNonpositiveOnFixedPoints (finsetBoxFold s u) := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, (∀ i ∈ l, IsNonpositiveOnFixedPoints (u i)) → IsNonpositiveOnFixedPoints ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.extended_filtered_system_is_dense
      exact Shukta.DigitFiltrations.DigitCombination.replication_bound_zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.replication_bound_smul_box w.toNumberFieldLocalShuktaData.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem partition_fixed_finset_box_sum (w : ShuktaAnalyticData L) {Δ : Type} {Z : DigitSampleSpace → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, DigitFiltrations.IsFixedOverVariable Z (u i)) : DigitFiltrations.IsFixedOverVariable Z (finsetBoxFold s u) := by
  intro g hg
  rw [smul_finset_box_fold]
  unfold finsetBoxFold
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.AdmissibleBoxSums

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SpliceCentering
open Shukta Shukta.DigitFiltrations MetricCone
theorem splice_config_mean_eq_zero {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, DigitSampleSpace → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (spliceConfig W Z t).slopeMoment = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.slopeMoment = 0) → (l.foldr (· ⊞₂ ·) 0).slopeMoment = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using ValuedFiltration.slope_moment_zero
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, ValuedFiltration.slope_moment_box_add, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold spliceConfig finsetBoxFold
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [ValuedFiltration.slope_moment_smul, ShuktaAnalysis.partitionFiltration2_mean_eq_zero W (hL j), mul_zero]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SpliceCentering

-- <<REGION A13a>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPrimeConstruction
open Shukta Shukta.DigitFiltrations MetricCone

private theorem not_mem_later_grid_of_mem_earlier {g : IsScaledIntegral} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.encodedInput i)
    (hj : μ ∈ g.encodedInput j) : False := by
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.log_step_pos.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.base_scale_pos.le
  linarith [hi.2, hj.1]

private theorem grid_profile_preserved_by_extension {g : IsScaledIntegral} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.IsLogGridStepProfile a) :
    (extendScaleGrid g T).IsLogGridStepProfile a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.encodedInput i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj hMuBelowCutoffOrMem => ?_
    exact not_mem_later_grid_of_mem_earlier (lt_of_lt_of_le hj hi) hMuBelowCutoffOrMem hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

/-- Each Frobenius stage profile is bounded decreasing, fits the extended grid, and has values at most one. -/
theorem frobenius_stage_profile_conditions (g : IsScaledIntegral) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (LiftedFiltration L))
    (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (hOriginalBoxDepthBound : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : FrobeniusStageIndex κ Ps n × (L ≃ₐ[ℚ] L)) :
    IsBoundedDecreasingDigitProfile n (frobeniusStageProfile g σ n iA tileEnd S i) ∧ (extendScaleGrid g T).IsLogGridStepProfile (frobeniusStageProfile g σ n iA tileEnd S i) ∧
      ∀ m μ, frobeniusStageProfile g σ n iA tileEnd S i m μ ≤ 1 := by
  have hgen : ∀ IsPrimePowerShearCompatible : StepBoxUnion g, (∀ k, IsPrimePowerShearCompatible.f k ≤ n) →
      IsBoundedDecreasingDigitProfile n IsPrimePowerShearCompatible.prefixAggregate ∧ (extendScaleGrid g T).IsLogGridStepProfile IsPrimePowerShearCompatible.prefixAggregate ∧ ∀ m μ, IsPrimePowerShearCompatible.prefixAggregate m μ ≤ 1 :=
    fun IsPrimePowerShearCompatible h => ⟨IsPrimePowerShearCompatible.prefix_aggregate_bounded_decreasing h, grid_profile_preserved_by_extension T IsPrimePowerShearCompatible.prefix_aggregate_is_log_grid_step, IsPrimePowerShearCompatible.prefix_aggregate_le_one⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [frobeniusStageProfile]
    refine hgen _ fun k => ?_
    simp only [galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox]
    have h1 := hOriginalBoxDepthBound α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [frobeniusStageProfile, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [frobeniusStageProfile, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := shear_path_depth_bounds g hσ n (iA x.2.1) (tileEnd x.2.1) (shearSplitIndex g (iA x.2.1) (liftedRationalPrime x.1.1))
        (S x.2.1) (hOriginalBoxDepthBound x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

theorem bounded_digit_profile_mono_depth {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (h : n ≤ n') : IsBoundedDecreasingDigitProfile n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem sum_grid_indicators_of_mem_interval (g : IsScaledIntegral) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.encodedInput i) :
    ∑ j ∈ s, (g.encodedInput j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjoint_log_grid_intervals hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.disjoint_log_grid_intervals (by rintro rfl; exact hi hj)) h' hμ) _

theorem interval_profile_on_grid_of_end_le (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.IsLogGridStepProfile (g.intervalBlockDigitProfile i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold IsScaledIntegral.intervalBlockDigitProfile
    split_ifs
    · rw [sum_grid_indicators_of_mem_interval g _ hμ, sum_grid_indicators_of_mem_interval g _ hμ']
    · rfl
  · unfold IsScaledIntegral.intervalBlockDigitProfile
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem le_and_sq_le_of_pow_ten_le {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · rcases le_total x 1 with hx | hx
    · linarith
    · exact (le_self_pow₀ hx (by norm_num)).trans h
  · rcases le_total (x ^ 2) 1 with hx | hx
    · linarith
    · exact (le_self_pow₀ hx (by norm_num : 5 ≠ 0)).trans (by rw [← pow_mul]; exact h)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPrimeConstruction
-- <</REGION A13a>>

-- <<REGION A2>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IsFiniteStepPresentation
open Shukta.DigitFiltrations ShuktaAnalyticData.HasNearbyRationalFiltration

namespace RationalBoxSumBounds

theorem approx_zero_eq_zero (w : ShuktaAnalyticData L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.HasNearbyRationalFiltration (0 : w.W.M.F) R B e :=
  ⟨0, .mono .inducedConstruction hR hB, by simpa⟩

/-- At the prescribed scale, the finite box sum of centered rational approximants has polynomial radius and degree bounds and linear accumulated error. -/
theorem rational_box_sum_at_polynomial_scale (w : ShuktaAnalyticData L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (hInputRadiusLeApproxScale : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (hBasisCardLeApproxScale : (Fintype.card w.D : ℝ) ≤ X)
    (hDegreeCoefficientBound : w.fieldConstant ≤ X) (he₀ : 0 < e₀) (hBaseErrorLeOne : e₀ ≤ 1) (hInvApproxErrorLeScale : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (hInputDegreeLeBetaPowEight : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).slopeMoment = 0)
    (hx : ∀ i ∈ s, w.HasNearbyRationalFiltration (x i) R₀ B₀ e₀) :
    w.HasNearbyRationalFiltration (finsetBoxFold s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have hr : R₀ + 2 ≤ X ^ 2 := by nlinarith
  have h := w.nearby_rat_and_reduction_weighted_sum s hs hN x 1 ω hω hx0 hx
    (by simp) hR₀ hB₀ he₀ hBaseErrorLeOne one_pos rfl
  simp at h
  refine' mono w (h _).1 (by nlinarith) _ le_rfl
  -- The degree and the prime weight both contain the same logarithmic term.
  all_goals
    grw +useKAbstract [Real.log_le_self, div_eq_mul_inv, hInvApproxErrorLeScale, hr,
      hInputDegreeLeBetaPowEight, hDegreeCoefficientBound, hNX]
    try grw [hBasisCardLeApproxScale, ← hΛ]
    field_simp
    grw [← hX]
    linarith
  all_goals bound [w.card_basis_index_le_field_constant]

end RationalBoxSumBounds

open RationalBoxSumBounds Finset

/-- The nested box sum of the inner projective approximants is rationally approximable with outer polynomial radius and degree and inverse twentieth power error. -/
theorem rational_nested_box_sum_of_inner_lifts (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ShuktaAnalyticData L) (sc sc₂ : DigitApproximationScales) (g : IsScaledIntegral) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.HasAccurateFieldWindow c sc g → IsFrobeniusInnerScale w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (IsNonpositiveOnFixedPoints (x i τ') ∧
      w.HasNearbyRationalFiltration (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.HasNearbyRationalFiltration (finsetBoxFold Finset.univ fun i => finsetBoxFold Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  -- The outer scale is the cube of the inner scale, so its twentieth power has exponent 60 * m.
  set m := 30 * (cH + c₂ + 10) with hmDef
  use 60 * m
  rintro c hc w s t g f I _ x ⟨-, ⟨-, -, hg, -, hw, -⟩, ⟨-, hs, -⟩, hf⟩ hi ha hx
  simp [hi.1] at hx
  have := s.hundred_le_scale
  grw [← one_le_pow₀] at hg
  have := w.one_le_card_basis_index
  have hd := w.card_basis_index_le_field_constant
  grw [← le_self_pow₀ (le_trans _ hd)] at hf
  have hm i j (_ : j ∈ univ) := (hx i j).elim
    (· ▸ Shukta.ValuedFiltration.slope_moment_zero) (·.1.slopeMoment)
  -- Use max 1 (Fintype.card I) to cover the empty outer family.
  refine' mono w
    (rational_box_sum_at_polynomial_scale w univ (le_max_right 1 _)
      (le_max_left ..) _ _ hs _ hg _ le_rfl
      _ _ _ _ ?small ?inv _ _ _
      (fun i _ ↦ w.special_fiber_digit_sum_reindex _ _ (hm i))
      (fun i _ ↦ rational_box_sum_at_polynomial_scale w univ
        (by simp [w.card_basis_index_eq_finrank, ← IsGalois.card_aut_eq_finrank])
        this _ _ hs (X := s.T ^ m) _ hg (by bound) _ _ _ _
        _ _ _ _ _ _ (hm i)
        (fun j _ ↦ (hx i j).elim
          (· ▸ approx_zero_eq_zero w _ _ _) And.right))) _ _ ?err
  all_goals
    push_cast
    try grw [card_univ, max_le _ ha]
  case' small | err =>
    field_simp
    grw [show 20 ≤ s.T by linarith, hd, hf]
    conv_lhs => ring_nf
  case' inv =>
    field_simp
    grw [← le_mul_of_one_le_left, ← le_self_pow₀]
  all_goals
    try positivity
    try grw [← hw, mul_pow]
    try simp [← pow_mul]
    try gcongr 2
    try grw [← le_self_pow₀]
  all_goals first | linarith | bound

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IsFiniteStepPresentation

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tileEnd : κ → ℕ} {S : κ → StepBoxUnion g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)} {V : ∀ α, DigitSampleSpace → Θ α} {Ps : Finset (LiftedFiltration L)}
  {s : κ → LiftedFiltration L → ℝ}

/-- The number of selected lifts over a rational prime coprime to the discriminant is at most the field degree. -/
theorem card_lifted_primes_over_le_degree (Ps : Finset (LiftedFiltration L)) (P : Nat.Primes) (hP : IsDiscriminantCoprimePrime L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* primeFieldAlgClosure P) = Module.finrank ℚ L :=
    card_residue_homs_eq_finrank (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* primeFieldAlgClosure P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* primeFieldAlgClosure P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* primeFieldAlgClosure Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨hLeadingCoordinatesZero, firstResidueEmbedding⟩, g1⟩, m1⟩ ⟨⟨⟨hRemainingCoordinateBounds, ι2⟩, g2⟩, hAuxiliaryIdentity⟩ he
    have h1 : hLeadingCoordinatesZero = P := (Finset.mem_filter.1 m1).2
    have h2 : hRemainingCoordinateBounds = P := (Finset.mem_filter.1 hAuxiliaryIdentity).2
    subst h1
    subst h2
    have hι : firstResidueEmbedding = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* primeFieldAlgClosure P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

/-- The number of lifted primes below a scale bound is at most the field degree times that bound. -/
theorem lifted_prime_card_le_degree_mul (Ps : Finset (LiftedFiltration L)) (T : ℝ) (hTargetNonzero : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have hFiberCardOrComparison : ∀ P ∈ Ps.image (fun p : LiftedFiltration L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact card_lifted_primes_over_le_degree Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : LiftedFiltration L => p.1.P) Ps (Module.finrank ℚ L) hFiberCardOrComparison
  have h2 : (Ps.image fun p : LiftedFiltration L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : LiftedFiltration L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : LiftedFiltration L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : LiftedFiltration L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le hTargetNonzero)
  calc (Ps.card : ℝ) ≤ Module.finrank ℚ L * ((Ps.image fun p : LiftedFiltration L => p.1.P).card : ℝ) := by exact_mod_cast h1
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem IsFrobeniusPairingInput.input_prime_le_outer_scale (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, hPowerOrMembershipBound, -⟩ := h.natPrimeFactorSet p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans hPowerOrMembershipBound

theorem IsFrobeniusPairingInput.card_a2 (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) :
    (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have hd : (Module.finrank ℚ L : ℝ) * 100 ≤ sc.T := by
    have := w.uniform_field_degree_estimates.hundred
    have := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
    have := h.scale_capacity_bound.2.2.2
    rw [← w.card_basis_index_eq_finrank]
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ w.fieldConstant) (by norm_num : 2 ≤ 10)]
  have := sc.hundred_le_scale
  have hk := h.card
  have hn := sc.cast_levels_le_scaleT
  simp only [FrobeniusStageIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  push_cast
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤ (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) := by
    gcongr
    nlinarith [lifted_prime_card_le_degree_mul Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.input_prime_le_outer_scale]
  nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : 3 ≤ 4)]

/-- The number of original and auxiliary stages is at most half the fourth power of the scale under the degree and depth bounds. -/
theorem IsFrobeniusPairingInput.frobenius_stage_card_le_pow_four (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
  h.card_a2

theorem ten_mul_a2 {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (hDenominatorCondition : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ β), mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ T * T * β)])
      (pow_le_pow_right₀ (by nlinarith) (by nlinarith : 2 ≤ c * (n + 1)))
  have hβ0 : 0 < β := by linarith
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * q := by gcongr; exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans hq
    _ ≤ τ * q := by gcongr; exact (mul_nonneg (by linarith) (by positivity)).trans hq
/-- The available size margin absorbs rounding loss and leaves the rounded stage modulus above the required projective threshold. -/
theorem required_a2 {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (hRoundingPowerGeOne : 1 ≤ Γ)
    (hRoundingPowerLeFourth : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hpos : 0 < Γ ^ j := by positivity
  have hΓj : Γ ^ j ≤ B ^ (8 * n + 4) :=
    (pow_le_pow_left₀ (by linarith) hRoundingPowerLeFourth j).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hB1 (by omega))
  have hΓn : Γ ^ (n + 3) ≤ B ^ (8 * n + 12) :=
    (pow_le_pow_left₀ (by linarith) hRoundingPowerLeFourth _).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hB1 (by omega))
  have e1 : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 16 * n + 16) :=
    (mul_le_mul hA hΓj hpos.le (by positivity)).trans (by rw [mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith))
  have e2 : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 16 * n + 16) :=
    (mul_le_mul hΓn hΓj hpos.le (by positivity)).trans (by rw [← pow_add]; exact (pow_le_pow_right₀ hB1 (by omega)).trans (le_mul_of_one_le_left (by positivity) hY))
  have e3 : 2 * B ^ (30 * cH + 16 * n + 16) ≤ B ^ (c * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((pow_succ' B _).symm.le.trans (pow_le_pow_right₀ hB1 (by nlinarith)))
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_le_mul_of_nonneg_left e3 (by linarith : (0 : ℝ) ≤ Y ^ n)]
theorem IsFrobeniusPairingInput.stage_moduli_fit (hH : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) {cF : ℕ} (hc : 30 * cF + 100 ≤ c)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) (γ : FrobeniusStageIndex κ Ps sc.n) :
    frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ ≠ 0 ∧ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF ≤ frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ ∧
      (Fintype.card w.D : ℝ) * Real.log (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ) ≤ sc.T := by
  obtain ⟨⟨-, ⟨-, -, hScalePowLeBeta, -⟩⟩, -⟩ := hH.scale_capacity_bound
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hOneLeScale : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hT) hScalePowLeBeta
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith [sc.hundred_le_scale]
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [sc.digit_base_log_and_length_bounds.1])
  have key : sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ : ℝ) ∧
      ∃ a, frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ ≤ q a := by
    rcases γ with a | ⟨p, a, j⟩
    · exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
        (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _)))) (by linarith)).trans (hH.side a), a, le_rfl⟩
    · have hP2 : 2 ≤ liftedRationalPrime p.1 := p.1.1.P.2.two_le
      have hX1 : 1 < frobeniusRoundingThreshold g sc.T := by
        unfold frobeniusRoundingThreshold; exact one_lt_pow₀ (by linarith) (by norm_num)
      obtain ⟨hΓ1, hΓP, -⟩ := ceiling_prime_power_bounds hP2 hX1
      have hΓ : (1 : ℝ) ≤ ceilingPrimePower (liftedRationalPrime p.1) (frobeniusRoundingThreshold g sc.T) := hX1.le.trans hΓ1
      have hΓ4 : (ceilingPrimePower (liftedRationalPrime p.1) (frobeniusRoundingThreshold g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
        refine hΓP.le.trans ?_
        unfold frobeniusRoundingThreshold
        rw [pow_succ' (g.β * sc.T) 3]
        exact mul_le_mul_of_nonneg_right ((hH.input_prime_le_outer_scale p.1 p.2).trans (le_mul_of_one_le_left (by linarith) hOneLeScale)) (by positivity)
      obtain ⟨hb1, hb2⟩ := rounded_modulus_scaled_bounds (liftedRationalPrime p.1) (frobeniusRoundingThreshold g sc.T) sc.n (q a) (j.1 + 1)
      push_cast [roundingBlockSize] at hb2
      exact ⟨required_a2 (cH := cF) (j := j.1 + 1) hB hY hΓ hΓ4 j.2 (by omega) le_rfl (hH.side a) hb2, a,
        (Nat.le_mul_of_pos_right _ (pow_pos (by exact_mod_cast lt_of_lt_of_le one_pos hΓ) _)).trans hb1⟩
  obtain ⟨hM, a, hle⟩ := key
  have hpos : (0 : ℝ) < frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ := by
    linarith [one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ hB1 : (1 : ℝ) ≤ (g.β * sc.T) ^ (30 * cF))]
  refine ⟨by exact_mod_cast hpos.ne', le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hM,
    (mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)).trans (hq a)⟩
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeScale (by norm_num)) (by positivity)

/-- Sufficient capacity supplies the tolerance budget for the original moduli and the projective lower and upper size bounds for the rounded auxiliary moduli. -/
theorem IsFrobeniusPairingInput.moduli_a2 (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) {cH c₂ cF : ℕ} (hc : 30 * cH + 100 ≤ c)
    (hLogModulusLeTime : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {sc₂ : DigitApproximationScales} (hI : IsFrobeniusInnerScale w sc sc₂ g c₂ cF) :
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (FrobeniusStageIndex κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  obtain ⟨⟨-, -, -, hBetaGeCapacityPower, -⟩, -, -, data_const_le_T⟩ := h.scale_capacity_bound
  have hHundredLeTime := sc.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeScale : (1 : ℝ) ≤ g.β := (one_le_pow₀ hSummationOrLowerBound).trans hBetaGeCapacityPower
  have hYPowLower : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [sc.digit_base_log_and_length_bounds.1])
  have hAnalyticConstantBound := w.uniform_field_degree_estimates.hundred
  have hdc := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  have hAnalyticConstantLeT : w.fieldConstant ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans data_const_le_T
  have hCoordinateSupportBound : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hAnalyticConstantLeT
  have hDenominatorCondition : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have hRealGaloisCardEqBasisCard : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => ten_mul_a2 hHundredLeTime hOneLeScale hCoordinateSupportBound hDenominatorCondition (by omega) sc.one_le_digit_depth hYPowLower (h.side α) hτ₂, fun x => ?_, ?_, ?_⟩
  · obtain ⟨-, h1, h2⟩ := h.stage_moduli_fit (cF := cH) (by omega) hLogModulusLeTime (Sum.inr x)
    rw [hT₂]
    exact ⟨h1, h2.trans (le_self_pow₀ hSummationOrLowerBound (by norm_num))⟩
  · have := h.card_a2
    rw [hRealGaloisCardEqBasisCard]
    nlinarith [mul_le_mul hCoordinateSupportBound this (by positivity) (by linarith)]
  · rw [hRealGaloisCardEqBasisCard]; exact hCoordinateSupportBound


/-- The prescribed inner error powers and capacity gap satisfy the error, cardinality, capacity, and norm budgets for assembling projective parts. -/
theorem budget_a2 {T T₂ e₁ e₂ G₁ G₂ fieldConstant : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (hAssemblyErrorLeInvInnerScale : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (data_const_le_T : fieldConstant ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * fieldConstant * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ fieldConstant ≤ T₂ := by
  have h1 : (1 : ℝ) ≤ T := by linarith
  have h23 : T ^ 23 ≤ T₂ := hT₂ ▸ pow_le_pow_right₀ h1 (by norm_num)
  have h2 : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ h1 (by norm_num)
  have h4 : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ h1 (by norm_num)
  have h5 : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ h1 (by norm_num)
  have hT2 : (10000 : ℝ) ≤ T₂ := by nlinarith
  have hT0 : (0 : ℝ) < T₂ := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hp : (0 : ℝ) < T₂ ^ 10 := by positivity
  have he : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have he₂0 : 0 ≤ e₂ := by rw [he₂]; positivity
  have he₁0 : 0 ≤ e₁ := by rw [he₁]; positivity
  have g2 : 3600 * (N : ℝ) * e₁ ≤ e₂ := by
    rw [he, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hp]
    have hNT : (N : ℝ) ≤ T₂ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (show 3600 * (N : ℝ) ≤ T₂ ^ 10 by nlinarith [mul_le_mul_of_nonneg_left hNT hT0.le, pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T₂) (show 2 ≤ 10 by norm_num)]) he₂0]
  have hfc := FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le h1 data_const_le_T
  refine ⟨by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10000) hT2], g2, by linarith [Real.add_one_le_exp T₂], ?_,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)), ?_, by nlinarith⟩
  · have hS : 2500 * fieldConstant ^ 2 * (N : ℝ) ^ 4 ≤ T₂ :=
      (mul_le_mul (mul_le_mul (by nlinarith : (2500 : ℝ) ≤ T ^ 2) hfc.2 (sq_nonneg _) (by positivity)) (pow_le_pow_left₀ hN0 hN 4) (by positivity)
        (mul_nonneg (sq_nonneg T) (by linarith))).trans ((show T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 by ring).trans_le h23)
    calc (50 * fieldConstant * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * fieldConstant ^ 2 * (N : ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := by gcongr
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · have hd2 : 1000 * (d : ℝ) ^ 2 ≤ T₂ ^ 3 := by
      nlinarith [mul_le_mul (by nlinarith : (1000 : ℝ) ≤ T ^ 2) (pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2) (by positivity) (by positivity),
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T₂) (show 1 ≤ 3 by norm_num)]
    have he1 : e₁ ≤ (T₂ ^ 10)⁻¹ := by rw [he₁]; exact inv_anti₀ hp (pow_le_pow_right₀ (by linarith) (by omega))
    calc 1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 := by gcongr
      _ = (T₂ ^ 5)⁻¹ := by field_simp
open Classical in
/-- Marks all original stages and auxiliary stages with a nonidentity automorphism and a nonterminal stage index. -/
def active_a2 {κ : Type} {Ps : Finset (LiftedFiltration L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : FrobeniusStageIndex κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
-- <</REGION A2>>

-- <<REGION A13b>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone

/-- Sufficient capacity yields the joint Frobenius lift realization and compatible local contexts at every selected prime. -/
theorem exists_frobenius_pairing_data (hH : HasStepDigitPatternLifts L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ frobeniusExponentThreshold : ℕ, c₂ ≤ frobeniusExponentThreshold ∧ ∀ cF : ℕ, frobeniusExponentThreshold ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    Nonempty (FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps) := by
  obtain ⟨cH, hGridScaleComparison, hP⟩ := exists_projective_lifts_at_inner_scale hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hP cF hcF
  obtain ⟨cS, hWitnessProperty⟩ := IsFiniteStepPresentation.stage_moduli_bounds_of_capacity (L := L)
  obtain ⟨c₄, hLogErrorTermLe⟩ := IsFiniteStepPresentation.rational_nested_box_sum_of_inner_lifts (L := L) cH c₂
  obtain ⟨c₅, hS⟩ := exists_frobenius_inner_scale (L := L) c₂ cF (by omega)
  refine ⟨max (max c₁ cS) (max (30 * cF + 100) (max c₄ c₅)), fun c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s h => ?_⟩
  obtain ⟨sc₂, hI⟩ := hS w sc g (ShuktaAnalyticData.HasAccurateFieldWindow.mono w (by omega) h.scale_capacity_bound) h.eta
  have hpc := FrobeniusPrimeConstruction.frobenius_stage_profile_conditions g sc.T σ sc.n sc.one_le_digit_depth κ Ps iA tileEnd S h.depth h.below
  have hK : ∀ p ∈ Ps, ∃ K : FrobeniusPrimeContext w c₂ cF sc₂ (extendScaleGrid g sc.T) sc.T σ p κ,
      K.iA = iA ∧ K.Γ = ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) ∧
        K.AreFrobeniusProfilesAdmissible (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) := by
    intro p hp
    obtain ⟨sc₁, ⟨hProjectiveWeightsEqOuter, hProjectiveDepthEqOuter, hProjectiveFloorEqOuter, hProjectiveModulusBaseEqOuter⟩, hInvTBound, hProjectiveToleranceEqInner, hProjectiveErrorFormula, hOuterErrorLeProjective, hProjectiveCapacityLower, hInnerCapacityGeProjectiveTimesCube, hLogProjectiveCapacityOverError, hMoveCoordEq⟩ :=
      hc₁ c (by omega) w sc sc₂ g h.scale_capacity_bound h.eta hI
    have hStageModulusControl := h.stage_moduli_fit (cF := cF) (by omega) fun α => (J α 1).log_modulus_le_budget
    obtain ⟨⟨hInnerWeightsEqOuter, h2n, hInnerFloorEqOuter, hOneLeDoubleWindowBase, hTwoTNonneg⟩, hNormalizedParameterBound, ⟨hTwiceTauLe, hInnerToleranceGeReciprocalBeta, hInnerToleranceRangeUpper⟩, hErrorCoefficientLe, hInnerCapacityGeFrobeniusPower, hScaleIntegralRegime⟩ := hI
    obtain ⟨hScaledTwistIdentity, hComplexityLtSelectedPrime, hBlockFactorEq, -⟩ := h.natPrimeFactorSet p hp
    have hT := sc.hundred_le_scale
    have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
    have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
    have hInnerScaleGeOuter : sc.T ≤ sc₂.T := by rw [hTwoTNonneg]; exact le_self_pow₀ hSummationOrLowerBound (by norm_num)
    have hAlmostEverywhereCondition : (1 : ℝ) ≤ sc₂.T := le_trans hSummationOrLowerBound hInnerScaleGeOuter
    have hGridSpacingBound : Real.exp (g.K * g.η) ≤ sc.T := h.scale_capacity_bound.2.1.2.1
    have hBetaPowerComparison : sc.T ^ c ≤ g.β := h.scale_capacity_bound.2.1.2.2.1
    have hOneLeScale : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hSummationOrLowerBound) hBetaPowerComparison
    have hAnalyticConstantPowBound : w.fieldConstant ^ 10 ≤ sc.T := h.scale_capacity_bound.2.2.2
    have hP2 : 2 ≤ liftedRationalPrime p := (p.1.P).2.two_le
    have hP1 : (1 : ℝ) ≤ (liftedRationalPrime p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
    have hSeparatingWitness : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
    have hDerivedBoundOrVanishing : 1 ≤ Fintype.card w.D := by rw [hSeparatingWitness]; exact Module.finrank_pos
    have hApproximationBound : (liftedRationalPrime p : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ hP1 (by omega)) hBlockFactorEq
    have hCoordinateSupportBound : (Fintype.card w.D : ℝ) ≤ sc.T := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing.trans
      (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le hSummationOrLowerBound hAnalyticConstantPowBound).1
    have hCardGalEqCardD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← hSeparatingWitness]; exact hCoordinateSupportBound
    have hOutsideOrCardBound : (Fintype.card κ : ℝ) ≤ sc.T := h.card
    set Q := inverseFrobeniusExponent p with hQ
    have hQHeightPos : 1 ≤ Q := one_le_pow₀ hP1
    have hLevelGadgetBounds : Q ≤ sc.T := by
      refine le_trans (pow_le_pow_right₀ hP1 ?_) hBlockFactorEq
      have := (residue_norm_prime_pow_and_degree p).2.2
      rw [← hSeparatingWitness] at this
      exact le_trans (Nat.sub_le _ _) this
    have htop : ∀ α, residueWindowEnd (extendScaleGrid g sc.T) (iA α) Q ≤ (extendScaleGrid g sc.T).K := by
      intro α
      have hIndexLtGridTop : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
      have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
        le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
          (Real.log_le_log (by linarith) hLevelGadgetBounds) g.log_step_pos.le)) (Nat.floor_le_ceil _)
      show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
      omega
    have hSingleProfileBound : ∀ α, IsBoundedDecreasingDigitProfile sc.n (residueWindowProfile (extendScaleGrid g sc.T) (iA α) Q) := fun α =>
      FrobeniusPrimeConstruction.bounded_digit_profile_mono_depth (residue_window_profile_bounds (extendScaleGrid g sc.T) (iA α) hQHeightPos).2.1 sc.one_le_digit_depth
    have hResidueProfilesOnExtendedGrid : ∀ α, (extendScaleGrid g sc.T).IsLogGridStepProfile (residueWindowProfile (extendScaleGrid g sc.T) (iA α) Q) := fun α =>
      FrobeniusPrimeConstruction.interval_profile_on_grid_of_end_le _ (htop α)
    have hImageComparison : ∀ α, ∀ m μ, residueWindowProfile (extendScaleGrid g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
      (residue_window_profile_bounds (extendScaleGrid g sc.T) (iA α) hQHeightPos).2.2.1
    have hOneLeBetaMulInnerScale : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le hOneLeScale hAlmostEverywhereCondition
    have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
      intro N hN
      rw [hProjectiveModulusBaseEqOuter, hProjectiveDepthEqOuter, hInvTBound, Real.rpow_natCast] at hN
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulInnerScale (by omega)) (pow_nonneg (by linarith [sc.digit_base_log_and_length_bounds.1]) _)).trans hN
    let U : w.ApproximateProjectivePairFamily sc₁ σ κ (fun α => residueWindowProfile (extendScaleGrid g sc.T) (iA α) Q) g.β cF :=
      { projectivePairAtModulus := fun α N _ hN log_node_abs_le_sq => Classical.choose
          (hMoveCoordEq σ (residueWindowProfile (extendScaleGrid g sc.T) (iA α) Q) N (hSingleProfileBound α) (hResidueProfilesOnExtendedGrid α) (hImageComparison α) (hadm N hN)
            (by rw [← hInvTBound]; exact log_node_abs_le_sq)) }
    obtain ⟨hε, he, hN, hG, hP5, ho, hc⟩ := budget_a2 hT hTwoTNonneg hProjectiveErrorFormula hNormalizedParameterBound sc₂.error_le_scale_bound
      (hOutsideOrCardBound.trans (le_self_pow₀ hSummationOrLowerBound (by norm_num))) hCardGalEqCardD hAnalyticConstantPowBound
      (by linarith [sc₁.scale_le_size_bound, sc₁.hundred_le_scale]) hInnerCapacityGeProjectiveTimesCube
    have hTermBitBound : U.IsDiscriminantCoprimePrime sc₂ (sc₂.T ^ 5)⁻¹ :=
      ShuktaAnalyticData.ApproximateProjectivePairFamily.admissible_of_realization w U (ShuktaAnalyticData.HasTripleDivisorWindow.prime_support_in_coordinates (w := w) hScaleIntegralRegime.2.2.1) (by rw [hInvTBound]; exact hc) (hProjectiveWeightsEqOuter.trans hInnerWeightsEqOuter.symm)
        (hProjectiveDepthEqOuter.trans h2n.symm) hProjectiveToleranceEqInner (hProjectiveModulusBaseEqOuter.trans hOneLeDoubleWindowBase.symm) (le_of_eq hInvTBound.symm) (fun α => by rw [h2n]; exact hSingleProfileBound α) hε he hLogProjectiveCapacityOverError hN hG
        hP5 (by rw [hInvTBound]; exact ho)
    have hx1 : 1 < frobeniusRoundingThreshold g sc.T := by
      unfold frobeniusRoundingThreshold
      have hScaleLowerBound := mul_le_mul hOneLeScale hT (by norm_num) g.base_scale_pos.le
      have : (1 : ℝ) < g.β * sc.T := by linarith
      exact one_lt_pow₀ this (by norm_num)
    obtain ⟨hCubeScaleLeCeilingPrimePower, hCeilingPowerLtPrimeMulThreshold, -⟩ := ceiling_prime_power_bounds hP2 hx1
    have hPrimeLeBetaScale : (liftedRationalPrime p : ℝ) ≤ g.β * sc.T := le_trans hApproximationBound (le_mul_of_one_le_left hTargetNonzero.le hOneLeScale)
    have hInnerExponentLeFrobenius : c₂ ≤ cF := by omega
    have hInvOuterScaleLeGridSpacing : sc.T⁻¹ ≤ (extendScaleGrid g sc.T).η := h.eta
    have hPrimePowerLogBound : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, hOneLeDoubleWindowBase]; exact sc.depth_mul_log_endpoint_le
    have hAnchorScaleLeBetaScale : ∀ α, (extendScaleGrid g sc.T).β * Real.exp (iA α * (extendScaleGrid g sc.T).η) ≤
        (extendScaleGrid g sc.T).β * sc.T := fun α =>
      mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.log_step_pos.le)) hGridSpacingBound) g.base_scale_pos.le
    have hProjectiveInnerParametersAgree : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
      ⟨hProjectiveWeightsEqOuter.trans hInnerWeightsEqOuter.symm, hProjectiveDepthEqOuter.trans h2n.symm, hProjectiveModulusBaseEqOuter.trans hOneLeDoubleWindowBase.symm, hInvTBound, hProjectiveToleranceEqInner⟩
    refine ⟨⟨hScaleIntegralRegime, hInnerExponentLeFrobenius, hTwoTNonneg, hT, hInvOuterScaleLeGridSpacing, hAnalyticConstantPowBound, hScaledTwistIdentity, hComplexityLtSelectedPrime, hBlockFactorEq, hOutsideOrCardBound, hPrimePowerLogBound, iA, htop, hAnchorScaleLeBetaScale, sc₁, hProjectiveInnerParametersAgree,
      U, hTermBitBound, ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T), ⟨_, rfl⟩, hCubeScaleLeCeilingPrimePower, ?_⟩, rfl, rfl, ?_, ?_⟩
    · refine le_trans hCeilingPowerLtPrimeMulThreshold.le ?_
      show (liftedRationalPrime p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
      rw [pow_succ' (g.β * sc.T) 3]
      exact mul_le_mul_of_nonneg_right hPrimeLeBetaScale (pow_nonneg (mul_nonneg g.base_scale_pos.le hTargetNonzero.le) 3)
    · intro i
      rw [h2n]; exact hpc i
    · intro γ
      obtain ⟨h0, hY, log_node_abs_le_sq⟩ := hStageModulusControl γ
      refine ⟨h0, ?_, log_node_abs_le_sq⟩
      show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
      rw [hProjectiveModulusBaseEqOuter, hProjectiveDepthEqOuter, hInvTBound, hTwoTNonneg, Real.rpow_natCast]
      exact hY
  choose K hK using hK
  refine (?_ : Nonempty _).elim fun lv => ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩
  classical
  obtain ⟨sc₁, h₁, hT₁, hτ₁, he₁, hee, hMeasurableRepresentativeEq, hG₂, log_node_abs_le_sq, hCoordinateImageBound⟩ :=
    hc₁ c (by omega) w sc sc₂ g h.scale_capacity_bound h.eta hI
  have hSideCondition := hWitnessProperty c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s h
  haveI hFirstTopLabelNormBound : ∀ γ : FrobeniusStageIndex κ Ps sc.n, NeZero (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨hSideCondition γ⟩
  obtain ⟨correctionSampleType, correctionFintypeWitness, correctionDecidableEqWitness, Z, extendedSamples, hu, hinl, hFunctionEquality, hScaledPowerMono⟩ :=
    IsFiniteStepPresentation.extended_sample_modulus_bounds w g sc.T sc.n Ps q X V h.unitIntervalMeasure
  obtain ⟨stageRealization, hOriginalPartRealization, hStageRealizationRelation, hAuxiliaryPartHasRationalApprox⟩ : ∃ Λ : w.GradedSubspaceFamily sc₂ (FrobeniusStageIndex κ Ps sc.n) (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : DigitSampleSpace → modularBasisCoordinates w.D (q α)), Λ.part (Sum.inl α) X' = w.boxGaloisLifts (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : DigitSampleSpace → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x))), IsLocallyUniform X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = finsetBoxFold Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (IsNonpositiveOnFixedPoints (y τ') ∧ w.HasNearbyRationalFiltration (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
    have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).log_modulus_le_budget
    obtain ⟨hConvolutionClosed, hStageModulusControl, hcard, hCoordinateSupportBound⟩ := h.moduli_a2 (cH := cH) (by omega) hq hI
    obtain ⟨⟨hω₂, hn₂, -, hSubEntry, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, hFrobeniusInnerCapacity⟩ := hI
    obtain ⟨hω₁, hn₁, hTargetScaleBound, hLocY1⟩ := h₁
    have hW₂ : w.HasScaledFieldWindow c₂ sc₂ (extendScaleGrid g sc.T) sc₂.T := hFrobeniusInnerCapacity.2
    have hω : w.HasFiniteSupportBound sc₂.ω := hW₂.2.1.prime_support_in_coordinates
    have hW : w.HasScaledFieldWindow c sc g sc.T := h.scale_capacity_bound.2
    have data_const_le_T : w.fieldConstant ^ 10 ≤ sc.T := hW.2.2
    let restrictWitnessToImage : Finset (FrobeniusStageIndex κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => active_a2 σ sc.n i.1
    have ha0 : ∀ i ∉ restrictWitnessToImage, frobeniusStageProfile g σ sc.n iA tileEnd S i = 0 := by
      rintro ⟨γ, τ'⟩ hi
      have hi' : ¬ active_a2 σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      rcases γ with α | x
      · exact (hi' trivial).elim
      · by_cases hσ : σ = 1
        · simp [frobeniusStageProfile, hσ]
        · have hj : x.2.2 = Fin.last (2 * sc.n) := by
            by_contra hj
            exact hi' ⟨hσ, hj⟩
          obtain ⟨p, α, j⟩ := x
          simp only at hj
          subst hj
          simp only [frobeniusStageProfile, Fin.val_last, if_neg hσ]
          funext m μ
          simp only [StepBoxUnion.prefixAggregate, shear_path_terminal_depth_zero g σ sc.n (iA α) (tileEnd α) (shearSplitIndex g (iA α) (liftedRationalPrime (p : LiftedFiltration L))) (S α) (h.depth α) τ', Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]
    have hT : sc.T ≤ sc₁.T := by
      rw [hT₁, hT₂]
      exact le_self_pow₀ (by linarith [sc.hundred_le_scale]) (by norm_num)
    have hOffsetSupportDisjointUnion : ∀ α τ', ∃ J' : w.HasApproximateProjectivePair sc₁ τ' (q α) ((galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate),
        J'.Y = (J α τ').Y := fun α τ' =>
      ShuktaAnalyticData.HasApproximateProjectivePair.rescaleRank w (J α τ') hω₁ hn₁ hTargetScaleBound hLocY1 hT hee hMeasurableRepresentativeEq (by rw [hτ₁]; exact hτ₂)
        (by rw [hτ₁, hLocY1, hn₁]; exact hConvolutionClosed α)
    have hAuxiliaryProjectivePairApprox : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
        ∃ J' : w.HasApproximateProjectivePair sc₁ τ' (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (frobeniusStageProfile g σ sc.n iA tileEnd S (Sum.inr x, τ')),
          ∀ X', IsLocallyUniform X' → w.HasNearbyRationalFiltration (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
      hCoordinateImageBound τ' _ _ (hpc _).1 (hpc _).2.1 (hpc _).2.2 (hStageModulusControl x).1 (hStageModulusControl x).2
    let combinedAtomSupport : ∀ (γ : FrobeniusStageIndex κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
        w.HasApproximateProjectivePair sc₁ τ' (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ) (frobeniusStageProfile g σ sc.n iA tileEnd S (γ, τ')) := fun γ τ' =>
      Sum.rec (motive := fun γ => w.HasApproximateProjectivePair sc₁ τ' (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ) (frobeniusStageProfile g σ sc.n iA tileEnd S (γ, τ')))
        (fun α => (hOffsetSupportDisjointUnion α τ').choose) (fun x => (hAuxiliaryProjectivePairApprox x τ').choose) γ
    let supportedStagePairs : ∀ i : restrictWitnessToImage, w.HasApproximateProjectivePair sc₁ i.1.2 (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q i.1.1) (frobeniusStageProfile g σ sc.n iA tileEnd S i.1) :=
      fun i => combinedAtomSupport i.1.1 i.1.2
    have hCopySupportControl : (restrictWitnessToImage.card : ℝ) ≤ sc.T ^ 5 := by
      have h1 : restrictWitnessToImage.card ≤ Fintype.card (FrobeniusStageIndex κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
        rw [← Fintype.card_prod]; exact Finset.card_le_univ _
      calc (restrictWitnessToImage.card : ℝ) ≤ (Fintype.card (FrobeniusStageIndex κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
        _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
    obtain ⟨hε, he, hN, hG, hSourceIndexRelation, ho, hc⟩ := budget_a2 sc.hundred_le_scale hT₂ he₁ he₂ sc₂.error_le_scale_bound hCopySupportControl
      hCoordinateSupportBound data_const_le_T (by linarith [sc₁.scale_le_size_bound, sc₁.hundred_le_scale]) hG₂
    obtain ⟨Λ, hStepEstimate, hVanishing⟩ := ShuktaAnalyticData.GradedSubspaceFamily.exists_realization_of_projective_pairs w (sc := sc₂) (sc' := sc₁) restrictWitnessToImage ha0 supportedStagePairs hω (hT₁ ▸ hc)
      (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (hLocY1.trans hSubEntry.symm) hT₁.ge (fun i => by rw [hn₂]; exact (hpc i).1) hε he log_node_abs_le_sq hN hG hSourceIndexRelation
      (by rw [hT₁]; exact ho)
    refine ⟨Λ, fun α X' => ?_, fun p α => hVanishing _ fun τ' => ?_, fun x X' hX' => ?_⟩
    · refine (hStepEstimate (Sum.inl α) X').trans ?_
      unfold ShuktaAnalyticData.projectiveComponentBoxSum ShuktaAnalyticData.boxGaloisLifts
      refine congrArg (finsetBoxFold Finset.univ) (funext fun τ' => ?_)
      rw [dif_pos (show (Sum.inl α, τ') ∈ restrictWitnessToImage from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
      exact congrFun (hOffsetSupportDisjointUnion α τ').choose_spec X'
    · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
    · rw [show Λ.part (Sum.inr x) X' = w.projectiveComponentBoxSum restrictWitnessToImage supportedStagePairs (Sum.inr x) X' from hStepEstimate _ X']
      unfold ShuktaAnalyticData.projectiveComponentBoxSum
      refine ⟨_, rfl, fun τ' => ?_⟩
      by_cases hm : (Sum.inr x, τ') ∈ restrictWitnessToImage
      · right
        simp only [dif_pos hm]
        exact ⟨(supportedStagePairs ⟨_, hm⟩).replication_bound X' hX', (hAuxiliaryProjectivePairApprox x τ').choose_spec X' hX'⟩
      · left
        simp only [dif_neg hm]
  have hCoordinateUniformOrCase : IsLocallyUniform (fun t γ => extendedSamples γ t) := DigitProbabilityLemmas.locally_uniform_fst_of_pair hScaledPowerMono
  have hunif : ∀ γ, IsLocallyUniform (extendedSamples γ) := (Shukta.DigitFiltrations.locally_uniform_pi_iff.mp hCoordinateUniformOrCase).1
  obtain ⟨hsplit, hCorrectionAdmissible, hAssembledNormFormula, -⟩ := IsFiniteStepPresentation.GradedSubspaceFamily.realization_split_norm_sq_eq stageRealization extendedSamples hCoordinateUniformOrCase
  have hfix := IsFiniteStepPresentation.GradedSubspaceFamily.aux_realization_fixed_of_factors stageRealization extendedSamples hCoordinateUniformOrCase Z hFunctionEquality
  choose y hy hy' using fun x => hAuxiliaryPartHasRationalApprox x (extendedSamples (Sum.inr x)) (hunif (Sum.inr x))
  have hBucketPayloadArrayEq : (finsetBoxFold Finset.univ fun i => stageRealization.part (Sum.inr i) (extendedSamples (Sum.inr i))) =
      finsetBoxFold Finset.univ fun i => finsetBoxFold Finset.univ (y i) := congrArg _ (funext hy)
  have hd := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  have hf := w.uniform_field_degree_estimates.hundred
  have h10 := h.scale_capacity_bound.2.2.2
  have hfc := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ w.fieldConstant) (by norm_num : 2 ≤ 10)
  have hlog := sc.digit_base_log_and_length_bounds
  have hT := sc.hundred_le_scale
  have hcard : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ sc.T ^ 4 := by
    have := h.card_a2
    have h' : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ Fintype.card (FrobeniusStageIndex κ Ps sc.n) := by
      exact_mod_cast Fintype.card_le_of_injective (Sum.inr : _ → FrobeniusStageIndex κ Ps sc.n) Sum.inr_injective
    nlinarith
  have hB : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 4 := by
    have := mul_le_mul (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2] : (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T) sc.depth_mul_log_endpoint_le
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (10000 : ℝ) ≤ sc.T ^ 2) (sq_nonneg sc.T)]
  have hl0 : 0 ≤ Real.log sc.Y := by linarith [hlog.2.1]
  have hCorrectionRationalApproximation := hLogErrorTermLe c (by omega) w sc sc₂ g cF y h.scale_capacity_bound hI hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, he₁ ▸ h.2⟩)
  have hOriginalPartsBoxSumEq : (finsetBoxFold Finset.univ fun α => stageRealization.part (Sum.inl α) (extendedSamples (Sum.inl α))) = w.boxGaloisLiftFamilies J X := by
    unfold ShuktaAnalyticData.boxGaloisLiftFamilies
    congr 1
    funext α
    rw [hinl α]
    exact hOriginalPartRealization α (X α)
  have hsq : radialNorm (finsetBoxFold Finset.univ fun i => stageRealization.part (Sum.inr i) (extendedSamples (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [hAssembledNormFormula]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) fun i _ => ?_).trans ?_
    · have := stageRealization.radial_norm_sq_eq_weighted_rank_sum (Sum.inr i) (extendedSamples (Sum.inr i)) (hunif (Sum.inr i))
      rwa [hI.1.2.1, hI.1.2.2.2.1] at this
    · rw [Finset.card_univ, nsmul_eq_mul]
      nlinarith [mul_le_mul hcard hB (by positivity) (by positivity)]
  refine ⟨{
    correctionSampleType := correctionSampleType
    Z := Z
    unitIntervalMeasure := hu
    BucketPayloadArray := (finsetBoxFold Finset.univ fun i => stageRealization.part (Sum.inr i) (extendedSamples (Sum.inr i)))
    replication_bound := hCorrectionAdmissible
    fix := hfix
    radial_norm_le_support_radius := ?_
    approx := hBucketPayloadArrayEq ▸ hCorrectionRationalApproximation
    extendedSamples := extendedSamples
    extended_samples_inl_eq := hinl
    aux_samples_factor_through_correction := hFunctionEquality
    extended_samples_uniform_with_side := hScaledPowerMono
    Λ := stageRealization
    realization_eq_original_box_correction := ?_
    terminal_stage_part_eq_zero := hStageRealizationRelation }⟩
  · exact (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  · rw [hsplit, hOriginalPartsBoxSumEq]

/-- Computes the local pairing of the corrected realization with side information against the weighted residue and side sample splice. -/
def frobeniusLocalPairing (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (a α)) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α))
    {Θ : κ → Type} (V : ∀ α, DigitSampleSpace → Θ α) (BucketPayloadArray : w.W.M.F) (s : κ → LiftedFiltration L → ℝ) (p : LiftedFiltration L) : ℝ :=
  (w.toPlaceEmbedding p).b ((w.boxGaloisLiftFamilies J X ⊞₂ BucketPayloadArray) ⊞₂ kernelPartitionFiltration w.W (fun o α => V α o))
    ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (fun α o => (p.1.ι (w.liftBasisVariable 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

/-- Sums the weighted residue and side-sample entropy costs and the scale-dependent Frobenius approximation errors. -/
def frobeniusPairingError (sc : DigitApproximationScales) (g : IsScaledIntegral) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → LiftedFiltration L → ℝ) (p : LiftedFiltration L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

/-- Splices the partitions obtained from the residue samples with the specified weights. -/
def residueSampleSplice (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  spliceConfig w.W (fun α o => p.1.ι (w.liftBasisVariable 1 (Y α) o)) t

/-- Reduces the integral lift of a modular basis sample at the selected lifted prime. -/
def reduceModularSample (p : LiftedFiltration L) {w : ShuktaAnalyticData L} {N : ℕ} (Z : DigitSampleSpace → modularBasisCoordinates w.D N) : DigitSampleSpace → primeFieldAlgClosure p.1.P :=
  fun o => p.1.ι (w.liftBasisVariable 1 Z o)

/-- Relates two component profiles by a unit depth drop in a specified window at one automorphism with unit weights and identical remaining boxes. -/
def IsProfileDropAtAutomorphism {g : IsScaledIntegral} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → StepBoxUnion g, (∀ τ', a (x, τ') = (A τ').prefixAggregate) ∧ (∀ τ', a (y, τ') = (B τ').prefixAggregate) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ IsUnitDepthDropOnWindow (A τ) (B τ) lo hi

/-- Embeds the weighted splice of selected residue samples into the local place. -/
def localResidueSplicePoint (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ ν : Type} [Fintype κ] {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.toPlaceEmbedding p).T.toShiftedLatticeSystem.X :=
  (w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (fun α => reduceModularSample p (X (pos α))) s)

/-- Splices the selected residue samples with the given weights in the reduced filtration system. -/
def fiberResidueSplice (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ ν : Type} [Fintype κ] {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  spliceConfig (w.A.res p.1.P) (fun α => reduceModularSample p (X (pos α))) t

open Classical in
/-- Adds the lifted auxiliary modular sample at each index hit by the selection map and keeps the other samples unchanged. -/
def shiftSelectedModularSamples (w : ShuktaAnalyticData L) {κ ν : Type} {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω) : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.translateBasisVariable 1 (X γ) (w.liftBasisVariable 1 (W h.choose)) else X γ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
-- <</REGION A13b>>

-- <<REGION B>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.IndependentSideSampleSplicing
open Shukta Shukta.DigitFiltrations MetricCone
/-- Combines two sample families into a single dependent family indexed by the disjoint sum. -/
def sumIndexedSampleFamily {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, DigitSampleSpace → Γ α) (V : ∀ α, DigitSampleSpace → Θ α) :
    ∀ j : κ ⊕ κ, DigitSampleSpace → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

/-- A uniform side family independent of the source sample combines with its derived uniform family into a jointly uniform sum-indexed family. -/
theorem uniform_sum_family_of_indep_side {Γ₁ : Type} {W₁ : DigitSampleSpace → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, DigitSampleSpace → Θ α} (hV : IsLocallyUniform fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, DigitSampleSpace → Γ α} (hE : ∀ α, IsDeterminedBy (E α) W₁)
    (hRestrictedFamilyUniform : IsIndependentDigitFamily E) : IsIndependentDigitFamily (sumIndexedSampleFamily E V) := by
  obtain ⟨hAuxiliaryCoordinateUniform, -⟩ := locally_uniform_pi_iff.mp hV
  have hFactoredInputIndep : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact hRestrictedFamilyUniform.1 α
    | inr α => exact (hAuxiliaryCoordinateUniform α).1
  · have hEventuallyLocal : (fun ω => ∀ j, sumIndexedSampleFamily E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      refine propext ⟨fun h => ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩, ?_⟩
      rintro ⟨h1, h2⟩ (α | α)
      exacts [congrFun h2 α, congrFun h1 α]
    have hCoordinateReductionMismatch : uniformEventProb (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, uniformEventProb (fun ω => E α ω = c (.inl α)) := by
      rw [← hRestrictedFamilyUniform.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have hSideTupleEventProb : uniformEventProb (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, uniformEventProb (fun ω => V α ω = c (.inr α)) := by
      have hBaseChangeRel : ∀ α, uniformEventProb (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (hAuxiliaryCoordinateUniform α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => hBaseChangeRel α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show uniformEventProb (fun ω => ∀ j, sumIndexedSampleFamily E V j ω = c j) = ∏ j, uniformEventProb (fun ω => sumIndexedSampleFamily E V j ω = c j)
    rw [hEventuallyLocal, hFactoredInputIndep.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, hSideTupleEventProb, hCoordinateReductionMismatch, mul_comm]
    rfl

/-- Each coordinate of the uniform side sample is independent of the joint sample of the base and all other side coordinates. -/
theorem side_coordinate_indep_rest {Γ₁ : Type} {W₁ : DigitSampleSpace → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, DigitSampleSpace → Θ α} (hV : IsLocallyUniform fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (commonRefinement W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : IsLocallyUniform (commonRefinement (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (locally_uniform_pair_iff.mp hsplit).2.2
  have h : Indep W₁ (commonRefinement (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (DigitProbabilityLemmas.determined_by_refl W₁)).symm
  exact (h.box_assoc_on_compatible_points h').2

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.IndependentSideSampleSplicing

namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

/-- Independent unit affine transformations of the modular digits leave their box sum with the parameter partition unchanged. -/
theorem digit_box_partition_affine_invariant {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (h1 : ∀ α, ∀ μ ∈ openDigitInterval p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : DigitSampleSpace → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : DigitSampleSpace → σ → ZMod (p ^ n)} (hE : IsLocallyUniform E)
    (hi : Indep E Z) :
    Cone.assembleDigitBox S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ kernelPartitionFiltration W Z =
      Cone.assembleDigitBox S n a E ⊞₂ kernelPartitionFiltration W Z := by
  classical
  obtain ⟨hPointwiseCompatibility, hi'⟩ := hi.shearTransform hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := box_shift_eq_of_le_scaled_partition (Cone.digit_box_replication_family S ha).eqv (Cone.digit_box_le_smul_partition S ha h1) hPointwiseCompatibility hi' fun d α => κ α d
  have hPiCoordMap : ∀ α, IsLocallyUniform fun ω => E ω α := fun α =>
    hE.comp (equal_fiber_sizes_of_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have hDigitAssemblyIdentity : Cone.assembleDigitBox S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.assembleDigitBox S n a E :=
    finset_box_fold_congr_on fun α _ => Cone.assemble_prime_power_unit_mul S (ha α) (u α) (hPiCoordMap α)
  rw [hDigitAssemblyIdentity, one_smul] at key
  exact key

end ShuktaAnalysis.Field

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

/-- The pairing after adjoining the side sample on both sides is bounded by the base pairing plus the sum of the weighted side log cardinalities. -/
theorem local_pairing_side_information_bound (p : LiftedFiltration L) {Γ₁ : Type} {W₁ : DigitSampleSpace → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, DigitSampleSpace → Θ α} (hV : IsLocallyUniform fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : IsNonpositiveOnFixedPoints Λ) (hBaseFiltrationFixedBySample : DigitFiltrations.IsFixedOverVariable W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, DigitSampleSpace → Γ α} (hE : ∀ α, IsDeterminedBy (E α) W₁) (hRestrictedFamilyUniform : IsIndependentDigitFamily E) (s : κ → ℝ≥0) :
    (w.toPlaceEmbedding p).b (Λ ⊞₂ kernelPartitionFiltration w.W fun o α => V α o)
        ((w.toPlaceEmbedding p).centeredFiltrationLift (ShuktaAnalysis.spliceConfig w.W (fun α => commonRefinement (E α) (V α)) s)) ≤
      (w.toPlaceEmbedding p).b Λ ((w.toPlaceEmbedding p).centeredFiltrationLift (ShuktaAnalysis.spliceConfig w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  refine le_trans (b := (w.toPlaceEmbedding p).b Λ ((w.toPlaceEmbedding p).centeredFiltrationLift (ShuktaAnalysis.spliceConfig w.W (fun α => commonRefinement (E α) (V α)) s)) + _) ?_ (add_le_add ?_ le_rfl)
  · haveI : w.W.IsDense := Ext.extended_filtered_system_is_dense w.toNumberFieldLocalShuktaData.toExt
    set z := ShuktaAnalysis.spliceConfig w.W (fun α => commonRefinement (E α) (V α)) s with hz
    obtain ⟨B, hSideSampleBlockRealization, hLiftComplementCompatibility⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hV hVW
    have htop : B.top w.W = kernelPartitionFiltration w.W (fun o α => V α o) := DigitBlock.Is.top (W := w.W) hSideSampleBlockRealization
    have hPreservedCondition : ValuedFiltration.IsOppositeFiltration (B.top w.W) (B.negateInput w.W) := FrobeniusPairingEstimates.block_top_and_opposite w.toNumberFieldLocalShuktaData B
    have hsum' : B.negateInput w.W ⊞₂ B.top w.W = 0 := by rw [cone_box_comm]; exact hPreservedCondition
    have hBlockTopFiniteSupport : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (B.top w.W) := htop ▸ finite_support_image_of_local_expansion hSideSampleBlockRealization.localExpansion
    have hBlockNegateFiniteSupport : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (B.negateInput w.W) := finite_support_image_negate_input B
    have hTopMomentZero : (B.top w.W).slopeMoment = 0 := hBlockTopFiniteSupport.slope_moment_zero
    have hNegatedTopMomentZero : (B.negateInput w.W).slopeMoment = 0 := hBlockNegateFiniteSupport.slope_moment_zero
    have hOffBlockCompatibility := FrobeniusPairingEstimates.embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData B hΛ (IsFixedOverVariable.complCoordPartition (W := w.W) hBaseFiltrationFixedBySample hLiftComplementCompatibility)
    have hx0 : (Λ ⊞₂ B.top w.W).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_box_add, hΛ.slopeMoment, hTopMomentZero, add_zero]
    have hxk : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (Λ ⊞₂ B.top w.W) :=
      FrobeniusPairingEstimates.block_compatible_box_add w.toNumberFieldLocalShuktaData B hOffBlockCompatibility.1 (ValuedFiltration.IsOppositeFiltration.is_split_along_opposite_left hPreservedCondition)
    have hip : conePairing (Λ ⊞₂ B.top w.W) (B.negateInput w.W) + conePairing (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
      have := (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hPreservedCondition _).1 hxk; linarith
    have hBaseCompatibilityBound := centered_box_lift_comparison (w.toPlaceEmbedding p) (x := Λ ⊞₂ B.top w.W) hx0 hNegatedTopMomentZero hTopMomentZero hsum'
      (hBlockNegateFiniteSupport.centered_lifts_opposite_of_finite_support (isometric_place_embedding_on_partitions _) p hBlockTopFiniteSupport) hip (GaussianPlaceApproximation.embedded_matrix_degree_defect_zero (w.toPlaceEmbedding p) z)
    rw [ValuedFiltration.IsOppositeFiltration.box_box_opposite_cancel hPreservedCondition hOffBlockCompatibility.1] at hBaseCompatibilityBound
    have hEachCoordinateLocal : ∀ α, Loc (E α) := fun α => hW₁.local_of_determined_by (hE α)
    have hFunctionEquality : ∀ α, IsDeterminedBy (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
    have hEncodingLocal : ∀ α, Loc (V α) := fun α => hV.1.local_of_determined_by (hFunctionEquality α)
    have hNormNonneg : z.slopeMoment = 0 := by
      rw [hz, ShuktaAnalysis.spliceConfig, digit_filtration_sum_compat]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [ValuedFiltration.slope_moment_smul, (finite_support_image_of_local_expansion (h := w.toNumberFieldLocalShuktaData) ((hEachCoordinateLocal α).commonRefinement (hEncodingLocal α))).slope_moment_zero, mul_zero]
    have hb := PlaceEmbeddingEquivariance.centered_pairing_le_place_pairing w.toNumberFieldLocalShuktaData p (B.negateInput w.W) z
    rw [center_eq_self_of_slope_moment_zero hNegatedTopMomentZero, center_eq_self_of_slope_moment_zero hNormNonneg] at hb
    have hSlopeFamilyProperties : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ conePairing (B.negateInput w.W) (kernelPartitionFiltration w.W (commonRefinement (E α) (V α))) := by
      intro α
      have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (hFunctionEquality α)
      rw [(partition_joint_eq_box_of_indep (W := w.W) hind).1]
      have h1 := pairing_sum_le_pairing_box (B.negateInput w.W) (kernelPartitionFiltration w.W (E α)) (kernelPartitionFiltration w.W (V α))
      have hPairingErrorIdentity : conePairing (B.negateInput w.W) (kernelPartitionFiltration w.W (E α)) = 0 :=
        (FrobeniusPairingEstimates.embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData B (finite_support_image_of_local_expansion (hEachCoordinateLocal α)).replication_bound
          (IsFixedOverVariable.complCoordPartition (W := w.W) ((partitionFiltration_fixed_by_stabilizer (W := w.W) (hEachCoordinateLocal α)).mono (hE α)) hLiftComplementCompatibility)).2.2
      have hPlaneRealization := FrobeniusPairingEstimates.block_compatible_of_finite_support w.toNumberFieldLocalShuktaData B (FiniteDigitModels.block_support_of_input_fixed (W := w.W) hSideSampleBlockRealization ((partitionFiltration_fixed_by_stabilizer (W := w.W) (hEncodingLocal α)).mono (hFunctionEquality α)))
      have hVs := (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hPreservedCondition _).1 hPlaneRealization
      have hSidePartitionPairingEqEntropy : conePairing (kernelPartitionFiltration w.W (V α)) (B.top w.W) = H (V α) := by
        rw [cone_pairing_comm, htop]; exact pairing_partition_of_factors_through hV.1 (hFunctionEquality α)
      have hH := ShuktaAnalysis.entropy_le_log_fintype_card (hEncodingLocal α)
      rw [cone_pairing_comm (B.negateInput w.W) (kernelPartitionFiltration w.W (V α))] at h1
      linarith
    have hUniformPointwiseBound : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ conePairing (B.negateInput w.W) z := by
      refine le_trans ?_ (DigitFiltrations.pairing_finset_box_fold (B.negateInput w.W) Finset.univ _)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun α _ => ?_
      rw [cone_pairing_smul_right]
      have := mul_le_mul_of_nonneg_left (hSlopeFamilyProperties α) (NNReal.coe_nonneg (s α))
      linarith
    rw [← htop]
    linarith
  · have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
    set Z' := IndependentSideSampleSplicing.sumIndexedSampleFamily E V with hZ'
    have hProfileCompatibility : IsIndependentDigitFamily Z' := IndependentSideSampleSplicing.uniform_sum_family_of_indep_side hV hVW hE hRestrictedFamilyUniform
    have hCompletedSubspaceMembership : ∀ j, Loc (Z' j) := hProfileCompatibility.1
    set selectedSideWeights : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
    have hSlopeFamilyProperties : ShuktaAnalysis.spliceConfig w.W (fun α => commonRefinement (E α) (V α)) s = ShuktaAnalysis.spliceConfig w.W Z' (selectedSideWeights Finset.univ) := by
      have hα : ∀ α, s α • kernelPartitionFiltration w.W (commonRefinement (E α) (V α)) =
          ShuktaAnalysis.spliceConfig w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
        intro α
        rw [ShuktaAnalysis.spliceConfig_smul]
        have h := ShuktaAnalysis.partFiltration2_pair_eq_spliceConfig w.W hProfileCompatibility hCompletedSubspaceMembership (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
        rw [← h]
        rfl
      unfold ShuktaAnalysis.spliceConfig
      rw [show (fun α => s α • kernelPartitionFiltration w.W (commonRefinement (E α) (V α))) = fun α =>
          ShuktaAnalysis.spliceConfig w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
      rw [ShuktaAnalysis.finsetBox_spliceConfig_eq_sum w.W hK hProfileCompatibility hCompletedSubspaceMembership]
      unfold ShuktaAnalysis.spliceConfig
      congr 2
      funext j
      rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
    have hEmptySideSpliceEqBase : ShuktaAnalysis.spliceConfig w.W E s = ShuktaAnalysis.spliceConfig w.W Z' (selectedSideWeights ∅) := by
      have hα : ∀ α, s α • kernelPartitionFiltration w.W (E α) = ShuktaAnalysis.spliceConfig w.W Z' (Pi.single (Sum.inl α) (s α)) := by
        intro α
        rw [ShuktaAnalysis.spliceConfig_single_eq_smul]
        rfl
      conv_lhs => unfold ShuktaAnalysis.spliceConfig
      rw [show (fun α => s α • kernelPartitionFiltration w.W (E α)) = fun α => ShuktaAnalysis.spliceConfig w.W Z' (Pi.single (Sum.inl α) (s α)) from
        funext hα]
      rw [ShuktaAnalysis.finsetBox_spliceConfig_eq_sum w.W hK hProfileCompatibility hCompletedSubspaceMembership]
      congr 1
      funext j
      rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
    rw [hSlopeFamilyProperties, hEmptySideSpliceEqBase]
    have hF0 : ∀ {Δ : Type} (integerCorrection : DigitSampleSpace → Δ), IsDeterminedBy W₁ integerCorrection → DigitFiltrations.IsFixedOverVariable integerCorrection (0 : w.W.M.F) := by
      intro Δ integerCorrection hW
      have h := DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (IsFixedOverVariable.mono (partitionFiltration_fixed_by_stabilizer (W := w.W) hW₁) hW) (0 : ℝ≥0)
      rwa [MetricCone.zero_smul'] at h
    have key : ∀ S : Finset κ, (w.toPlaceEmbedding p).b Λ ((w.toPlaceEmbedding p).centeredFiltrationLift (ShuktaAnalysis.spliceConfig w.W Z' (selectedSideWeights S))) ≤
        (w.toPlaceEmbedding p).b Λ ((w.toPlaceEmbedding p).centeredFiltrationLift (ShuktaAnalysis.spliceConfig w.W Z' (selectedSideWeights ∅))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact le_rfl
      | insert a S ha ih =>
        refine le_trans ?_ ih
        have hsplit : selectedSideWeights (insert a S) = selectedSideWeights S + Pi.single (Sum.inr a) (s a) := by
          funext j
          rcases j with β | β
          · simp [htS, Pi.single_apply]
          · by_cases hβ : β = a
            · subst hβ
              simp [htS, ha]
            · simp [htS, hβ, Pi.single_apply]
        rw [hsplit, ShuktaAnalysis.discrete_window_support_bound w.W hK hProfileCompatibility hCompletedSubspaceMembership, ShuktaAnalysis.spliceConfig_single_eq_smul]
        set integerCorrection : DigitSampleSpace → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := commonRefinement W₁ fun o β => V β.1 o with hReferenceIdentity
        have hW : IsDeterminedBy W₁ integerCorrection := fun o o' h => congrArg Prod.fst h
        have hind : Indep (V a) integerCorrection := IndependentSideSampleSplicing.side_coordinate_indep_rest hV hVW a
        have hPartitionPreservation : DigitFiltrations.IsFixedOverVariable integerCorrection (ShuktaAnalysis.spliceConfig w.W Z' (selectedSideWeights S)) := by
          unfold ShuktaAnalysis.spliceConfig
          refine FrobeniusPairingEstimates.AdmissibleBoxSums.partition_fixed_finset_box_sum w _ ?_
          intro j _
          rcases j with α | β
          · exact DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (IsFixedOverVariable.mono (partitionFiltration_fixed_by_stabilizer (W := w.W) (hCompletedSubspaceMembership (Sum.inl α)))
              fun o o' h => hE α o o' (congrArg Prod.fst h)) _
          · by_cases hβ : β ∈ S
            · have hSideCondition : β ≠ a := fun h => ha (h ▸ hβ)
              exact DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (IsFixedOverVariable.mono (partitionFiltration_fixed_by_stabilizer (W := w.W) (hCompletedSubspaceMembership (Sum.inr β)))
                fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, hSideCondition⟩) _
            · have h0 : selectedSideWeights S (Sum.inr β) = 0 := by simp [htS, hβ]
              rw [h0, MetricCone.zero_smul']
              exact hF0 integerCorrection hW
        have hSelectedSpliceAdmissible : IsNonpositiveOnFixedPoints (ShuktaAnalysis.spliceConfig w.W Z' (selectedSideWeights S)) := by
          unfold ShuktaAnalysis.spliceConfig
          exact FrobeniusPairingEstimates.AdmissibleBoxSums.admissible_finset_box_sum w _ fun j _ => (partitionFiltration_replication_bound (W := w.W) (hCompletedSubspaceMembership j)).smul _
        exact local_pairing_box_indep_le (isometric_place_embedding_on_partitions w.toNumberFieldLocalShuktaData) p ((locally_uniform_pi_iff.mp hV).1 a) hind hPartitionPreservation hSelectedSpliceAdmissible
          (IsFixedOverVariable.mono hBaseFiltrationFixedBySample hW) hΛ (s a)
    exact key Finset.univ

/-- Near minimizers for the original and approximately affine-transformed samples become close after adding the independent parameter partition to both. -/
theorem dist_box_near_minimizers_affine_le {sc : DigitApproximationScales} (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → DigitSampleSpace → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.HasCenteredDigitBoxLift sc a V x) (hx' : w.HasCenteredDigitBoxLift sc a V' x') {Δ : Type} [Fintype Δ] {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Loc Z) (hAuxiliaryInputUniform : IsLocallyUniform Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, uniformEventProb (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ kernelPartitionFiltration w.W Z) (x ⊞₂ kernelPartitionFiltration w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.mismatch_tolerance_pos
  have he := sc.entropy_drop_pos
  have hProjectionGoodPrimeEstimate : sc.ω.HasSmallExceptionalPrimeWeight (1 / 2) fun P =>
      dist (w.reducedSubspaceHom P x' ⊞₂ w.reducedSubspaceHom P (kernelPartitionFiltration w.W Z)) (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P (kernelPartitionFiltration w.W Z)) ≤ 2 * sc.e := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.CoordinateSubspace := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_supported_prime P hP
    have hPrimeGeSupportLower : sc.lo ≤ (P : ℝ) := (sc.has_bounded_filtration_support P hP).1
    obtain ⟨E, ⟨hJointUniformResidues, hJointInputFactorization⟩, hInputContextIndep⟩ := hE P hP
    have hInterpolationLevel : m < (P : ℕ) := by exact_mod_cast hml.trans_le hPrimeGeSupportLower
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm hInterpolationLevel)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.readIndexedCoordinate P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with hPointwiseCompatibility
    have hs₁ := Indep.shearTransform hJointUniformResidues hInputContextIndep fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.shearTransform hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have hFreshResidueUniform : IsLocallyUniform (fun o i => E' i o) := hs₂.1
    have hAffineDigitMismatchBound : ∀ α τ', uniformEventProb (fun o => E' (α, τ') o ≠ w.readIndexedCoordinate P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hJointInputFactorization α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.readIndexedCoordinate P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have statusFlagWeight : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.prime_power_residue_mul hSp, statusFlagWeight, w.prime_power_residue_natCast hSp, ← h1]
          simp only [hPointwiseCompatibility, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨hFreshResidueUniform, hAffineDigitMismatchBound⟩
    have d₂ := h₂ E ⟨hJointUniformResidues, fun α τ' => (hJointInputFactorization α τ').trans (by linarith)⟩
    have hcone : (finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E' i)) ⊞₂ kernelPartitionFiltration (w.A.res P) Z =
        (finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) ⊞₂ kernelPartitionFiltration (w.A.res P) Z := by
      have key := digit_box_partition_affine_invariant (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' hJointUniformResidues hInputContextIndep
      have hDerivedComparison := congrArg (w.core P).levelSliceRel key
      erw [(w.core P).core_map_box, (w.core P).core_map_box, (w.core P).core_map_partitionFiltration integerNodeProjectiveConv] at hDerivedComparison
      simp only [Cone.assembleDigitBox, ShuktaAnalysis.level_slice_finset_box_sum] at hDerivedComparison
      simp only [ShuktaAnalysis.ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]
      exact hDerivedComparison
    rw [w.reduced_subspace_hom_partition hSp integerNodeProjectiveConv]
    calc dist (w.reducedSubspaceHom P x' ⊞₂ kernelPartitionFiltration (w.A.res P) Z) (w.reducedSubspaceHom P x ⊞₂ kernelPartitionFiltration (w.A.res P) Z)
        ≤ dist (w.reducedSubspaceHom P x' ⊞₂ kernelPartitionFiltration (w.A.res P) Z)
            ((finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E' i)) ⊞₂ kernelPartitionFiltration (w.A.res P) Z) +
          dist ((finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E' i)) ⊞₂ kernelPartitionFiltration (w.A.res P) Z)
            (w.reducedSubspaceHom P x ⊞₂ kernelPartitionFiltration (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_box_le_sum_dist _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_box_le_sum_dist _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_scale sc.scale_le_size_bound
  have he1 : sc.e ≤ 1 := le_trans sc.error_le_scale_bound (by rw [div_le_one (by linarith [sc.hundred_le_scale])]; linarith [sc.hundred_le_scale])
  have hUniformConstantNonneg : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hF0 : (kernelPartitionFiltration w.W Z).slopeMoment = 0 := (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local integerNodeProjectiveConv)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqSqrtG : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFirstEntropyBound : H Z ≤ √sc.G ^ 2 := by rw [hSqSqrtG]; exact (ShuktaAnalysis.entropy_le_log_fintype_card integerNodeProjectiveConv).trans hH
  have hFa := scaled_comparison_norm_le w integerNodeProjectiveConv hsq he he1 hFirstEntropyBound
  rw [hSqSqrtG] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.dist_box_le_of_prime_weight_dist_box sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg hUniformConstantNonneg (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) hUniformConstantNonneg]) hProjectionGoodPrimeEstimate
  linarith

theorem HasCenteredDigitBoxLift.of_reindexing {sc : DigitApproximationScales} (hω : w.HasFiniteSupportBound sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i)) {V : ν → DigitSampleSpace → 𝓞 L} {x : w.W.M.F} (h : w.HasCenteredDigitBoxLift sc a V x) :
    w.HasCenteredDigitBoxLift sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨hJointUniformResidues, hCoordinateReductionMismatch⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have hPointwiseCompatibility : IsLocallyUniform fun o k => E (e'.symm k) o := IsLocallyUniform.of_reindexing (by convert hJointUniformResidues) e'.symm.injective
  have hp' : ∀ α τ', uniformEventProb (fun o => E (e'.symm (α, τ')) o ≠ w.readIndexedCoordinate P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := hCoordinateReductionMismatch (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert hPointwiseCompatibility, hp'⟩
  have hb := ShuktaAnalysis.ShiftedStepProfiles.finset_box_specialFiber_reindex w.toRationalShuktaData P sc.n e' hs hPointwiseCompatibility
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (finsetBoxFold Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (e.symm i.1, i.2)) (E i)) =
      finsetBoxFold Finset.univ fun k => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.reducedSubspaceHom P x)) hb').le.trans hd

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
-- <</REGION B>>

-- <<REGION C>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPairingComparison
open Shukta Shukta.DigitFiltrations MetricCone

open Classical in
/-- The assembled Frobenius data give the local preliminary pairing estimates at the selected lifted place. -/
theorem frobenius_pairing_preparatory_bounds {c c₂ cF : ℕ} (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ)
    (hC : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps) (p : LiftedFiltration L) :
    letI := U.lv.stageModulusNeZero
    frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.stageModulusNeZero
  have hu := locally_uniform_pair_iff.mp U.lv.extended_samples_uniform_with_side
  have hW := locally_uniform_pi_iff.mp hu.1
  have hFunctionEquality : ∀ γ, IsDeterminedBy (U.lv.extendedSamples γ) (fun o γ' => U.lv.extendedSamples γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : IsNonpositiveOnFixedPoints (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) :=
    AdmissibleBoxSums.admissible_finset_box_sum w _ fun γ _ => U.lv.Λ.replication_bound γ _ (hW.1 γ)
  have hBaseFiltrationFixedBySample : DigitFiltrations.IsFixedOverVariable (fun o γ' => U.lv.extendedSamples γ' o) (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) :=
    AdmissibleBoxSums.partition_fixed_finset_box_sum w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (hFunctionEquality γ)
  have hE : ∀ α, IsDeterminedBy (fun o => p.1.ι (w.liftBasisVariable 1 (X α) o)) (fun o γ' => U.lv.extendedSamples γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.extendedSamples (Sum.inl α) o = U.lv.extendedSamples (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.extended_samples_inl_eq] at h2
    simp only [ShuktaAnalyticData.liftBasisVariable, h1]
  have hRestrictedFamilyUniform : IsIndependentDigitFamily (fun α o => p.1.ι (w.liftBasisVariable 1 (X α) o)) := by
    refine ShuktaAnalysis.IsIndependentDigitFamily.of_coordwise_factors (locally_uniform_pi_iff.mp hC.unitIntervalMeasure).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [ShuktaAnalyticData.liftBasisVariable, h1]
  have key := ShuktaAnalyticData.local_pairing_side_information_bound w p hu.1.1 hu.2.1 hu.2.2.symm hΛ hBaseFiltrationFixedBySample hE hRestrictedFamilyUniform (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold frobeniusLocalPairing residueSampleSplice
  rw [← U.lv.realization_eq_original_box_correction]
  exact key

open Classical in
/-- The place pairing against a scaled residue splice is at most the scaled fiber pairing plus twice the centered norm. -/
theorem local_residue_splice_pairing_upper (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (primeWeightCap : ℝ≥0)
    (hst : s = primeWeightCap • t) :
    (w.toPlaceEmbedding p).b y ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p X s)) ≤
      primeWeightCap * conePairing (w.reduceFiltration p y) (spliceConfig (w.A.res p.1.P) (fun α => reduceModularSample p (X α)) t) + 2 * radialNorm y.centerBySlopeMoment := by
  have hU := locally_uniform_pi_iff.mp hX
  have hL : ∀ α, Loc (reduceModularSample p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x)
  have hC : IsIndependentDigitFamily fun α => reduceModularSample p (X α) := jointly_indep_comp hU.2 fun _ x => p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x)
  have hs : residueSampleSplice w p X s = primeWeightCap • residueSampleSplice w p X t := by
    rw [hst]
    exact spliceConfig_smul w.W primeWeightCap t
  have hReductionComparison : w.reduceFiltration p (residueSampleSplice w p X t) = spliceConfig (w.A.res p.1.P) (fun α => reduceModularSample p (X α)) t :=
    exists_scaled_lift_of_error_bound w p hC hL t
  have hm : (spliceConfig (w.A.res p.1.P) (fun α => reduceModularSample p (X α)) t).slopeMoment = 0 :=
    SpliceCentering.splice_config_mean_eq_zero _ hL t
  have hTotalValuationComparison : Shukta.totalValuation ((w.A.res p.1.P).M.Sub Unit) = 1 := RankedSubspaceSystem.total_valuation_eq_total_mass.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (ShuktaAnalysis.Field.PrimeLocalScalarExtension.local_pairing_le_reduced_centered (w.res p) y (residueSampleSplice w p X t) primeWeightCap).trans (le_of_eq ?_)
  change primeWeightCap * conePairing (w.reduceFiltration p y).centerBySlopeMoment (w.reduceFiltration p (residueSampleSplice w p X t)).centerBySlopeMoment + 2 * radialNorm y.centerBySlopeMoment = _
  rw [hReductionComparison, ValuedFiltration.centered_innerProd_eq_sub_means hTotalValuationComparison, hm, mul_zero, sub_zero]

/-- If every residue is fixed by the prime power map, the residue quotient has cardinality equal to the underlying prime. -/
theorem residue_quotient_card_eq_prime (p : LiftedFiltration L) (h : ∀ a : 𝓞 L, p.1.ι a = p.1.ι a ^ (p.1.P : ℕ)) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) := by
  classical
  obtain ⟨⟨P, ι⟩, _⟩ := p
  dsimp only at h ⊢
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [Nat.card_congr (RingHom.quotientKerEquivRange ι).toEquiv]
  set f : Polynomial (primeFieldAlgClosure P) := Polynomial.X ^ (P : ℕ) - Polynomial.X with hf
  have hNonnegOrNonzero : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (primeFieldAlgClosure P) P.2.one_lt
  have hsub : (ι.range : Set (primeFieldAlgClosure P)) ⊆ (f.roots.toFinset : Set (primeFieldAlgClosure P)) := by
    rintro _ ⟨a, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hNonnegOrNonzero, Polynomial.IsRoot.def, hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact (h a).symm
  have hfin : (ι.range : Set (primeFieldAlgClosure P)).Finite := (Finset.finite_toSet _).subset hsub
  apply le_antisymm
  · calc Nat.card ι.range = Nat.card (ι.range : Set (primeFieldAlgClosure P)) := rfl
      _ ≤ Nat.card (f.roots.toFinset : Set (primeFieldAlgClosure P)) := Nat.card_mono (Finset.finite_toSet _) hsub
      _ = f.roots.toFinset.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = P := FiniteField.X_pow_card_sub_X_natDegree_eq (primeFieldAlgClosure P) P.2.one_lt
  · have hinj : Function.Injective (ZMod.castHom (dvd_refl (P : ℕ)) (primeFieldAlgClosure P)) :=
      (ZMod.castHom _ _).injective
    have hrange : Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (primeFieldAlgClosure P)) ⊆ (ι.range : Set (primeFieldAlgClosure P)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨((n.val : ℕ) : 𝓞 L), ?_⟩
      rw [map_natCast, ZMod.castHom_apply, ZMod.natCast_val]
    calc (P : ℕ) = Nat.card (ZMod (P : ℕ)) := (Nat.card_zmod _).symm
      _ = Nat.card (Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (primeFieldAlgClosure P))) :=
        (Nat.card_range_of_injective hinj).symm
      _ ≤ Nat.card (ι.range : Set (primeFieldAlgClosure P)) := Nat.card_mono hfin hrange

theorem card_mul_linear_norm_le_scale_pow {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (hScalarNeZero : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have hTopTimeX : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have hPolynomialOverheadBound : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
/-- The assembled data satisfy the Frobenius local pairing bound in the identity automorphism case. -/
theorem frobenius_pairing_bound_of_identity : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s → σ = 1 →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero;
      radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.stageModulusNeZero
  have hU : IsLocallyUniform (fun o γ => U.lv.extendedSamples γ o) :=
    IsLocallyUniform.joint_uniform_fst (E := fun o γ => U.lv.extendedSamples γ o) (E' := fun o α => V α o) U.lv.extended_samples_uniform_with_side
  obtain ⟨hUniformStageMarginals, hI⟩ := locally_uniform_pi_iff.mp hU
  have hComponentEstimates : ∀ γ, IsNonpositiveOnFixedPoints (U.lv.Λ.part γ (U.lv.extendedSamples γ)) ∧ IsFixedOverVariable (U.lv.extendedSamples γ) (U.lv.Λ.part γ (U.lv.extendedSamples γ)) :=
    fun γ => ⟨U.lv.Λ.replication_bound γ _ (hUniformStageMarginals γ), U.lv.Λ.fix γ _ (hUniformStageMarginals γ)⟩
  have hsum : radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ^ 2 = ∑ γ, radialNorm (U.lv.Λ.part γ (U.lv.extendedSamples γ)) ^ 2 :=
    (ShuktaAnalysis.Field.GaloisShuktaAnalysis.box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hI hComponentEstimates hComponentEstimates).2.1
  have hScaleDominatesReference := sc.hundred_le_scale
  have data_const_le_T : w.fieldConstant ^ 10 ≤ sc.T := hyp.scale_capacity_bound.2.2.2
  have hHundredLeAnalyticConstant := w.uniform_field_degree_estimates.hundred
  have hDegCardLeConst := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  have hDenominatorCondition : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hRequiredLowerEstimate : (1 : ℝ) ≤ w.fieldConstant := by linarith
  have hPolynomialOrImageBound : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.fieldConstant ^ 4 := pow_le_pow_left₀ hDenominatorCondition hDegCardLeConst 4
      _ ≤ w.fieldConstant ^ 10 := pow_le_pow_right₀ hRequiredLowerEstimate (by norm_num)
      _ ≤ sc.T := data_const_le_T
  have hcard := hyp.card_a2
  have hStepEstimate : ∀ γ, radialNorm (U.lv.Λ.part γ (U.lv.extendedSamples γ)) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.radial_norm_sq_eq_weighted_rank_sum γ _ (hUniformStageMarginals γ)
    rw [U.inner.1.2.1, U.inner.1.2.2.2.1] at h
    nlinarith [sc.depth_mul_log_endpoint_le, sq_nonneg (Fintype.card w.D : ℝ)]
  rw [hsum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun γ _ => hStepEstimate γ).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  exact card_mul_linear_norm_le_scale_pow hScaleDominatesReference (by positivity) hPolynomialOrImageBound (Nat.cast_nonneg _) hcard

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPairingComparison

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison
open Shukta Shukta.DigitFiltrations MetricCone

/-- Collects the profile, norm, uniformity, selection, divisibility, and modulus bounds for shifting selected modular samples. -/
structure IsFrobeniusShiftInput {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {realizationError : ℝ}
    (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω) : Prop where
  realization_error_le_inv_pow_five : realizationError ≤ (sc.T ^ 5)⁻¹
  stage_profiles_admissible : K.AreFrobeniusProfilesAdmissible coordinateModuli a
  card : (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4
  base_modular_samples_uniform : IsLocallyUniform (fun o γ => X γ o)
  realization_norm_sq_le_outer_pow : radialNorm (Λ.toRealCoordinates X) ^ 2 ≤ comparisonBase ^ 6
  inj : Function.Injective pos
  joint_shift_samples_uniform : IsLocallyUniform (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : liftedRationalPrime p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * coordinateModuli (pos α) / 4

/-- Identifies reduced filtrations expressible as finite weighted box sums of partitions determined by the auxiliary sample. -/
def IsAuxiliaryFiberBoxSum (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} {ω : ℕ} (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → modularBasisCoordinates w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = finsetBoxFold Finset.univ fun i => s i • kernelPartitionFiltration (w.A.res p.1.P) (fun o => f i fun α => W α o)

/-- A finite coordinate renaming realizes the selected modular shifts, fixes the auxiliary samples, and supplies disjointness witnesses for the associated blocks. -/
theorem exists_renaming_of_modular_shift {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) :
    ∃ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) ∧ (∀ α, renameDigits k (W α) = W α) ∧
      sourceBlock.Is (fun o α => X (pos α) o) ∧ reverseMap.Is (fun o α => W α o) ∧ reverseMap.IsLocalOffBlock (fun o γ => X γ o) ∧
      sourceBlock.IsLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨hFirstMarginalUniform, hAuxiliaryTupleUniform, hInputSideIndep⟩ := locally_uniform_pair_iff.mp hG.joint_shift_samples_uniform
  let e : (κ → modularBasisCoordinates w.D ω) → (∀ γ, modularBasisCoordinates w.D (coordinateModuli γ)) ≃ (∀ γ, modularBasisCoordinates w.D (coordinateModuli γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli γ) (liftModularBasisVector (w.binaryFormBasisPolynomial 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, hCastLower, hCastUpper⟩ := exists_rename_by_dependent_equiv hG.base_modular_samples_uniform hInputSideIndep e
  have hNodeCountLeX : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ := by
    intro γ
    funext o
    have h1 : renameDigits k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun hCastLower o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold shiftSelectedModularSamples
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold shiftSelectedModularSamples
      rw [dif_neg h]
      rfl
  have hRenamingFixesAuxiliarySamples : ∀ α, renameDigits k (W α) = W α := fun α => funext fun o => congrFun (congrFun hCastUpper o) α
  let sp : ((∀ γ, modularBasisCoordinates w.D (coordinateModuli γ)) × (κ → modularBasisCoordinates w.D ω)) ≃
      ((∀ α, modularBasisCoordinates w.D (coordinateModuli (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, modularBasisCoordinates w.D (coordinateModuli γ.1)) ×
        (κ → modularBasisCoordinates w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => modularBasisCoordinates w.D (coordinateModuli γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => modularBasisCoordinates w.D (coordinateModuli γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : IsLocallyUniform (commonRefinement (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hG.joint_shift_samples_uniform sp
  obtain ⟨hSelectedPairUniform, -, hSelectedTupleIndepComplement⟩ := locally_uniform_pair_iff.mp hu
  obtain ⟨sourceBlock, hBX, hSelectedBlockAwayFromComplement⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hSelectedPairUniform hSelectedTupleIndepComplement
  obtain ⟨reverseMap, hBlockRealizesInput, hAuxiliaryBlockAwayFromBase⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hAuxiliaryTupleUniform hInputSideIndep.symm
  exact ⟨k, sourceBlock, reverseMap, hNodeCountLeX, hRenamingFixesAuxiliarySamples, hBX, hBlockRealizesInput, hAuxiliaryBlockAwayFromBase, hSelectedBlockAwayFromComplement⟩

theorem block_top_and_dual_are_paired {K : Type} [Field K] (W : FilteredSubspaceSystem K) (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) := by
  show B.top W ⊞₂ B.negateInput W = 0
  rw [cone_box_comm]
  exact FiniteDigitModels.block_complement_box_top_zero B

/-- Convolution preserves compatibility with the top and dual filtrations of a block. -/
theorem block_compatible_box {K : Type} [Field K] (W : FilteredSubspaceSystem K) (B : DigitBlock) {y y' : W.M.F}
    (hy : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y) (hy' : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y') :
    ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) (y ⊞₂ y') :=
  (block_top_and_dual_are_paired W B).is_split_along_box hy hy'

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.AuxiliaryBlockOrthogonality
open Shukta Shukta.DigitFiltrations MetricCone

theorem compatible_finset_box_sum {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Ξ oppositeFiltration : W.M.F} (hOppositeFiltrations : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (u i)) : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (finsetBoxFold s u) := by
  apply ValuedFiltration.IsOppositeFiltration.mem_parallel_set_of_pairing_add_nonneg hOppositeFiltrations
  have h₁ := pairing_finset_box_fold Ξ s u
  have h₂ := pairing_finset_box_fold oppositeFiltration s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing oppositeFiltration (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [cone_pairing_comm Ξ, cone_pairing_comm oppositeFiltration]; exact ValuedFiltration.IsOppositeFiltration.to_param_constraints hOppositeFiltrations (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [cone_pairing_comm (finsetBoxFold s u) Ξ, cone_pairing_comm (finsetBoxFold s u) oppositeFiltration]
  linarith

theorem reduced_block_facts {w : ShuktaAnalyticData L} (p : LiftedFiltration L) {Γ : Type} {E : DigitSampleSpace → Γ} {B : DigitBlock} (hB : B.Is E) {y : w.W.M.F}
    (hy : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) y) :
    ValuedFiltration.IsSplitAlongFiltration (B.top (w.A.res p.1.P)) (B.negateInput (w.A.res p.1.P)) (w.reduceFiltration p y) ∧
      conePairing (w.reduceFiltration p y) (B.top (w.A.res p.1.P)) = conePairing y (B.top w.W) := by
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hu : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (B.top w.W) := by
    rw [hB.top]; exact finite_support_image_of_local_expansion hB.localExpansion
  have h := reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p hu (finite_support_image_negate_input B) (DigitBlock.opposite_pairs B)
    (DigitBlock.opposite_pairs B) hy (by simpa using reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p B 1)
  rw [reduce_block_top_eq, reduce_block_opposite_eq] at h
  exact ⟨h.1, h.2.1⟩

/-- Under the Frobenius shift hypotheses, the reduced realization is compatible with the opposite pair associated to the auxiliary sample block. -/
theorem reduced_realization_aux_compatible (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α => X (pos α) o) → reverseMap.Is (fun o α => W α o) → reverseMap.IsLocalOffBlock (fun o γ => X γ o) →
      sourceBlock.IsLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ValuedFiltration.IsSplitAlongFiltration (reverseMap.top (w.A.res p.1.P)) (reverseMap.negateInput (w.A.res p.1.P)) (w.reduceFiltration p (Λ.toRealCoordinates X)) := by
  refine ⟨0, fun c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap _ _ _ hB hA _ => ?_⟩
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hfix : IsFixedOverVariable (fun o γ => X γ o) (Λ.toRealCoordinates X) :=
    AdmissibleBoxSums.partition_fixed_finset_box_sum w _ fun γ _ => (Λ.fix γ (X γ) ((locally_uniform_pi_iff.1 hG.base_modular_samples_uniform).1 γ)).mono fun o o' h => congrFun h γ
  exact (reduced_block_facts p hB (DigitBlock.compatible_of_generated_away_block (hfix.complCoordPartition hA))).1

/-- Under the Frobenius shift hypotheses, the reduced realization has zero pairing with the top of the auxiliary sample block. -/
theorem reduced_realization_aux_pairing_zero (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α => X (pos α) o) → reverseMap.Is (fun o α => W α o) → reverseMap.IsLocalOffBlock (fun o γ => X γ o) →
      sourceBlock.IsLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (reverseMap.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, fun c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap _ _ _ hB hA _ => ?_⟩
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hfix : IsFixedOverVariable (fun o γ => X γ o) (Λ.toRealCoordinates X) :=
    AdmissibleBoxSums.partition_fixed_finset_box_sum w _ fun γ _ => (Λ.fix γ (X γ) ((locally_uniform_pi_iff.1 hG.base_modular_samples_uniform).1 γ)).mono fun o o' h => congrFun h γ
  rw [(reduced_block_facts p hB (DigitBlock.compatible_of_generated_away_block (hfix.complCoordPartition hA))).2, hB.top]
  exact (pairing_joint_full_of_indep (ShiftedDigitProjections.indep_of_joint_local_uniform hG.joint_shift_samples_uniform) hfix).2

/-- The perturbing action sends the reduced weight realization to the reduction of the realization on the perturbed samples. -/
theorem smul_reduce_eq_reduce_perturbed (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α => X (pos α) o) → reverseMap.Is (fun o α => W α o) → reverseMap.IsLocalOffBlock (fun o γ => X γ o) →
      sourceBlock.IsLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      k • w.reduceFiltration p (Λ.toRealCoordinates X) = w.reduceFiltration p (Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W)) := by
  classical
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap hNodeCountLeX hRenamingFixesAuxiliarySamples _ _ _ _
  have hSeqDefectEq : ∀ γ, IsLocallyUniform (X γ) := (locally_uniform_pi_iff.mp hG.base_modular_samples_uniform).1
  have statusFlagWeight : k • Λ.toRealCoordinates X = Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W) := by
    simp only [ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates, smul_finset_box_fold]
    congr 1
    funext γ
    rw [Λ.eqv γ k (X γ) (hSeqDefectEq γ), hNodeCountLeX γ]
  rw [← statusFlagWeight, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq]

/-- The reduced weight realization is compatible with the top and dual filtrations of the selected source block. -/
theorem reduced_realization_source_compatible (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α => X (pos α) o) → reverseMap.Is (fun o α => W α o) → reverseMap.IsLocalOffBlock (fun o γ => X γ o) →
      sourceBlock.IsLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ValuedFiltration.IsSplitAlongFiltration (sourceBlock.top (w.A.res p.1.P)) (sourceBlock.negateInput (w.A.res p.1.P)) (w.reduceFiltration p (Λ.toRealCoordinates X)) := by
  refine ⟨0, fun c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap _ _ hBX _ _ hSelectedBlockAwayFromComplement => ?_⟩
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hU : ∀ γ, IsLocallyUniform (X γ) := (locally_uniform_pi_iff.1 hG.base_modular_samples_uniform).1
  apply (reduced_block_facts p hBX ?_).1
  refine compatible_finset_box_sum (block_top_and_opposite w.toNumberFieldLocalShuktaData sourceBlock) _ fun γ _ => ?_
  by_cases hγ : γ ∈ Set.range pos
  · obtain ⟨α, rfl⟩ := hγ
    have hfix : DigitFiltrations.IsFixedOverVariable (fun o α' => X (pos α') o) (Λ.part (pos α) (X (pos α))) :=
      (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h α
    exact block_compatible_of_finite_support w.toNumberFieldLocalShuktaData sourceBlock (FiniteDigitModels.block_support_of_input_fixed hBX hfix)
  · have hfix : DigitFiltrations.IsFixedOverVariable (fun o => ((fun γ' : {γ // γ ∉ Set.range pos} => X γ'.1 o), fun α => W α o))
        (Λ.part γ (X γ)) :=
      (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun (congrArg Prod.fst h) ⟨γ, hγ⟩
    exact (embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData sourceBlock (Λ.replication_bound _ _ (hU _)) (hfix.complCoordPartition hSelectedBlockAwayFromComplement)).1

/-- The reduced weight realization has nonnegative cone pairing with every admissible complement to the auxiliary samples. -/
theorem reduced_pairing_complement_nonneg (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α => X (pos α) o) → reverseMap.Is (fun o α => W α o) → reverseMap.IsLocalOffBlock (fun o γ => X γ o) →
      sourceBlock.IsLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ∀ C, IsAuxiliaryFiberBoxSum w p W C → 0 ≤ conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap _ _ _ hBlockRealizesInput _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.extended_filtered_system_is_dense w.toNumberFieldLocalShuktaData.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set coordinateBlockData : DigitSampleSpace → ∀ γ, modularBasisCoordinates w.D (coordinateModuli γ) := fun o γ => X γ o with hNextXBudgetLe
  set ValuationLaurentAlgebra : DigitSampleSpace → κ → modularBasisCoordinates w.D ω := fun o α => W α o with hCompatibilityWitness
  have hFamilyCompatibility : Indep coordinateBlockData ValuationLaurentAlgebra := IsLocallyUniform.indep_generated_of_disjoint_supports (E := coordinateBlockData) (E' := ValuationLaurentAlgebra) hG.joint_shift_samples_uniform
  have hU : ∀ γ, IsLocallyUniform (X γ) := fun γ => ((locally_uniform_pi_iff (E := X)).mp hG.base_modular_samples_uniform).1 γ
  set y := Λ.toRealCoordinates X with hy
  have hPointFixedByStabilizer : DigitFiltrations.IsFixedOverVariable coordinateBlockData y := by
    rw [hy]; unfold ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates
    exact AdmissibleBoxSums.partition_fixed_finset_box_sum w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have hJointSideVariableLocal : Loc ValuationLaurentAlgebra := DigitBlock.Is.localExpansion hBlockRealizesInput
  have hPointwiseTermControl : ∀ i, 0 ≤ conePairing (w.reduceFiltration p y) (kernelPartitionFiltration (w.A.res p.1.P) fun o => f i (ValuationLaurentAlgebra o)) := by
    intro i
    have hI : Indep coordinateBlockData (fun o => f i (ValuationLaurentAlgebra o)) :=
      hFamilyCompatibility.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : conePairing y (kernelPartitionFiltration w.W fun o => f i (ValuationLaurentAlgebra o)) = 0 := (pairing_joint_full_of_indep (W := w.W) hI hPointFixedByStabilizer).2
    have hle : conePairing y (kernelPartitionFiltration w.W fun o => f i (ValuationLaurentAlgebra o)) ≤
        conePairing (w.toNumberFieldLocalShuktaData.reduceFiltration p y) (w.toNumberFieldLocalShuktaData.reduceFiltration p (kernelPartitionFiltration w.W fun o => f i (ValuationLaurentAlgebra o))) :=
      (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ (fun S => (w.toNumberFieldLocalShuktaData.res p).reduction_preserves_rank S) (w.toNumberFieldLocalShuktaData.res p).red_top_eq_top _ _).1
    have hloc : Loc fun o => f i (ValuationLaurentAlgebra o) := hJointSideVariableLocal.comp (f i)
    rw [ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (DigitFiltrations.pairing_finset_box_fold (w.reduceFiltration p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [MetricCone.cone_pairing_smul_right]
  exact mul_nonneg (s i).2 (hPointwiseTermControl i)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.AuxiliaryBlockOrthogonality
-- <</REGION C>>

-- <<REGION D1>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ModularShearBounds
open Shukta Shukta.DigitFiltrations MetricCone

/-- Bounds the coordinates of a multiplied modular lift in the binary-form basis in terms of the multiplier's house. -/
theorem abs_repr_mul_lift_le_basis_house (w : ShuktaAnalyticData L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ} (hu : NumberField.house (u : L) ≤ H)
    (x : modularBasisCoordinates w.D q) (i : w.D) :
    (|((w.binaryFormBasisPolynomial 1).repr (u * liftModularBasisVector (w.binaryFormBasisPolynomial 1) x) i : ℝ)|) ≤ w.fieldConstant ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.uniform_field_degree_estimates.house
  have hc0 : 0 < w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  set y : 𝓞 L := liftModularBasisVector (w.binaryFormBasisPolynomial 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.fieldConstant * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.binaryFormBasisPolynomial 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, liftModularBasisVector, Module.Basis.repr_sum_self, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (x j)).le
    calc ∑ j, (|((w.binaryFormBasisPolynomial 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have hOriginOrSign : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.binaryFormBasisPolynomial 1).repr (u * y) i : ℝ)|) ≤ w.fieldConstant * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.fieldConstant * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.fieldConstant * (H * (w.fieldConstant * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 hOriginOrSign (hu0.trans hu)) hc0.le
    _ = w.fieldConstant ^ 2 * Fintype.card w.D * H * q := by ring

/-- For a sufficiently large exponent, the probability that a bounded shear wraps in the modular lift is at most inverse T to power 901. -/
theorem exists_shear_wrap_prob_le_inv_pow : ∃ c₃ : ℕ, ∀ c : ℕ, c₃ ≤ c → ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
      (u : 𝓞 L), NumberField.house (u : L) ≤ sc.T ^ 62 →
      uniformEventProb (fun o => w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o => u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
        w.liftBasisVariable 1 shearProfileData.X o + u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  refine ⟨1000, ?_⟩
  intro c hc w sc g hR σ₀ σ₁ _ _ _ _ FirstLabelType SecondLabelType _ _ _ _ N _ coordinateModuli _ shearProfileData u hu
  have hT := sc.hundred_le_scale
  have hTargetNonzero : 0 < sc.T := by linarith
  have hSummationOrLowerBound : 1 ≤ sc.T := by linarith
  have data_const_le_T : w.fieldConstant ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := shearProfileData.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hFieldConstantSqLeT := (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le hSummationOrLowerBound data_const_le_T).2
  set q : ℕ := coordinateModuli (.inr shearProfileData.j) with hq
  set r : ℝ := w.fieldConstant ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basisCoeffMaxAbs (w.binaryFormBasisPolynomial 1) (u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basisCoeffMaxAbs
    refine Finset.sup_le fun i _ => ?_
    have h := abs_repr_mul_lift_le_basis_house w u hu (shearProfileData.U (.inr shearProfileData.j) o) i
    have h' : (((w.binaryFormBasisPolynomial 1).repr (u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : IsLocallyUniform (commonRefinement shearProfileData.X fun o => (shearProfileData.T₀ o, shearProfileData.T₁ o)) := shearProfileData.unitIntervalMeasure
  have hi : Indep shearProfileData.X fun o => u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o := by
    refine DigitProbability.indep_of_right_factor h.indep_generated_of_disjoint_supports fun o o' hPairEq => ?_
    have h1 : shearProfileData.T₁ o = shearProfileData.T₁ o' := congrArg Prod.snd hPairEq
    have h2 := shearProfileData.inr_factors_through_T1 shearProfileData.j o o' h1
    simp only [ShuktaAnalyticData.liftBasisVariable, h2]
  refine (prob_lift_translate_ne_add_le (w.binaryFormBasisPolynomial 1) h.joint_uniform_fst hi hB).trans ?_
  have hN := shearProfileData.base_modulus_N_bounds.1
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hLowerEndpoint : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.fieldConstant ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) hSummationOrLowerBound
      _ = sc.T ^ 65 * q := by ring
  have hOneLeScaledModulus : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSummationOrLowerBound) hLowerEndpoint
  have hScaleCompareLongRatio : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ hSummationOrLowerBound (by omega)
  rw [div_le_iff₀ hPositiveNormOrScale, inv_mul_eq_div, le_div_iff₀ hScaleCompareLongRatio]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ModularShearBounds

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.BoundedResidueRepresentatives
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem exists_bounded_residue_representatives (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := UniformDegreeEstimates.binary_form_basis_height_bound w.uniform_field_degree_estimates 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, hHouseEstimate, hneg⟩ := FrobeniusPairingEstimates.exists_bounded_residue_representatives _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := residue_norm_prime_pow_and_degree p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have hOneLeComparisonBase : (1 : ℝ) ≤ comparisonBase := le_trans (by norm_num) K.outer_scale_ge_hundred
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hBlockFactorEq := K.prime_pow_basis_card_le_scale
  have hRepresentativeCardFormula : (Fintype.card C : ℝ) ≤ comparisonBase := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ idealNormPrimeLog L p.1.P p.1.residueKernelIdeal := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ idealNormPrimeLog L p.1.P p.1.residueKernelIdeal ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ comparisonBase := hBlockFactorEq
  have hProfileLeT : comparisonBase ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ hOneLeComparisonBase (by norm_num)
  have hBasisCardPos : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have hDifferenceDegreeLe : ((p.1.P : ℕ) : ℝ) ≤ comparisonBase := (le_self_pow₀ hP1 (by omega)).trans hBlockFactorEq
  have hc1 : 1 ≤ w.fieldConstant := hb.one_le
  have hErrorScaleNonneg : w.fieldConstant ^ 5 ≤ comparisonBase :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.field_constant_le_scale
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans hRepresentativeCardFormula hProfileLeT, residue_frobenius_comp_injective p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have hUpperThresholdRelation : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have statusFlagWeight : ul v = (n : 𝓞 L) := by
      rw [← hUpperThresholdRelation] at h
      exact MulAction.injective σ h
    have := hneg v n statusFlagWeight
    omega
  · intro v
    have hTargetNonzero : (0 : ℝ) ≤ comparisonBase := le_trans zero_le_one hOneLeComparisonBase
    calc NumberField.house (ul v : L) ≤ w.fieldConstant ^ 5 * ((p.1.P : ℕ) : ℝ) := hHouseEstimate v
      _ ≤ comparisonBase * comparisonBase := mul_le_mul hErrorScaleNonneg hDifferenceDegreeLe (by positivity) hTargetNonzero
      _ = comparisonBase ^ 2 := by ring
      _ ≤ comparisonBase ^ (30 * 62) := pow_le_pow_right₀ hOneLeComparisonBase (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.BoundedResidueRepresentatives

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ProfileWindowSelection
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem gridLevel_mono (g : IsScaledIntegral) {i j : ℕ} (h : i ≤ j) : scaledGridLevel g i ≤ scaledGridLevel g j := by
  unfold scaledGridLevel
  apply mul_le_mul_of_nonneg_left _ g.base_scale_pos.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.log_step_pos.le

theorem grid_level_add_eq_mul_exp (g : IsScaledIntegral) (i k : ℕ) : scaledGridLevel g (i + k) = scaledGridLevel g i * Real.exp (k * g.η) := by
  unfold scaledGridLevel
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

/-- Assigns height one on a half-open interval of grid indices and height zero elsewhere. -/
def intervalStepHeights (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem prefix_aggregate_of_interval_steps (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (unitWeightStepBox g (intervalStepHeights i₀ i₁)).prefixAggregate = g.intervalBlockDigitProfile i₀ i₁ := by
  funext m μ
  simp only [StepBoxUnion.prefixAggregate, unitWeightStepBox, IsScaledIntegral.intervalBlockDigitProfile, one_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    have hsub : Finset.Ico i₀ i₁ ⊆ Finset.range g.K := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [intervalStepHeights, hi]
    · intro i _ hi
      simp [intervalStepHeights, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < intervalStepHeights i₀ i₁ i := by
      unfold intervalStepHeights
      split_ifs <;> omega
    simp [this]

theorem prefix_aggregate_of_zero_steps (g : IsScaledIntegral) : (unitWeightStepBox g fun _ => 0).prefixAggregate = 0 := by
  funext m μ
  simp [StepBoxUnion.prefixAggregate, unitWeightStepBox]

theorem exists_lattice_sup_representative (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      IsProfileDropAtAutomorphism (g := g) (ShuktaAnalyticData.extendSingleAutomorphismProfiles (Sum.inl : κ → κ ⊕ Unit) σ fun α => residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  have hLogarithmicWidthBound : g.η ≤ 1 := le_trans g.log_step_le_one_fiftieth (by norm_num)
  have hComparisonBaseGeHundred := K.outer_scale_ge_hundred
  have hT := sc.hundred_le_scale
  have hP2 : (2 : ℝ) ≤ (liftedRationalPrime p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := residue_degree_pos_and_card_eq (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (prime_mem_residue_hom_ker p.1.ι)
  have hfd : liftedResidueDegree p ≤ Fintype.card w.D := by
    rw [w.card_basis_index_eq_finrank]
    exact (residue_norm_prime_pow_and_degree p).2.2
  have hf' : 0 < liftedResidueDegree p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (liftedRationalPrime p : ℝ) * inverseFrobeniusExponent p := by
    rw [hcard]
    unfold inverseFrobeniusExponent
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have hQHeightPos : 1 ≤ inverseFrobeniusExponent p := one_le_pow₀ (by linarith)
  have hLevelGadgetBounds : inverseFrobeniusExponent p ≤ comparisonBase :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.prime_pow_basis_card_le_scale
  have hExpGridEtaLe : Real.exp g.η ≤ comparisonBase := by
    linarith [Real.exp_le_exp.mpr hLogarithmicWidthBound, Real.exp_one_lt_d9]
  have hStrictThresholdCondition : g.β * comparisonBase * comparisonBase ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := inverseFrobeniusExponent p with hQ
  set iU := residueWindowEnd g a Q with hiU
  have hUpperIndexLeGridSize : iU ≤ g.K := K.residue_window_end_le_grid α₀
  have hWindowLowerEq : scaledGridLevel g (a + 1) = scaledGridLevel g a * Real.exp g.η := by
    rw [grid_level_add_eq_mul_exp]; simp
  have hGridLevelLeSucc : scaledGridLevel g a ≤ scaledGridLevel g (a + 1) := gridLevel_mono g (Nat.le_succ a)
  have hSupportingCondition : 0 < scaledGridLevel g a := by unfold scaledGridLevel; positivity
  have hPositiveMultiplicity : 0 < scaledGridLevel g (a + 1) := by unfold scaledGridLevel; positivity
  have htop : scaledGridLevel g iU ≤ scaledGridLevel g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold residueWindowEnd; omega
    refine le_trans (gridLevel_mono g h1) ?_
    rw [grid_level_add_eq_mul_exp]
    apply mul_le_mul_of_nonneg_left _ hSupportingCondition.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQHeightPos) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨scaledGridLevel g (a + 1), max (scaledGridLevel g (a + 1)) (scaledGridLevel g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold scaledGridLevel
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [hWindowLowerEq]
      calc scaledGridLevel g a * Real.exp g.η ≤ g.β * comparisonBase * comparisonBase := by
            apply mul_le_mul (K.anchor_level_le_scaled_beta α₀) hExpGridEtaLe (Real.exp_pos _).le (by positivity)
        _ ≤ _ := hStrictThresholdCondition
    · calc scaledGridLevel g a * Q ≤ g.β * comparisonBase * comparisonBase := by
            apply mul_le_mul (K.anchor_level_le_scaled_beta α₀) hLevelGadgetBounds (by linarith) (by positivity)
        _ ≤ _ := hStrictThresholdCondition
  · rw [div_le_iff₀ hPositiveMultiplicity, hq]
    have hSummationOrLowerBound : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (liftedRationalPrime p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (liftedRationalPrime p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc scaledGridLevel g a * Q ≤ scaledGridLevel g (a + 1) * Q := mul_le_mul_of_nonneg_right hGridLevelLeSucc (by linarith)
        _ ≤ scaledGridLevel g (a + 1) * ((liftedRationalPrime p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ hPositiveMultiplicity.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then unitWeightStepBox g (intervalStepHeights (a + 1) iU) else unitWeightStepBox g fun _ => 0,
      fun _ => unitWeightStepBox g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, if_true]
        rw [Sum.inl_injective.extend_apply, prefix_aggregate_of_interval_steps g hUpperIndexLeGridSize]
        rfl
      · simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, h, if_false, prefix_aggregate_of_zero_steps]
    · intro τ'
      simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, prefix_aggregate_of_zero_steps]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [unitWeightStepBox]
    · intro i
      simp only [if_true, unitWeightStepBox]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold intervalStepHeights; split_ifs <;> omega
      · intro hSideCondition
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact hSideCondition (by simp [intervalStepHeights, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨gridLevel_mono g hi.1, ?_⟩
        exact le_trans (gridLevel_mono g hi.2) (le_trans htop (le_max_right _ _))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ProfileWindowSelection

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.PlacedProfileAdmissibility
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

/-- Placing the binary profiles in the left summand yields an admissible weight family for admissible coordinate moduli. -/
theorem admissible_placed_profiles_inl (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (coordinateModuli : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.IsFrobeniusModulus (coordinateModuli γ)) :
    K.AreFrobeniusProfilesAdmissible coordinateModuli (ShuktaAnalyticData.extendSingleAutomorphismProfiles (Sum.inl : κ → κ ⊕ Unit) σ fun α => residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) := by
  classical
  have hP : (1 : ℝ) ≤ (liftedRationalPrime p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hQHeightPos : (1 : ℝ) ≤ inverseFrobeniusExponent p := one_le_pow₀ hP
  have hVanishing : IsBoundedDecreasingDigitProfile sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.IsLogGridStepProfile (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles]
  split_ifs with h
  · rcases x with α | u
    · rw [Sum.inl_injective.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := residue_window_profile_bounds g (K.iA α) hQHeightPos
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.one_le_digit_depth hm')⟩,
        FrobeniusPrimeConstruction.interval_profile_on_grid_of_end_le g (K.residue_window_end_le_grid α), hle⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      exact hVanishing
  · exact hVanishing

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.PlacedProfileAdmissibility
-- <</REGION D1>>

-- <<REGION D2>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.PerturbationPreparations
open Shukta Shukta.DigitFiltrations MetricCone

/-- The modulus capacity bound ensures that the prime-power digit ratio fits the error budget and that the prime power fits the modulus. -/
theorem prime_power_ratio_le_quarter_error {d : ℕ} {P n c cF : ℕ} {Y β T τ comparisonBase Q : ℝ} (hP2 : 2 ≤ P) (hWindowBaseLtPrime : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (hComparisonBaseGeHundred : 100 ≤ comparisonBase) (hT : T = comparisonBase ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (log_node_abs_le_sq : (d : ℝ) * Real.log Q ≤ comparisonBase) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have hHundredLeTime : 100 * comparisonBase ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ comparisonBase := by linarith
    have : comparisonBase ^ 2 ≤ comparisonBase ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by nlinarith
  have hScalePowLeBeta : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ hSummationOrLowerBound hc
    simpa using this.trans hβ
  have hStrictNondegeneracy : 0 < β := by linarith
  have hBetaMulScaleGeOne : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hBetaMulScaleGeOne (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hOneLePrimePow : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have hYPowLower : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 hWindowBaseLtPrime n
  have hQHeightPos : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul hYPowLower hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have hLevelGadgetBounds : β * T ≤ Q := by nlinarith
  have hEvaluationScalePos : 0 < Q := by linarith
  have hLogLargeModulusBound : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le hEvaluationScalePos]
    have := Real.exp_one_lt_d9
    nlinarith
  have hDenominatorCondition : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ comparisonBase := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ hEvaluationScalePos]
  have hInverseBetaLeTolerance : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ hStrictNondegeneracy.le
    rwa [inv_mul_cancel₀ hStrictNondegeneracy.ne'] at this
  have hWeightNonneg : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have hPrimePowerNonneg : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ comparisonBase * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd hPrimePowerNonneg
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) hPrimePowerNonneg
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) hPrimePowerNonneg) hInverseBetaLeTolerance
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left hQHeightPos (by linarith)

/-- For sufficiently large exponents, each selected prime admits approximating digit samples independent of the auxiliary samples. -/
theorem exists_indep_prime_digit_samples : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun γ => w.liftBasisVariable 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.CoordinateSubspace := K.scale_capacity_bound.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨hYStrict, hCardNatPos, hEvaluationComponentIdentity, hTimeIndexBound, -⟩ := K.projective_scale_parameters_eq
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / coordinateModuli γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ coordinateModuli γ := by
    intro γ
    obtain ⟨-, hS, log_node_abs_le_sq⟩ := hG.stage_profiles_admissible.2 γ
    rw [hCardNatPos, hEvaluationComponentIdentity, hTimeIndexBound] at hS
    have hScaleIntegralRegime := prime_power_ratio_le_quarter_error P.prop.two_le
      (sc.has_bounded_filtration_support P hP).2 hc (hc.trans hcF) K.outer_scale_ge_hundred K.T_eq K.scale_capacity_bound.1.2.2.2.1 K.scale_capacity_bound.1.1.2 hS log_node_abs_le_sq
    refine ⟨by push_cast; exact hScaleIntegralRegime.1, ?_⟩
    exact_mod_cast hScaleIntegralRegime.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have hInputSideIndep : Indep (fun o γ => X γ o) (fun o α => W α o) := ShiftedDigitProjections.indep_of_joint_local_uniform hG.joint_shift_samples_uniform
  have hJointSideVariableLocal : Loc (fun o α => W α o) := hG.joint_shift_samples_uniform.1.comp Prod.snd
  obtain ⟨F, quotientSample, hFirstCodeUniform, hFamilyCompatibility, hpr⟩ := locally_uniform_of_interval_shear (σ := ν) (m := m) (fun _ => w.binaryFormBasisPolynomial 1)
    (q := coordinateModuli) (X := X) hG.base_modular_samples_uniform hJointSideVariableLocal hInputSideIndep (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → modularBasisCoordinates w.D m × (w.D → Fin (coordinateModuli γ / m))) ≃
      (ν → modularBasisCoordinates w.D m) × ((γ : ν) → (w.D → Fin (coordinateModuli γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hNodeFrameOrNormIdentity := Shukta.DigitFiltrations.DigitProbabilityLemmas.locally_uniform_comp_equiv hFirstCodeUniform e2
  have hF : IsLocallyUniform fun o (u : ν) => F u o :=
    Shukta.DigitFiltrations.DigitProbabilityLemmas.locally_uniform_fst_of_pair (E' := fun o (u : ν) => quotientSample u o) hNodeFrameOrNormIdentity
  let conjugateResidueHoms : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primePowerResidueHom P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms) := w.bijective_coordinate_prime_galois_eval hSp sc.n
  refine ⟨fun i o => evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert joint_uniform_residue_coordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms hbij hF
  · have hrd : ∀ a, w.readIndexedCoordinate P sc.n a = w.primePowerResidueHom P hSp sc.n a := fun a => by rw [ShuktaAnalyticData.readIndexedCoordinate, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.readIndexedCoordinate P sc.n (τ' • a) = conjugateResidueHoms τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X α o) =
        liftModularBasisVector (w.binaryFormBasisPolynomial 1) (F α o) + (m : ℤ) • ∑ j, ((quotientSample α o j : ℕ) : ℤ) • w.binaryFormBasisPolynomial 1 j →
        evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F α o) τ' = w.readIndexedCoordinate P sc.n (τ' • w.liftBasisVariable 1 (X α) o) := by
      intro o ho
      rw [hg, ShuktaAnalyticData.liftBasisVariable, ho, map_add, map_zsmul, indep_focus_of_reassociated_coords]
      simp only [evalResidueCoordinates, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc uniformEventProb (fun o => evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F α o) τ' ≠ w.readIndexedCoordinate P sc.n (τ' • w.liftBasisVariable 1 (X α) o))
        ≤ uniformEventProb (fun o => liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X α o) ≠
            liftModularBasisVector (w.binaryFormBasisPolynomial 1) (F α o) + (m : ℤ) • ∑ j, ((quotientSample α o j : ℕ) : ℤ) • w.binaryFormBasisPolynomial 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / coordinateModuli α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono hFamilyCompatibility (fun o o' h => ?_) (Shukta.DigitFiltrations.DigitProbabilityLemmas.determined_by_refl _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem coordinateBasisVectors : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    w.HasFiniteSupportBound sc.ω ∧ w.fieldConstant ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ IsLocallyUniform (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → modularBasisCoordinates w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, hScaleCapacityHyp⟩, hTruncImgMemLattice⟩ := K.scale_capacity_bound
  obtain ⟨_, hTripleDivisorWindow, hAnalyticConstantPowBound⟩ := hTruncImgMemLattice
  obtain ⟨_, _, hScalePowLeBeta, hScalePowLeLo, -⟩ := hScaleCapacityHyp
  have hT := sc.hundred_le_scale
  have hComparisonBaseGeHundred := K.outer_scale_ge_hundred
  refine ⟨hTripleDivisorWindow.prime_support_in_coordinates, ?_, ?_, ?_, ?_, ?_⟩
  · exact (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le (by linarith) hAnalyticConstantPowBound).1
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans hScalePowLeBeta)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans hScalePowLeLo)
  · exact Loc.comp hG.joint_shift_samples_uniform.1 Prod.snd
  · exact IsLocallyUniform.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.joint_shift_samples_uniform
  · have hTopPowFourLeG : comparisonBase ^ 2 ≤ sc.G := by
      have h2 : comparisonBase ^ 2 ≤ comparisonBase ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.scale_le_size_bound
      rw [K.T_eq] at h3
      linarith
    have hRequiredSideCondition : (0 : ℝ) ≤ sc.G := (sq_nonneg comparisonBase).trans hTopPowFourLeG
    have hcard : (Fintype.card (κ → modularBasisCoordinates w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact hRequiredSideCondition
    · have hProfileOrScaleIdentity : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have hLogAuxiliaryModulusNonneg : 0 ≤ Real.log ω :=  Real.log_nonneg hProfileOrScaleIdentity
      obtain ⟨hWeightNonnegative, -, hLogModLeT⟩ := hG.stage_profiles_admissible.2 (pos α)
      have hStageModulusControl := hG.side α
      have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        refine sc.mismatch_le_error_ratio_pow.trans (pow_le_one₀ (div_nonneg sc.entropy_drop_pos.le hTargetNonzero.le) ?_)
        rw [div_le_one hTargetNonzero]
        linarith [sc.error_le_scale_bound, (div_le_one hTargetNonzero).2 (by linarith : (1 : ℝ) ≤ sc.T)]
      have hEvaluationScalePos : (0 : ℝ) < coordinateModuli (pos α) := by exact_mod_cast Nat.pos_of_ne_zero hWeightNonnegative
      have hDenominatorCondition : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ comparisonBase := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have hDerivedBoundOrVanishing : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have hAuxiliaryModulusLeSelected : (ω : ℝ) ≤ coordinateModuli (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) hEvaluationScalePos.le,
              mul_nonneg (sub_nonneg.2  hDerivedBoundOrVanishing) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (coordinateModuli (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hAuxiliaryModulusLeSelected) hDenominatorCondition
            _ ≤ comparisonBase := hLogModLeT
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ comparisonBase * comparisonBase :=
            mul_le_mul K.card hdl (mul_nonneg hDenominatorCondition hLogAuxiliaryModulusNonneg) (by linarith)
        _ = comparisonBase ^ 2 := by ring
        _ ≤ sc.G := hTopPowFourLeG

theorem reduce_filtration_smul (w : ShuktaAnalyticData L) (p : LiftedFiltration L) (g : DigitRenamingGroup) (y : w.W.M.F) :
    w.reduceFiltration p (g • y) = g • w.reduceFiltration p y := by
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration w.W, FilteredSubspaceSystem.smul_eq_act_on_filtration (w.A.res p.1.P)]
  exact NumberFieldLocalShuktaData.reduceFiltration_dist_eq w.toNumberFieldLocalShuktaData p g y

/-- Filtrations supported on disjoint index sets have zero cone pairing. -/
theorem cone_pairing_eq_zero_of_disjoint_support (w : ShuktaAnalyticData L) {I I' : Finset RichIndex} {y : w.W.M.F} {x : IndexedPartitionFiltration RichIndex}
    (hy : IsFixedOffCoordinates I y) (hx : x.IsSupportedFiltration I') (hxp : x.HasFiniteFiltrationSupport) (hd : Disjoint I I') : conePairing y (w.W.F x) = 0 := by
  haveI := w.toExt.extended_filtered_system_is_dense
  rw [cone_pairing_comm]
  exact pairing_eq_zero_of_disjoint_support (W := w.W) hd.symm (admissible_realization_replication_bound hxp) (supported_realization_of_supported_input hx) hy

/-- After reduction, filtrations supported on disjoint index sets have nonpositive cone pairing. -/
theorem reduced_pairing_nonpos_of_disjoint (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {I I' : Finset RichIndex} {y : w.W.M.F} {x : IndexedPartitionFiltration RichIndex}
    (hy : IsFixedOffCoordinates I y) (hx : x.IsSupportedFiltration I') (hxp : x.HasFiniteFiltrationSupport) (hd : Disjoint I I') :
    conePairing ((w.A.res p.1.P).F x) (w.reduceFiltration p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := exists_fresh_disjoint_copy_sequence hd ∅
  have hfix : ∀ i, σ i • w.reduceFiltration p y = w.reduceFiltration p y := by
    intro i
    rw [← reduce_filtration_smul w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (IsDigitBlockSwap.renaming (hc.is_convergent_basis_average i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.of_filtration_steps i)).symm
  have hip : ∀ i, conePairing (σ i • (w.A.res p.1.P).F x) (w.reduceFiltration p y) = conePairing ((w.A.res p.1.P).F x) (w.reduceFiltration p y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_preserves_inner]
  have hc' : IsDisjointBlockCopySequence ∅ I' σ J :=
    { base_disjoint_source := Finset.disjoint_empty_left _
      is_convergent_basis_average := hc.is_convergent_basis_average
      of_filtration_steps := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.of_filtration_steps k)
      disjoint_base_supports := hc.disjoint_base_supports }
  refine nonpos_of_linear_le_sqrt (D := radialNorm ((w.A.res p.1.P).F x) * radialNorm (w.reduceFiltration p y)) fun N hN => ?_
  have hsum := sum_pairing_le_partial_convolution (fun i => σ i • (w.A.res p.1.P).F x) N (w.reduceFiltration p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [partial_convolution_eq_finite_box] at hsum
  have hn := norm_renamed_box_fold_le (X := (w.A.res p.1.P).M.F) hc' (admissible_realization_replication_bound (W := w.A.res p.1.P) hxp)
    (supported_realization_of_supported_input (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * conePairing ((w.A.res p.1.P).F x) (w.reduceFiltration p y)
      ≤ conePairing (MetricCone.iteratedBoxSum (fun i => σ i • (w.A.res p.1.P).F x) N) (w.reduceFiltration p y) := hsum
    _ ≤ radialNorm (MetricCone.iteratedBoxSum (fun i => σ i • (w.A.res p.1.P).F x) N) * radialNorm (w.reduceFiltration p y) :=
        (le_abs_self _).trans (abs_cone_pairing_le_mul_norm _ _)
    _ ≤ radialNorm ((w.A.res p.1.P).F x) * √N * radialNorm (w.reduceFiltration p y) := by
      rw [← digit_iterated_box_sum_eq_metric]
      exact mul_le_mul_of_nonneg_right hn (by unfold radialNorm; exact dist_nonneg)
    _ = radialNorm ((w.A.res p.1.P).F x) * radialNorm (w.reduceFiltration p y) * √N := by ring

/-- Reduction commutes with convolution when the two factors have zero cone pairing before and after reduction. -/
theorem reduce_box_of_pairing_eq_zero (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {y z : w.W.M.F} (h0 : conePairing y z = 0)
    (h1 : conePairing (w.reduceFiltration p y) (w.reduceFiltration p z) = 0) : w.reduceFiltration p (y ⊞₂ z) = w.reduceFiltration p y ⊞₂ w.reduceFiltration p z := by
  have hdist : dist (w.reduceFiltration p y) (w.reduceFiltration p z) = dist y z := by
    have h2 : dist (w.reduceFiltration p y) (w.reduceFiltration p z) ^ 2 = dist y z ^ 2 := by
      rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, (NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData p y).2, (NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.reduceFiltration p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using NumberFieldLocalShuktaData.reduceFiltration_inner_eq w.toNumberFieldLocalShuktaData p a b
  exact map_box_of_smul_and_dist_preserved hlip (fun a u => (w.res p).reduceFiltration_box_eq a u) hdist

theorem reduce_box_indep_partition (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {Γ Δ : Type} {movedBoxCoordinate : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} {y : w.W.M.F}
    (hy : DigitFiltrations.IsFixedOverVariable movedBoxCoordinate y) (hc : y.slopeMoment = 0) (hind : Indep movedBoxCoordinate Z) (integerNodeProjectiveConv : Loc Z) :
    w.reduceFiltration p (y ⊞₂ kernelPartitionFiltration w.W Z) = w.reduceFiltration p y ⊞₂ kernelPartitionFiltration (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := StabilizerProjection.exists_disjoint_support_realization hind
  have hActedSampleLocal : Loc (renameDigits g Z) := ⟨I', hW'⟩
  have hon : (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g Z))).IsSupportedFiltration I' := IndexedPartitionFiltration.isSupported_stepFiltration (DigitFiltrations.depends_on_iff_kernel_support.1 hW')
  have hConcatenatedDefectFormula : (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g Z))).HasFiniteFiltrationSupport := kernel_partition_admissible_of_local hActedSampleLocal
  have hCopySupportControl : IsFixedOffCoordinates I (g • y) := by
    intro h I'' hRenamingOnPairSupport hdisj
    have hConjugateFixesSample : renameDigits (g⁻¹ * h * g) movedBoxCoordinate = movedBoxCoordinate := by
      rw [DigitProjectionLemmas.rename_digits_mul, DigitProjectionLemmas.rename_digits_mul, DigitFiltrations.Renaming.rename_eq_of_disjoint_support hRenamingOnPairSupport hdisj.symm hX,
        DigitProjectionLemmas.rename_digits_inv_mul_cancel]
    have := hy (g⁻¹ * h * g) hConjugateFixesSample
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : conePairing (g • y) (w.W.F (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g Z)))) = 0 := cone_pairing_eq_zero_of_disjoint_support w hCopySupportControl hon hConcatenatedDefectFormula hd
  have h0 : conePairing (w.reduceFiltration p (g • y)) ((w.A.res p.1.P).F (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [cone_pairing_comm]
      exact reduced_pairing_nonpos_of_disjoint w p hCopySupportControl hon hConcatenatedDefectFormula hd
    · have := (w.res p).reduceFiltration_norm_eq (g • y) (w.W.F (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g Z))))
      change conePairing _ _ ≤ conePairing (w.reduceFiltration p _) (w.reduceFiltration p _) at this
      rwa [hq, NumberFieldLocalShuktaData.reduce_realized_filtration w.toNumberFieldLocalShuktaData p _ hConcatenatedDefectFormula] at this
  have hReductionComparison : w.reduceFiltration p (kernelPartitionFiltration w.W (renameDigits g Z)) = kernelPartitionFiltration (w.A.res p.1.P) (renameDigits g Z) := rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hActedSampleLocal
  have key : w.reduceFiltration p (g • y ⊞₂ kernelPartitionFiltration w.W (renameDigits g Z)) = w.reduceFiltration p (g • y) ⊞₂ kernelPartitionFiltration (w.A.res p.1.P) (renameDigits g Z) := by
    rw [reduce_box_of_pairing_eq_zero w p ?_ ?_, hReductionComparison]
    · simpa only [kernelPartitionFiltration] using hq
    · rw [hReductionComparison]
      simpa only [kernelPartitionFiltration] using h0
  have hChangeOfBasisEq : ∀ {K : Type} [Field K] (V : FilteredSubspaceSystem K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ kernelPartitionFiltration V (renameDigits g Z)) = u ⊞₂ kernelPartitionFiltration V Z := by
    intro K _ V u
    rw [← smul_partitionFiltration g integerNodeProjectiveConv, FilteredSubspaceSystem.smul_eq_act_on_filtration V g⁻¹, FilteredSubspaceSystem.filtration_action_box]
    simp only [← FilteredSubspaceSystem.smul_eq_act_on_filtration, inv_smul_smul]
  rw [← hChangeOfBasisEq w.W y, reduce_filtration_smul w p, key, reduce_filtration_smul w p, hChangeOfBasisEq (w.A.res p.1.P)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.PerturbationPreparations

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ZeroWeightPairingBounds
open Shukta Shukta.DigitFiltrations MetricCone

theorem radial_norm_finset_box_le_sum (w : ShuktaAnalyticData L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    radialNorm (finsetBoxFold s u) ≤ ∑ i ∈ s, radialNorm (u i) := by
  unfold finsetBoxFold
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (HasIteratedValuationContraction.projection_comparison_le _ _).trans (add_le_add le_rfl ih)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ZeroWeightPairingBounds

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.SpliceComplements
open Shukta Shukta.DigitFiltrations MetricCone
section SpliceReindexing

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}

/-- Repeating independent local partition coordinates in a splice preserves the filtration when the weights sum to the original weight on each fiber. -/
theorem splice_reindex_eq_of_fiber_sum [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    spliceConfig W (fun i => Z (f i)) u = spliceConfig W Z t := by
  classical
  obtain ⟨c⟩ := nonempty_core_of_nontrivial_field hK W
  obtain ⟨𝒦, hCone, hmem⟩ := exists_flatSubcone_of_indep_partition W c integerNodeProjectiveConv hL
  rw [← levelSliceRel_spliceConfig W c (fun i => hL (f i)), ← levelSliceRel_spliceConfig W c hL]
  congr 1
  refine hCone.ext (ShuktaAnalysis.finset_box_fold_mem_cone hCone _ fun i => hCone.smul _ _ (hmem (f i)))
    (ShuktaAnalysis.finset_box_fold_mem_cone hCone _ fun j => hCone.smul _ _ (hmem j)) fun z hz => ?_
  rw [conePairing_spliceConfig_eq_sum c.W' hCone (fun i => hmem (f i)) hz, conePairing_spliceConfig_eq_sum c.W' hCone hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * conePairing z (kernelPartitionFiltration c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end SpliceReindexing

/-- Assigns one coordinate type to the left copy of the index type and another to the right copy. -/
def SumCoordinateTypes (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

/-- Provides the finite-type instance for each branch of the sum-indexed coordinate types. -/
instance SumCoordinateTypes.sumCoordinateFintype (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (SumCoordinateTypes κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

/-- Extracts the first or second component at the specified sum index using the given product equivalence. -/
def splitProductCoordinate {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → SumCoordinateTypes κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def surjectiveKernelEquiv {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, SumCoordinateTypes κ A B j where
  toFun x j := splitProductCoordinate e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [splitProductCoordinate]
  right_inv y := funext fun j => by cases j <;> simp [splitProductCoordinate]

/-- A splice with weights at most one admits a complement in the auxiliary block with a lower bound on its pairing. -/
theorem exists_splice_complement_with_pairing {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) {k : DigitRenamingGroup} {sourceBlock reverseMap : DigitBlock}
    (hk : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) (hRenamingFixesAuxiliarySamples : ∀ α, renameDigits k (W α) = W α)
    (hBX : sourceBlock.Is (fun o α => X (pos α) o)) (hBlockRealizesInput : reverseMap.Is (fun o α => W α o))
    (hAuxBlockAwayFromAllBase : reverseMap.IsLocalOffBlock (fun o γ => X γ o))
    (hSelectedBlockAwayFromComplement : sourceBlock.IsLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, IsAuxiliaryFiberBoxSum w p W C ∧ spliceConfig (w.A.res p.1.P) (fun α => reduceModularSample p (W α)) t ⊞₂ C = reverseMap.top (w.A.res p.1.P) ∧
      radialNorm (reverseMap.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        conePairing (reverseMap.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : primeFieldAlgClosure p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (primeFieldAlgClosure p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := ModularLiftReduction.exists_modular_residue_product_equiv (w.binaryFormBasisPolynomial 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, DigitSampleSpace → SumCoordinateTypes κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => splitProductCoordinate e j (fun α => W α o) with hComparisonObjectDef
  have hAuxiliaryLiftBound : IsLocallyUniform (fun o α => W α o) := DigitProbabilityLemmas.locally_uniform_snd_of_pair hG.joint_shift_samples_uniform
  have hAuxiliaryInputUniform : IsLocallyUniform (fun o j => Z j o) := DigitProbabilityLemmas.locally_uniform_comp_equiv hAuxiliaryLiftBound (surjectiveKernelEquiv e)
  obtain ⟨hSplitCoordinateLaws, hProfileCompatibility⟩ := locally_uniform_pi_iff.1 hAuxiliaryInputUniform
  have hL : ∀ j, Loc (Z j) := fun j => (hSplitCoordinateLaws j).1
  set M := w.A.res p.1.P
  have htop : reverseMap.top M = spliceConfig M Z 1 := by
    rw [hBlockRealizesInput.top, spliceConfig_one_eq_partitionFiltration M hProfileCompatibility hL]
    exact partitionFiltration_eq_of_mutual_factor (fun o o' h => (surjectiveKernelEquiv e).injective h) fun o o' h => congrArg (surjectiveKernelEquiv e) h
  have hExtensionProperty : ∀ α o, reduceModularSample p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [reduceModularSample, Z, splitProductCoordinate, he, RingHom.kerLift_mk]
  have hA : spliceConfig M (fun α => reduceModularSample p (W α)) t = spliceConfig M Z (Sum.elim t 0) := by
    have h1 : spliceConfig M (fun α => reduceModularSample p (W α)) t = spliceConfig M (fun α => Z (.inl α)) t := by
      unfold spliceConfig
      congr 1
      funext α
      congr 1
      refine partitionFiltration_eq_of_mutual_factor (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [hExtensionProperty, hExtensionProperty, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← hExtensionProperty, ← hExtensionProperty, h])
    rw [h1]
    refine splice_reindex_eq_of_fiber_sum M hK hProfileCompatibility hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set sumIndexEquivFin := Fintype.equivFin (κ ⊕ κ)
  refine ⟨spliceConfig M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => SumCoordinateTypes κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (sumIndexEquivFin.symm i),
      fun i x => splitProductCoordinate e (sumIndexEquivFin.symm i) x, fun i => s (sumIndexEquivFin.symm i), ?_⟩
    show spliceConfig M Z s = spliceConfig M (fun i => Z (sumIndexEquivFin.symm i)) (fun i => s (sumIndexEquivFin.symm i))
    refine (splice_reindex_eq_of_fiber_sum M hK hProfileCompatibility hL sumIndexEquivFin.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => sumIndexEquivFin.symm i = j) = {sumIndexEquivFin j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← discrete_window_support_bound M hK hProfileCompatibility hL, hsum]
  · rw [htop, ← MetricCone.cone_pairing_self, fourier_convolution_restriction M hK hProfileCompatibility hL, fourier_convolution_restriction M hK hProfileCompatibility hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(hSplitCoordinateLaws (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.SpliceComplements
-- <</REGION D2>>
