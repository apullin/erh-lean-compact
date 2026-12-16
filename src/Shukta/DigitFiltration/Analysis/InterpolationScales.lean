module

public import Shukta.Existence.AnalyticPrerequisites
public import Shukta.PolynomialFiltration.TwistedFramePullbacks
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Constructs node interpolation bases and partial saturations and specifies the scales and rank integrands for digit approximation. -/

section
@[expose] public section
noncomputable section
namespace ShuktaAnalysis
open Shukta Finset ZMod Real

section
open Polynomial

variable {R : Type} [CommRing R] {K : Type} [Field K]





namespace LinearFactorInterpolation













section ComponentwiseSubmodules
variable {k : ℕ} (s : Fin k → ℕ) (e : ℕ)





variable {s e}




end ComponentwiseSubmodules

end LinearFactorInterpolation

end

open scoped NNReal BigOperators
open DigitFiltrations

section
open SubspaceSystem.Sub RankedSubspaceSystem ArithmeticShukta HasRoutingSizeBound

section Elements
variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]




end Elements


end



section
open Polynomial PolynomialFiltrations PolynomialFiltrations.GradedMatrixCalculus PolynomialFiltrations.PolynomialFamilyGeneration PolynomialFiltrations.HomogeneousPolynomialMatrices SubspaceSystem.Sub

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k)

variable [Infinite K]



end

section
open MeasureTheory MetricCone

structure IsScaledIntegral where
  β : ℝ
  η : ℝ
  K : ℕ
  base_scale_pos : 0 < β
  log_step_pos : 0 < η
  log_step_le_one_fiftieth : η ≤ 1 / 50

namespace IsScaledIntegral

def encodedInput (g : IsScaledIntegral) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end IsScaledIntegral

structure StepBoxUnion (g : IsScaledIntegral) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  step_weight_le_one : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace StepBoxUnion
variable {g : IsScaledIntegral} (s : StepBoxUnion g)

def prefixAggregate : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.encodedInput i).indicator 1 μ else 0

/-- Sums the interval indicators weighted by their step coefficients. -/
def stepWeightIntegrand (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.encodedInput i).indicator 1 μ

def centeredRankIntegrand (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.encodedInput i).indicator 1 μ


end StepBoxUnion

/-- Bundles prime weights, interval endpoints, digit depth, size budgets, and approximation tolerances. -/
structure DigitApproximationScales where
  ω : PrimeWeightDistribution
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  has_bounded_filtration_support : ω.HasPrimeSupportInClosedInterval lo Y
  one_le_digit_depth : 1 ≤ n
  depth_mul_log_endpoint_le : n * Real.log Y ≤ T
  hundred_le_scale : 100 ≤ T
  scale_le_size_bound : T ≤ G
  entropy_drop_pos : 0 < e
  error_le_scale_bound : e ≤ 1 / T
  mismatch_tolerance_pos : 0 < τ
  mismatch_le_error_ratio_pow : τ ≤ (e / T) ^ 4
  weight_normalizer_ge_error_ratio : (G / e) ^ 20 ≤ ω.Λ



structure EquivariantLimitData (g : IsScaledIntegral) (L : ℕ) where
  rankProfile : ℕ → ℕ
  anti : Antitone rankProfile
  flat : ∀ i < L, rankProfile i = rankProfile 0
  zero : ∀ i, g.K ≤ i → rankProfile i = 0

namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)





end EquivariantLimitData


namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)



variable {sc : DigitApproximationScales} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]




end ShuktaAnalyticData

/-- Requires every digit weight to be constant on each logarithmic grid interval and vanish outside the grid. -/
def IsScaledIntegral.IsLogGridStepProfile (g : IsScaledIntegral) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.encodedInput i, ∀ μ' ∈ g.encodedInput i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.encodedInput i) → a m μ = 0

def StepBoxUnion.valuationFiltrationPairingSum {g : IsScaledIntegral} (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

/-- Computes the square root of the entropy power bound plus the mismatch rate times the logarithmic size. -/
def entropyMismatchRadius (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def matrixDefectLogSum (S : ℝ) : ℝ := S⁻¹ ^ 20


section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Requires a jointly uniform residue family and a coordinatewise probability bound for disagreement with the given reductions. -/
def IsApproximateUniformResidueFamily {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → DigitSampleSpace → ZMod m) (V : σ → DigitSampleSpace → ℤ) : Prop :=
  IsLocallyUniform (fun o α => E α o) ∧ ∀ α, uniformEventProb (fun o => E α o ≠ reduceIntVariable m (V α) o) ≤ τ



namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- Box-convolves the digit filtrations of a finite family of residue variables. -/
def assembleDigitBox (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  finsetBoxFold Finset.univ fun α => w.specialFiberDigitFiltration P n (a α) (E α)




end ShuktaAnalyticData
end Family


section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

/-- Splits a modular representative in a complete block into its remainder and quotient and uses the supplied pair on the leftover block. -/
private def splitResidueWithFallback (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

/-- Encodes a residue and a bounded quotient as a single modular representative. -/
private def joinResidueQuotient (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem join_residue_quotient_lt (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem join_residue_quotient_val (c : ZMod m × Fin (q / m)) : (joinResidueQuotient c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold joinResidueQuotient
  rw [val_natCast, Nat.mod_eq_of_lt ((join_residue_quotient_lt c).trans_le (Nat.div_mul_le_self q m))]

private theorem split_residue_eq_iff_join {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = joinResidueQuotient c := by
  have hm := NeZero.pos m
  have hc1 := val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by simpa only [val_natCast] using congrArg (fun p : ZMod m × Fin (q / m) ↦ p.1.val) he
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [join_residue_quotient_val, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have := join_residue_quotient_val (q := q) c
    ext
    · apply ZMod.val_injective
      simp only [this, val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    · simp only [this, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]

omit [NeZero m] in
private theorem card_complete_residue_blocks : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x ↦ ⟨x.1.val, x.2⟩
      invFun := fun i ↦ ⟨(i.val : ZMod q), by rw [val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x ↦ Subtype.ext (natCast_zmod_val x.1)
      right_inv := fun i ↦ Fin.ext (by simp only; rw [val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem card_incomplete_residue_block : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q ↦ x.val < q / m * m)
  rw [card_complete_residue_blocks, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem card_split_residue_fiber (c : ZMod m × Fin (q / m)) : Fintype.card {p // splitResidueWithFallback p = c} = q := by
  classical
  rw [Fintype.card_subtype, card_filter, ← univ_product_univ, sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if splitResidueWithFallback (x, u) = c then 1 else 0) =
      (if x = joinResidueQuotient c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u ↦ by simp [splitResidueWithFallback, h]
      simp only [hx, split_residue_eq_iff_join h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have hSideCondition : x ≠ joinResidueQuotient c := by
        rintro rfl; exact h (by rw [join_residue_quotient_val]; exact join_residue_quotient_lt c)
      have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = u := fun u ↦ by simp [splitResidueWithFallback, h]
      simp [hx, hSideCondition, h]
  rw [sum_congr rfl fun x _ ↦ hT x, sum_add_distrib, sum_ite_eq' univ]
  simp only [mem_univ, ite_true, sum_boole, card_incomplete_residue_block, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

/-- Applies the remainder and quotient split with a fallback separately to each coordinate. -/
private def splitResidueFamilyWithFallback {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => splitResidueWithFallback (p.1 α, p.2 α)

private theorem residue_family_split_uniform_fibers {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    HasEqualFiberSizes (splitResidueFamilyWithFallback (q := q) (m := m)) := by
  intro c
  let e : {p // splitResidueFamilyWithFallback (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // splitResidueWithFallback r = c α}) :=
    { toFun := fun p α ↦ ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r ↦ ⟨(fun α ↦ (r α).1.1, fun α ↦ (r α).1.2), funext fun α ↦ (r α).2⟩
      left_inv := fun p ↦ rfl
      right_inv := fun r ↦ rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_split_residue_fiber, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


/-- A uniform family admits jointly uniform remainders and quotients that preserve independence from the side variable and recover each lift with bounded error. -/
theorem exists_uniform_remainder_quotient_split {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → ZMod (q α)}
    (hX : IsLocallyUniform fun o α => X α o) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → DigitSampleSpace → ZMod m) (Q : (α : σ) → DigitSampleSpace → Fin (q α / m)),
      IsLocallyUniform (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, uniformEventProb (fun o => liftModularBasisVector (X α) o ≠ liftModularBasisVector (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨inputSupport, hIX⟩ := hX.1
  obtain ⟨sideVariableSupport, hOtherSupportDependence⟩ := integerNodeProjectiveConv
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α ↦ (0, ⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩)⟩
  obtain ⟨U, J, shift_scale_tendsto_atTop, hU, hFreshFallbackDependsOn⟩ := exists_fresh_uniform_block ((α : σ) → ZMod m × Fin (q α / m)) (inputSupport ∪ sideVariableSupport)
  have parts_disjoint := DigitProbabilityLemmas.depends_on_of_realizes_base_block hFreshFallbackDependsOn
  have hInputFallbackIndep : Indep (fun o α ↦ X α o) U :=
    indep_of_disjoint_coordinate_support hIX parts_disjoint (disjoint_of_subset_left subset_union_left shift_scale_tendsto_atTop)
  have hFallbackIndepOfJointInput : Indep U (commonRefinement (fun o α ↦ X α o) Z) :=
    indep_of_disjoint_coordinate_support parts_disjoint (DigitProbabilityLemmas.depends_on_pair_union hIX hOtherSupportDependence) shift_scale_tendsto_atTop.symm
  have hFallbackInputJointIndep : Indep (commonRefinement U (fun o α ↦ X α o)) Z := (Indep.box_assoc_on_compatible_points hFallbackIndepOfJointInput hXZ).1
  have hF : IsLocallyUniform (splitResidueFamilyWithFallback ∘ commonRefinement (fun o α ↦ X α o) U) := (locally_uniform_pair_iff.2 ⟨hX, hU, hInputFallbackIndep⟩).comp residue_family_split_uniform_fibers
  refine ⟨fun α o ↦ (splitResidueFamilyWithFallback ((fun α ↦ X α o), U o) α).1, fun α o ↦ (splitResidueFamilyWithFallback ((fun α ↦ X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine hFallbackInputJointIndep.mono ?_ (DigitProbabilityLemmas.determined_by_refl Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α ↦ X α o) = fun α ↦ X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    refine (DigitProbability.uniform_event_prob_mono (B := fun o ↦ ¬ (X α o).val < q α / m * m) fun o ho hlt ↦ ho ?_).trans ?_
    · rw [DigitProbabilityLemmas.event_prob_of_locally_uniform ((locally_uniform_pi_iff.1 hX).1 α) fun x ↦ ¬ x.val < q α / m * m]
      unfold SharedLabelAssignment.uniformEventProb
      rw [ZMod.card]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 := Nat.mod_add_div (q α) m
      have h2 := Nat.mod_lt (q α) (NeZero.pos m)
      have h4 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
      convert (Nat.cast_le.2 (by omega : q α - q α / m * m ≤ m) : ((q α - q α / m * m : ℕ) : ℝ) ≤ m) using 2
      convert card_incomplete_residue_block (q := q α) (m := m)
    have he : splitResidueFamilyWithFallback ((fun α ↦ X α o), U o) α =
        (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
      simp [splitResidueFamilyWithFallback, splitResidueWithFallback, hlt]
    simp only [liftModularBasisVector, he, val_natCast]
    exact_mod_cast (Nat.mod_add_div (X α o).val m).symm

end

def fanoBound (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)




theorem IsScaledIntegral.disjoint_log_grid_intervals (g : IsScaledIntegral) {i j : ℕ} (h : i ≠ j) : Disjoint (g.encodedInput i) (g.encodedInput j) := by
  simpa [IsScaledIntegral.encodedInput, Function.onFun] using (Monotone.pairwise_disjoint_on_Ioc_succ (f := fun i : ℕ ↦ g.β * exp (i * g.η))
    fun a b hab ↦ mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) g.log_step_pos.le)) g.base_scale_pos.le) h








def backwardAverageProfile (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def forwardAverageProfile (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (AdjacentProfileAveraging.forwardAverageProfile e (fun j => (om j μ : ℝ)) i).toNNReal


def geometricIteration (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (AdjacentProfileAveraging.geometricIteration (γ μ) e N i).toNNReal

end

/-- Caps the ratio of the positive part of the input to the scale at one. -/
def cappedScaleRatio (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

/-- Divides the positive part of the input by the given scale. -/
def positiveScaleRatio (lam μ : ℝ) : ℝ := max μ 0 / lam

/-- Computes the backward profile increment using the capped short-scale ratio and the positive long-scale ratio. -/
def adjacentProfileIncrement (t lam μ : ℝ) : ℝ := 2 * cappedScaleRatio t μ - 1 - 2 * positiveScaleRatio lam μ



namespace PrimeWeightDistribution
variable (ω : PrimeWeightDistribution)










end PrimeWeightDistribution

section

variable {Γ Δ : Type}



end


/-- Collects the three tensor coordinate indices used to construct the base and difference variables. -/
def tripleTensorSupport (H N' : ℕ) : Finset RichIndex := {digitCoordinate H 0, digitCoordinate N' 1, digitCoordinate N' 2}


namespace PointwiseShiftProfile
open ShiftedProfileRecurrence

section

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem cutoff_le_total_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) : i₀ + 3 ≤ n := by
  have := H.depth_ge_cutoff_add_error_margin
  have : 0 < 1 / (2 * e) := by have := H.entropy_drop_pos; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) + 3 ≤ n)

theorem local_scale_factor_zero_at_depth (H : IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : localScaleFactor e x y w i = 0 := by
  unfold localScaleFactor
  rw [(shift_budget_antitone_and_zero_tail H).2 i (by omega)]
  split_ifs
  · rfl
  · exact min_eq_left H.scale_ratio_pos.le

theorem lower_shift_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.q e x y w n i = 0 := by
  unfold q
  rw [local_scale_factor_zero_at_depth H hi, Ioo_eq_empty (show ¬ i < n by omega), sum_empty, add_zero]

theorem upper_shift_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.p e x y w n i = 0 := by
  unfold p ShiftedProfileRecurrence.matrixDefectLogSum
  rw [lower_shift_zero_at_depth H hi, local_scale_factor_zero_at_depth H hi, (shift_budget_antitone_and_zero_tail H).2 i (by omega)]
  norm_num

theorem backward_average_zero_at_depth (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : AdjacentProfileAveraging.backwardAverageProfile γ e w i = 0 := by
  unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem forward_average_zero_at_depth (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : AdjacentProfileAveraging.forwardAverageProfile e w i = 0 := by
  unfold AdjacentProfileAveraging.forwardAverageProfile
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem backward_average_succ_le (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    AdjacentProfileAveraging.backwardAverageProfile γ e w (i + 1) ≤ AdjacentProfileAveraging.backwardAverageProfile γ e w i := by
  unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  refine max_le_max ?_ le_rfl
  split_ifs with h
  · subst h; linarith [hw (Nat.zero_le 1), le_max_right γ 0]
  · linarith [hw (show i - 1 ≤ i + 1 by omega)]

theorem forward_average_succ_le (hw : Antitone w) (i : ℕ) : AdjacentProfileAveraging.forwardAverageProfile e w (i + 1) ≤ AdjacentProfileAveraging.forwardAverageProfile e w i := by
  unfold AdjacentProfileAveraging.forwardAverageProfile
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem backward_average_le_weight_bound_add_one (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    AdjacentProfileAveraging.backwardAverageProfile γ e w i ≤ S + 1 := by
  unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  split_ifs <;> exact max_le (by linarith [hS 0, hS i, hS (i - 1), max_le hγ zero_le_one]) (by linarith [hS 0])

theorem forward_average_le_weight_bound_add_one (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    AdjacentProfileAveraging.forwardAverageProfile e w i ≤ S + 1 := by
  unfold AdjacentProfileAveraging.forwardAverageProfile
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem upper_envelope_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.upperShiftEnvelope e x y w n i = 0 := by
  unfold upperShiftEnvelope backwardShiftAverage
  simp [upper_shift_zero_at_depth H hi, backward_average_zero_at_depth _ H.entropy_drop_pos H.weight_profile_zero_tail (cutoff_le_total_depth H) hi,
    local_scale_factor_zero_at_depth H hi]

theorem lower_envelope_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n i = 0 := by
  unfold lowerShiftEnvelope forwardShiftAverage
  simp [lower_shift_zero_at_depth H hi, forward_average_zero_at_depth H.entropy_drop_pos H.weight_profile_zero_tail (cutoff_le_total_depth H) hi,
    local_scale_factor_zero_at_depth H hi]

theorem upper_shift_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.p e x y w n (i + 1) ≤ ShiftedProfileRecurrence.p e x y w n i :=
  (shift_bounds_interlace H i).2.2.2.trans (shift_bounds_interlace H i).2.1

theorem lower_shift_succ_comparison (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.q e x y w n (i + 1) ≤ ShiftedProfileRecurrence.q e x y w n i :=
  (shift_bounds_interlace H (i + 1)).2.1.trans (shift_bounds_interlace H i).2.2.2

theorem upper_interlaced_succ_comparison (H : IsAdmissible e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    upperInterlacedProfile e x y w n (i + 1) ≤ upperInterlacedProfile e x y w n i :=
  (interlaced_profiles_order H i (by omega)).2.2.2.trans (interlaced_profiles_order H i (by omega)).2.2.1

theorem lower_interlaced_succ_le (H : IsAdmissible e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    lowerInterlacedProfile e x y w n (i + 1) ≤ lowerInterlacedProfile e x y w n i :=
  (interlaced_profiles_order H (i + 1) hi).2.2.1.trans (interlaced_profiles_order H i (by omega)).2.2.2

theorem upper_raw_le_budget (H : IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) : a' e x y w n i ≤ S + 1 + n := by
  have := shift_bounds_interlace H i
  unfold a'
  linarith [hS i]

theorem depth_le_weight_budget_sum (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.weight_profile_nonneg 0, hS 0]

theorem weight_budget_sum_nonneg (H : IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n :=
  (Nat.cast_nonneg n).trans (depth_le_weight_budget_sum H hS)

theorem upper_interlaced_le_budget (H : IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    upperInterlacedProfile e x y w n i ≤ S + 1 + n :=
  (show upperInterlacedProfile e x y w n i ≤ a' e x y w n i by cases i; exacts [le_rfl, min_le_left _ _]).trans (upper_raw_le_budget H hS i)

theorem upper_envelope_succ_comparison (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.upperShiftEnvelope e x y w n (i + 1) ≤ max (ShiftedProfileRecurrence.upperShiftEnvelope e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H (i + 1) hi).1, ← (interlaced_sub_error_eq_envelopes H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (upper_interlaced_succ_comparison H hi) _) le_rfl)
  · rw [upper_envelope_zero_at_depth H hi]
    exact le_max_right _ _

theorem lower_envelope_succ_le_max_zero (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n (i + 1) ≤ max (ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H (i + 1) hi).2, ← (interlaced_sub_error_eq_envelopes H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (lower_interlaced_succ_le H hi) _) le_rfl)
  · rw [lower_envelope_zero_at_depth H hi]
    exact le_max_right _ _

theorem upper_envelope_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ShiftedProfileRecurrence.upperShiftEnvelope e x y w n i ≤ S + 1 + n := by
  rcases lt_or_ge i n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H i hi).1]
    exact max_le (by unfold halfPlusError; linarith [H.entropy_drop_pos, upper_interlaced_le_budget H hS i]) (weight_budget_sum_nonneg H hS)
  · rw [upper_envelope_zero_at_depth H hi]
    exact weight_budget_sum_nonneg H hS

theorem lower_envelope_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n i ≤ S + 1 + n := by
  rcases lt_or_ge i n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H i hi).2]
    exact max_le (by unfold halfPlusError; linarith [H.entropy_drop_pos, upper_interlaced_le_budget H hS i, (interlaced_profiles_order H i hi).2.2.1])
      (weight_budget_sum_nonneg H hS)
  · rw [lower_envelope_zero_at_depth H hi]
    exact weight_budget_sum_nonneg H hS

theorem truncated_upper_interlaced_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ShiftedProfileRecurrence.upperInterlacedProfile e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then ShiftedProfileRecurrence.upperInterlacedProfile e x y w n i - 1 / 2 else 0) 0 := by
  split_ifs with h <;> first | omega | exact le_max_right _ _ | exact le_max_of_le_left (by linarith [upper_interlaced_succ_comparison H h])

theorem truncated_lower_interlaced_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ShiftedProfileRecurrence.lowerInterlacedProfile e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then ShiftedProfileRecurrence.lowerInterlacedProfile e x y w n i - 1 / 2 else 0) 0 := by
  split_ifs with h <;> first | omega | exact le_max_right _ _ | exact le_max_of_le_left (by linarith [lower_interlaced_succ_le H h])

theorem truncated_lower_raw_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ShiftedProfileRecurrence.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then ShiftedProfileRecurrence.c' e x y w n i else 0) 0 := by
  split_ifs <;> first | omega | exact le_max_right _ _ |
    exact le_max_of_le_left (by unfold c'; linarith [upper_shift_succ_le H i, H.weight_profile_antitone (Nat.le_succ i)])

theorem truncated_upper_raw_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then ShiftedProfileRecurrence.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then ShiftedProfileRecurrence.a' e x y w n i else 0) 0 := by
  split_ifs <;> first | omega | exact le_max_right _ _ |
    exact le_max_of_le_left (by unfold a'; linarith [lower_shift_succ_comparison H i, H.weight_profile_antitone (Nat.le_succ i)])

theorem truncated_upper_interlaced_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ShiftedProfileRecurrence.upperInterlacedProfile e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  split_ifs <;> linarith [upper_interlaced_le_budget H hS i, weight_budget_sum_nonneg H hS]

theorem truncated_lower_interlaced_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ShiftedProfileRecurrence.lowerInterlacedProfile e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  split_ifs with hi
  · linarith [upper_interlaced_le_budget H hS i, (interlaced_profiles_order H i hi).2.2.1]
  · exact weight_budget_sum_nonneg H hS

theorem truncated_lower_raw_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ShiftedProfileRecurrence.c' e x y w n i else 0) ≤ S + 1 + n := by
  split_ifs
  · unfold c'; linarith [hS i, (shift_bounds_interlace H i).2.2.1]
  · exact weight_budget_sum_nonneg H hS

theorem truncated_upper_raw_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then ShiftedProfileRecurrence.a' e x y w n i else 0) ≤ S + 1 + n := by
  split_ifs <;> linarith [upper_raw_le_budget H hS i, weight_budget_sum_nonneg H hS]

end Point

end

variable {e : ℝ} {n : ℕ}

section MeasurableProfileParameters

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurable_shift_budget (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [T, initialShiftCap]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurable_local_scale_factor (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.localScaleFactor e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ ↦ T e (A μ) (P μ) (W μ) i := measurable_shift_budget hA hP hW i
  unfold localScaleFactor
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurable_lower_shift (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.q e (A μ) (P μ) (W μ) n i := by
  unfold q
  exact (measurable_local_scale_factor hA hP hW i).add
    (measurable_sum _ fun l _ ↦ (measurable_shift_budget hA hP hW l).add (measurable_local_scale_factor hA hP hW l))

theorem measurable_upper_shift (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.p e (A μ) (P μ) (W μ) n i := by
  unfold p ShiftedProfileRecurrence.matrixDefectLogSum
  exact (measurable_lower_shift hA hP hW i).add ((measurable_shift_budget hA hP hW i).sub (measurable_local_scale_factor hA hP hW i))

theorem measurable_upper_raw_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.a' e (A μ) (P μ) (W μ) n i := by
  unfold a'
  exact ((hW i).add_const 1).add (measurable_lower_shift hA hP hW i)

theorem measurable_lower_raw_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.c' e (A μ) (P μ) (W μ) n i := by
  unfold c'
  exact (hW i).add (measurable_upper_shift hA hP hW i)

theorem measurable_upper_interlaced_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.upperInterlacedProfile e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [upperInterlacedProfile]
    exact measurable_upper_raw_profile hA hP hW 0
  | succ i =>
    simp only [upperInterlacedProfile, slopeMoment]
    exact (measurable_upper_raw_profile hA hP hW _).min (((measurable_upper_raw_profile hA hP hW _).add (measurable_lower_raw_profile hA hP hW i)).div_const 2)

theorem measurable_lower_interlaced_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.lowerInterlacedProfile e (A μ) (P μ) (W μ) n i := by
  unfold lowerInterlacedProfile slopeMoment
  exact (measurable_lower_raw_profile hA hP hW i).max (((measurable_upper_raw_profile hA hP hW _).add (measurable_lower_raw_profile hA hP hW i)).div_const 2)

theorem measurable_backward_shift_average (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.backwardShiftAverage e (A μ) (P μ) (W μ) i := by
  unfold backwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating restrictedIdentityWeight
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurable_upper_shift_envelope (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.upperShiftEnvelope e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ ↦ backwardShiftAverage e (A μ) (P μ) (W μ) i := measurable_backward_shift_average hA hP hW i
  unfold upperShiftEnvelope
  exact ((measurable_upper_shift hA hP hW i).add hb).add (measurable_local_scale_factor hA hP hW i)

theorem measurable_lower_shift_envelope (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.lowerShiftEnvelope e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ ↦ forwardShiftAverage e (W μ) i := by
    unfold forwardShiftAverage AdjacentProfileAveraging.forwardAverageProfile
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold lowerShiftEnvelope
  exact ((measurable_lower_shift hA hP hW i).add hb).sub (measurable_local_scale_factor hA hP hW i)

end MeasurableProfileParameters

end PointwiseShiftProfile
end ShuktaAnalysis
end
end
end
