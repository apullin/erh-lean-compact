module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import NumberFieldTransfer.Scalars.PrimeComponents
public import DigitFiltration.Profiles.LogarithmicPairings
public import Shukta.AnalyticPrerequisites
public import Amplification.Windows.InterpolationScales
public import Amplification.Theta.ProfileInterlacing
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import PrimeEstimate.QuarticSmoothing

/-! Combines digit profiles and valuation entries by convolution and controlled scaling and obtains theta table entries from the uniform node construction. -/

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace FrameActionData

theorem residue_approx_four_mul_error {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    {V : σ → DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformResidueFamily P n τ E V) : w.IsApproximateUniformResidueFamily P n (4 * τ) E V :=
  PairedProfileSymmetry.modular_coupling_mono_tolerance h $ by linarith

end FrameActionData

open FrameActionData MetricCone Finset PrimeWeightDistribution Real IntervalProfileBounds
  GaloisShuktaAnalysis.ShuktaAnalyticData ShuktaAnalysis.ShuktaAnalyticData

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.add {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ha : w.IsRegularShiftedSystem ω S n a V) (hb : w.IsRegularShiftedSystem ω S n b V)
    (hab : w.IsRegularShiftedSystem ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (hBasisEmbeddingOrPos : e' ≤ 1)
    (h : w.HasCubicRadiusDigitLift ω S n a V B e) (h' : w.HasCubicRadiusDigitLift ω S n b V B' e') :
    w.HasCubicRadiusDigitLift ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  choose hS hsg hl hL using hreg.1
  have h3 : S ^ 3 ≤ G := le_trans (by
    gcongr
    all_goals linarith) hsg
  have hc := hreg.field_constant_le_scale w
  have : S ≤ S ^ 3 := by
    field_simp
    nlinarith
  have hg : 1 ≤ G := by linarith
  have := inv_le_one_of_one_le₀ hg

  choose y f hy hf hfe H using h
  choose x g hx hg' hge K using h'
  -- Use G⁻¹ for the box approximation. It fits both inverse-power bounds below.
  choose z hz _ hq using exists_rational_box_approx w ω hreg.2.1
    (by linarith) (by linarith) (by simp) this h3 h3 hB hB' (le_trans (by
      gcongr
      decide) hL) hy hx
  choose! _ _ _ _ E hE using hab.2

  refine' valuation_witness_of_approx_reductions _ hreg hab (hz.mono _ _) le_rfl E
    (fun P hp ↦ residue_approx_four_mul_error _ $ hE P hp)
    (add_nonneg (a := f) hf hg') ..

  nlinarith [sq_nonneg $ S ^ 2]

  gcongr
  grw [hc, hl, show 1 ≤ S ^ 3 by linarith]
  field_simp
  grw [← hS]
  norm_num
  exact log_nonneg hg

  unfold matrixDefectLogSum
  positivity

  linarith

  simp [mul_add, sum_add_distrib]
  linarith

  apply hq.mono
  swap
  intro P hp hq
  specialize hE P hp
  erw [assemble_digit_box_add _ _ (seven_le_supported_prime _ _ hp)
    (ha.2.2 P hp).1 (hb.2.2 P hp).1 hE.1, add_comm]
  refine' le_trans (dist_triangle ..) $ add_le_add (hq.1.trans _) $
    le_trans (dist_box_le_sum_dist ..) $ add_le_add (H P hp _ hE) $ K P hp _ hE

  all_goals
    field_simp
    grw [← hsg]
    gcongr
    all_goals linarith

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.smul {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ha : w.IsRegularShiftedSystem ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : w.IsRegularShiftedSystem ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1)
    (h : w.HasCubicRadiusDigitLift ω S n a V B e) :
    w.HasCubicRadiusDigitLift ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  choose hs _ using hreg.1
  choose y f hy hf hfe H using h
  choose! _ _ _ _ E hE using hca.2

  refine' valuation_witness_of_approx_reductions _ hreg hca (hy.smul c) _ E
    (fun P hp ↦ residue_approx_four_mul_error _ $ hE P hp)
    (fun P ↦ mul_nonneg c.2 $ hf P) ..
  grw [hc]
  ring_nf
  gcongr
  any_goals linarith

  unfold matrixDefectLogSum
  positivity

  grw [← hfe]
  simp [mul_sum, mul_left_comm]

  refine' le_trans (exceptional_weight_zero_of_support _ _) $ by positivity
  intro P hp
  specialize hE P hp
  erw [reduced_subspace_hom_smul,
    assemble_digit_box_smul _ _ (seven_le_supported_prime _ _ hp) (ha.2.2 P hp).1 c hE.1,
    dist_scale_cone_points]
  grw [H P hp _ hE]
  simp
  positivity

/-- Scaling the profiles by a nonnegative scalar at most one scales the degree and error bounds by the same factor. -/
theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.smul_of_le_one_exact {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} (hS : 0 ≤ S) (hω : w.HasFiniteSupportBound ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, IsBoundedDecreasingDigitProfile n (a P α)) {V : σ → DigitSampleSpace → 𝓞 L} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.HasCubicRadiusDigitLift ω S n a V B e) :
    w.HasCubicRadiusDigitLift ω S n (c • a) V (c * B) (c * e) := by
  choose y f hy hf hfe H using h
  refine' ⟨_, _, (hy.smul c).mono _ le_rfl, fun P ↦ mul_nonneg c.2 $ hf P, _, _⟩
  grw [hc]
  simp

  grw [← hfe]
  simp [mul_sum, mul_left_comm]

  intro P hp E hE
  erw [reduced_subspace_hom_smul,
    assemble_digit_box_smul _ _ (seven_le_supported_prime _ _ hp) (ha P hp) c hE.1,
    dist_scale_cone_points]
  grw [H P hp E hE]
  rfl

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.joinVal {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L}
    (ha : ∀ i ∈ s, w.IsRegularShiftedSystem ω S n (a i) V) (hsum : w.IsRegularShiftedSystem ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ}
    (hB : ∀ i ∈ s, B i ≤ G) (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1)
    (h : ∀ i ∈ s, w.HasCubicRadiusDigitLift ω S n (a i) V (B i) (e i)) :
    w.HasCubicRadiusDigitLift ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  choose hS hsg hl hL using hreg.1
  have h3 : S ^ 3 ≤ G := le_trans (by
    gcongr
    all_goals linarith) hsg
  have hc := hreg.field_constant_le_scale w
  have : S ≤ S ^ 3 := by
    field_simp
    nlinarith
  have hg : 1 ≤ G := by linarith
  have := inv_le_one_of_one_le₀ hg

  choose! y f hy hf hfe H using h
  choose z hz _ hq using exists_rational_finset_box_approx w ω hreg.2.1
    (by linarith) (by linarith) (by simp) this s (by linarith)
    hy (fun _ _ ↦ h3) hB (le_trans (by
      gcongr
      decide) hL)
  choose! _ hprof _ _ E hE using hsum.2
  simp at hz

  refine' valuation_witness_of_approx_reductions _ hreg hsum (hz.mono _ _) le_rfl E
    (fun P hp ↦ residue_approx_four_mul_error _ $ hE P hp)
    (sum_nonneg (f := f) hf) ..

  nlinarith [sq_nonneg $ S ^ 2]

  gcongr
  grw [hc, hl, hs, hs, show 1 ≤ S ^ 4 by nlinarith]
  field_simp
  grw [← hS]
  norm_num
  exact log_nonneg hg

  unfold matrixDefectLogSum
  positivity

  grw [sum_le_sum he]
  simp
  linarith

  simp [mul_sum]
  rw [sum_comm]
  exact sum_le_sum hfe

  apply hq.mono
  swap
  intro P hp hq
  rw [add_comm]
  refine' le_trans (dist_triangle ..) $ add_le_add (hq.trans _) _
  swap
  specialize hE P hp
  have h7 := seven_le_supported_prime _ _ hp

  -- Carry the profile bound for the tail along with its distance estimate.
  apply (and_iff_right $ hprof P hp).1
  simp only [finsetBoxFold, ← sum_map_toList, ← s.toList.attach_map_subtype_val]
  induction s.toList.attach
  simp [IsBoundedDecreasingDigitProfile, measurable_zero, multidigit_assembly_zero_profile _ _ h7 hE.1]
  erw [dist_self]

  rename_i i _ ih
  have hi := mem_toList.1 i.2
  choose ht hd using ih
  choose _ _ hu _ using ha i hi
  specialize hu P hp
  refine' ⟨fun j ↦ bounded_decreasing_digit_profile_add (hu j) $ ht j, _⟩
  erw [assemble_digit_box_add _ _ h7 hu ht hE.1]
  exact le_trans (dist_box_le_sum_dist ..) $ add_le_add (H i hi P hp _ hE) hd

  all_goals
    field_simp
    grw [← hsg]
    gcongr
    all_goals linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem uniform_comp_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) (e : Γ ≃ Δ) :
    IsLocallyUniform fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem bounded_decreasing_profile_min_const_aux {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem bounded_decreasing_profile_sub_const {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem admissible_profiles_sum_elim {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : HasBoundedPrimeDigitProfiles ω S n x)
    (hy : HasBoundedPrimeDigitProfiles ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, ?_, hx.2.2⟩
  · cases γ with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases γ with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem admissible_profiles_min_const {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasBoundedPrimeDigitProfiles ω S n a) (θ : ℝ≥0) : HasBoundedPrimeDigitProfiles ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => bounded_decreasing_profile_min_const_aux ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem admissible_profiles_tsub_const {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasBoundedPrimeDigitProfiles ω S n a) (θ : ℝ≥0) : HasBoundedPrimeDigitProfiles ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => bounded_decreasing_profile_sub_const ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem shift_data_sum_elim {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : w.ShiftData ω S n q) (hq' : w.ShiftData ω S n q') : w.ShiftData ω S n (Sum.elim q q') := fun γ => by
  cases γ with
  | inl α => exact hq α
  | inr α => exact hq' α

/-- Swapping the summands of the profile and modulus index types preserves a valuation table entry. -/
private theorem valuation_entry_sum_swap {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (x P) (y P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.HasValuationTableEntry ω S n (fun P => Sum.elim (x P) (y P)) β (Sum.elim q q') B e) :
    w.HasValuationTableEntry ω S n (fun P => Sum.elim (y P) (x P)) β (Sum.elim q' q) B e := by
  intro X hX
  let swapInteriorLabel : ((γ : σ' ⊕ σ) → modularBasisCoordinates w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → modularBasisCoordinates w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → DigitSampleSpace → modularBasisCoordinates w.D (Sum.elim q q' γ) := fun γ o => swapInteriorLabel (fun δ => X δ o) γ
  have hY : IsLocallyUniform fun o γ => Y γ o := uniform_comp_equiv hX swapInteriorLabel
  have h1 := (h Y hY).of_reindexing hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P γ; cases γ <;> rfl
  have e2 : (fun γ o => liftModularBasisVector (w.binaryFormBasisPolynomial β) (X γ o)) =
      (fun γ o => liftModularBasisVector (w.binaryFormBasisPolynomial β) (Y γ o)) ∘ (Equiv.sumComm σ σ').symm := by
    funext γ; cases γ <;> rfl
  rw [e1, e2]; exact h1

/-- Valuation table entries combine under profile addition with an explicit degree overhead and inverse scale error. -/
private theorem valuation_entry_of_profile_add {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hb : HasBoundedPrimeDigitProfiles ω S n b) (hab : HasBoundedPrimeDigitProfiles ω S n (a + b))
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ShiftData ω S n q) {B B' e e' : ℝ} (hB : B ≤ G)
    (hB' : B' ≤ G) (he : e ≤ 1) (hBasisEmbeddingOrPos : e' ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) (h' : w.HasValuationTableEntry ω S n b β q B' e') :
    w.HasValuationTableEntry ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact ShuktaAnalyticData.HasCubicRadiusDigitLift.add hreg (split_mismatch_prob_le_ratio w hS hreg.2.1 ha hq hX) (split_mismatch_prob_le_ratio w hS hreg.2.1 hb hq hX)
    (split_mismatch_prob_le_ratio w hS hreg.2.1 hab hq hX) hB hB' he hBasisEmbeddingOrPos (h X hX) (h' X hX)

private theorem valuation_scale_bounds_of_regular {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hAbsorbIntoPowThirty : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.1.2.1
  refine ⟨hS, hAbsorbIntoPowThirty.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem ShuktaAnalyticData.HasValuationTableEntry.shiftedProjection {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ShiftData ω S n q)
    (hModulusDominatesPrimePowers : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) :
    w.HasValuationTableEntry ω S n (fun P α i μ => min (a P α i μ) θ) β q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hAbsorbIntoPowThirty, hS', hRequiredSideCondition⟩ := valuation_scale_bounds_of_regular hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra hSideCondition
    rw [Finset.not_nonempty_iff_eq_empty] at hSideCondition
    have := ω.prime_weights_sum_one
    simp [hSideCondition] at this
  have hScalePowerLowerBound : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have hSmallerModulusPrimeBound : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have hPositiveMargin := hModulusDominatesPrimePowers α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have hPrimePowerComparison : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have hExponentFortyComparison : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have hLocalDivisibility : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ hScalePowerLowerBound]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have hSmallerModuliPos : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := hSmallerModulusPrimeBound α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := hSmallerModuliPos α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hScaleGrowthBound : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ hScalePowerLowerBound).mp this
  have hq' : w.ShiftData ω S n q' := fun α => by
    refine ⟨?_, hSmallerModulusPrimeBound α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := hScaleGrowthBound α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (hSmallerModuliPos α).le (one_le_pow₀ hS1)
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hSmallerModuliPos α) hle) hd).trans (hq α).1
  have hCountablySpanningIci := ShuktaAnalyticData.HasValuationTableEntry.split hreg ha hσ hq hq' hScaleGrowthBound hθ (by linarith) (by linarith) h
  have hst := admissible_profiles_sum_elim (admissible_profiles_min_const ha θ) (admissible_profiles_tsub_const ha θ) (by linarith)
  have hd := ShuktaAnalyticData.HasValuationTableEntry.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (shift_data_sum_elim hq hq') (by linarith) (by linarith) hCountablySpanningIci
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem ShuktaAnalyticData.HasValuationTableEntry.restrictToDigitInterval {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.ShiftData ω S n q) (hq' : w.ShiftData ω S n q') (hScaleGrowthBound : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) :
    w.HasValuationTableEntry ω S n (fun P α i μ => a P α i μ - θ) β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hAbsorbIntoPowThirty, hS', hRequiredSideCondition⟩ := valuation_scale_bounds_of_regular hreg
  have hCountablySpanningIci := ShuktaAnalyticData.HasValuationTableEntry.split hreg ha hσ hq hq' hScaleGrowthBound hθ (by linarith) (by linarith) h
  have hNormSqLePairing := valuation_entry_sum_swap (admissible_profiles_sum_elim (admissible_profiles_min_const ha θ) (admissible_profiles_tsub_const ha θ) (by linarith)) hCountablySpanningIci
  have hst := admissible_profiles_sum_elim (admissible_profiles_tsub_const ha θ) (admissible_profiles_min_const ha θ) (by linarith)
  have hd := ShuktaAnalyticData.HasValuationTableEntry.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (shift_data_sum_elim hq' hq) (by linarith) (by linarith) hNormSqLePairing
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem ShuktaAnalyticData.HasValuationTableEntry.exists_three_step_width_amplification {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.ShiftData ω S n q) (hq' : w.ShiftData ω S n q') (hScaleGrowthBound : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) : w.HasValuationTableEntry ω S n a β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := ShuktaAnalyticData.HasValuationTableEntry.restrictToDigitInterval hreg ha hσ hq hq' hScaleGrowthBound (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1.1]) hB he h
  simpa only [tsub_zero] using hc


theorem ShuktaAnalyticData.HasValuationTableEntry.add {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a)
    (hb : HasBoundedPrimeDigitProfiles ω S n b) (hab : HasBoundedPrimeDigitProfiles ω S n (a + b)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ShiftData ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (hBasisEmbeddingOrPos : e' ≤ 1)
    (h : w.HasValuationTableEntry ω S n a β q B e) (h' : w.HasValuationTableEntry ω S n b β q B' e') :
    w.HasValuationTableEntry ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact valuation_entry_of_profile_add hreg ha hb hab hq hB hB' he hBasisEmbeddingOrPos h h'

theorem ShuktaAnalyticData.HasValuationTableEntry.smul {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : HasBoundedPrimeDigitProfiles ω S n (c • a)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ShiftData ω S n q) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) :
    w.HasValuationTableEntry ω S n (c • a) β q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact ShuktaAnalyticData.HasCubicRadiusDigitLift.smul hreg (split_mismatch_prob_le_ratio w hS hreg.2.1 ha hq hX) hc (split_mismatch_prob_le_ratio w hS hreg.2.1 hca hq hX) hB he hce
    (h X hX)

theorem ShuktaAnalyticData.HasValuationTableEntry.joinVal {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, HasBoundedPrimeDigitProfiles ω S n (a i)) (hsum : HasBoundedPrimeDigitProfiles ω S n (∑ i ∈ s, a i)) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ShiftData ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.HasValuationTableEntry ω S n (a i) β q (B i) (e i)) :
    w.HasValuationTableEntry ω S n (∑ i ∈ s, a i) β q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact ShuktaAnalyticData.HasCubicRadiusDigitLift.joinVal hreg s hs (fun i hi => split_mismatch_prob_le_ratio w hS hreg.2.1 (ha i hi) hq hX)
    (split_mismatch_prob_le_ratio w hS hreg.2.1 hsum hq hX) hB hBs he (fun i hi => h i hi X hX)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Real ThetaIterationBounds IntervalProfileBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
/-- The uniform node construction supplies valuation table entries for iterated theta profiles. -/
theorem theta_entries_of_node_construction (h : HasShortWindowProjectiveApprox L) : intervalMixingProfile L := by
  rcases h with ⟨c, node⟩
  let C := c + 45
  use C
  intro w ω β S G T z lam Y n B N k q _ reg cT short T2 Ts Tg Ty B2 Bn ns Ns kS ktS ly lG qd z1 qz zs
  obtain ⟨s100, sg, gs, -⟩ := reg.1
  have s1 : 1 ≤ S := by linarith
  have s0 := zero_lt_one.trans_le s1
  obtain rfl | N0 := Nat.eq_zero_or_pos N
  · simp [theta_iterate_zero]
    exact fun _ _ => w.valuation_witness_zero_profiles ω s0.le n _
  let t := lam / (k : ℝ)
  have p1 : 1 ≤ S ^ C := one_le_pow₀ s1
  have k1 := p1.trans kS
  have st :=
    (pow_le_pow_left₀ s0.le (le_mul_of_one_le_left s0.le k1) C).trans ktS
  have t0 := (pow_pos s0 _).trans_le st
  have kt : (k : ℝ) * t = lam := mul_div_cancel₀ _ (by positivity)
  have tl : t ≤ lam := kt ▸ le_mul_of_one_le_left t0.le k1
  have l0 := t0.trans_le tl
  have sl := st.trans tl
  have l1 := p1.trans sl
  have sY := sl.trans ((le_self_pow₀ l1 (by omega)).trans ly)
  have y1 := p1.trans sY
  obtain ⟨P, hP⟩ : ω.S.Nonempty := by
    by_contra! h
    simpa [h] using ω.prime_weights_sum_one
  have logBounds p (hp : p ∈ ω.S) : (n : ℝ) * log p ≤ z ∧ 20 * log S ≤ z := by
    have p0 : (0 : ℝ) < p := mod_cast p.2.pos
    have h := (log_le_log (by positivity) ((qd ()).2 p hp)).trans qz
    simp (disch := positivity) [log_mul, log_pow] at h
    constructor <;> linarith only [h, show 0 ≤ log 4 by positivity, log_nonneg s1,
      show 0 ≤ (n : ℝ) * log p by positivity]
  have yp : (Y : ℝ) ≤ P := by
    exact_mod_cast (short.exists_short_interval_prime_support w P hP).1.le
  have ny : (n : ℝ) * log Y ≤ z :=
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (mod_cast (short.exists_short_interval_prime_support w P hP).1.le)) (by positivity)).trans (logBounds P hP).1
  have logY1 : 1 ≤ log (Y : ℝ) := (le_log_iff_exp_le (by positivity)).2
    (by linarith [exp_one_lt_d9, (le_self_pow₀ s1 (by omega)).trans sY])
  have : log Y ≤ z :=
    (le_mul_of_one_le_left (by positivity) (mod_cast (show 1 ≤ n by omega))).trans ny
  have : sqrt S ≤ S / 5 := (sqrt_le_left (by positivity)).2 (by nlinarith only [s100])
  have y0 : 0 < Y := mod_cast y1
  let M := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊
  let Q := Y * M
  have : NeZero Q := NeZero.of_pos (by positivity)
  have Q1 : (1 : ℝ) ≤ Q := mod_cast NeZero.pos Q
  have logQ := log_enlarged_window_le s1 y0 (NeZero.pos q)
    (by omega) ((le_mul_of_one_le_right (by positivity) logY1).trans ny) ny qz (logBounds P hP).2
  let d : ℝ := Fintype.card w.D
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have deg := w.uniform_field_degree_estimates
  have dl : d * log Q ≤ S / 2 := ThetaDegreeBounds.dim_mul_log_modulus_le_half_scale d0
    deg.generated_integral_le_generic_pairing deg.hundred reg.2.2 (log_nonneg Q1) logQ zs
  have enlarged : (q : ℝ) * S ^ 20 ≤ Q := by
    push_cast [Q, M]
    exact (mul_le_mul (le_max_left _ _) (Nat.le_ceil _) (by positivity) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) y1)
  have up m (h : m ≤ C := by omega) : S ^ m ≤ S ^ C := pow_le_pow_right₀ s1 h
  have sc := up c
  obtain ⟨V, R, step⟩ := node w β ω S G reg Y n M
    (short.mono w (inv_anti₀ (by positivity) sc))
    (by
      norm_cast
      exact (le_max_right _ _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
        (Nat.le_mul_of_pos_left _ y0))) dl (sc.trans sY)
  have cut : B + 1 ≤ n := by omega
  specialize step t k B B (sc.trans st) (sc.trans kS)
    (kt.symm ▸ (pow_le_pow_right₀ l1 (by omega : c ≤ C)).trans ly)
    B2 ((mod_cast (Nat.le_of_lt cut) : (B : ℝ) ≤ n).trans (by linarith)) (by omega)
  rw [kt] at step
  let e : ℝ := 1 / (2 * B)
  let γ := adjacentProfileIncrement t lam
  let a := geometricIteration γ e
  have e0 : 0 ≤ e := by positivity
  have e1 : e ≤ 1 := (div_le_one (by positivity)).2 (by norm_cast; omega)
  have meas := measurable_step_weight t lam
  have weight := step_weight_le_one2 (t := t) l0
  have bounded r {m} (hm : B ≤ m := by omega) : IsBoundedDecreasingDigitProfile m (a r) :=
    ThetaIterationBounds.theta_iterate_bounded_digit_profile meas weight (by omega) r hm
  have depth p (hp : p ∈ ω.S) : (n : ℝ) * log p ≤ S :=
    (logBounds p hp).1.trans (by linarith)
  have N1 : (1 : ℝ) ≤ N := mod_cast N0
  have N4 : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have castN {r} (hr : r ≤ N) : (r : ℝ) ≤ N := mod_cast hr
  have small {r} (hr : r ≤ N) i μ : (a r i μ : ℝ) ≤ S - 1 := by
    linarith only [theta_profile_le_quarter_iterations weight e0 r i μ, castN hr, N4, N1]
  have c1 : 1 ≤ w.fieldConstant := by linarith [deg.hundred]
  let U := min T S
  have u2 : 2 ≤ U := le_min T2 (by linarith)
  have costMin :=
    ThetaDegreeBounds.total_degree_cost_le N1 s100 ((one_le_pow₀ s1).trans sg) u2
      (le_min Ts (by linarith [log_le_sub_one_of_pos s0])) (le_min Tg gs)
      (le_min Ty (by linarith)) y1 z1 zs Q1 logQ ((up 40).trans sl) d0
      deg.generated_integral_le_generic_pairing c1 (le_min cT reg.field_constant_le_scale)
  have cost29 := costMin.trans (show _ ≤ N * lam * z * U ^ 29 by
    have b : (10 : ℝ) ^ 7 ≤ U ^ 24 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) u2 _)
    rw [show 29 = 24 + 5 by decide, pow_add]
    calc
      _ = (N * lam * z) * (10 ^ 7 * U ^ 5) := by ring
      _ ≤ _ := by gcongr)
  have cG := cost29.trans ((show _ ≤ lam ^ 2 by
    have hS : sqrt S ≤ S := by linarith
    grw [Ns.trans hS, zs.trans hS, show U ≤ S from min_le_right _ _]
    convert mul_le_mul_of_nonneg_right ((up 31).trans sl) l0.le using 1 <;> ring).trans ((pow_le_pow_right₀ l1 (by decide)).trans lG))
  have iter := w.valuation_table_entry_theta_iterate reg meas weight e0 e1 cut
    (fun r _ i hi => congrFun ((bounded r le_rfl).2.2.2 i hi))
    N4 ?cost_pos ?budget
    (regular_pair_data_implies_swap_transfer w reg R depth)
    (regular_pair_data_implies_drop_transfer w reg R depth) (by
      intro r hr b f hb hG hf h
      have := castN hr.le
      simpa only [Nat.cast_pow, add_assoc] using
        w.approximation_of_theta_step reg step le_rfl
        ((up 4).trans st) tl ((le_self_pow₀ l1 (by decide)).trans lG) (one_le_sqrt.mpr (by linarith only [mul_nonneg d0 (log_nonneg Q1)]))
        ((sqrt_le_left s0.le).2 (by nlinarith only [dl, s100]))
        (by norm_num [log_pow]; linarith) meas weight e0 e1
        cut (bounded r le_rfl) (small hr.le) (theta_profile_le_succ_add_pos_part γ e0 r)
        (fun i _ _ hμ hν => (theta_profile_log_lipschitz t0 tl e0 r i hμ hν).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))) (by
          exact ⟨R.1, by simp; linarith, fun p hp => ⟨
            fun i => by fin_cases i <;> exact bounded r,
            fun i j μ => by fin_cases i <;> exact (small hr.le j μ).trans (by linarith),
            depth p hp, (R.2.2.2 p hp).imp fun _ h => h.1⟩⟩)
        hb hG (hf.trans ((div_le_iff₀ s0).2 (by linarith))) h)
  case cost_pos =>
    have := log_natCast_nonneg (2 * Y ^ 2)
    push_cast at this
    positivity
  case budget => linarith only [cG, pow_pos s0 30]
  have entries := iter.exists_three_step_width_amplification reg
    (admissible_const_unit_profile (bounded N) (fun i μ => (small le_rfl i μ).trans (by linarith)) s1 depth)
    (by simp; linarith)
    (fun _ => ⟨by linarith, fun p hp => ((qd ()).2 p hp).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ s1)).trans enlarged)⟩)
    qd (fun _ => enlarged) (by linarith only [cG, pow_pos s0 30])
    (by rw [div_le_one s0]; linarith)
  rw [theta_profile_eq_of_step_div (mod_cast k1) l0 e0 N, kt]
  refine fun X hX => (entries X hX).mono (cost29.trans ?_) ?_
  · grw [show U ≤ T from min_le_left _ _]
    gcongr <;> first | omega | linarith
  · rw [← add_div]
    gcongr
    linarith only [N1]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
