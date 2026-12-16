module

public import NumberFieldTransfer.Nodes.SampledShearGraphs
public import Amplification.Projective.InsertedNodes
public import Amplification.Projective.NodeEnergyBounds
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Assembly.TruncationAndStability
public import Amplification.Projective.ShearGraphNorms
public import Amplification.Projective.IntervalShearData
public import NumberFieldTransfer.Sampling.TranslatedBoxes
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Galois.ThetaWitnesses
public import Amplification.Theta.ProfileInterlacing
public import Amplification.Windows.InterpolationScales
public import Amplification.Galois.TiledProfileAssembly
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Projective.DerivativeLowerBounds
public import PolynomialFiltration.DivisorGeneration
public import ShuktaDegree.LatticeDegrees
public import DigitFiltration.Probability.FreshBlockSampling
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import Amplification.Galois.TwistedCarryCoupling
public import DigitFiltration.Fourier.ShiftEnergy
public import DigitFiltration.Equivariance.PrimePowerActions

/-! Controls random node failure and approximation error, proves prime-system mixing, and extends configurations by integral nodes. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → DigitSampleSpace → ℤ} {ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ}

open Classical in
def sampleResidueNodes (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup DigitRenamingGroup) {k : ℕ} (x : Fin k → Θ × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((c (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))

open Classical in
private theorem upper_node_gap_congr {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : scaledLimitDigitScore N d m μ = scaledLimitDigitScore N d' m μ := by
  unfold scaledLimitDigitScore
  congr 1
  have hl := abs_limit_score_sub_le N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v statusFlagWeight => by simp [h v statusFlagWeight]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem lower_node_gap_congr {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : scaledDiagonalScore N d m μ = scaledDiagonalScore N d' m μ := by
  unfold scaledDiagonalScore
  rw [Finset.sum_congr rfl fun v statusFlagWeight => by rw [h v statusFlagWeight]]

open Classical in
/-- For an injective tuple, pushing both scaled profiles to its classes gives the same integrated gap energy as the node formula. -/
private theorem scaled_node_gap_eq_pushed_energy (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    scaledNodeGapEnergy (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) t lam e om n =
      fourierProfileEnergyGap p n (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x)
        (ShuktaAnalysis.ProjectiveNodeScores.pushDigitProfiles (fun _ : Fin k => fun m μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ) x)
        (ShuktaAnalysis.ProjectiveNodeScores.pushDigitProfiles (fun _ : Fin k => fun m μ => t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (upperEnvelopeDigitProfile t lam e om n i ν - lowerEnvelopeDigitProfile t lam e om n i ν) with hg
  set a := ShuktaAnalysis.ProjectiveNodeScores.pushDigitProfiles (fun _ : Fin k => fun m μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ) x with ha
  set c := ShuktaAnalysis.ProjectiveNodeScores.pushDigitProfiles (fun _ : Fin k => fun m μ => t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ) x with hc
  have hPointwiseRewrite : ∀ m μ, ∀ v ∈ ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x, g v m μ = (a - c) v m μ := by
    intro m μ v statusFlagWeight
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp statusFlagWeight
    simp only [hg, ha, hc, Pi.sub_apply, ShuktaAnalysis.ProjectiveNodeScores.pushDigitProfiles, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, scaledLimitDigitScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) g m μ = scaledLimitDigitScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) (a - c) m μ :=
    fun m μ => upper_node_gap_congr (hPointwiseRewrite m μ)
  have hI : ∀ m μ, scaledDiagonalScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) g m μ = scaledDiagonalScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) (a - c) m μ :=
    fun m μ => lower_node_gap_congr (hPointwiseRewrite m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, (1 / 2 : ℝ) * ((scaledLimitDigitScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) g m μ : ℝ) ^ 2 -
      (scaledDiagonalScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) g m μ : ℝ) ^ 2) ∂logDigitMeasure p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in openDigitInterval p, ((scaledLimitDigitScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) (a - c) m μ : ℝ) ^ 2 -
      (scaledDiagonalScore (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage x) (a - c) m μ : ℝ) ^ 2) ∂logDigitMeasure p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
/-- Adjoining the finite group coordinate leaves the uniform sample's residue atom bound unchanged. -/
private theorem product_sample_atom_le [Nonempty Θ] (c : Θ → ℤ)
    (hat : ∀ z : ZMod p, ((Finset.univ.filter fun θ => ((c θ : ℤ) : ZMod p) = z).card : ℝ) /
      Fintype.card Θ ≤ ρ) (v : OnePoint (ZMod p)) :
    ∑ θ : Θ × G, (if (((c θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ ρ := by
  have hRhoNonneg : 0 ≤ ρ := le_trans (by positivity) (hat 0)
  have hB : ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
      Fintype.card Θ ≤ ρ := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun θ : Θ =>
          (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      exact hRhoNonneg
    | coe z => simpa only [OnePoint.coe_eq_coe] using hat z
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Θ, (Fintype.card G : ℝ) *
        (if (((c b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card Θ := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem expect_scaled_node_gap_energy_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        scaledNodeGapEnergy (sampleResidueNodes p (sl ∘ ν) G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 * ρ) := by
  classical
  haveI := F.lifts.endpoint_family_nonempty
  have hμ1 : ∀ μ ∈ openDigitInterval p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(ShuktaAnalysis.Cone.one_lt_and_lt_prime_of_digit_mem F.hw hμ).1.le, (ShuktaAnalysis.Cone.one_lt_and_lt_prime_of_digit_mem F.hw hμ).2⟩
  have hPositiveOrNonneg : 0 ≤ t := le_trans zero_le_one F.ht
  have hDerivedBoundOrVanishing : ∀ m, ∀ μ ∈ openDigitInterval p, ((upperEnvelopeDigitProfile t lam e om n m μ - lowerEnvelopeDigitProfile t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := coe_shift_digit_profiles_eq_pointwise F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (ShuktaAnalysis.ShiftedProfileRecurrence.shift_envelope_gap_mem_unit_interval (pointwise_shift_conditions_of_profile F.hyps hμ0) m hm).2
      unfold ShuktaAnalysis.ShiftedProfileRecurrence.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : upperEnvelopeDigitProfile t lam e om n m μ = 0 := by
        rw [(shift_envelopes_bounded_decreasing F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ openDigitInterval p,
      (((fun (_ : Fin k) m μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ hPositiveOrNonneg]
    simpa using mul_le_mul_of_nonneg_left (hDerivedBoundOrVanishing m μ hμ) hPositiveOrNonneg
  have hl : ∀ m, ∀ μ ∈ openDigitInterval p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.long_scale_eq_count_mul_short]; simp
  have hBarycenterTranslationEq : lam ≤ 2 * p := by
    rw [F.hyps.long_scale_eq_count_mul_short]
    have := F.node_count_mul_scale_le_prime
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((shift_envelopes_bounded_decreasing F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((shift_envelopes_bounded_decreasing F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card (Θ × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card (Θ × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : Θ × G,
      (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have hRhoNonneg : 0 ≤ ρ := le_trans (by positivity) (F.lifts.atom 0)
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : Θ × G,
      (if (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ ρ :=
    fun _ v => product_sample_atom_le (G := G) (sl ∘ ν) F.lifts.atom v
  have key := ShuktaAnalysis.ProjectiveNodeScores.expected_profile_gap_energy_le
    (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹)
    hπ hRhoNonneg hρ n _ _ hA hC hμ1 hd hl hBarycenterTranslationEq
  have hPointwiseRewrite : ∀ x : Fin k → Θ × G,
      (if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        scaledNodeGapEnergy (sampleResidueNodes p (sl ∘ ν) G x) t lam e om n else 0) ≤
      (if Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        fourierProfileEnergyGap p n (ShuktaAnalysis.ProjectiveNodeScores.sampleClassImage fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (ShuktaAnalysis.ProjectiveNodeScores.pushDigitProfiles (fun _ : Fin k => fun m μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (ShuktaAnalysis.ProjectiveNodeScores.pushDigitProfiles (fun _ : Fin k => fun m μ => t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x
    · have hinj : Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, residueClassAtSample] at hab ⊢; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (scaled_node_gap_eq_pushed_energy _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact ShuktaAnalysis.Cone.FiniteGradedFamilyFiltration.node_profile_gap_energy_nonneg (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → Θ × G) → ℝ, (𝔼 x : Fin k → Θ × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hPointwiseRewrite x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → DigitSampleSpace → ℤ} {ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ}

private theorem profile_self_pairing_le_uniform_cap {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    limitTowerPairing p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold limitTowerPairing
  calc ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a i)) (ShuktaAnalysis.restrictToDigitInterval p (a i))
      = ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a i * a i)) (ShuktaAnalysis.restrictToDigitInterval p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => DigitPairingBounds.restricted_digit_pairing_congr_real_mul fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => DigitPairingBounds.digit_pairing_le_bound_mul_log (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

/-- A pointwise half-coefficient comparison and two restricted expectation bounds control the expected excess over a constant. -/
private theorem expect_sub_le_of_half_comparison {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (hPointwiseRewrite : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := hPointwiseRewrite x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

/-- The norm, score, and atom error terms together fit the stated fourth-power scale budget. -/
private theorem combined_kernel_error_budget_le {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (hConstructionWitness : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst hConstructionWitness
  have hIndexPos : 0 < k := by linarith
  have hPositiveOrNonneg : 0 < t := by linarith
  have hNormNonzeroOrSign : 0 < M := by linarith
  have hFourthPowerScaleBound : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have hScaleCubeLeFourth : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hScalePowFourNonneg : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have hUniformDigitBlock : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have hScaleLeThreshold : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have hSummationOrLowerBound : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have hQuantityNonneg : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL hQuantityNonneg
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have hScaleTimesStepSqLeBudget : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right hFourthPowerScaleBound (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have hCardSqTermLeBudget : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right hFourthPowerScaleBound (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have hAtomEnergyTermLeBudget : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have three_le_node_count : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul hFourthPowerScaleBound three_le_node_count (by positivity) hScalePowFourNonneg
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have hPolynomialOverheadBound : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul hScaleCubeLeFourth hε hε0 hScalePowFourNonneg
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, hSummationOrLowerBound]
  have hTotalErrorTermNonneg : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have hCombinedErrorTermNonneg : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have hQuadraticBudgetTerm : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [hQuadraticBudgetTerm]
  have hWindowErrorTermNonneg : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem expect_kernel_norm_sq_sub_energy_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.endpoint_family_nonempty
  have hy := F.hyps
  have hAlmostEverywhereCondition : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have three_le_node_count : (3 : ℝ) ≤ k := by exact_mod_cast F.three_le_node_count
  have hComparisonErrorNonneg : 0 ≤ ε₁ := F.base_error_nonneg.trans F.base_error_le_comparison_error
  have hComparisonErrorLeTotalSq : ε₁ ≤ δ ^ 2 := by linarith [F.combined_error_le_total_sq, F.hη, F.support_error_nonneg]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.total_error_nonneg]
  have hComparisonErrorLeOne : ε₁ ≤ 1 := hComparisonErrorLeTotalSq.trans F.hδ1
  have hComparisonErrorLeTotal : ε₁ ≤ δ := hComparisonErrorLeTotalSq.trans (by nlinarith [F.total_error_nonneg])
  have hScaleSign : 0 ≤ lam := by rw [hy.long_scale_eq_count_mul_short]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have hProfileCapLeFourScale : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have hProfileSelfValuationBound : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → limitTowerPairing p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (profile_self_pairing_le_uniform_cap (by linarith) (hProfileCapLeFourScale a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have hComparisonProfileEnergyLe : limitTowerPairing p n (pS t lam e om n) (pS t lam e om n) + limitTowerPairing p n (lowerShiftDigitProfile t lam e om n) (lowerShiftDigitProfile t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := hProfileSelfValuationBound _ fun i μ => (shift_digit_profiles_le_budget hy i μ).1
    have h2 := hProfileSelfValuationBound _ fun i μ => (shift_digit_profiles_le_budget hy i μ).2.1
    linarith
  have hOneLeScaledCube : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have hPointwiseRewrite : ∀ x : Fin k → Θ × G, IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x →
      (∑ j, nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (residueClassAtSample p (sl ∘ ν) G (x j))
          (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x)) -
          (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).degreeDefect ≤
        radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)) +
            scaledNodeGapEnergy (sampleResidueNodes p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have hTransformedRowCondition : ∀ j, residueClassAtSample p (sl ∘ ν) G (x j) = primePointEmbedding (K := PrimeFieldClosure p) p (v j) := fun j => rfl
    have hResidueNodesInjective : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, hTransformedRowCondition, hij])
    have hsum : ∑ j, nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (residueClassAtSample p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ sampleResidueNodes p (sl ∘ ν) G x, (CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p u)
          (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput u) w - t * conePairing F.T.β.η w) := by
      rw [sampleResidueNodes, Finset.sum_image (fun i _ j _ h => hResidueNodesInjective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [nodeFourierScore, hTransformedRowCondition, Function.leftInverse_invFun (primePointEmbedding (K := PrimeFieldClosure p) p).injective (v j)]
    have hN : (sampleResidueNodes p (sl ∘ ν) G x).card = k := by
      rw [sampleResidueNodes, Finset.card_image_of_injective _ hResidueNodesInjective]
      simp
    have hNN : Disjoint (sampleResidueNodes p (sl ∘ ν) G x) (finiteResidueNodes N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (primePointEmbedding (K := PrimeFieldClosure p) p).injective hc
      obtain ⟨c', hc', hEmbeddedResidueEq⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (hEmbeddedResidueEq.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ sampleResidueNodes p (sl ∘ ν) G x := by
      simp [sampleResidueNodes]
    have hKernelFiniteSupport : w.HasFiniteFiltrationDegree := (projective_limit_is_objective_support p _ _).fin
    have hE := sum_node_pairing_le_energy_bound exteriorLabel F.hw hy F.unitIntervalMeasure F.T hN hNN hinf hOneLeScaledCube hComparisonProfileEnergyLe hComparisonErrorNonneg hComparisonErrorLeOne w hKernelFiniteSupport
    rw [hsum]
    exact hE
  have hR := expect_kernel_norm_sq_le_score (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) (admissibleResidueClasses p N') k
    (nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (localPrime := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (sample_step_norm_le F) (node_fourier_score_sub_le_dist F) (by positivity)
    (by have := F.total_error_nonneg; have := F.window_error_nonneg; positivity) (fun w hw A' hA' => expect_node_pairing_sub_score_le F w hw A' hA')
  have hE := expect_scaled_node_gap_energy_le F
  have key := expect_sub_le_of_half_comparison (fun x => IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x)
    (fun x => radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (residueClassAtSample p (sl ∘ ν) G (x j))
          (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x)) -
          (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).degreeDefect)
    (fun x => scaledNodeGapEnergy (sampleResidueNodes p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) hPointwiseRewrite hR hE
  refine key.trans ?_
  have := combined_kernel_error_budget_le three_le_node_count hAlmostEverywhereCondition hy.long_scale_eq_count_mul_short hM1 F.total_error_nonneg F.window_error_nonneg hComparisonErrorNonneg hComparisonErrorLeTotal F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → DigitSampleSpace → ℤ} {ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ}

theorem sampled_filtration_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ≤ 6 * M ^ 2 := by
  have hb := shift_averages_bounded_decreasing F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine box_assemblies_norm_le_six_mul_sq exteriorLabel F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.unitIntervalMeasure
  · have := (shift_digit_profiles_le_budget F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (shift_digit_profiles_le_budget F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (ShuktaAnalysis.forwardAverageProfile e om i μ : ℝ) ≤ 4 * M
    linarith

theorem sampled_evaluation_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) ≤ 36 * M ^ 4 := by
  have hb := shift_averages_bounded_decreasing F.hyps
  have h := Cone.FiniteGradedFamilyFiltration.projective_assembly_norm_sq exteriorLabel (a := backwardShiftDigitAverage t lam e om) (c := forwardShiftDigitAverage e om) hb.1 hb.2 F.unitIntervalMeasure
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [node_box_zero_eq_pair_assembly] at h
  have hTerminalRelation := sampled_filtration_comparison F
  have h0 := radial_norm_nonneg (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput)
  rw [← h]
  calc radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem sampled_node_label_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (θ : Θ × G) (Z : W.M.F) (integerNodeProjectiveConv : dist (kernelPartitionFiltration W (Lv (ν θ.1))) Z ≤ η) :
    dist (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : DigitRenamingGroup) • digitSupportComplement W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold sampleStepFiltration
  rw [MetricCone.dist_scale_cone_points, Real.coe_toNNReal _ (by linarith)]
  have h1 := dist_box_le_sum_dist (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W ((Lv ∘ ν) θ.1))
    ((1 / 2 + e.toNNReal) • ((θ.2 : DigitRenamingGroup) • digitSupportComplement W I₀)) (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : DigitRenamingGroup) • digitSupportComplement W I₀))
  have h2 := dist_box_le_sum_dist (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput) (kernelPartitionFiltration W ((Lv ∘ ν) θ.1)) (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput) Z
  have hZ' : dist (kernelPartitionFiltration W ((Lv ∘ ν) θ.1)) Z ≤ η := integerNodeProjectiveConv
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem sampled_node_kernel_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, IsFixedOverFiniteDigits y ∧ dist (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n)
          (fun o => firstDigitInput o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ y) ⊞₂
        (ShiftedProfileRecurrence.halfPlusError e).toNNReal • (⟨(θ.2 : DigitRenamingGroup), I₀⟩ : DigitBlock).negateInput W)) ≤ t * η := by
  have hom : IsBoundedDecreasingDigitProfile n om := by
    refine Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth F.hyps.prefixAggregate ?_
    have h1 := F.hyps.depth_ge_cutoff_add_error_margin
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.entropy_drop_pos; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [exists_sum_complement_block, to_nnreal_half_add_error F.hyps.entropy_drop_pos.le]
  obtain ⟨v, L', h⟩ := F.lifts.endpoint_lift_at_prime_power θ.1
  rcases h with ⟨statusFlagWeight, ⟨shearEdge⟩⟩ | ⟨statusFlagWeight, ⟨shearEdge⟩⟩
  · have hl : Loc shearEdge.topDigitLabel := shearEdge.uniform_pair_with_endpoint_top_labels.1.1.comp Prod.snd
    refine ⟨kernelPartitionFiltration W shearEdge.topDigitLabel, (partitionFiltration_fixed_by_stabilizer hl).fixed_over_finite_digits_of_local hl, ?_⟩
    rw [← statusFlagWeight, ← (shearEdge.endpoint_boxes_split_top_digit exteriorLabel F.hw hom F.unitIntervalMeasure).1, equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure hom]
    exact sampled_node_label_comparison F θ _ shearEdge.tendsto_of_approximation
  · have hl : Loc shearEdge.shearedTopDigitLabel := shearEdge.uniform_pair_with_endpoint_top_labels.2.1.comp Prod.snd
    refine ⟨kernelPartitionFiltration W shearEdge.shearedTopDigitLabel, (partitionFiltration_fixed_by_stabilizer hl).fixed_over_finite_digits_of_local hl, ?_⟩
    rw [← statusFlagWeight, ← (shearEdge.endpoint_boxes_split_top_digit exteriorLabel F.hw hom F.unitIntervalMeasure).2, equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure hom]
    exact sampled_node_label_comparison F θ _ shearEdge.opposite_approx_dist_le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → DigitSampleSpace → ℤ} {ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ}

/-- Bounds the pointwise squared distance at 0 between the rescaled evaluation and target box sum on a valid tuple x. -/
theorem dist_sq_eval_zero_le_of_valid (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ)
    (x : Fin k → Θ × G) (hx : IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x) :
    dist (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber
        ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) ^ 2 -
        lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have three_le_node_count := F.three_le_node_count
  let c : Fin k → OnePoint (ZMod p) := fun j => (((sl (ν (x j).1) : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, residueClassAtSample p (sl ∘ ν) G (x j) = primePointEmbedding (K := PrimeFieldClosure p) p (c j) := fun j => rfl
  have hCodeInjective : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have hIndexRelation : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact hCodeInjective h.choose_spec
  have hNodeRepresentativeRightInverse : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [hIndexRelation]
  let z : OnePoint (ZMod p) → W.M.F := fun u => sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) (x (jx u))
  let L : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n) :=
    fun u o => firstDigitInput o + ((sl (ν (x (jx u)).1) : ℤ) : ZMod (p ^ n)) * secondDigitInput o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (sampled_node_kernel_comparison F (x (jx u))).choose
  let B : OnePoint (ZMod p) → DigitBlock := fun u => ⟨((x (jx u)).2 : DigitRenamingGroup), I₀⟩
  have hFiberCardOrComparison : ∀ s, (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber s =
      (primePointComplexFourierKernel N z).evaluationFiber s := by
    intro s
    unfold tupleClassFourierKernel primePointComplexFourierKernel
    rw [eval_projective_support_eq_section, eval_projective_support_eq_section]
    have hNormalizedCoordinateBound : N.map (primePointEmbedding (K := PrimeFieldClosure p) p) = Finset.univ.image (residueClassAtSample p (sl ∘ ν) G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [hNormalizedCoordinateBound]
    apply projective_conv_congr_nodes
    intro v statusFlagWeight
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp statusFlagWeight
    have h : ∃ j', residueClassAtSample p (sl ∘ ν) G (x j') = (residueClassAtSample p (sl ∘ ν) G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (primePointEmbedding (K := PrimeFieldClosure p) p).injective (c j), z, hIndexRelation]
  have hNormPreservation : radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) =
      radialNorm (primePointComplexFourierKernel N z) := by
    rw [← CompletedFamilyFiltration.norm_completed_filtration_eval _ ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ← CompletedFamilyFiltration.norm_completed_filtration_eval (primePointComplexFourierKernel N z) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      hFiberCardOrComparison]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ hCodeInjective]
    simp
  have hNN : Disjoint N (finiteResidueNodes N') := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have hResidueOfExcludedClassEq : b = ((sl (ν (x j).1) : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact F.lifts.off (x j).1 (hResidueOfExcludedClassEq ▸ hb)
  have hF : ∀ u ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput u (L u) ((fun _ => secondDigitInput) u) := by
    intro u hu
    have := integer_shear_is_node_frame firstDigitInput secondDigitInput (sl (ν (x (jx u)).1))
    rwa [show (((sl (ν (x (jx u)).1) : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from hNodeRepresentativeRightInverse u hu] at this
  have hy : ∀ u ∈ N, IsFixedOverFiniteDigits (y u) := fun u _ => (sampled_node_kernel_comparison F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂
      assemblePrimePowerDigitFiltration exteriorLabel n om ((fun _ => secondDigitInput) u)) ⊞₂ y u) ⊞₂ (ShiftedProfileRecurrence.halfPlusError e).toNNReal • (B u).negateInput W)) ≤ t * η :=
    fun u _ => (sampled_node_kernel_comparison F (x (jx u))).choose_spec.2
  have hLogarithmicWidthBound : η ≤ 1 := by linarith [F.combined_error_le_total_sq, F.hδ1, F.hη, F.support_error_nonneg, F.base_error_nonneg, F.base_error_le_comparison_error]
  have hε₀ : 0 ≤ ε₁ := F.base_error_nonneg.trans F.base_error_le_comparison_error
  have hε₁ : ε₁ ≤ 1 := by linarith [F.combined_error_le_total_sq, F.hδ1, F.hη, F.support_error_nonneg]
  have hFourthPowerScaleBound : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := dist_eval_to_target_profile_box exteriorLabel F.hyps F.unitIntervalMeasure F.T hN hNN L (fun _ => secondDigitInput) hF y hy B z F.hη hLogarithmicWidthBound hz (M := 36 * M ^ 4) hFourthPowerScaleBound
    (sampled_evaluation_comparison F) hε₀ hε₁ F.base_error_nonneg F.base_error_le_comparison_error
  rw [prime_point_embedding_at_zero, node_box_zero_eq_pair_assembly, ← hFiberCardOrComparison, ← hNormPreservation] at hl
  have hConstructionWitness : 0 < lam := by
    rw [F.hyps.long_scale_eq_count_mul_short]
    have := F.hyps.interval_scale_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have hPositiveLimitOrScale : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hConstructionWitness).ne'
  have hP : assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput =
      lam.toNNReal⁻¹ • (lam.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput)) := by
    rw [smul_smul, inv_mul_cancel₀ hPositiveLimitOrScale, one_smul]
  rw [hP, MetricCone.dist_scale_cone_points, NNReal.coe_inv, Real.coe_toNNReal _ hConstructionWitness.le]
  have hLowerEstimate : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G)
        (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (lam.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) ^ 2 -
        lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * hLowerEstimate

open Classical in
/-- Bounds the expectation over random tuples of the squared evaluation error at 0 on valid configurations. -/
theorem expect_dist_sq_eval_zero_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        dist (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  have three_le_node_count := F.three_le_node_count
  haveI : Nonempty Θ := F.lifts.endpoint_family_nonempty
  have hConstructionWitness : 0 < lam := by
    rw [F.hyps.long_scale_eq_count_mul_short]
    have := F.hyps.interval_scale_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have hScalarSignOrAnnihilation : 0 ≤ η + ε₁ := by linarith [F.hη, F.base_error_nonneg, F.base_error_le_comparison_error]
  have hPointwiseRewrite : ∀ x : Fin k → Θ × G,
      (if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        dist (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber
          ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact dist_sq_eval_zero_le_of_valid F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) hScalarSignOrAnnihilation
  refine (Finset.expect_le_expect fun x _ => hPointwiseRewrite x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (expect_kernel_norm_sq_sub_energy_le F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have hLowerEstimate : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have hEdgeAndComparisonErrorLeTotal : η + ε₁ ≤ δ := by nlinarith [F.combined_error_le_total_sq, F.hη, F.support_error_nonneg, F.total_error_nonneg, F.hδ1]
  have hX : δ ≤ (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
    have h1 := F.window_error_nonneg
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 * ρ := by positivity
    linarith
  have hFourthPowerScaleBound : 0 ≤ M ^ 4 := by positivity
  have hErrorMajorantBound : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) :=
    mul_nonneg hFourthPowerScaleBound (F.total_error_nonneg.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ)) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ)) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ))) * hLowerEstimate
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) :=
    mul_le_mul_of_nonneg_left (hEdgeAndComparisonErrorLeTotal.trans hX) hFourthPowerScaleBound
  nlinarith

/-- Proves the uniform worst-case distance bound 20 * M ^ 2 at 0 for any tuple x. -/
theorem dist_eval_zero_le_twenty_sq (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (x : Fin k → Θ × G) :
    dist (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
      (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ≤ 20 * M ^ 2 := by
  classical
  have hConstructionWitness : 0 < lam := by
    rw [F.hyps.long_scale_eq_count_mul_short]
    have := F.hyps.interval_scale_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.interval_scale_pos
  have hM := F.hM
  have hFiberCardOrComparison : radialNorm ((tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber
      ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) ≤ k * (8 * t * M ^ 2) := by
    unfold tupleClassFourierKernel
    rw [eval_projective_support_eq_section]
    refine (norm_projective_conv_le_sum p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact sample_step_norm_le F _
      · rw [radial_norm_zero]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hDistanceComparison := dist_triangle (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) 0
    (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput)
  rw [dist_comm 0] at hDistanceComparison
  have h1 : dist (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) 0 ≤ 8 * M ^ 2 := by
    change radialNorm _ ≤ _
    rw [radial_norm_smul, NNReal.coe_inv, Real.coe_toNNReal _ hConstructionWitness.le]
    have hPositiveMargin : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.long_scale_eq_count_mul_short]
      have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * radialNorm _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := hPositiveMargin
  have h2 : dist (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) 0 ≤ 6 * M ^ 2 := sampled_filtration_comparison F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations.RestrictedProductCounts

variable {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T]

theorem card_pi_finset_one_restriction (Z : Finset T) (j : ι) :
    (Fintype.piFinset fun a => if a = j then Z else (Finset.univ : Finset T)).card * Fintype.card T =
      Z.card * Fintype.card (ι → T) := by
  have h1 : ∏ a, (if a = j then Z else (Finset.univ : Finset T)).card =
      Z.card * ∏ a ∈ (Finset.univ : Finset ι).erase j, Fintype.card T := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos (rfl : j = j)]
    congr 1
    exact Finset.prod_congr rfl fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), Finset.card_univ]
  have h2 : ∏ _a : ι, Fintype.card T = Fintype.card T * ∏ a ∈ (Finset.univ : Finset ι).erase j, Fintype.card T :=
    (Finset.mul_prod_erase Finset.univ (fun _ => Fintype.card T) (Finset.mem_univ j)).symm
  rw [Fintype.card_piFinset, Fintype.card_pi, h1, h2]
  ring

theorem card_pi_finset_two_restrictions (Z₁ Z₂ : Finset T) {i j : ι} (hij : i ≠ j) :
    (Fintype.piFinset fun a => if a = i then Z₁ else if a = j then Z₂ else (Finset.univ : Finset T)).card *
      (Fintype.card T * Fintype.card T) = Z₁.card * Z₂.card * Fintype.card (ι → T) := by
  have hj : j ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have h1 : ∏ a, (if a = i then Z₁ else if a = j then Z₂ else (Finset.univ : Finset T)).card =
      Z₁.card * (Z₂.card * ∏ a ∈ ((Finset.univ : Finset ι).erase i).erase j, Fintype.card T) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos (rfl : i = i),
      ← Finset.mul_prod_erase _ _ hj, if_neg hij.symm, if_pos (rfl : j = j)]
    congr 2
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)), if_neg (Finset.ne_of_mem_erase ha),
      Finset.card_univ]
  have h2 : ∏ _a : ι, Fintype.card T =
      Fintype.card T * (Fintype.card T * ∏ a ∈ ((Finset.univ : Finset ι).erase i).erase j, Fintype.card T) := by
    rw [Finset.mul_prod_erase _ (fun _ => Fintype.card T) hj,
      Finset.mul_prod_erase _ (fun _ => Fintype.card T) (Finset.mem_univ i)]
  rw [Fintype.card_piFinset, Fintype.card_pi, h1, h2]
  ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations.RestrictedProductCounts

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ : Type} [Fintype Θ]
  {ν : Θ → Λ} {sl : Λ → ℤ} {k : ℕ} {ρ : ℝ}

open Classical in
theorem invalid_tuple_fraction_le_atoms
    (hatom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
      Fintype.card Θ ≤ ρ)
    (hoff : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N') :
    ((Finset.univ.filter fun x : Fin k → Θ × G =>
        ¬ IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x).card : ℝ) /
      Fintype.card (Fin k → Θ × G) ≤ (k : ℝ) * (k + 1) * ρ := by
  set cl : Θ × G → ZMod p := fun t => ((sl (ν t.1) : ℤ) : ZMod p) with hExtensionProperty
  set zCopies : ZMod p → Finset (Θ × G) := fun c => Finset.univ.filter fun t => cl t = c with hZc
  have hρ : 0 ≤ ρ := le_trans (by positivity) (hatom 0)
  have hPrimePointMap : Function.Injective fun c : ZMod p => primePointEmbedding (K := PrimeFieldClosure p) p (c : OnePoint (ZMod p)) :=
    (primePointEmbedding (K := PrimeFieldClosure p) p).injective.comp OnePoint.coe_injective
  have hProductResidueFiberCard : ∀ c, (zCopies c).card =
      (Finset.univ.filter fun θ : Θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card * Fintype.card G := by
    intro c
    rw [← Finset.card_univ (α := G), ← Finset.card_product]
    congr 1
    ext t
    simp [hZc, hExtensionProperty]
  have hFiberCardinalityBound : ∀ c, ((zCopies c).card : ℝ) ≤ ρ * Fintype.card (Θ × G) := by
    intro c
    rw [hProductResidueFiberCard, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · have h := Finset.card_filter_le (Finset.univ : Finset Θ) fun θ : Θ => ((sl (ν θ) : ℤ) : ZMod p) = c
      rw [Finset.card_univ, h0] at h
      rw [Nat.le_zero.1 h, h0]
      simp
    · exact (div_le_iff₀ (by exact_mod_cast h0)).1 (hatom c)
  have hsum : ∑ c, (zCopies c).card = Fintype.card (Θ × G) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cl) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hA : ∀ j : Fin k, ((Fintype.piFinset fun a => if a = j then zCopies 0 else (Finset.univ : Finset (Θ × G))).card : ℝ)
      ≤ ρ * Fintype.card (Fin k → Θ × G) := by
    intro j
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × G)) with h0 | h0
    · have hScalarNeZero : Fintype.card (Fin k → Θ × G) = 0 := by
        rw [Fintype.card_fun, h0, Fintype.card_fin]; exact zero_pow (Fin.pos j).ne'
      have h := Finset.card_le_univ (Fintype.piFinset fun a => if a = j then zCopies 0 else (Finset.univ : Finset (Θ × G)))
      rw [hScalarNeZero, Nat.le_zero] at h
      rw [h, hScalarNeZero]
      simp
    · have hpos : (0 : ℝ) < Fintype.card (Θ × G) := by exact_mod_cast h0
      have e : ((Fintype.piFinset fun a => if a = j then zCopies 0 else (Finset.univ : Finset (Θ × G))).card : ℝ) *
          Fintype.card (Θ × G) = (zCopies 0).card * Fintype.card (Fin k → Θ × G) := by
        exact_mod_cast RestrictedProductCounts.card_pi_finset_one_restriction (zCopies 0) j
      refine le_of_mul_le_mul_right ?_ hpos
      rw [e]
      calc ((zCopies 0).card : ℝ) * Fintype.card (Fin k → Θ × G)
          ≤ (ρ * Fintype.card (Θ × G)) * Fintype.card (Fin k → Θ × G) :=
            mul_le_mul_of_nonneg_right (hFiberCardinalityBound 0) (Nat.cast_nonneg _)
        _ = ρ * Fintype.card (Fin k → Θ × G) * Fintype.card (Θ × G) := by ring
  have hC : ∀ q : Fin k × Fin k, q.1 ≠ q.2 → ((Finset.univ.biUnion fun c : ZMod p => Fintype.piFinset fun a =>
      if a = q.1 then zCopies c else if a = q.2 then zCopies c else (Finset.univ : Finset (Θ × G))).card : ℝ) ≤
      ρ * Fintype.card (Fin k → Θ × G) := by
    intro q hq
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × G)) with h0 | h0
    · have hScalarNeZero : Fintype.card (Fin k → Θ × G) = 0 := by
        rw [Fintype.card_fun, h0, Fintype.card_fin]; exact zero_pow (Fin.pos q.1).ne'
      have h : ∀ c, (Fintype.piFinset fun a => if a = q.1 then zCopies c else if a = q.2 then zCopies c else
          (Finset.univ : Finset (Θ × G))).card = 0 := by
        intro c
        have h := Finset.card_le_univ (Fintype.piFinset fun a => if a = q.1 then zCopies c else if a = q.2 then zCopies c else
          (Finset.univ : Finset (Θ × G)))
        omega
      simp [h, hScalarNeZero]
    · have hpos : (0 : ℝ) < Fintype.card (Θ × G) := by exact_mod_cast h0
      have e : ∀ c, ((Fintype.piFinset fun a => if a = q.1 then zCopies c else if a = q.2 then zCopies c else
          (Finset.univ : Finset (Θ × G))).card : ℝ) * (Fintype.card (Θ × G) * Fintype.card (Θ × G)) =
          (zCopies c).card * (zCopies c).card * Fintype.card (Fin k → Θ × G) := fun c => by
        exact_mod_cast RestrictedProductCounts.card_pi_finset_two_restrictions (zCopies c) (zCopies c) hq
      refine le_of_mul_le_mul_right ?_ (mul_pos hpos hpos)
      rw [Finset.sum_mul, Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_mul]
      have hs : ∑ c, ((zCopies c).card : ℝ) * (zCopies c).card ≤
          ρ * Fintype.card (Θ × G) * Fintype.card (Θ × G) := by
        calc ∑ c, ((zCopies c).card : ℝ) * (zCopies c).card ≤ ∑ c, ρ * Fintype.card (Θ × G) * (zCopies c).card :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hFiberCardinalityBound c) (Nat.cast_nonneg _)
          _ = ρ * Fintype.card (Θ × G) * ∑ c, ((zCopies c).card : ℝ) := by rw [Finset.mul_sum]
          _ = ρ * Fintype.card (Θ × G) * Fintype.card (Θ × G) := by rw [← Nat.cast_sum, hsum]
      calc (∑ c, ((zCopies c).card : ℝ) * (zCopies c).card) * Fintype.card (Fin k → Θ × G)
          ≤ (ρ * Fintype.card (Θ × G) * Fintype.card (Θ × G)) * Fintype.card (Fin k → Θ × G) :=
            mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
        _ = ρ * Fintype.card (Fin k → Θ × G) * (Fintype.card (Θ × G) * Fintype.card (Θ × G)) := by ring
  have hcover : (Finset.univ.filter fun x : Fin k → Θ × G =>
        ¬ IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x) ⊆
      (Finset.univ.biUnion fun j : Fin k =>
        Fintype.piFinset fun a => if a = j then zCopies 0 else (Finset.univ : Finset (Θ × G))) ∪
      ((Finset.univ.filter fun q : Fin k × Fin k => q.1 ≠ q.2).biUnion fun q =>
        Finset.univ.biUnion fun c : ZMod p => Fintype.piFinset fun a =>
          if a = q.1 then zCopies c else if a = q.2 then zCopies c else (Finset.univ : Finset (Θ × G))) := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    unfold IsValidClassTuple at hx'
    by_cases hinj : Function.Injective (residueClassAtSample p (sl ∘ ν) G ∘ x)
    · have hPointwiseSquaredBound : ¬ ∀ j, residueClassAtSample p (sl ∘ ν) G (x j) ∈ admissibleResidueClasses p N' := fun h => hx' ⟨hinj, h⟩
      push_neg at hPointwiseSquaredBound
      obtain ⟨j, hj⟩ := hPointwiseSquaredBound
      have h0 : cl (x j) = 0 := by
        by_contra hSideCondition
        exact hj ⟨cl (x j), rfl, hoff (x j).1, hSideCondition⟩
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun a => ?_⟩)
      split_ifs with ha
      · subst ha
        simp [hZc, h0]
      · exact Finset.mem_univ _
    · obtain ⟨a, b, hab, hSideCondition⟩ := Function.not_injective_iff.1 hinj
      have hc : cl (x a) = cl (x b) := hPrimePointMap hab
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hSideCondition⟩,
        Finset.mem_biUnion.2 ⟨cl (x a), Finset.mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩⟩)
      split_ifs with h1 h2
      · subst h1
        simp [hZc]
      · subst h2
        simp [hZc, hc]
      · exact Finset.mem_univ _
  have hExceptionalPrimeEstimate : ((Finset.univ.filter fun x : Fin k → Θ × G =>
        ¬ IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x).card : ℝ) ≤
      (k : ℝ) * (k + 1) * ρ * Fintype.card (Fin k → Θ × G) := by
    refine (Nat.cast_le.2 ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _))).trans ?_
    rw [Nat.cast_add]
    have h1 : ((Finset.univ.biUnion fun j : Fin k =>
        Fintype.piFinset fun a => if a = j then zCopies 0 else (Finset.univ : Finset (Θ × G))).card : ℝ) ≤
        k * (ρ * Fintype.card (Fin k → Θ × G)) := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine (Finset.sum_le_sum fun j _ => hA j).trans ?_
      simp
    have h2 : (((Finset.univ.filter fun q : Fin k × Fin k => q.1 ≠ q.2).biUnion fun q =>
        Finset.univ.biUnion fun c : ZMod p => Fintype.piFinset fun a =>
          if a = q.1 then zCopies c else if a = q.2 then zCopies c else (Finset.univ : Finset (Θ × G))).card : ℝ) ≤
        (k * k) * (ρ * Fintype.card (Fin k → Θ × G)) := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine (Finset.sum_le_sum fun q hq => hC q (Finset.mem_filter.1 hq).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hρ (Nat.cast_nonneg _))
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) fun q => q.1 ≠ q.2
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
      exact_mod_cast h
    calc _ ≤ k * (ρ * Fintype.card (Fin k → Θ × G)) + (k * k) * (ρ * Fintype.card (Fin k → Θ × G)) :=
          add_le_add h1 h2
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin k → Θ × G)) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact mul_nonneg (by positivity) hρ
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    exact hExceptionalPrimeEstimate

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShortIntervalDigitAverages
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

/-- Cauchy-Schwarz bound showing the average of a nonnegative function is at most its root-mean-square. -/
theorem fintype_avg_le_sqrt_avg_sq {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
/-- Bounds both the bad-event probability and average approximation distance of a random tuple at prime P by S⁻¹ ^ 8. -/
theorem random_tuple_failure_and_dist_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ}
    {ζ : ℝ} (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform (commonRefinement (E 0) (E 1)))
    {G : Subgroup DigitRenamingGroup} [Fintype G] {ε₁ δ' δ η stabilityMargin ζ' : ℝ}
    (F : DigitFiltrationRelations.ShearGraphEstimateData (w.sys P h7) n (E 0) (T.rescaleDifferenceResidue P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.fieldTripleSupport Y N') G
      (T.unusedGridResidues β P n (w.fieldSamplingBoxWidth Y S) k) (w.taggedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (w.unshiftedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S))
      (T.shiftedBasisBoxPoint β P (H' := w.fieldSamplingBoxWidth Y S)) (T.assemblePairingCoordinates P n) (T.timeBitLength β N') ε₁ δ' δ S η stabilityMargin ζ' (1 / (w.fieldSamplingBoxWidth Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.fieldSamplingBoxWidth Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (hHouseEstimate : ∀ b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S)),
      NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hUpdatedPushFromSelector : ∀ b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S)), T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0)
    (hRootMeanSquareErrorLe : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.fieldSamplingBoxWidth Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (hInvalidTupleContributionLe : (k : ℝ) * (k + 1) / w.fieldSamplingBoxWidth Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G =>
        ¬ (T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G,
        if (T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P then
          dist ((T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).projectiveNodeAverage P
              (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E))
            (w.toRationalShuktaData.assembleDigitBox P n ![ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t ((k : ℝ) * t)) e om, ShuktaAnalysis.forwardAverageProfile e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.fieldSamplingBoxWidth Y S with hParameterLowerBound
  set sampleNodePackage := T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector with hSamplePackageComparison
  set validSampleTuple : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    IsValidClassTuple (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G) (DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) (T.unusedGridResidues β P n H' k)) x
    with hComparisonCompatible
  have hValidTupleDiscriminantCoprime : ∀ x, validSampleTuple x → (sampleNodePackage x).IsDiscriminantCoprimePrime P := fun x hx =>
    (T.sampled_discriminant_coprime_iff_valid β hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector hIn hP hn F.lifts.off x).2
      (by rw [T.repair_node_tuple_eq_of_valid β hk hx]; exact hx)
  have hSampleOrCouplingBound := DigitFiltrationRelations.invalid_tuple_fraction_le_atoms (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.endpoint_family_nonempty
  have hTupleCardPos : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have hScalarSignOrAnnihilation : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have hLowerEndpoint : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right hScalarSignOrAnnihilation hS2
      _ ≤ S⁻¹ ^ 8 / 2 := hInvalidTupleContributionLe
  have hFailureOrResidueRatioLe : ((Finset.univ.filter fun x => ¬ validSampleTuple x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine hSampleOrCouplingBound.trans (le_of_eq ?_)
    rw [mul_one_div]
  have hNoncoprimeSampleCountLe : ((Finset.univ.filter fun x => ¬ (sampleNodePackage x).IsDiscriminantCoprimePrime P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ validSampleTuple x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (hValidTupleDiscriminantCoprime x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (sampleNodePackage x).IsDiscriminantCoprimePrime P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ validSampleTuple x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right hNoncoprimeSampleCountLe hTupleCardPos.le
      _ ≤ (k : ℝ) * (k + 1) / H' := hFailureOrResidueRatioLe
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.depth_ge_cutoff_add_error_margin
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.entropy_drop_pos; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : IsBoundedDecreasingDigitProfile n om := ShuktaAnalysis.Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth F.hyps.prefixAggregate hi₀
    have hst := ShuktaAnalysis.ShiftDigitProfiles.shift_averages_bounded_decreasing F.hyps
    set targetFiberBox := assemblePrimePowerDigitFiltration (w.sys P h7) n (ShuktaAnalysis.ShiftProfilePairing.backwardShiftDigitAverage t ((k : ℝ) * t) e om) (E 0) ⊞₂
      assemblePrimePowerDigitFiltration (w.sys P h7) n (ShuktaAnalysis.ShiftProfilePairing.forwardShiftDigitAverage e om) (T.rescaleDifferenceResidue P n (E 1)) with hTargetPairBoxDef
    have hDigitMidpointFormula : w.toRationalShuktaData.assembleDigitBox P n ![ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t ((k : ℝ) * t)) e om, ShuktaAnalysis.forwardAverageProfile e om] E =
        (w.core P).levelSliceRel targetFiberBox := by
      rw [T.reduced_pair_assembly_eq_core_boxes h7 hIn hP hn hst.1 hst.2 hE, hTargetPairBoxDef, (w.core P).core_map_box]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (tupleClassFourierKernel (P : ℕ) (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G)
          (DigitFiltrationRelations.sampleStepFiltration (w.sys P h7) n om (E 0) (T.rescaleDifferenceResidue P n (E 1)) t e (w.fieldTripleSupport Y N') G (T.timeBitLength β N' ∘ w.taggedBasisBoxPoint β))
            y).evaluationFiber ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) targetFiberBox with hd
    have hPrimaryStepRepresentation : ∀ x, (sampleNodePackage x).IsDiscriminantCoprimePrime P → dist ((sampleNodePackage x).projectiveNodeAverage P (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E))
        (w.toRationalShuktaData.assembleDigitBox P n ![ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t ((k : ℝ) * t)) e om, ShuktaAnalysis.forwardAverageProfile e om] E) =
          d (T.repairNodeTuple β hk x) := by
      intro x hx
      rw [hSamplePackageComparison, T.reduce_sampled_eval_zero_eq_conv β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x hx, hDigitMidpointFormula,
        (w.core P).isometry_core_filtration_map.dist_eq]
    have hUniformEvalErrorLe : ∀ y, d y ≤ 20 * S ^ 2 := fun y => DigitFiltrationRelations.dist_eval_zero_le_twenty_sq F y
    have hDenominatorCondition : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have hScalePowerLowerBound : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have hPointwiseTermControl : ∀ x, (if (sampleNodePackage x).IsDiscriminantCoprimePrime P then dist ((sampleNodePackage x).projectiveNodeAverage P (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E))
        (w.toRationalShuktaData.assembleDigitBox P n ![ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t ((k : ℝ) * t)) e om, ShuktaAnalysis.forwardAverageProfile e om] E) else 0) ≤
        (if validSampleTuple x then d x else 0) + (if validSampleTuple x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (sampleNodePackage x).IsDiscriminantCoprimePrime P <;> by_cases hx : validSampleTuple x
      · rw [if_pos hg, if_pos hx, if_pos hx, hPrimaryStepRepresentation x hg, T.repair_node_tuple_eq_of_valid β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, hPrimaryStepRepresentation x hg, zero_add]; exact hUniformEvalErrorLe _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact hDenominatorCondition x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact hScalePowerLowerBound
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => hPointwiseTermControl x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if validSampleTuple x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ validSampleTuple x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have hUniformCoreExistence := DigitFiltrationRelations.expect_dist_sq_eval_zero_le F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at hUniformCoreExistence
    have hj := fintype_avg_le_sqrt_avg_sq (fun x => if validSampleTuple x then d x else 0)
      (fun x => by by_cases hx : validSampleTuple x <;> simp only [hx, if_true, if_false] <;> [exact hDenominatorCondition x; exact le_rfl])
    have hsq : ∀ x, (if validSampleTuple x then d x else 0) ^ 2 = if validSampleTuple x then d x ^ 2 else 0 := fun x => by
      by_cases hx : validSampleTuple x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if validSampleTuple x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans hRootMeanSquareErrorLe)
      rw [← e1]
      exact hUniformCoreExistence
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ validSampleTuple x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ validSampleTuple x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left hFailureOrResidueRatioLe hScalePowerLowerBound
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := hInvalidTupleContributionLe
    calc _ ≤ ((∑ x, if validSampleTuple x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ validSampleTuple x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum hTupleCardPos.le
      _ = (∑ x, if validSampleTuple x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ validSampleTuple x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShortIntervalDigitAverages
end
end
end

section
@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis ShuktaAnalysis.Field ShuktaAnalysis.ShiftDigitProfiles

set_option maxHeartbeats 800000 in
/-- Unconditionally establishes the prime-system mixing and projection estimate for a Galois number field L. -/
theorem prime_system_mixing_theorem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : HasShortWindowProjectiveApprox L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ hShortPrimeSupport hq hlq hWindowBaseLeFromScale
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.card_basis_index_eq_finrank
  rw [← hdc] at hShortPrimeSupport hWindowBaseLeFromScale ⊢
  set d := Fintype.card w.D with hFieldDegreeDef
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.fieldConstant ^ 10 ≤ S := hR.2.2
  have hIn : w.HasFiniteSupportBound ω := hR.2.1
  have hc1 : 100 ≤ w.fieldConstant := w.uniform_field_degree_estimates.hundred
  have hDerivedBoundOrVanishing : 1 ≤ d := w.one_le_card_basis_index
  have hSupportOrDimensionBound : (d : ℝ) ≤ w.fieldConstant := w.card_basis_index_le_field_constant
  have hD : 0 < d := hDerivedBoundOrVanishing
  have hScalePowerComparison : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) hWindowBaseLeFromScale
    omega
  have hSecondLowerBound : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have hLogModulusBudget : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have hYStrict : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hLocalComponentIdentity : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast hSecondLowerBound
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ hLocalComponentIdentity (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := hShortPrimeSupport.tripleDivisorData with hT
  have hSupportedPrimeWindowBounds := hShortPrimeSupport.1
  refine ⟨T.V β N', T.triple_variable_is_regular_shift_pair β hSecondLowerBound hN2 hS1 hScalePowerComparison hIn hSupportedPrimeWindowBounds (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk node_count_mul_scale_le_prime hRelTendstoZero hBS hn om hom hle hPrimaryStepRepresentation _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.prime_weights_sum_one
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.field_triple_window_numeric_bounds hS hc hc1 hDerivedBoundOrVanishing hSupportOrDimensionBound ht hk node_count_mul_scale_le_prime (hSupportedPrimeWindowBounds P hP).1 (hSupportedPrimeWindowBounds P hP).2 hq' hLogModulusBudget
  obtain ⟨-, ⟨hSizeComparedToOne, hSubsetMembershipCase, -, h3, -, hOneLeDoubleWindowBase, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast hRelTendstoZero
  have he0 : 0 < e := by positivity
  have hErrorLeQuarter : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : HasShiftProfileConditions t ((k : ℝ) * t) e S k i₀ n om :=
    { interval_scale_pos := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      long_scale_eq_count_mul_short := rfl
      entropy_drop_pos := he0
      error_le_scale_bound := hErrorLeQuarter
      depth_ge_cutoff_add_error_margin := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      prefixAggregate := hom
      profile_height_le_scale := hle
      profile_le_succ_add_increment := hPrimaryStepRepresentation }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (hSupportedPrimeWindowBounds P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.tripleFiberCard Y N' := by
    unfold ShuktaAnalyticData.tripleFiberCard
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      IsLocallyUniform (commonRefinement (E 0) (E 1)) ∧ w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N')) I)],
        Nonempty (DigitFiltrationRelations.ShearGraphEstimateData (w.sys P (h7 P hP)) n (E 0) (T.rescaleDifferenceResidue P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.fieldTripleSupport Y N') (Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N')) I) (T.unusedGridResidues β P n (w.fieldSamplingBoxWidth Y S) k)
          (w.taggedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (w.unshiftedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (T.shiftedBasisBoxPoint β P (H' := w.fieldSamplingBoxWidth Y S))
          (T.assemblePairingCoordinates P n) (T.timeBitLength β N') (TripleWindowEstimates.reciprocalBlockError S k) (1 / k) (S⁻¹ ^ 30) S (w.fieldTripleEntropyRadius S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.gridTranslationError Y S) (1 / (w.fieldSamplingBoxWidth Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, hAlmostEverywhereCondition, three_le_node_count, hSamplingScaleConstraint, -, log_node_abs_le_sq⟩, ⟨hGridSidePos, -, hProfileOrStepWitness, hPullbackComparison, hSamplingBoxNormLtPrime, -, hζ'⟩, -,
      ⟨hDensityOrProjectionEq, hQ, -, hPrimeScaleErrorBound, hCoordinateCouplingBudget, -, hTauFormula, -⟩, ⟨support_error_nonneg, hScaledErrorAndValuationBounds, hδ1, -⟩, ⟨hNormNonneg, hCriticalValueCondition⟩, -⟩ := num P hP
    have hImageMonotone := (hSupportedPrimeWindowBounds P hP).1
    have hPrimeLeTwiceCenter : (P : ℕ) ≤ 2 * Y := by
      have h1 := (hSupportedPrimeWindowBounds P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have hYStrict : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, hJointUniformResidues, -, hCouplingDisagreementBound⟩ := T.exists_approx_uniform_reduction β hSecondLowerBound hN2 (hIn hP) hImageMonotone hDensityOrProjectionEq
    have hSampleCoordinatesJointUniform : IsLocallyUniform (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact joint_uniform_fin_two_iff_pair.2 hJointUniformResidues
    have hLeadingTermCondition : w.IsApproximateUniformResidueFamily P n (TripleWindowEstimates.originEvaluationDefectSum P n N') E (T.V β N') :=
      ⟨hSampleCoordinatesJointUniform, fun α => by unfold TripleWindowEstimates.originEvaluationDefectSum; exact_mod_cast hCouplingDisagreementBound α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have prime_power_error_le_tau_eighth := T.residue_approx_normalized_triple β hIn hP hn1 hLeadingTermCondition
    have hτ1 : w.fieldTripleMismatchBudget S P n Y N' ≤ 1 :=
      hTauFormula.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have hNormPreservation : Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) log_node_abs_le_sq
    have hL := T.interval_nodes_satisfy_shear_lift_law β (k := k) hIn hP hn1 hSecondLowerBound hN2 hImageMonotone hPrimeLeTwiceCenter hQ hS hc hc1 hSupportOrDimensionBound hζ' hLeadingTermCondition hτ1 hGridSidePos hPullbackComparison hSamplingBoxNormLtPrime
      (by omega) hNormPreservation
    obtain ⟨hcard, -⟩ := T.unused_grid_residues_card_and_avoid β P n (w.fieldSamplingBoxWidth Y S) k (by omega)
    have hProfilePairingLower : radialNorm (kernelPartitionFiltration (w.core P).W' (restrictDigitCoordinates (w.fieldTripleSupport Y N'))) + 1 ≤ S := by
      have h1 := (interval_partitions_and_compl_norm_le (w.core P).W' hSecondLowerBound hM2).1
      change radialNorm (kernelPartitionFiltration (w.core P).W' (restrictDigitCoordinates (ShuktaAnalysis.tripleTensorSupport Y (w.tripleFiberCard Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) log_node_abs_le_sq
    refine ⟨E, hJointUniformResidues, ⟨hSampleCoordinatesJointUniform, fun α => (hLeadingTermCondition.2 α).trans hCoordinateCouplingBudget⟩, ?_⟩
    exact DigitFiltrationRelations.eventually_exists_shear_graph_data (w.sys P (h7 P hP)) w.explicit_digit_interval_criteria hyps (joint_uniform_fin_two_iff_pair.1 prime_power_error_le_tau_eighth.1)
      (fun i => T.normalized_triple_depends_on_support β hSecondLowerBound hN2 i) prime_power_error_le_tau_eighth hL hcard hS1 hnS hnp hProfilePairingLower hAlmostEverywhereCondition (hCriticalValueCondition.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) hNormNonneg three_le_node_count hSamplingScaleConstraint hPrimeScaleErrorBound support_error_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hScaledErrorAndValuationBounds hδ1
      (by positivity)
  choose E hJointUniformResidues hNodeHeightOrConstructionEq hI using hex
  have hEventuallyLocal : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N')) I)],
        Nonempty (DigitFiltrationRelations.ShearGraphEstimateData (w.sys P (h7 P hP)) n (E P hP 0) (T.rescaleDifferenceResidue P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.fieldTripleSupport Y N') (Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N')) I) (T.unusedGridResidues β P n (w.fieldSamplingBoxWidth Y S) k)
          (w.taggedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (w.unshiftedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (T.shiftedBasisBoxPoint β P (H' := w.fieldSamplingBoxWidth Y S))
          (T.assemblePairingCoordinates P n) (T.timeBitLength β N') (TripleWindowEstimates.reciprocalBlockError S k) (1 / k) (S⁻¹ ^ 30) S (w.fieldTripleEntropyRadius S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.gridTranslationError Y S) (1 / (w.fieldSamplingBoxWidth Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, hAuxiliarySupportWitness⟩ := hEventuallyLocal.exists
  haveI : Finite (Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N')) I) := Lift.projection_comparison_bound _ _
  letI : Fintype (Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have hHouseEstimate := T.house_sampled_interval_node_le β hc1 hSupportOrDimensionBound hζ hS h3 hOneLeDoubleWindowBase
  have hUpdatedPushFromSelector := T.sampled_interval_node_ne_zero β hc1 hSupportOrDimensionBound hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N')) I, inferInstance,
    ⟨w.canonicalNodeTuple hSubsetMembershipCase⟩, T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hSecondLowerBound hN2 hD hSubsetMembershipCase hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector, ?_⟩
  intro P hP
  obtain ⟨F⟩ := hAuxiliarySupportWitness P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨hRootMeanSquareErrorLe, hInvalidTupleContributionLe⟩⟩ := num P hP
  have hs := ShortIntervalDigitAverages.random_tuple_failure_and_dist_le T β (h7 P hP) hIn hP hn1 (hJointUniformResidues P hP) F hSecondLowerBound hN2 hD hSubsetMembershipCase hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector
    hRootMeanSquareErrorLe hInvalidTupleContributionLe hS1
  exact ⟨hs.1, E P hP, hNodeHeightOrConstructionEq P hP, hs.2⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Computes the integer rank cutoff at the scale parameter β T² and T. -/
def scaleRankCutoff (sc : DigitApproximationScales) (g : IsScaledIntegral) : ℕ := filtrationRankCutoff (g.β * sc.T ^ 2) sc.T

namespace SingleShearTransferDatum
variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
  (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)

def R₀ : ℕ := ⌈2 * shearProfileData.MatchesOrbitActivity * sc.T ^ 4⌉₊ + 4

/-- Computes the total squared L2 norm of the scaled digit-profile family. -/
def profileL2NormSq : ℝ := sumLogSelfPairing sc.n shearProfileData.b

def D₁ : ℝ := profileDiffIntegralSum sc.n (shearProfileData.b (none, shearProfileData.τ)) (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ))

def divisorConstrainedLevel (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((shearProfileData.b (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', logTotalValuation sc.n (shearProfileData.b (some γ, τ'))

end SingleShearTransferDatum

/-- Packages a k-node projective filtration configuration with norm, pairing, approximation, and mean estimates. -/
structure ProjectiveNodePackage {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
    {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  nodes_injective : Function.Injective cN
  nodes_in_neg_interval : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  nodes_disjoint_forbidden : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : PolynomialFiltrations.DivisorFiltrationData w.W.M k
  hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = shearProfileData.R₀
  err : ℝ
  err_nonneg : 0 ≤ err
  card_mul_inv_T_pow_five_le : err ≤ g.β ^ 2 * sc.T ^ 30
  node_norm_sq_le : ∀ v, (k : ℝ) ^ 2 * radialNorm (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq + err
  origin_norm_sq_ge : (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq - 2 * k * shearProfileData.D₁ - err ≤ radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2
  degree_le_of_approximation_transfer : D.divisorFiltration.degreeDefect ≤ k * shearProfileData.D₁ + err
  three_mul_origin_norm_le_err : 3 * radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ err
  sqrt_profile_l2_le : Real.sqrt shearProfileData.profileL2NormSq ≤ g.β * sc.T ^ 3
  neg : ∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * sumLogTotalValuation sc.n shearProfileData.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, conePairing (D.z v) (uniformDigitBlock.negateInput w.W)
  pairing_lower_at_finite_point : ∀ u : 𝓞 L, (∀ v, shearProfileData.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : DigitSampleSpace → Θ), IsLocallyUniform Z → ∀ κ : Θ → 𝓞 L,
      uniformEventProb (fun o => κ (Z o) ≠ shearProfileData.V none o + u * shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr shearProfileData.j ∉ A₀ → (∀ γ ∈ A₀, IsDeterminedBy (shearProfileData.U γ) Z) →
      ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (scaleRankCutoff sc g) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
        k * shearProfileData.divisorConstrainedLevel t A₀ - 2 * err ≤ D.divisorFiltration.finiteJetPairing (toF (upperUnipotentShearMatrix (shearProfileData.τ • u))) y (scaleRankCutoff sc g)
  pairing_lower_at_infty : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : DigitSampleSpace → Θ), IsLocallyUniform Z → ∀ κ : Θ → 𝓞 L,
      uniformEventProb (fun o => κ (Z o) ≠ shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr shearProfileData.j ∉ A₀ → (∀ γ ∈ A₀, IsDeterminedBy (shearProfileData.U γ) Z) →
      ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (scaleRankCutoff sc g) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
        k * shearProfileData.divisorConstrainedLevel t A₀ - 2 * err ≤ D.divisorFiltration.finiteJetPairing (projectiveChartMatrix (OnePoint.infty : OnePoint L)) y (scaleRankCutoff sc g)
  approx_at_finite_point : ∀ u : 𝓞 L, (∀ v, shearProfileData.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : DigitSampleSpace → 𝓞 L, Loc V₀ → uniformEventProb (fun o => V₀ o ≠ shearProfileData.V none o + u * shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α => α.elim V₀ fun γ => w.liftBasisVariable 1 (shearProfileData.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.divisorFiltration.evaluationFiber ((((shearProfileData.τ • u : 𝓞 L)) : L), 1)).centerBySlopeMoment) (shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤
        g.β / sc.T ^ 9
  approx_at_infty : ∀ x : w.W.M.F,
    w.HasCenteredDigitBoxLift sc (shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ)) shearProfileData.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.divisorFiltration.evaluationFiber (1, 0)).centerBySlopeMoment) (shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.divisorFiltration.evaluationFiber q).slopeMoment| ≤ k * g.β / sc.T ^ 100

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Computes the target valuation-pairing lower bound across Galois embeddings and auxiliary coordinates A₀. -/
def galoisPairingTarget {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (indexedStep : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) (t : ℝ) : ℝ :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some γ, τ'))

open Classical in
/-- Bundles the analytic, profile, and prime-fiber approximation hypotheses for a Galois projective node configuration. -/
structure GaloisProjectiveNodeInput (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (n : ℕ) (T exclSet suppCut τ tauCap ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L)
    (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k) : Prop where
  hT : 100 ≤ T
  hn : ∀ P ∈ ω.S, n * Real.log P ≤ T
  hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T
  hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)
  hundred_le_max_bound : 100 ≤ exclSet
  profile_le_max_bound : ∀ i m μ, (b i m μ : ℝ) ≤ exclSet
  he₁ : e₁ ≤ exclSet
  cutoff_sq_le_R : exclSet ^ 2 * T ^ 2 + 1 ≤ R
  hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < suppCut
  supp_cut_le_prime : ∀ P ∈ ω.S, suppCut ≤ (P : ℝ)
  hint : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ ∧
    b (none, indexedStep) (m + 1) μ ≤ b (some (.inr j), indexedStep) m μ
  hk : 3 ≤ k
  profile_gap_bounds : ∀ m μ, (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≠ 0 → μ ≤ exclSet ∧
    2 * μ / k ≤ (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ∧
    (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≤ μ
  heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ')
  hV : ∀ α, Loc (V α)
  hω : w.HasFiniteSupportBound ω
  data_const_le_T : w.fieldConstant ≤ T
  exists_mod_approx : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateGaloisResidueFamily P n τ E V
  hτ : 0 ≤ τ
  tau_le_tau_cap : τ ≤ tauCap
  tau_cap_small : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * tauCap ≤ 1 / 2
  hc : Function.Injective cN
  hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2
  nodes_inj_mod_most_primes : ω.HasSmallExceptionalPrimeWeight ε fun P => Function.Injective fun v => (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)
  hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B
  node_prime_approx : ∀ v, ω.HasSmallExceptionalPrimeWeight ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
    w.IsApproximateGaloisResidueFamily P n τ E V →
    dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_algEquiv_le (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) ≤ NumberField.house x := by
  unfold NumberField.house
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at]
  exact NumberField.norm_embedding_le_house x (φ.comp τ.toRingEquiv.toRingHom)

theorem house_algEquiv_eq (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) = NumberField.house x := by
  refine le_antisymm (house_algEquiv_le τ x) ?_
  simpa using house_algEquiv_le τ.symm (τ x)

theorem house_smul_ringOfIntegers (τ : L ≃ₐ[ℚ] L) (u : 𝓞 L) :
    NumberField.house (((τ • u : 𝓞 L)) : L) = NumberField.house (u : L) := by
  have h : (((τ • u : 𝓞 L)) : L) = τ (u : L) := rfl
  rw [h, house_algEquiv_eq]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ExtendedNodeLift

private theorem nodeMatrix_intCast_entry_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨-c, by simp [upperUnipotentShearMatrix], by simp⟩
  · exact ⟨0, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩

private theorem house_intCast_eq_natAbs (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem house_nodeMatrix_entry_le (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((upperUnipotentShearMatrix a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [upperUnipotentShearMatrix, h1, hz, hneg] <;> linarith

private theorem extended_node_height_sum_le {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (hAlphaCond : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (log_node_abs_le_sq v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 hAlphaCond
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem exceptional_weight_ratio_le_quarter (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {m : ℕ} (E : w.IntegralNumberFieldNodeFamily m) {X : ℝ} (hFiveHundredLeX : 500 ≤ X)
    (hAggregateEquality : (E.totalWindowRadius : ℝ) ≤ X) (hFiberWitnessBounds : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ X) (data_const_le_T : w.fieldConstant ≤ X)
    (hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ X) (hLogHBound : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 := by
  have hRadiusCastNonneg : (0 : ℝ) ≤ (E.totalWindowRadius : ℝ) := Nat.cast_nonneg _
  have hSizeComparedToOne : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogFactorNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) := by
    rcases eq_or_lt_of_le hRadiusCastNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.totalWindowRadius : ℝ) := by
        have : 0 < E.totalWindowRadius := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, hSizeComparedToOne])
  have hCoordinateCountBound : Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le hRadiusCastNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hSizeComparedToOne])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, hLogHBound, hAggregateEquality, hFiveHundredLeX]
  have hQuantityNonneg : 0 ≤ X := by linarith only [hFiveHundredLeX]
  have hSupportingCondition : 0 ≤ (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) := mul_nonneg (by positivity) hLogFactorNonneg
  have hA : (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hCoordinateCountBound (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRadiusCastNonneg hAggregateEquality 2) (by positivity))
  have hLogErrorTermLe : w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul data_const_le_T (by nlinarith only [hA]) hSupportingCondition hQuantityNonneg
  have hI : ∑ v, w.numberFieldFiltrationDegree (E.z v) + w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hLogErrorTermLe, hFiberWitnessBounds]
  have hE : integralNodeErrorWeight w E = 2 * (E.totalWindowRadius : ℝ) * (∑ v, w.numberFieldFiltrationDegree (E.z v) +
      w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ))) := rfl
  have hB1 : integralNodeErrorWeight w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.totalWindowRadius : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.totalWindowRadius : ℝ) ≤ 2 * X by linarith only [hAggregateEquality])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have hChosenConstantNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hRelTendstoZero : (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 hChosenConstantNonneg).trans (mul_le_mul_of_nonneg_right hBasisCardLeT (by positivity))
  have hPolyBoundLeXPow8 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have hMaskWidthLe : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hFiveHundredLeX]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, hMaskWidthLe, hFiveHundredLeX]
  rw [div_le_iff₀ ω.prime_weight_normalizer_pos]
  linarith only [hRelTendstoZero, hPolyBoundLeXPow8, hΛ]

end ExtendedNodeLift

open ExtendedNodeLift in
/-- Extends a k-node integral configuration by an algebraic integer node while keeping the exceptional prime weight below 1/4. -/
theorem exists_extended_integral_node_config (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {k : ℕ} (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B) (log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (data_const_le_T : w.fieldConstant ≤ T)
    (hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (hAlphaCond : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.IsFinitelyGeneratedFiltration y) {R₁ : ℕ} (hyI : IsBoundedIntegralFiltration y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.numberFieldFiltrationDegree y ≤ R) :
    ∃ E : w.IntegralNumberFieldNodeFamily (k + 1), (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) ∧
      E.integralNodeMatrices (Fin.last k) = upperUnipotentShearMatrix a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, hTerminalRelation, hH⟩ : ∃ E : w.IntegralNumberFieldNodeFamily (k + 1),
      (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) ∧
      E.integralNodeMatrices (Fin.last k) = upperUnipotentShearMatrix a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      toDivisorFiltrationData :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (upperUnipotentShearMatrix a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, upperUnipotentShearMatrix, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          pairwise_distinct_directions := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, upperUnipotentShearMatrix]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, upperUnipotentShearMatrix]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.pairwise_distinct_directions (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      integralNodeMatrices := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
        (upperUnipotentShearMatrix a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
        | cast v => simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := house_nodeMatrix_entry_le a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := nodeMatrix_intCast_entry_bound (L := L) (cN v) i l
          rw [hx, house_intCast_eq_natAbs]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, hTerminalRelation, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hFiveHundredLeX : 500 ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS]
  have hOneLeFourMSqWdS : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z hNormNonneg hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz hNormNonneg (by linarith only [hS])
  have hRadiusLeX : R ≤ X := by
    have := hOneLeFourMSqWdS R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, hIndexPos, hR1]
  have hImageOrSizeBound : T ≤ X := by
    have := hOneLeFourMSqWdS T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hIndexPos, hT]
  have hNodeCountLeX : (k : ℝ) + 1 ≤ X := by
    have := hOneLeFourMSqWdS 2 (by norm_num) (by linarith only [hS]); linarith only [this, hIndexPos]
  have hAggregateEquality : (E.totalWindowRadius : ℝ) ≤ 2 * X := by
    unfold PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, hTerminalRelation]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := hOneLeFourMSqWdS R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, hRadiusLeX]
  have hFiberWitnessBounds : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.numberFieldFiltrationDegree (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.numberFieldFiltrationDegree (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := hOneLeFourMSqWdS B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, hRadiusLeX]
  have hLogHBound : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have hHeightBound := extended_node_height_sum_le (L := L) cN a log_node_abs_le_sq hAlphaCond
    have hSizeComparedToOne : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at hHeightBound
    have h1 := Real.log_le_log (by linarith only [hSizeComparedToOne]) hHeightBound
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hImageOrSizeBound 2
    nlinarith only [h1, h2, h3, hNodeCountLeX, hFiveHundredLeX]
  have hTwoXPow8LeLambda : (2 * X) ^ 8 ≤ ω.Λ := by
    have hPositiveMargin : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have hArithmeticRewrite : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hFiveHundredLeX]) (by norm_num)
    have hProductExpansion : X ^ 9 = X * X ^ 8 := by ring
    rw [hPositiveMargin]
    nlinarith only [hp, hArithmeticRewrite, hProductExpansion, hFiveHundredLeX, hΛ]
  exact exceptional_weight_ratio_le_quarter w E (by linarith only [hFiveHundredLeX]) hAggregateEquality hFiberWitnessBounds (by linarith only [data_const_le_T, hImageOrSizeBound, hFiveHundredLeX])
    (by linarith only [hBasisCardLeT, hImageOrSizeBound, hFiveHundredLeX]) hLogHBound hTwoXPow8LeLambda

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

namespace MultiEmbedShear

theorem shearCoords_comm_disjoint {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → DigitSampleSpace → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (hOtherSourceNeTarget : i' ≠ j) (hOtherTargetNeSource : j' ≠ i) (s χ : ZMod m) :
    shearResidueTuple (shearResidueTuple E i' j' χ) i j s = shearResidueTuple (shearResidueTuple E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [shearResidueTuple, Function.update_of_ne hi'i.symm, Function.update_of_ne hOtherSourceNeTarget.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [shearResidueTuple, Function.update_of_ne hi'i, Function.update_of_ne hOtherTargetNeSource]
    · simp [shearResidueTuple, Function.update_of_ne hα, Function.update_of_ne hα']

theorem specialFiber_shear_eq_of_profile_eq (w : ShuktaAnalysis.ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) {i j : ι} (hij : i ≠ j) (hFiberInj : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hF : IsLocallyUniform fun o α => F α o) :
    w.assembleDigitBox P n b (shearResidueTuple F i j χ) = w.assembleDigitBox P n b F := by
  have key := ShuktaAnalysis.ShuktaAnalyticData.digit_box_eq_of_dominated_shear w P h7 hb hij 0 (fun m μ _ => by simp [hFiberInj]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [shearResidueTuple]
  · simp [shearResidueTuple, Function.update_of_ne h]

def residueRowShearEquiv {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → DigitSampleSpace → ZMod m) (j : κ)
    (indexedStep : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → DigitSampleSpace → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ indexedStep then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem multiEmbedShear_empty (E : Option κ × G → DigitSampleSpace → ZMod m) (j : κ) (indexedStep : G) (c : G → ZMod m) :
    residueRowShearEquiv E j indexedStep c ∅ = E := by
  funext i o
  simp [residueRowShearEquiv]

theorem multiEmbedShear_insert_self (E : Option κ × G → DigitSampleSpace → ZMod m) (j : κ) (indexedStep : G) (c : G → ZMod m) (S : Finset G) :
    residueRowShearEquiv E j indexedStep c (insert indexedStep S) = residueRowShearEquiv E j indexedStep c S := by
  funext i o
  simp only [residueRowShearEquiv, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem multiEmbedShear_insert_of_ne (E : Option κ × G → DigitSampleSpace → ZMod m) (j : κ) (indexedStep : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (hExtensionPairCondition : a ≠ indexedStep) :
    residueRowShearEquiv E j indexedStep c (insert a S) = shearResidueTuple (residueRowShearEquiv E j indexedStep c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [shearResidueTuple, residueRowShearEquiv, ha, hExtensionPairCondition]
  · rw [shearResidueTuple, Function.update_of_ne hi]
    obtain ⟨finite_alphabet_instance, alphabet_auxiliary_instance⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [residueRowShearEquiv, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

/-- Proves that shearing non-distinguished Galois embeddings preserves uniformity and both unsheared and sheared digit filtrations. -/
theorem multiEmbedShear_uniform_and_invariant (w : ShuktaAnalysis.ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (j : κ) (indexedStep : G)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun o i => E i o) (S : Finset G) :
    (IsLocallyUniform fun o i => residueRowShearEquiv E j indexedStep c S i o) ∧ w.assembleDigitBox P n b (residueRowShearEquiv E j indexedStep c S) = w.assembleDigitBox P n b E ∧
      ∀ x, w.assembleDigitBox P n b (shearResidueTuple (residueRowShearEquiv E j indexedStep c S) (none, indexedStep) (some j, indexedStep) x) =
        w.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some j, indexedStep) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have node_prime_approx : ((none : Option κ), indexedStep) ≠ (some j, indexedStep) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [multiEmbedShear_empty]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases hExtensionPairCondition : a = indexedStep
    · subst hExtensionPairCondition
      rw [multiEmbedShear_insert_self]
      exact ih
    · rw [multiEmbedShear_insert_of_ne E j indexedStep c ha hExtensionPairCondition]
      obtain ⟨hU, hM, hL⟩ := ih
      have hSideCondition : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨ShuktaAnalysis.uniform_sheared_coords hSideCondition hU _, (specialFiber_shear_eq_of_profile_eq w h7 hb hSideCondition (heq a hExtensionPairCondition) _ hU).trans hM, fun x => ?_⟩
      rw [shearCoords_comm_disjoint _ (i := (none, indexedStep)) (j := (some j, indexedStep)) (by simpa using hExtensionPairCondition) (by simp) (by simp)]
      rw [specialFiber_shear_eq_of_profile_eq w h7 hb hSideCondition (heq a hExtensionPairCondition) _ (ShuktaAnalysis.uniform_sheared_coords node_prime_approx hU x)]
      exact hL x

end MultiEmbedShear

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Adjusts a prime-power modular approximation along non-distinguished Galois embeddings to match a linear combination V none + u * V j. -/
theorem exists_aligned_galois_shear_approx (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : w.IsApproximateGaloisResidueFamily P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (idxType : Θ → 𝓞 L)
    (hKappaSubLe : uniformEventProb (fun o => idxType (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.readIndexedCoordinate P n (indexedStep • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = indexedStep → E' i = E i) ∧
      w.toRationalShuktaData.assembleDigitBox P n b E' = w.toRationalShuktaData.assembleDigitBox P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E' (none, indexedStep) (some (.inr j), indexedStep) x) =
        w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) x)) ∧
      uniformEventProb (fun o => optionShearLinearComb E' (none, indexedStep) (some (.inr j), indexedStep) (some s) o ≠ w.readIndexedCoordinate P n (indexedStep • idxType (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ indexedStep → uniformEventProb (fun o => E' (none, τ'') o ≠ w.readIndexedCoordinate P n (τ'' • idxType (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', uniformEventProb (fun o => E' (some γ, τ'') o ≠ w.readIndexedCoordinate P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hRealTermsNonneg : IsLocallyUniform fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := MultiEmbedShear.multiEmbedShear_uniform_and_invariant w.toRationalShuktaData h7 b hb (.inr j) indexedStep heq
    (fun τ'' => w.readIndexedCoordinate P n (τ'' • u)) E hRealTermsNonneg Finset.univ
  set E' := MultiEmbedShear.residueRowShearEquiv E (.inr j) indexedStep (fun τ'' => w.readIndexedCoordinate P n (τ'' • u)) Finset.univ with hPointwiseCompatibility
  have hRestrictedStepsAgree : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = indexedStep → E' i = E i := by
    intro i hi
    funext o
    rw [hPointwiseCompatibility, MultiEmbedShear.residueRowShearEquiv, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have hConjugatedMem : ∀ τ'', τ'' ≠ indexedStep → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.readIndexedCoordinate P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [hPointwiseCompatibility, MultiEmbedShear.residueRowShearEquiv, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.readIndexedCoordinate P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.readIndexedCoordinate P n (τ'' • V (some (.inr j)) o) →
      idxType (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.readIndexedCoordinate P n (τ'' • u) * E (some (.inr j), τ'') o = w.readIndexedCoordinate P n (τ'' • idxType (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.prime_power_residue_mul hP]
  have bound : ∀ τ'', uniformEventProb (fun o => E (none, τ'') o + w.readIndexedCoordinate P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.readIndexedCoordinate P n (τ'' • idxType (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hE.2 none τ'')
          (Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection.event_prob_or_le_add (hE.2 (some (.inr j)) τ'') hKappaSubLe) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.readIndexedCoordinate P n (indexedStep • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, hRestrictedStepsAgree, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, indexedStep) = E (none, indexedStep) := hRestrictedStepsAgree _ (Or.inr rfl)
    have h1 : E' (some (.inr j), indexedStep) = E (some (.inr j), indexedStep) := hRestrictedStepsAgree _ (Or.inl (by simp))
    have hs : (((w.readIndexedCoordinate P n (indexedStep • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.readIndexedCoordinate P n (indexedStep • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [optionShearLinearComb, Option.elim, h0, h1, hs]
    exact bound indexedStep
  · intro τ'' hτ
    simp only [hConjugatedMem τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [hRestrictedStepsAgree (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Collects the auxiliary coordinate pairs and non-distinguished Galois embeddings on the none coordinate. -/
def finitePointIndexSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (indexedStep : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ indexedStep)).image fun τ'' => (none, τ'')

open Classical in
/-- Identifies the prime-local pairing target on the finite-point index set with the global Galois pairing target. -/
theorem localPairingTarget_finite_eq_galois (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ'))
    (hle : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ) (A₀ : Finset (σ₀ ⊕ σ₁)) {t : ℝ} (ht : 0 ≤ t) :
    localPairingTarget p n b (none, indexedStep) (some (.inr j), indexedStep) (finitePointIndexSet A₀ indexedStep) t.toNNReal = galoisPairingTarget n b j indexedStep A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have hTotalValuationComparison : ∀ α, Cone.totalValuation p n (b α) = logTotalValuation n (b α) := by
    intro α
    unfold Cone.totalValuation logTotalValuation
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ShuktaAnalysis.restrictToDigitInterval_eq_self_of_support hW (hs α m), Shukta.DigitFiltrationSynthesis.digitWeightMass, ShuktaAnalysis.integral_logDigitMeasure_eq_setIntegral]
    refine ShuktaAnalysis.setIntegral_Ico_inv_mul_eq_Ioi_div fun μ hμ => ?_
    simp [hz α m μ hμ]
  have hDigitPairingTermNonneg : ∀ m, Shukta.DigitFiltrationSynthesis.digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => b (none, indexedStep) m μ - b (some (.inr j), indexedStep) m μ)
      (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ) * min t μ / μ := by
    intro m
    rw [Shukta.DigitFiltrationSynthesis.digitWeightPairing, ShuktaAnalysis.integral_logDigitMeasure_eq_setIntegral, ShuktaAnalysis.setIntegral_Ico_inv_mul_eq_Ioi_div]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [ShuktaAnalysis.restrictToDigitInterval, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, ShuktaAnalysis.restrictToDigitInterval, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [ShuktaAnalysis.restrictToDigitInterval, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ finitePointIndexSet A₀ indexedStep, Cone.totalValuation p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ indexedStep), logTotalValuation n (b (some (.inr j), τ'')) := by
    unfold finitePointIndexSet
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => hTotalValuationComparison _
        · refine Finset.sum_congr rfl fun τ hτ => ?_
          rw [hTotalValuationComparison, heq τ (Finset.mem_filter.1 hτ).2]
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, -, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp at hγ
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some (.inr j), τ')) =
      logTotalValuation n (b (some (.inr j), indexedStep)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ indexedStep), logTotalValuation n (b (some (.inr j), τ'')) := by
    rw [Fintype.sum_eq_add_sum_compl indexedStep]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  unfold localPairingTarget galoisPairingTarget
  rw [Real.coe_toNNReal _ ht, hA, hTotalValuationComparison, hsplit]
  simp only [hDigitPairingTermNonneg]
  ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
end
end
end
