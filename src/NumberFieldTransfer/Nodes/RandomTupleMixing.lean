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

private def sampleResiduePoint (p : ℕ) {Θ : Type} (c : Θ → ℤ) (x : Θ × G) :
    OnePoint (ZMod p) :=
  ((c x.1 : ZMod p) : OnePoint (ZMod p))

open Classical in
def sampleResidueNodes (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup DigitRenamingGroup) {k} (x : Fin k → Θ × G) :=
  Finset.univ.image fun j ↦ (((c (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))

private theorem sample_residue_injective {c : Θ → ℤ} {x : Fin k → Θ × G}
    (hx : IsValidClassTuple (residueClassAtSample p c G) (admissibleResidueClasses p N') x) :
    Function.Injective (sampleResiduePoint p c ∘ x) :=
  fun _ _ h ↦ hx.1 (congrArg (primePointEmbedding (K := PrimeFieldClosure p) p) h)

open Classical in
private theorem sample_residue_nodes_spec {c : Θ → ℤ} {x : Fin k → Θ × G}
    (hx : IsValidClassTuple (residueClassAtSample p c G) (admissibleResidueClasses p N') x) :
    (sampleResidueNodes p c G x).card = k ∧ Disjoint (sampleResidueNodes p c G x) (finiteResidueNodes N') := by
  constructor
  · change (Finset.univ.image (sampleResiduePoint p c ∘ x)).card = k
    rw [Finset.card_image_of_injective _ (sample_residue_injective hx)]
    exact Fintype.card_fin k
  · rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hu'
    obtain ⟨w, hw, hw', -⟩ := hx.2 j
    exact hw' ((OnePoint.coe_injective
      (he.trans ((primePointEmbedding (K := PrimeFieldClosure p) p).injective hw))) ▸ hz)

open Classical in
/-- For an injective tuple, pushing both scaled profiles to its classes gives the same integrated gap energy as the node formula. -/
private theorem scaled_node_gap_eq_pushed_energy (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    scaledNodeGapEnergy (ProjectiveNodeScores.sampleClassImage x) t lam e om n =
      fourierProfileEnergyGap p n (ProjectiveNodeScores.sampleClassImage x)
        (ProjectiveNodeScores.pushDigitProfiles (fun _ m μ ↦ t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ) x)
        (ProjectiveNodeScores.pushDigitProfiles (fun _ m μ ↦ t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ) x) := by
  unfold scaledNodeGapEnergy fourierProfileEnergyGap
  set N := ProjectiveNodeScores.sampleClassImage x
  set g := fun (_ : OnePoint (ZMod p)) m μ ↦
    t.toNNReal * (upperEnvelopeDigitProfile t lam e om n m μ - lowerEnvelopeDigitProfile t lam e om n m μ)
  set a := ProjectiveNodeScores.pushDigitProfiles
    (fun _ m μ ↦ t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ) x
  set c := ProjectiveNodeScores.pushDigitProfiles
    (fun _ m μ ↦ t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ) x
  have h m μ v (hv : v ∈ N) : g v m μ = (a - c) v m μ := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    simp [g, a, c, Pi.sub_apply, ProjectiveNodeScores.pushDigitProfiles, hx.eq_iff, mul_tsub]
  simp_rw [Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  apply integral_congr_ae
  filter_upwards with μ
  have hu : scaledLimitDigitScore N g m μ = scaledLimitDigitScore N (a - c) m μ := by
    unfold scaledLimitDigitScore
    congr 1
    have hl := abs_limit_score_sub_le N (fun v ↦ g v m μ / μ.toNNReal) (fun v ↦ (a - c) v m μ / μ.toNNReal)
    have hz : ∑ v ∈ N, |(↑(g v m μ / μ.toNNReal) : ℝ) - ↑((a - c) v m μ / μ.toNNReal)| = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [h m μ v hv]; simp
    rw [hz] at hl
    exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))
  have hd : scaledDiagonalScore N g m μ = scaledDiagonalScore N (a - c) m μ := by
    unfold scaledDiagonalScore
    congr 2
    exact Finset.sum_congr rfl fun v hv ↦ by rw [h m μ v hv]
  rw [hu, hd]

open Classical in
private theorem product_sample_atom_le {C : Type} [DecidableEq C] (cl : Θ → C) {ρ : ℝ}
    (h : ∀ z, ((Finset.univ.filter fun θ ↦ cl θ = z).card : ℝ) / Fintype.card Θ ≤ ρ) (z : C) :
    (𝔼 a : Θ × G, if cl a.1 = z then (1 : ℝ) else 0) ≤ ρ := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  refine (Finset.expect_congr rfl (g := fun θ ↦ if cl θ = z then (1 : ℝ) else 0)
    fun _ _ ↦ Fintype.expect_const _).trans_le ?_
  simpa [Fintype.expect_eq_sum_div_card, Finset.sum_ite] using h z

open Classical in
theorem expect_scaled_node_gap_energy_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        scaledNodeGapEnergy (sampleResidueNodes p (sl ∘ ν) G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 * ρ) := by
  classical
  haveI := F.lifts.endpoint_family_nonempty
  have hμ1 : ∀ μ ∈ openDigitInterval p, 1 ≤ μ ∧ μ < p := fun μ hμ ↦
    ⟨(one_lt_and_lt_prime_of_digit_mem F.hw hμ).1.le, (one_lt_and_lt_prime_of_digit_mem F.hw hμ).2⟩
  have hPositiveOrNonneg := le_trans zero_le_one F.ht
  have hDerivedBoundOrVanishing : ∀ m, ∀ μ ∈ openDigitInterval p, ((upperEnvelopeDigitProfile t lam e om n m μ - lowerEnvelopeDigitProfile t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := coe_shift_digit_profiles_eq_pointwise F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (ShiftedProfileRecurrence.shift_envelope_gap_mem_unit_interval (pointwise_shift_conditions_of_profile F.hyps hμ0) m hm).2
      unfold ShiftedProfileRecurrence.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      simp_all
    · have h0 : upperEnvelopeDigitProfile t lam e om n m μ = 0 := by
        rw [(shift_envelopes_bounded_decreasing F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]
        rfl
      simp_all
  let upper (_ : Fin k) m μ := t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ
  let lower (_ : Fin k) m μ := t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ
  let c := sampleResiduePoint p (sl ∘ ν) (G := G)
  have hd (i : Fin k) m μ (hμ : μ ∈ openDigitInterval p) :
      ((upper i m μ - lower i m μ : ℝ≥0) : ℝ) ≤ t := by
    dsimp [upper, lower]
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ hPositiveOrNonneg]
    bound
  have hl m μ (hμ : μ ∈ openDigitInterval p) :
      ∑ i, ((upper i m μ - lower i m μ : ℝ≥0) : ℝ) ≤ lam := by
    calc _ ≤ ∑ _ : Fin k, t := Finset.sum_le_sum fun i _ ↦ hd i m μ hμ
      _ = lam := by simp [F.hyps.long_scale_eq_count_mul_short]
  have hlam : lam ≤ 2 * p := by
    rw [F.hyps.long_scale_eq_count_mul_short]
    linarith [F.node_count_mul_scale_le_prime]
  have hπ (i : Fin k) : ∑ _ : Θ × G, (Fintype.card (Θ × G) : ℝ≥0)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hρ := le_trans (by positivity) (F.lifts.atom 0)
  have hatom (v : OnePoint (ZMod p)) :
      ∑ θ : Θ × G, (if c θ = v then ((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ) else 0) ≤ ρ := by
    have h (v : OnePoint (ZMod p)) :
        ((Finset.univ.filter fun θ : Θ ↦ ((sl (ν θ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card Θ ≤ ρ := by
      cases v using OnePoint.rec with
      | infty => simpa using hρ
      | coe z => simpa only [OnePoint.coe_eq_coe] using F.lifts.atom z
    simpa [c, sampleResiduePoint, Fintype.expect_eq_sum_div_card, Finset.sum_ite,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using product_sample_atom_le (G := G) _ h v
  have key := ProjectiveNodeScores.expected_profile_gap_energy_le
    (fun (_ : Fin k) ↦ c) (fun _ _ ↦ (Fintype.card (Θ × G) : ℝ≥0)⁻¹)
    hπ hρ (fun _ ↦ hatom) n upper lower
    (fun _ m ↦ measurable_const.mul ((shift_envelopes_bounded_decreasing F.hyps).2.2.1.1 m))
    (fun _ m ↦ measurable_const.mul ((shift_envelopes_bounded_decreasing F.hyps).2.2.2.1 m))
    hμ1 (fun i m μ hμ ↦ hd i m μ hμ) hl hlam
  let valid := IsValidClassTuple (k := k) (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N')
  have hgap (x : Fin k → Θ × G) :
      (if valid x then scaledNodeGapEnergy (sampleResidueNodes p (sl ∘ ν) G x) t lam e om n else 0) ≤
      if Function.Injective (c ∘ x) then
        fourierProfileEnergyGap p n (ProjectiveNodeScores.sampleClassImage (c ∘ x))
          (ProjectiveNodeScores.pushDigitProfiles upper (c ∘ x)) (ProjectiveNodeScores.pushDigitProfiles lower (c ∘ x))
      else 0 := by
    by_cases hx : valid x
    · have hinj : Function.Injective (c ∘ x) := sample_residue_injective hx
      rw [if_pos hx, if_pos hinj]
      exact (scaled_node_gap_eq_pushed_energy (c ∘ x) hinj).le
    · rw [if_neg hx]
      split_ifs
      · exact FiniteGradedFamilyFiltration.node_profile_gap_energy_nonneg (n := n) _ _ _
      · rfl
  have hE : ∀ f : (Fin k → Θ × G) → ℝ, (𝔼 x : Fin k → Θ × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [div_eq_inv_mul]
    simp
    left
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (hgap x) (Finset.prod_nonneg fun j _ ↦ NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]
                ring

private theorem profile_self_pairing_le_uniform_cap {n} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    limitTowerPairing p n a a ≤ n * (B ^ 2 * Real.log p) := by
  calc ∑ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (a i))
      = ∑ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a i * a i)) (restrictToDigitInterval p (fun _ ↦ 1)) :=
        Finset.sum_congr rfl fun i _ ↦ DigitPairingBounds.restricted_digit_pairing_congr_real_mul fun μ _ ↦ by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ ↦ DigitPairingBounds.digit_pairing_le_bound_mul_log (by positivity)
          (fun μ _ ↦ by
            have h1 := ha i μ
            simp 
            nlinarith) (fun μ _ ↦ by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

/-- A pointwise half-coefficient comparison and two restricted expectation bounds control the expected excess over a constant. -/
private theorem expect_sub_le_of_half_comparison {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) B C X Z (hC : 0 ≤ C)
    (hPointwiseRewrite : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect (by
    grind)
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
  subst lam
  have hk0 : 0 < k := by linarith
  have ht0 : 0 < t := by linarith
  have hM4 : M ≤ M ^ 4 := by bound
  have hM34 : M ^ 3 ≤ M ^ 4 := by bound
  have hK : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
  have hL' := hL.trans hM4
  have hA : L * t ^ 2 ≤ (M ^ 4 * t ^ 2) * k :=
    (mul_le_mul_of_nonneg_right hL' (sq_nonneg t)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hB : L * k ^ 2 ≤ (M ^ 4 * k ^ 2) * t :=
    (mul_le_mul_of_nonneg_right hL' (sq_nonneg k)).trans (le_mul_of_one_le_right (by positivity) ht)
  have hC : L * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ M ^ 4 * (k ^ 3 * (k * t) ^ 2 * ρ) := by gcongr
  have hD : (k * t) ^ 2 * M ^ 3 * ε₁ ≤ (k * t) ^ 2 * M ^ 4 * δ := by gcongr
  have hδ' : 0 ≤ (k * t) ^ 2 * M ^ 4 * δ := by positivity
  have hζ' : 0 ≤ (k * t) ^ 2 * M ^ 4 * ζ := by positivity
  have hρ' : 0 ≤ M ^ 4 * (k ^ 3 * (k * t) ^ 2 * ρ) := by positivity
  have ht' : 0 ≤ (M ^ 4 * t ^ 2) * k := by positivity
  have hk' : 0 ≤ (M ^ 4 * k ^ 2) * t := by positivity
  calc _ ≤ 10 ^ 5 * ((k * t) ^ 2 * M ^ 4 * (δ + ζ + k ^ 3 * ρ) + M ^ 4 * t ^ 2 * k + M ^ 4 * k ^ 2 * t) := by
        nlinarith only [hA, hB, hC, hD, hδ', hζ', hρ', ht', hk']
    _ = _ := by field_simp <;> ring

open Classical in
theorem expect_kernel_norm_sq_sub_energy_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        radialNorm (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  let cls := residueClassAtSample p (sl ∘ ν) G
  let step := sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)
  let valid := IsValidClassTuple (k := k) cls (admissibleResidueClasses p N')
  let kernel := tupleClassFourierKernel p cls step (k := k)
  let score := nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η
  let a := backwardShiftDigitAverage t lam e om
  let b := forwardShiftDigitAverage e om
  let energy := lam ^ 2 * (limitTowerPairing p n a a + limitTowerPairing p n b b)
  haveI := F.lifts.endpoint_family_nonempty
  have hy := F.hyps
  have hAlmostEverywhereCondition := F.ht
  have hM1 := F.hM
  have three_le_node_count : (3 : ℝ) ≤ k := by exact_mod_cast F.three_le_node_count
  have hComparisonErrorNonneg := F.base_error_nonneg.trans F.base_error_le_comparison_error
  have hComparisonErrorLeTotalSq : ε₁ ≤ δ ^ 2 := by linarith [F.combined_error_le_total_sq, F.hη, F.support_error_nonneg]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1]
  have hComparisonErrorLeOne := hComparisonErrorLeTotalSq.trans F.hδ1
  have hComparisonErrorLeTotal : ε₁ ≤ δ := hComparisonErrorLeTotalSq.trans (by nlinarith [F.total_error_nonneg])
  have hScaleSign := (DigitProfileIntegration.long_scale_pos hy).le
  have hρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have hcap {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i μ, (f i μ : ℝ) ≤ S + n + 2) :
      limitTowerPairing p n f f ≤ 16 * M ^ 3 := by
    refine (profile_self_pairing_le_uniform_cap (B := 4 * M) (by linarith) (fun i μ ↦ ?_)).trans ?_
    · linarith [hf i μ, F.hSM, F.hn]
    · nlinarith [F.hnp]

  have hComparisonProfileEnergyLe : limitTowerPairing p n (pS t lam e om n) (pS t lam e om n) + limitTowerPairing p n (lowerShiftDigitProfile t lam e om n) (lowerShiftDigitProfile t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := hcap fun i μ ↦ (shift_digit_profiles_le_budget hy i μ).1
    have h2 := hcap fun i μ ↦ (shift_digit_profiles_le_budget hy i μ).2.1
    linarith
  have hOneLeScaledCube : 1 ≤ 32 * M ^ 3 := by bound
  have hR := expect_kernel_norm_sq_le_score cls step (admissibleResidueClasses p N') k score
    (ℓ := 8 * t * M ^ 2) (localPrime := 13 * t * M ^ 2) (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ))
    (sample_step_norm_le F) (node_fourier_score_sub_le_dist F) (by positivity)
    (by have := F.total_error_nonneg
        have := F.window_error_nonneg
        positivity) (fun w hw A' hA' ↦ expect_node_pairing_sub_score_le F w hw A' hA')
  have key := expect_sub_le_of_half_comparison valid (fun x ↦ radialNorm (kernel x) ^ 2)
    (fun x ↦ (∑ j, score (cls (x j)) (kernel x)) - (kernel x).degreeDefect)
    (fun x ↦ scaledNodeGapEnergy (sampleResidueNodes p (sl ∘ ν) G x) t lam e om n)
    energy (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) (by
    intro x hx
    let w := kernel x
    let v := sampleResiduePoint p (sl ∘ ν) ∘ x
    let N := sampleResidueNodes p (sl ∘ ν) G x
    let pair u := CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p u)
      (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n)
        (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput u) w - t * conePairing F.T.β.η w
    have hv : Function.Injective v := sample_residue_injective hx
    have hsum : ∑ j, score (cls (x j)) w = ∑ u ∈ N, pair u := by
      change _ = ∑ u ∈ Finset.univ.image v, pair u
      rw [Finset.sum_image (fun i _ j _ h ↦ hv h)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [score, cls, pair, nodeFourierScore, v, Function.comp_apply, residueClassAtSample,
          sampleResiduePoint, ProjectiveDigit.invFun_prime_field_point_apply]
    obtain ⟨hN, hNN⟩ := sample_residue_nodes_spec hx
    have hw : w.HasFiniteFiltrationDegree := (projective_limit_is_objective_support p _ _).fin
    have hE := sum_node_pairing_le_energy_bound exteriorLabel F.hw hy F.unitIntervalMeasure F.T hN hNN
      (by simp [sampleResidueNodes]) hOneLeScaledCube hComparisonProfileEnergyLe
      hComparisonErrorNonneg hComparisonErrorLeOne w hw
    change (∑ u ∈ N, pair u) - w.degreeDefect ≤ _ at hE
    rw [← hsum] at hE
    exact hE) hR (expect_scaled_node_gap_energy_le F)
  refine key.trans ?_
  have := combined_kernel_error_budget_le three_le_node_count hAlmostEverywhereCondition hy.long_scale_eq_count_mul_short hM1 F.total_error_nonneg F.window_error_nonneg hComparisonErrorNonneg hComparisonErrorLeTotal F.hnp hρ
  linarith

theorem sampled_filtration_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ≤ 6 * M ^ 2 := by
  have hb := shift_averages_bounded_decreasing F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine box_assemblies_norm_le_six_mul_sq exteriorLabel F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ ↦ ?_) (fun i μ ↦ ?_) F.unitIntervalMeasure
  · have := (shift_digit_profiles_le_budget F.hyps i μ).2.2.2.2.2.2.2.2.1
    linarith
  · have := (shift_digit_profiles_le_budget F.hyps i μ).2.2.2.2.2.2.2.2.2
    linarith

theorem sampled_evaluation_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) ≤ 36 * M ^ 4 := by
  have hb := shift_averages_bounded_decreasing F.hyps
  have h := Cone.FiniteGradedFamilyFiltration.projective_assembly_norm_sq exteriorLabel (a := backwardShiftDigitAverage t lam e om) (c := forwardShiftDigitAverage e om) hb.1 hb.2 F.unitIntervalMeasure
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [node_box_zero_eq_pair_assembly] at h
  have hTerminalRelation := sampled_filtration_comparison F
  have h0 := radial_norm_nonneg (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput)
  nlinarith

theorem sampled_node_label_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (θ : Θ × G) (Z : W.M.F) (integerNodeProjectiveConv : dist (kernelPartitionFiltration W (Lv (ν θ.1))) Z ≤ η) :
    dist (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : DigitRenamingGroup) • digitSupportComplement W I₀))) ≤
      t * η := by
  unfold sampleStepFiltration
  rw [dist_scale_cone_points, Real.coe_toNNReal _ ((zero_le_one : (0 : ℝ) ≤ 1).trans F.ht)]
  have h := dist_box_le_sum_dist
    (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput)
    (kernelPartitionFiltration W (Lv (ν θ.1)))
    (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput) Z
  rw [dist_self, zero_add] at h
  have h' := dist_box_le_sum_dist
    (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W (Lv (ν θ.1)))
    ((1 / 2 + e.toNNReal) • ((θ.2 : DigitRenamingGroup) • digitSupportComplement W I₀))
    (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : DigitRenamingGroup) • digitSupportComplement W I₀))
  rw [dist_self, add_zero] at h'
  exact mul_le_mul_of_nonneg_left (h'.trans (h.trans integerNodeProjectiveConv)) (zero_le_one.trans F.ht)

theorem sampled_node_kernel_comparison (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, IsFixedOverFiniteDigits y ∧ dist (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n)
          (fun o ↦ firstDigitInput o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ y) ⊞₂
        (ShiftedProfileRecurrence.halfPlusError e).toNNReal • (⟨(θ.2 : DigitRenamingGroup), I₀⟩ : DigitBlock).negateInput W)) ≤ t * η := by
  have hom := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth
    F.hyps.prefixAggregate (DigitProfileIntegration.cutoff_le_total_depth F.hyps)
  rw [exists_sum_complement_block, to_nnreal_half_add_error F.hyps.entropy_drop_pos.le]
  obtain ⟨v, L', h⟩ := F.lifts.endpoint_lift_at_prime_power θ.1
  rcases h with ⟨statusFlagWeight, ⟨shearEdge⟩⟩ | ⟨statusFlagWeight, ⟨shearEdge⟩⟩
  · have hl := shearEdge.uniform_pair_with_endpoint_top_labels.1.1.comp Prod.snd
    refine ⟨kernelPartitionFiltration W shearEdge.topDigitLabel, (partitionFiltration_fixed_by_stabilizer hl).fixed_over_finite_digits_of_local hl, ?_⟩
    rw [← statusFlagWeight, ← (shearEdge.endpoint_boxes_split_top_digit exteriorLabel F.hw hom F.unitIntervalMeasure).1, equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure hom]
    exact sampled_node_label_comparison F θ _ shearEdge.tendsto_of_approximation
  · have hl := shearEdge.uniform_pair_with_endpoint_top_labels.2.1.comp Prod.snd
    refine ⟨kernelPartitionFiltration W shearEdge.shearedTopDigitLabel, (partitionFiltration_fixed_by_stabilizer hl).fixed_over_finite_digits_of_local hl, ?_⟩
    rw [← statusFlagWeight, ← (shearEdge.endpoint_boxes_split_top_digit exteriorLabel F.hw hom F.unitIntervalMeasure).2, equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure hom]
    exact sampled_node_label_comparison F θ _ shearEdge.opposite_approx_dist_le

open Classical in
/-- Bounds the expectation over random tuples of the squared evaluation error at 0 on valid configurations. -/
theorem expect_dist_sq_eval_zero_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x then
        dist (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  let cls := residueClassAtSample p (sl ∘ ν) G
  let step := sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)
  let kernel := tupleClassFourierKernel p cls step (k := k)
  let valid := IsValidClassTuple (k := k) cls (admissibleResidueClasses p N')
  let zero : OnePoint (PrimeFieldClosure p) := (0 : PrimeFieldClosure p)
  let a := backwardShiftDigitAverage t lam e om
  let b := forwardShiftDigitAverage e om
  let box := assemblePrimePowerDigitFiltration exteriorLabel n a firstDigitInput ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n b secondDigitInput
  let excess (x : Fin k → Θ × G) := radialNorm (kernel x) ^ 2 -
    lam ^ 2 * (limitTowerPairing p n a a + limitTowerPairing p n b b)
  have hlam := DigitProfileIntegration.long_scale_pos F.hyps
  have hcancel : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hvalid (x : Fin k → Θ × G) (hx : valid x) :
      dist (lam.toNNReal⁻¹ • (kernel x).evaluationFiber zero) box ^ 2 ≤
        2 * lam⁻¹ ^ 2 * excess x + 1440 * M ^ 4 * (η + ε₁) := by
    haveI : Nonempty (Fin k) := ⟨⟨0, F.hyps.k_pos⟩⟩
    let c := sampleResiduePoint p (sl ∘ ν) ∘ x
    let N := sampleResidueNodes p (sl ∘ ν) G x
    let jx := Function.invFun c
    have hj := Function.leftInverse_invFun (sample_residue_injective hx)
    let z : OnePoint (ZMod p) → W.M.F := fun u ↦ step (x (jx u))
    let L : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n) :=
      fun u o ↦ firstDigitInput o + ((sl (ν (x (jx u)).1) : ℤ) : ZMod (p ^ n)) * secondDigitInput o
    let y : OnePoint (ZMod p) → W.M.F := fun u ↦ (sampled_node_kernel_comparison F (x (jx u))).choose
    let B : OnePoint (ZMod p) → DigitBlock := fun u ↦ ⟨((x (jx u)).2 : DigitRenamingGroup), I₀⟩
    have hFiberCardOrComparison : ∀ s, (kernel x).evaluationFiber s =
        (primePointComplexFourierKernel N z).evaluationFiber s := by
      intro s
      unfold kernel tupleClassFourierKernel primePointComplexFourierKernel
      rw [eval_projective_support_eq_section, eval_projective_support_eq_section]
      have hmap : N.map (primePointEmbedding (K := PrimeFieldClosure p) p) =
          Finset.univ.image (cls ∘ x) := by
        change (Finset.univ.image c).map _ = _
        rw [Finset.map_eq_image, Finset.image_image]
        rfl
      rw [hmap]
      apply projective_conv_congr_nodes
      intro v hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      have h : ∃ i, cls (x i) = cls (x j) := ⟨j, rfl⟩
      simp only [Function.comp_apply]
      rw [dite_eq_left h, hx.1 h.choose_spec]
      exact (congrArg (step ∘ x) (hj j).symm).trans
        (congrArg z (ProjectiveDigit.invFun_prime_field_point_apply (c j)).symm)
    have hNormPreservation : radialNorm (kernel x) =
        radialNorm (primePointComplexFourierKernel N z) := by
      rw [← CompletedFamilyFiltration.norm_completed_filtration_eval _ zero, ← CompletedFamilyFiltration.norm_completed_filtration_eval (primePointComplexFourierKernel N z) zero,
        hFiberCardOrComparison]
    obtain ⟨hN, hNN⟩ := sample_residue_nodes_spec hx
    have hLogarithmicWidthBound : η ≤ 1 := by linarith [F.combined_error_le_total_sq, F.hδ1, F.hη, F.support_error_nonneg, F.base_error_nonneg, F.base_error_le_comparison_error]
    have hε₀ := F.base_error_nonneg.trans F.base_error_le_comparison_error
    have hε₁ : ε₁ ≤ 1 := by linarith [F.combined_error_le_total_sq, F.hδ1, F.hη, F.support_error_nonneg]
    have hFourthPowerScaleBound : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM
                                                       linarith
    have hl := dist_eval_to_target_profile_box exteriorLabel F.hyps F.unitIntervalMeasure F.T hN hNN L (fun _ ↦ secondDigitInput) (by
      intro u hu
      have hi : c (jx u) = u := Function.invFun_eq (by
        change u ∈ Finset.univ.image c at hu
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hu
        exact ⟨j, hj⟩)
      nth_rw 1 [← hi]
      exact integer_shear_is_node_frame firstDigitInput secondDigitInput (sl (ν (x (jx u)).1))) y (fun u _ ↦ (sampled_node_kernel_comparison F (x (jx u))).choose_spec.1) B z F.hη hLogarithmicWidthBound (fun u _ ↦ (sampled_node_kernel_comparison F (x (jx u))).choose_spec.2) (M := 36 * M ^ 4) hFourthPowerScaleBound
      (sampled_evaluation_comparison F) hε₀ hε₁ F.base_error_nonneg F.base_error_le_comparison_error
    rw [prime_point_embedding_at_zero, node_box_zero_eq_pair_assembly, ← hFiberCardOrComparison, ← hNormPreservation] at hl
    have hbox : box = lam.toNNReal⁻¹ • (lam.toNNReal • box) :=
      (inv_smul_smul₀ (Real.toNNReal_pos.mpr hlam).ne' box).symm
    rw [hbox, dist_scale_cone_points, NNReal.coe_inv, Real.coe_toNNReal _ hlam.le]
    change dist ((kernel x).evaluationFiber zero) (lam.toNNReal • box) ^ 2 ≤
      2 * excess x + 40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁) at hl
    calc _ ≤ lam⁻¹ ^ 2 * (2 * excess x + 40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by
          rw [mul_pow]
          gcongr
      _ = _ := by
        nlinarith only [congrArg (fun r : ℝ ↦ 1440 * r * M ^ 4 * (η + ε₁)) hcancel]
  haveI := F.lifts.endpoint_family_nonempty
  have herror : 0 ≤ η + ε₁ := by linarith [F.hη, F.base_error_nonneg, F.base_error_le_comparison_error]
  change (𝔼 x, if valid x then dist (lam.toNNReal⁻¹ • (kernel x).evaluationFiber zero) box ^ 2 else 0) ≤ _
  have hpointwise (x : Fin k → Θ × G) :
      (if valid x then dist (lam.toNNReal⁻¹ • (kernel x).evaluationFiber zero) box ^ 2 else 0) ≤
      2 * lam⁻¹ ^ 2 * (if valid x then excess x else 0) + 1440 * M ^ 4 * (η + ε₁) := by
    split_ifs with hx
    · exact hvalid x hx
    · positivity
  refine (Finset.expect_le_expect fun x _ ↦ hpointwise x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (expect_kernel_norm_sq_sub_energy_le F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  change 2 * lam⁻¹ ^ 2 * (𝔼 x, if valid x then excess x else 0) ≤ _ at hmn
  have hρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have hEdgeAndComparisonErrorLeTotal : η + ε₁ ≤ δ := by nlinarith [F.combined_error_le_total_sq, F.hη, F.support_error_nonneg, F.total_error_nonneg, F.hδ1]
  have hX : δ ≤ (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
    have h1 := F.window_error_nonneg
    have h2 : 0 ≤ 1 / t := by have := F.ht
                              positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 * ρ := by positivity
    linarith
  have hFourthPowerScaleBound : 0 ≤ M ^ 4 := by positivity
  have hsize := mul_nonneg hFourthPowerScaleBound (F.total_error_nonneg.trans hX)
  have hscaled := mul_le_mul_of_nonneg_left (hEdgeAndComparisonErrorLeTotal.trans hX) hFourthPowerScaleBound
  have hscaled' := congrArg (fun r : ℝ ↦ (2 * 10 ^ 5) * r * M ^ 4 *
    (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ)) hcancel
  nlinarith only [hmn, hsize, hscaled, hscaled']

/-- Proves the uniform worst-case distance bound 20 * M ^ 2 at 0 for any tuple x. -/
theorem dist_eval_zero_le_twenty_sq (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (x : Fin k → Θ × G) :
    dist (lam.toNNReal⁻¹ • (tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x).evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
      (assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput) ≤ 20 * M ^ 2 := by
  classical
  let kernel := tupleClassFourierKernel p (residueClassAtSample p (sl ∘ ν) G)
    (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν)) x
  let z := kernel.evaluationFiber ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  let box := assemblePrimePowerDigitFiltration exteriorLabel n (backwardShiftDigitAverage t lam e om) firstDigitInput ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n (forwardShiftDigitAverage e om) secondDigitInput
  have hlam := DigitProfileIntegration.long_scale_pos F.hyps
  have ht := F.hyps.interval_scale_pos
  have hz : radialNorm z ≤ k * (8 * t * M ^ 2) := by
    dsimp only [z, kernel]
    unfold tupleClassFourierKernel
    rw [eval_projective_support_eq_section]
    refine (norm_projective_conv_le_sum p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ ↦ ?_).trans ?_)
    · split_ifs
      · exact sample_step_norm_le F _
      · simp
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by simp)
  have h1 : dist (lam.toNNReal⁻¹ • z) 0 ≤ 8 * M ^ 2 := by
    change radialNorm (lam.toNNReal⁻¹ • z) ≤ _
    rw [radial_norm_smul, NNReal.coe_inv, Real.coe_toNNReal _ hlam.le]
    calc _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = _ := by
        rw [F.hyps.long_scale_eq_count_mul_short]
        have hk : (0 : ℝ) < k := by exact_mod_cast F.hyps.k_pos
        field_simp
  have h2 : dist box 0 ≤ 6 * M ^ 2 := sampled_filtration_comparison F
  have h := dist_triangle (lam.toNNReal⁻¹ • z) 0 box
  rw [dist_comm 0] at h
  change dist (lam.toNNReal⁻¹ • z) box ≤ _
  nlinarith only [h, h1, h2, sq_nonneg M]

open Classical in
private theorem expect_coordinate_match_le {ι T C : Type} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq C]
    (cl : T → C) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ z, (𝔼 a : T, if cl a = z then (1 : ℝ) else 0) ≤ ρ)
    (i : ι) (target : ({j : ι // j ≠ i} → T) → C) :
    (𝔼 x : ι → T, if cl (x i) = target (fun j ↦ x j) then (1 : ℝ) else 0) ≤ ρ := by
  cases isEmpty_or_nonempty T with
  | inl he =>
    letI : IsEmpty (ι → T) := ⟨fun x ↦ he.false (x i)⟩
    simpa only [Finset.univ_eq_empty, Finset.expect_empty] using hρ
  | inr hn =>
    rw [Fintype.expect_equiv (Equiv.funSplitAt i T)
      (fun x ↦ if cl (x i) = target (fun j ↦ x j) then (1 : ℝ) else 0)
      (fun (a, y) ↦ if cl a = target y then (1 : ℝ) else 0) (fun _ ↦ rfl),
      ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    exact (Finset.expect_le_expect fun y _ ↦ h (target y)).trans_eq (Fintype.expect_const _)

open Classical in
theorem invalid_tuple_fraction_le_atoms
    (hatom : ∀ c : ZMod p, ((Finset.univ.filter fun θ ↦ ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
      Fintype.card Θ ≤ ρ)
    (hoff : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N') :
    ((Finset.univ.filter fun x : Fin k → Θ × G ↦
        ¬ IsValidClassTuple (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N') x).card : ℝ) /
      Fintype.card (Fin k → Θ × G) ≤ (k : ℝ) * (k + 1) * ρ := by
  let cl : Θ × G → ZMod p := fun a ↦ (sl (ν a.1) : ZMod p)
  let valid := IsValidClassTuple (k := k) (residueClassAtSample p (sl ∘ ν) G) (admissibleResidueClasses p N')
  let A (x : Fin k → Θ × G) (j : Fin k) : ℝ := if cl (x j) = 0 then 1 else 0
  let B (x : Fin k → Θ × G) (q : Fin k × Fin k) : ℝ :=
    if q.1 ≠ q.2 ∧ cl (x q.1) = cl (x q.2) then 1 else 0
  have hρ := le_trans (by positivity) (hatom 0)
  have hAtom z : (𝔼 a : Θ × G, if cl a = z then (1 : ℝ) else 0) ≤ ρ :=
    product_sample_atom_le (G := G) _ hatom z
  have hA j : (𝔼 x, A x j) ≤ ρ := expect_coordinate_match_le cl hρ hAtom j (fun _ ↦ 0)
  have hB (q : Fin k × Fin k) : (𝔼 x, B x q) ≤ ρ := by
    by_cases hq : q.2 = q.1
    · simpa [B, hq] using hρ
    simpa [B, Ne.symm hq] using expect_coordinate_match_le cl hρ hAtom q.1
      (fun y ↦ cl (y ⟨q.2, hq⟩))
  have hcover x : (if ¬ valid x then (1 : ℝ) else 0) ≤ (∑ j, A x j) + ∑ q, B x q := by
    have ha (j : Fin k) : 0 ≤ A x j := by dsimp [A]; positivity
    have hb (q : Fin k × Fin k) : 0 ≤ B x q := by dsimp [B]; positivity
    by_cases hx : valid x
    · simp only [hx, not_true_eq_false, if_false]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ ha j) (Finset.sum_nonneg fun q _ ↦ hb q)
    rw [if_pos hx]
    by_cases hinj : Function.Injective (residueClassAtSample p (sl ∘ ν) G ∘ x)
    · have h : ∃ j, cl (x j) = 0 := by
        by_contra! hh
        exact hx ⟨hinj, fun j ↦ ⟨cl (x j), rfl, hoff (x j).1, hh j⟩⟩
      obtain ⟨j, hj⟩ := h
      have hj' : A x j ≤ ∑ i, A x i :=
        Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ j)
      rw [show A x j = 1 by simp [A, hj]] at hj'
      exact hj'.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦ hb q))
    · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hinj
      have h : cl (x i) = cl (x j) :=
        OnePoint.coe_injective ((primePointEmbedding (K := PrimeFieldClosure p) p).injective he)
      have hq : B x (i, j) ≤ ∑ q, B x q :=
        Finset.single_le_sum (fun q _ ↦ hb q) (Finset.mem_univ (i, j))
      rw [show B x (i, j) = 1 by simp [B, hij, h]] at hq
      exact hq.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ ha i))
  calc _ = (𝔼 x, if ¬ valid x then (1 : ℝ) else 0) := by
        simp [valid, Fintype.expect_eq_sum_div_card, Finset.sum_ite]
    _ ≤ _ := Finset.expect_le_expect fun x _ ↦ hcover x
    _ ≤ (∑ _ : Fin k, ρ) + ∑ _ : Fin k × Fin k, ρ := by
      rw [Finset.expect_add_distrib, Finset.expect_sum_comm, Finset.expect_sum_comm]
      exact add_le_add (Finset.sum_le_sum fun j _ ↦ hA j) (Finset.sum_le_sum fun q _ ↦ hB q)
    _ = _ := by simp [Fintype.card_prod]; ring


end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShortIntervalDigitAverages
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

/-- Cauchy-Schwarz bound showing the average of a nonnegative function is at most its root-mean-square. -/
theorem fintype_avg_le_sqrt_avg_sq {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simp_all
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

open Classical in
/-- Bounds both the bad-event probability and average approximation distance of a random tuple at prime P by S⁻¹ ^ 8. -/
theorem random_tuple_failure_and_dist_le {L} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ}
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
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G ↦
        ¬ (T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G,
        if (T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P then
          dist ((T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).projectiveNodeAverage P
              (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E))
            (w.toRationalShuktaData.assembleDigitBox P n ![backwardAverageProfile (adjacentProfileIncrement t ((k : ℝ) * t)) e om, forwardAverageProfile e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.fieldSamplingBoxWidth Y S
  let X := Fin k → (Bool × (w.D → Fin H')) × G
  set sampleNodePackage := T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector with hSamplePackageComparison
  set validSampleTuple : X → Prop := fun x ↦
    IsValidClassTuple (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G) (DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) (T.unusedGridResidues β P n H' k)) x
    with hComparisonCompatible
  have hValidTupleDiscriminantCoprime : ∀ x, validSampleTuple x → (sampleNodePackage x).IsDiscriminantCoprimePrime P := fun x hx ↦
    (T.sampled_discriminant_coprime_iff_valid β hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector hIn hP hn F.lifts.off x).2
      (by rw [T.repair_node_tuple_eq_of_valid β hk hx]
          simp_all)
  have hSampleOrCouplingBound := DigitFiltrationRelations.invalid_tuple_fraction_le_atoms (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.endpoint_family_nonempty
  have hTupleCardPos : (0 : ℝ) < Fintype.card X := by
    positivity
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have hScalarSignOrAnnihilation : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have hLowerEndpoint : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    nlinarith
  have hFailureOrResidueRatioLe : ((Finset.univ.filter fun x ↦ ¬ validSampleTuple x).card : ℝ) /
      Fintype.card X ≤ (k : ℝ) * (k + 1) / H' := by
    grind
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x ↦ ¬ (sampleNodePackage x).IsDiscriminantCoprimePrime P).card : ℝ) /
          Fintype.card X
        ≤ (Finset.univ.filter fun x ↦ ¬ validSampleTuple x).card / Fintype.card X :=
          div_le_div_of_nonneg_right (by
    exact_mod_cast Finset.card_le_card fun x hx ↦ by
      simp at hx ⊢
      grind) hTupleCardPos.le
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have hom := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth F.hyps.prefixAggregate (by
      have h1 := F.hyps.depth_ge_cutoff_add_error_margin
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.entropy_drop_pos
                                            positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))
    have hst := ShiftDigitProfiles.shift_averages_bounded_decreasing F.hyps
    set targetFiberBox := assemblePrimePowerDigitFiltration (w.sys P h7) n (ShiftProfilePairing.backwardShiftDigitAverage t ((k : ℝ) * t) e om) (E 0) ⊞₂
      assemblePrimePowerDigitFiltration (w.sys P h7) n (ShiftProfilePairing.forwardShiftDigitAverage e om) (T.rescaleDifferenceResidue P n (E 1)) with hTargetPairBoxDef
    have hDigitMidpointFormula : w.toRationalShuktaData.assembleDigitBox P n ![backwardAverageProfile (adjacentProfileIncrement t ((k : ℝ) * t)) e om, forwardAverageProfile e om] E =
        (w.core P).levelSliceRel targetFiberBox := by
      rw [T.reduced_pair_assembly_eq_core_boxes h7 hIn hP hn hst.1 hst.2 hE, hTargetPairBoxDef, (w.core P).core_map_box]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y ↦ dist (((k : ℝ) * t).toNNReal⁻¹ •
        (tupleClassFourierKernel (P : ℕ) (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G)
          (DigitFiltrationRelations.sampleStepFiltration (w.sys P h7) n om (E 0) (T.rescaleDifferenceResidue P n (E 1)) t e (w.fieldTripleSupport Y N') G (T.timeBitLength β N' ∘ w.taggedBasisBoxPoint β))
            y).evaluationFiber ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) targetFiberBox with hd
    let dCore (x : X) := dist ((sampleNodePackage x).projectiveNodeAverage P (w.A.res P)
      (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E))
      (w.toRationalShuktaData.assembleDigitBox P n ![backwardAverageProfile (adjacentProfileIncrement t ((k : ℝ) * t)) e om, forwardAverageProfile e om] E)
    have hCore x (hx : (sampleNodePackage x).IsDiscriminantCoprimePrime P) :
        dCore x = d (T.repairNodeTuple β hk x) := by
      dsimp only [dCore]
      rw [hSamplePackageComparison, T.reduce_sampled_eval_zero_eq_conv β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x hx, hDigitMidpointFormula,
        (w.core P).isometry_core_filtration_map.dist_eq]
    have hPointwiseTermControl x :
        (if (sampleNodePackage x).IsDiscriminantCoprimePrime P then dCore x else 0) ≤
        (if validSampleTuple x then d x else 0) + (if validSampleTuple x then 0 else 20 * S ^ 2) := by
      by_cases hx : validSampleTuple x
      · rw [if_pos (hValidTupleDiscriminantCoprime x hx), if_pos hx, if_pos hx, hCore x (hValidTupleDiscriminantCoprime x hx),
          T.repair_node_tuple_eq_of_valid β hk hx, add_zero]
      · simp only [hx, ite_false, zero_add]
        split_ifs with h
        · rw [hCore x h]
          exact DigitFiltrationRelations.dist_eval_zero_le_twenty_sq F _
        · positivity
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset X)) ↦ hPointwiseTermControl x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if validSampleTuple x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x ↦ ¬ validSampleTuple x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h2] at hsum
    have hUniformCoreExistence := DigitFiltrationRelations.expect_dist_sq_eval_zero_le F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at hUniformCoreExistence
    have hj := fintype_avg_le_sqrt_avg_sq (fun x ↦ if validSampleTuple x then d x else 0)
      (fun x ↦ by positivity)
    have hsq : ∀ x, (if validSampleTuple x then d x else 0) ^ 2 = if validSampleTuple x then d x ^ 2 else 0 := by simp
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if validSampleTuple x then d x else 0) / Fintype.card X ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans hRootMeanSquareErrorLe)
      linarith
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x ↦ ¬ validSampleTuple x).card : ℝ) /
        Fintype.card X) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x ↦ ¬ validSampleTuple x).card : ℝ) /
            Fintype.card X) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left hFailureOrResidueRatioLe (by positivity)
        _ ≤ S⁻¹ ^ 8 / 2 := by linarith
    calc _ ≤ ((∑ x, if validSampleTuple x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x ↦ ¬ validSampleTuple x).card) /
          Fintype.card X := by bound
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := by grind
      _ = S⁻¹ ^ 8 := by ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShortIntervalDigitAverages
end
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
  have hdc := w.card_basis_index_eq_finrank
  rw [← hdc] at hShortPrimeSupport hWindowBaseLeFromScale ⊢
  set d := Fintype.card w.D with hFieldDegreeDef
  have hS := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc := hR.2.2
  have hIn := hR.2.1
  have hc1 := w.uniform_field_degree_estimates.hundred
  have hDerivedBoundOrVanishing := w.one_le_card_basis_index
  have hSupportOrDimensionBound := w.card_basis_index_le_field_constant
  have hD := hDerivedBoundOrVanishing
  have hScalePowerComparison : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) hWindowBaseLeFromScale
    omega
  have hSecondLowerBound : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    simp_all
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by simp_all
  have hLogModulusBudget : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by simp_all
  have hN2 : 2 ≤ N' := by
    have hLocalComponentIdentity : (1 : ℝ) ≤ 2 * Y := by
      bound
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := by bound
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    simp_all
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := hShortPrimeSupport.tripleDivisorData with hT
  have hSupportedPrimeWindowBounds := hShortPrimeSupport.1
  refine ⟨T.V β N', T.triple_variable_is_regular_shift_pair β hSecondLowerBound hN2 hS1 hScalePowerComparison hIn hSupportedPrimeWindowBounds (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk node_count_mul_scale_le_prime hRelTendstoZero hBS hn om hom hle hPrimaryStepRepresentation _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    have h1 := ω.prime_weights_sum_one
    simp_all
  have num := fun P hP ↦
    w.field_triple_window_numeric_bounds hS hc hc1 hDerivedBoundOrVanishing hSupportOrDimensionBound ht hk node_count_mul_scale_le_prime (hSupportedPrimeWindowBounds P hP).1 (hSupportedPrimeWindowBounds P hP).2 hq' hLogModulusBudget
  obtain ⟨-, ⟨hSizeComparedToOne, hSubsetMembershipCase, -, h3, -, hOneLeDoubleWindowBase, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by simp_all
  have he0 : 0 < e := by positivity
  have hErrorLeQuarter : e ≤ 1 / 4 := by
    bound
  have hn1 : 1 ≤ n := by omega
  have hyps : HasShiftProfileConditions t ((k : ℝ) * t) e S k i₀ n om :=
    { interval_scale_pos := by grind
      k_pos := by
        grind
      long_scale_eq_count_mul_short := rfl
      entropy_drop_pos := he0
      error_le_scale_bound := hErrorLeQuarter
      depth_ge_cutoff_add_error_margin := by
        have h1 : (1 : ℝ) / (2 * e) = B := by grind
        rw [h1]
        exact_mod_cast hn
      prefixAggregate := hom
      profile_height_le_scale := hle
      profile_le_succ_add_increment := hPrimaryStepRepresentation }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP ↦ by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (hSupportedPrimeWindowBounds P hP).1
    have h3 : 7 < Y := by simp_all
    omega
  have hM2 : 2 ≤ w.tripleFiberCard Y N' := by
    unfold ShuktaAnalyticData.tripleFiberCard
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := by bound
  let Aux := Lift.projectionAuxiliary (restrictDigitCoordinates (w.fieldTripleSupport Y N'))
  let comparison (P : Nat.Primes) (hP : P ∈ ω.S) (E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n))
      (I : Finset RichIndex) [Fintype (Aux I)] :=
    Nonempty (DigitFiltrationRelations.ShearGraphEstimateData (w.sys P (h7 P hP)) n (E 0) (T.rescaleDifferenceResidue P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.fieldTripleSupport Y N') (Aux I) (T.unusedGridResidues β P n (w.fieldSamplingBoxWidth Y S) k)
          (w.taggedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (w.unshiftedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (T.shiftedBasisBoxPoint β P (H' := w.fieldSamplingBoxWidth Y S))
          (T.assemblePairingCoordinates P n) (T.timeBitLength β N') (TripleWindowEstimates.reciprocalBlockError S k) (1 / k) (S⁻¹ ^ 30) S (w.fieldTripleEntropyRadius S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.gridTranslationError Y S) (1 / (w.fieldSamplingBoxWidth Y S : ℝ)))
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      IsLocallyUniform (commonRefinement (E 0) (E 1)) ∧ w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Aux I)], comparison P hP E I := by
    intro P hP
    obtain ⟨⟨hnS, hnp, hAlmostEverywhereCondition, three_le_node_count, hSamplingScaleConstraint, -, log_node_abs_le_sq⟩, ⟨hGridSidePos, -, hProfileOrStepWitness, hPullbackComparison, hSamplingBoxNormLtPrime, -, hζ'⟩, -,
      ⟨hDensityOrProjectionEq, hQ, -, hPrimeScaleErrorBound, hCoordinateCouplingBudget, -, hTauFormula, -⟩, ⟨support_error_nonneg, hScaledErrorAndValuationBounds, hδ1, -⟩, ⟨hNormNonneg, hCriticalValueCondition⟩, -⟩ := num P hP
    have hImageMonotone := (hSupportedPrimeWindowBounds P hP).1
    have hPrimeLeTwiceCenter : (P : ℕ) ≤ 2 * Y := by
      have h1 := (hSupportedPrimeWindowBounds P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := by bound
      have hYStrict : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, hJointUniformResidues, -, hCouplingDisagreementBound⟩ := T.exists_approx_uniform_reduction β hSecondLowerBound hN2 (hIn hP) hImageMonotone hDensityOrProjectionEq
    have hSampleCoordinatesJointUniform : IsLocallyUniform (fun o α ↦ E α o) := by
      have h1 : (fun o α ↦ E α o) = fun o α ↦ ![E 0, E 1] α o := by
        funext o α
        fin_cases α <;> rfl
      rw [h1]
      exact joint_uniform_fin_two_iff_pair.2 hJointUniformResidues
    have hLeadingTermCondition : w.IsApproximateUniformResidueFamily P n (TripleWindowEstimates.originEvaluationDefectSum P n N') E (T.V β N') :=
      ⟨hSampleCoordinatesJointUniform, fun α ↦ by bound⟩
    have prime_power_error_le_tau_eighth := T.residue_approx_normalized_triple β hIn hP hn1 hLeadingTermCondition
    have hL := T.interval_nodes_satisfy_shear_lift_law β (k := k) hIn hP hn1 hSecondLowerBound hN2 hImageMonotone hPrimeLeTwiceCenter hQ hS hc hc1 hSupportOrDimensionBound hζ' hLeadingTermCondition (hTauFormula.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) hGridSidePos hPullbackComparison hSamplingBoxNormLtPrime
      (by omega) (le_trans (le_add_of_nonneg_right zero_le_one) log_node_abs_le_sq)
    obtain ⟨hcard, -⟩ := T.unused_grid_residues_card_and_avoid β P n (w.fieldSamplingBoxWidth Y S) k (by omega)
    refine ⟨E, hJointUniformResidues, ⟨hSampleCoordinatesJointUniform, fun α ↦ (hLeadingTermCondition.2 α).trans hCoordinateCouplingBudget⟩, ?_⟩
    exact DigitFiltrationRelations.eventually_exists_shear_graph_data (w.sys P (h7 P hP)) w.explicit_digit_interval_criteria hyps (joint_uniform_fin_two_iff_pair.1 prime_power_error_le_tau_eighth.1)
      (fun i ↦ T.normalized_triple_depends_on_support β hSecondLowerBound hN2 i) prime_power_error_le_tau_eighth hL hcard hS1 hnS hnp (by
      have h1 := (interval_partitions_and_compl_norm_le (w.core P).W' hSecondLowerBound hM2).1
      change radialNorm (kernelPartitionFiltration (w.core P).W' (restrictDigitCoordinates (tripleTensorSupport Y (w.tripleFiberCard Y N')))) + 1 ≤ S
      linarith) hAlmostEverywhereCondition (hCriticalValueCondition.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) hNormNonneg three_le_node_count hSamplingScaleConstraint hPrimeScaleErrorBound support_error_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hScaledErrorAndValuationBounds hδ1
      (by positivity)
  choose E hJointUniformResidues hNodeHeightOrConstructionEq hI using hex
  have hEventuallyLocal : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Aux I)], comparison P hP (E P hP) I :=
    (eventually_all_finset ω.S).2 fun P hP ↦ (hI P hP).mono fun I hx _ _ ↦ hx
  obtain ⟨I, hAuxiliarySupportWitness⟩ := hEventuallyLocal.exists
  haveI : Finite (Aux I) := Lift.projection_comparison_bound _ _
  letI : Fintype (Aux I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have hHouseEstimate := T.house_sampled_interval_node_le β hc1 hSupportOrDimensionBound hζ hS h3 hOneLeDoubleWindowBase
  have hUpdatedPushFromSelector := T.sampled_interval_node_ne_zero β hc1 hSupportOrDimensionBound hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) × Aux I, inferInstance,
    ⟨w.canonicalNodeTuple hSubsetMembershipCase⟩, T.sampledNodeData β N' t (1 / 2 + e.toNNReal) hSecondLowerBound hN2 hD hSubsetMembershipCase hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector, ?_⟩
  intro P hP
  obtain ⟨F⟩ := hAuxiliarySupportWitness P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨hRootMeanSquareErrorLe, hInvalidTupleContributionLe⟩⟩ := num P hP
  have hs := ShortIntervalDigitAverages.random_tuple_failure_and_dist_le T β (h7 P hP) hIn hP hn1 (hJointUniformResidues P hP) F hSecondLowerBound hN2 hD hSubsetMembershipCase hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector
    hRootMeanSquareErrorLe hInvalidTupleContributionLe hS1
  tauto

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Computes the integer rank cutoff at the scale parameter β T² and T. -/
def scaleRankCutoff (sc : DigitApproximationScales) (g : IsScaledIntegral) := filtrationRankCutoff (g.β * sc.T ^ 2) sc.T

namespace SingleShearTransferDatum
variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
  (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)

def R₀ : ℕ := ⌈2 * shearProfileData.MatchesOrbitActivity * sc.T ^ 4⌉₊ + 4

/-- Computes the total squared L2 norm of the scaled digit-profile family. -/
def profileL2NormSq : ℝ := sumLogSelfPairing sc.n shearProfileData.b

def D₁ : ℝ := profileDiffIntegralSum sc.n (shearProfileData.b (none, shearProfileData.τ)) (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ))

def divisorConstrainedLevel (t : ℝ) A₀ :=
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
  D : DivisorFiltrationData w.W.M k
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
      uniformEventProb (fun o ↦ κ (Z o) ≠ shearProfileData.V none o + u * shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr shearProfileData.j ∉ A₀ → (∀ γ ∈ A₀, IsDeterminedBy (shearProfileData.U γ) Z) →
      ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (scaleRankCutoff sc g) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
        k * shearProfileData.divisorConstrainedLevel t A₀ - 2 * err ≤ D.divisorFiltration.finiteJetPairing (toF (upperUnipotentShearMatrix (shearProfileData.τ • u))) y (scaleRankCutoff sc g)
  pairing_lower_at_infty : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : DigitSampleSpace → Θ), IsLocallyUniform Z → ∀ κ : Θ → 𝓞 L,
      uniformEventProb (fun o ↦ κ (Z o) ≠ shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr shearProfileData.j ∉ A₀ → (∀ γ ∈ A₀, IsDeterminedBy (shearProfileData.U γ) Z) →
      ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (scaleRankCutoff sc g) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
        k * shearProfileData.divisorConstrainedLevel t A₀ - 2 * err ≤ D.divisorFiltration.finiteJetPairing (projectiveChartMatrix (OnePoint.infty : OnePoint L)) y (scaleRankCutoff sc g)
  approx_at_finite_point : ∀ u : 𝓞 L, (∀ v, shearProfileData.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : DigitSampleSpace → 𝓞 L, Loc V₀ → uniformEventProb (fun o ↦ V₀ o ≠ shearProfileData.V none o + u * shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α ↦ α.elim V₀ fun γ ↦ w.liftBasisVariable 1 (shearProfileData.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.divisorFiltration.evaluationFiber ((((shearProfileData.τ • u : 𝓞 L)) : L), 1)).centerBySlopeMoment) (shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤
        g.β / sc.T ^ 9
  approx_at_infty : ∀ x : w.W.M.F,
    w.HasCenteredDigitBoxLift sc (shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ)) shearProfileData.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.divisorFiltration.evaluationFiber (1, 0)).centerBySlopeMoment) (shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.divisorFiltration.evaluationFiber q).slopeMoment| ≤ k * g.β / sc.T ^ 100

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Computes the target valuation-pairing lower bound across Galois embeddings and auxiliary coordinates A₀. -/
def galoisPairingTarget {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (indexedStep : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) t :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some γ, τ'))

open Classical in
/-- Bundles the analytic, profile, and prime-fiber approximation hypotheses for a Galois projective node configuration. -/
structure GaloisProjectiveNodeInput (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (n : ℕ) (T exclSet suppCut τ tauCap ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L)
    (cN : Fin k → ℤ) (D : DivisorFiltrationData w.W.M k) : Prop where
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
  nodes_inj_mod_most_primes : ω.HasSmallExceptionalPrimeWeight ε fun P ↦ Function.Injective fun v ↦ (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)
  hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B
  node_prime_approx : ∀ v, ω.HasSmallExceptionalPrimeWeight ε fun P ↦ ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
    w.IsApproximateGaloisResidueFamily P n τ E V →
    dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_smul_ringOfIntegers (τ : L ≃ₐ[ℚ] L) u :
    NumberField.house (((τ • u : 𝓞 L)) : L) = NumberField.house (u : L) := by
  change NumberField.house (τ (u : L)) = _
  have le_house (σ : L ≃ₐ[ℚ] L) (x : L) : NumberField.house (σ x) ≤ NumberField.house x := by
    unfold NumberField.house
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun φ ↦ NumberField.norm_embedding_le_house x (φ.comp σ.toRingEquiv.toRingHom)
  exact le_antisymm (le_house τ _) (by simpa using le_house τ.symm (τ (u : L)))

namespace ExtendedNodeLift

theorem house_nodeMatrix_entry_le (a : 𝓞 L) i l :
    NumberField.house ((upperUnipotentShearMatrix a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [upperUnipotentShearMatrix, h1, hz, hneg] <;> linarith

private theorem extended_node_height_sum_le {k} (cN : Fin k → ℤ) {A T : ℝ} (ha0 : 0 ≤ A)
    (log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (hAlphaCond : Real.log (1 + A) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈A⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v ↦ by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (log_node_abs_le_sq v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 hAlphaCond
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ ↦ hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem exceptional_weight_ratio_le_quarter (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {m : ℕ} (E : w.IntegralNumberFieldNodeFamily m) {X} (hFiveHundredLeX : 500 ≤ X)
    (hAggregateEquality : (E.totalWindowRadius : ℝ) ≤ X) (hFiberWitnessBounds : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ X) (data_const_le_T : w.fieldConstant ≤ X)
    (hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ X) (hLogHBound : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 := by
  have hRadiusCastNonneg : (0 : ℝ) ≤ (E.totalWindowRadius : ℝ) := Nat.cast_nonneg _
  have hSizeComparedToOne : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogFactorNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) := by
    rcases eq_or_lt_of_le hRadiusCastNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.totalWindowRadius : ℝ) := by
        aesop
      bound
  have hCoordinateCountBound : Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le hRadiusCastNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith)]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith
  have hQuantityNonneg : 0 ≤ X := by linarith
  have hA :=
    (mul_le_mul_of_nonneg_left hCoordinateCountBound (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRadiusCastNonneg hAggregateEquality 2) (by positivity))
  have hLogErrorTermLe : w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul data_const_le_T (by nlinarith only [hA]) (mul_nonneg (by positivity) hLogFactorNonneg) hQuantityNonneg
  have hI : ∑ v, w.numberFieldFiltrationDegree (E.z v) + w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤
      X + 2 * X ^ 5 := by linarith
  have hE : integralNodeErrorWeight w E = 2 * (E.totalWindowRadius : ℝ) * (∑ v, w.numberFieldFiltrationDegree (E.z v) +
      w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ))) := rfl
  have hB1 : integralNodeErrorWeight w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.totalWindowRadius : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.totalWindowRadius : ℝ) ≤ 2 * X by linarith only [hAggregateEquality])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith
  have hRelTendstoZero :=
    (mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hBasisCardLeT (by positivity))
  have hPolyBoundLeXPow8 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have hMaskWidthLe : X ^ 3 ≤ X ^ 7 := by bound
    nlinarith
  rw [div_le_iff₀ ω.prime_weight_normalizer_pos]
  linarith

end ExtendedNodeLift

open ExtendedNodeLift in
/-- Extends a k-node integral configuration by a unimodular node matrix while keeping the exceptional prime weight below 1/4. -/
theorem exists_extended_integral_node_config (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {k : ℕ} (cN : Fin k → ℤ) (D : DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) {T R B}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B) (log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (data_const_le_T : w.fieldConstant ≤ T)
    (hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (M : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hM : M.det = 1) (ha : ∀ v, D.g v 0 0 * toF M 0 1 ≠ D.g v 0 1 * toF M 0 0) {A : ℝ} (hA0 : 0 ≤ A)
    (hMA : ∀ i l, NumberField.house ((M i l : 𝓞 L) : L) ≤ A + 1) (hAlphaCond : Real.log (1 + A) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.IsFinitelyGeneratedFiltration y) {R₁ : ℕ} (hyI : IsBoundedIntegralFiltration y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.numberFieldFiltrationDegree y ≤ R) :
    ∃ E : w.IntegralNumberFieldNodeFamily (k + 1), (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) ∧
      E.integralNodeMatrices (Fin.last k) = M ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨E, h1, h2, h3, h4, h5, hTerminalRelation, hH⟩ : ∃ E : w.IntegralNumberFieldNodeFamily (k + 1),
      (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) ∧
      E.integralNodeMatrices (Fin.last k) = M ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈A⌉₊ + 1 := by
    refine ⟨{
      toDivisorFiltrationData :=
        { g := Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) L) D.g (toF M)
          det := fun v ↦ by
            induction v using Fin.lastCases with
            | last => simp [← RingHom.mapMatrix_apply, ← RingHom.map_det, hM]
            | cast v => simpa using D.det v
          pairwise_distinct_directions := fun v u hvu ↦ by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc]
                exact fun h ↦ ha u (by linear_combination -h)
            | cast v =>
              induction u using Fin.lastCases with
              | last => simpa using ha v
              | cast u =>
                simpa using D.pairwise_distinct_directions (fun h ↦ hvu (by rw [h]))
          z := Fin.snoc (α := fun _ ↦ w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ ↦ ℕ) D.R R₁
          int := fun v ↦ by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      integralNodeMatrices := Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v ↦ upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) M
      cast := fun v ↦ by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v ↦ by
        induction v using Fin.lastCases with
        | last => simpa using hM
        | cast v => simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
      fin := fun v ↦ by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈A⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l ↦ by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact (hMA i l).trans ((by push_cast; linarith only [Nat.le_ceil A] : A + 1 ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ)).trans (Nat.cast_le.2 (by omega)))
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := GaloisShearLifts.int_node_matrix_entry_bound (L := L) (cN v) i l
          rw [hx, GaloisShearLifts.house_int_cast_natAbs]
          have h1 := hxc.trans
            (Finset.single_le_sum (f := fun v ↦ (cN v).natAbs + 1) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈A⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, hTerminalRelation, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hFiveHundredLeX : 500 ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS]
  have hOneLeFourMSqWdS : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z hNormNonneg hz ↦ by
    rw [hX]
    exact mul_le_mul (by linarith only) hz hNormNonneg (by linarith only [hS])
  have hRadiusLeX : R ≤ X := by
    have := hOneLeFourMSqWdS R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, hIndexPos, hR1]
  have hImageOrSizeBound : T ≤ X := by
    have := hOneLeFourMSqWdS T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hIndexPos, hT]
  have hNodeCountLeX : (k : ℝ) + 1 ≤ X := by
    have := hOneLeFourMSqWdS 2 (by norm_num) (by linarith only [hS]); linarith only [this, hIndexPos]
  have hAggregateEquality : (E.totalWindowRadius : ℝ) ≤ 2 * X := by
    unfold DivisorFiltrationData.totalWindowRadius
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, hTerminalRelation]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ ↦ hR v
        _ = k * R := by simp
    have h2 := hOneLeFourMSqWdS R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, hRadiusLeX]
  have hFiberWitnessBounds : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.numberFieldFiltrationDegree (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.numberFieldFiltrationDegree (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ ↦ hD v
        _ = k * B := by simp
    have h2 := hOneLeFourMSqWdS B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, hRadiusLeX]
  have hLogHBound : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have hHeightBound := extended_node_height_sum_le cN hA0 log_node_abs_le_sq hAlphaCond
    have hSizeComparedToOne : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at hHeightBound
    have h1 := Real.log_le_log (by linarith only [hSizeComparedToOne]) hHeightBound
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 := pow_le_pow_left₀ (by linarith only [hT]) hImageOrSizeBound 2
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
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

namespace MultiEmbedShear

theorem shearCoords_comm_disjoint {ι} [DecidableEq ι] {m} E {i j i' j' : ι} (hi'i : i' ≠ i)
    (hOtherSourceNeTarget : i' ≠ j) (hOtherTargetNeSource : j' ≠ i) (s χ : ZMod m) :
    shearResidueTuple (shearResidueTuple E i' j' χ) i j s = shearResidueTuple (shearResidueTuple E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [shearResidueTuple, Function.update_of_ne hi'i.symm, Function.update_of_ne hOtherSourceNeTarget.symm]
  · by_cases hα' : α = i'
    · simp_all [shearResidueTuple]
    simp_all [shearResidueTuple]

theorem specialFiber_shear_eq_of_profile_eq (w : ShuktaAnalysis.ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) {i j : ι} (hij : i ≠ j) (hFiberInj : b i = b j)
    χ {F : ι → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hF : IsLocallyUniform fun o α ↦ F α o) :
    w.assembleDigitBox P n b (shearResidueTuple F i j χ) = w.assembleDigitBox P n b F := by
  have key := ShuktaAnalyticData.digit_box_eq_of_dominated_shear w P h7 hb hij 0 (fun m μ _ ↦ by simp_all) 1 χ hF
  aesop

def residueRowShearEquiv {κ G : Type} [DecidableEq κ] [DecidableEq G] {m} (E : Option κ × G → DigitSampleSpace → ZMod m) (j : κ)
    (indexedStep : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → DigitSampleSpace → ZMod m :=
  fun i o ↦ if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ indexedStep then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem multiEmbedShear_insert_of_ne (E : Option κ × G → DigitSampleSpace → ZMod m) j (indexedStep : G) c {S : Finset G} {a : G}
    (ha : a ∉ S) (hExtensionPairCondition : a ≠ indexedStep) :
    residueRowShearEquiv E j indexedStep c (insert a S) = shearResidueTuple (residueRowShearEquiv E j indexedStep c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [shearResidueTuple, residueRowShearEquiv, ha, hExtensionPairCondition]
  · rw [shearResidueTuple, Function.update_of_ne hi]
    grind [residueRowShearEquiv]

/-- Proves that shearing non-distinguished Galois embeddings preserves uniformity and both unsheared and sheared digit filtrations. -/
theorem multiEmbedShear_uniform_and_invariant (w : ShuktaAnalysis.ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (j : κ) (indexedStep : G)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some j, τ')) c
    (E : Option κ × G → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun o i ↦ E i o) S :
    (IsLocallyUniform fun o i ↦ residueRowShearEquiv E j indexedStep c S i o) ∧ w.assembleDigitBox P n b (residueRowShearEquiv E j indexedStep c S) = w.assembleDigitBox P n b E ∧
      ∀ x, w.assembleDigitBox P n b (shearResidueTuple (residueRowShearEquiv E j indexedStep c S) (none, indexedStep) (some j, indexedStep) x) =
        w.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some j, indexedStep) x) := by
  refine Finset.induction_on S ?_ ?_
  · have he : residueRowShearEquiv E j indexedStep c ∅ = E := by grind [residueRowShearEquiv]
    rw [he]
    exact ⟨hE, rfl, fun _ ↦ rfl⟩
  · intro a S ha ih
    by_cases hExtensionPairCondition : a = indexedStep
    · subst a
      have : residueRowShearEquiv E j indexedStep c (insert indexedStep S) =
          residueRowShearEquiv E j indexedStep c S := by
        grind [residueRowShearEquiv]
      rwa [this]
    · rw [multiEmbedShear_insert_of_ne E j indexedStep c ha hExtensionPairCondition]
      obtain ⟨hU, hM, hL⟩ := ih
      have hSideCondition : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨uniform_sheared_coords hSideCondition hU _, (specialFiber_shear_eq_of_profile_eq w h7 hb hSideCondition (heq a hExtensionPairCondition) _ hU).trans hM, fun x ↦ ?_⟩
      rw [shearCoords_comm_disjoint _ (i := (none, indexedStep)) (j := (some j, indexedStep)) (by simp_all) (by simp) (by simp)]
      rw [specialFiber_shear_eq_of_profile_eq w h7 hb hSideCondition (heq a hExtensionPairCondition) _ (uniform_sheared_coords (by simp) hU x)]
      simp_all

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
    (hKappaSubLe : uniformEventProb (fun o ↦ idxType (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.readIndexedCoordinate P n (indexedStep • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform (fun o i ↦ E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = indexedStep → E' i = E i) ∧
      w.toRationalShuktaData.assembleDigitBox P n b E' = w.toRationalShuktaData.assembleDigitBox P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E' (none, indexedStep) (some (.inr j), indexedStep) x) =
        w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) x)) ∧
      uniformEventProb (fun o ↦ optionShearLinearComb E' (none, indexedStep) (some (.inr j), indexedStep) (some s) o ≠ w.readIndexedCoordinate P n (indexedStep • idxType (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ indexedStep → uniformEventProb (fun o ↦ E' (none, τ'') o ≠ w.readIndexedCoordinate P n (τ'' • idxType (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', uniformEventProb (fun o ↦ E' (some γ, τ'') o ≠ w.readIndexedCoordinate P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  obtain ⟨hU, hM, hL⟩ := MultiEmbedShear.multiEmbedShear_uniform_and_invariant w.toRationalShuktaData h7 b hb (.inr j) indexedStep heq
    (fun τ'' ↦ w.readIndexedCoordinate P n (τ'' • u)) E (by
    convert (hE.1)) Finset.univ
  set E' := MultiEmbedShear.residueRowShearEquiv E (.inr j) indexedStep (fun τ'' ↦ w.readIndexedCoordinate P n (τ'' • u)) Finset.univ with hPointwiseCompatibility
  have hRestrictedStepsAgree : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = indexedStep → E' i = E i := by
    intro i hi
    funext o
    rw [hPointwiseCompatibility, MultiEmbedShear.residueRowShearEquiv, if_neg]
    aesop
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
  have bound : ∀ τ'', uniformEventProb (fun o ↦ E (none, τ'') o + w.readIndexedCoordinate P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.readIndexedCoordinate P n (τ'' • idxType (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hE.2 none τ'')
          (DigitFiltrationStabilizerProjection.event_prob_or_le_add (hE.2 (some (.inr j)) τ'') hKappaSubLe) (fun o h1 h23 ↦ by
            simp_all)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.readIndexedCoordinate P n (indexedStep • u)).val : ℤ), by simp, E', by convert hU, hRestrictedStepsAgree, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, indexedStep) = E (none, indexedStep) := hRestrictedStepsAgree _ (Or.inr rfl)
    have h1 : E' (some (.inr j), indexedStep) = E (some (.inr j), indexedStep) := hRestrictedStepsAgree _ (Or.inl (by simp))
    have hs : (((w.readIndexedCoordinate P n (indexedStep • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.readIndexedCoordinate P n (indexedStep • u) := by
      simp
    simp only [optionShearLinearComb, Option.elim, h0, hs]
    exact bound indexedStep
  · intro τ'' hτ
    simp only [hConjugatedMem τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    simp [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Collects the auxiliary coordinate pairs and non-distinguished Galois embeddings on the none coordinate. -/
def finitePointIndexSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (indexedStep : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ indexedStep)).image fun τ'' ↦ (none, τ'')

open Classical in
/-- Identifies the prime-local pairing target on the finite-point index set with the global Galois pairing target. -/
theorem localPairingTarget_finite_eq_galois (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) indexedStep
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ'))
    (hle : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ) (A₀ : Finset (σ₀ ⊕ σ₁)) {t} (ht : 0 ≤ t) :
    localPairingTarget p n b (none, indexedStep) (some (.inr j), indexedStep) (finitePointIndexSet A₀ indexedStep) t.toNNReal = galoisPairingTarget n b j indexedStep A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by grind
  have hTotalValuationComparison : ∀ α, Cone.totalValuation p n (b α) = logTotalValuation n (b α) := by
    intro α
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [restrictToDigitInterval_eq_self_of_support hW (hs α m), DigitFiltrationSynthesis.digitWeightMass, integral_logDigitMeasure_eq_setIntegral]
    refine setIntegral_Ico_inv_mul_eq_Ioi_div fun μ hμ ↦ ?_
    simp_all
  have hDigitPairingTermNonneg : ∀ m, DigitFiltrationSynthesis.digitWeightPairing p (restrictToDigitInterval p fun μ ↦ b (none, indexedStep) m μ - b (some (.inr j), indexedStep) m μ)
      (restrictToDigitInterval p fun μ ↦ min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ) * min t μ / μ := by
    intro m
    rw [DigitFiltrationSynthesis.digitWeightPairing, integral_logDigitMeasure_eq_setIntegral, setIntegral_Ico_inv_mul_eq_Ioi_div]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 ↦ ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [restrictToDigitInterval, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, restrictToDigitInterval, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [restrictToDigitInterval, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ finitePointIndexSet A₀ indexedStep, Cone.totalValuation p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ indexedStep), logTotalValuation n (b (some (.inr j), τ'')) := by
    unfold finitePointIndexSet
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · simp_all
        · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          simp_all
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      grind
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some (.inr j), τ')) =
      logTotalValuation n (b (some (.inr j), indexedStep)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ indexedStep), logTotalValuation n (b (some (.inr j), τ'')) := by
    rw [Fintype.sum_eq_add_sum_compl indexedStep]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  unfold localPairingTarget galoisPairingTarget
  rw [Real.coe_toNNReal _ ht, hA, hTotalValuationComparison, hsplit]
  simp [hDigitPairingTermNonneg]
  ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
end
end
end
