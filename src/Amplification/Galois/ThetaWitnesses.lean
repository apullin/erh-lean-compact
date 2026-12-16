module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import DigitFiltration.Profiles.LogarithmicPairings
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Windows.InterpolationScales
public import NumberFieldTransfer.Scalars.PrimeComponents
public import DigitFiltration.Windows.AnalyticSetup
import ShuktaDegree.LatticeDegrees
import ShuktaDegree.Nodes.GridMidpointEstimates
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Probability.SampleSpaces
import NumberFieldTransfer.Sampling.TranslatedBoxes
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
import DigitFiltration.Windows.SmallBiasCones
import DigitFiltration.Profiles.FiberFieldExpansion
public import Amplification.Theta.ProfileInterlacing
public import ShuktaDegree.Elimination.LocalMatrixDefects
import Filtration.Valued.ConvolutionMetric
import DigitFiltration.Projective.SlicesAndFlats
import DigitFiltration.Profiles.GaussianMomentBounds
public import Amplification.Theta.PairedProfileSymmetry
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
import Shukta.AnalyticPrerequisites
import DigitFiltration.Probability.FreshBlockSampling
import Filtration.Geometry.CatZeroSpaces
public import Filtration.Partition.GaussianPairLaws
public import DigitFiltration.Projective.IndexedConvolution
public import DigitFiltration.Assembly.SplitErrorBounds

/-! Constructs Galois-indexed digit reductions and paired theta witnesses and transfers their estimates to single-coordinate valuation entries. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Extends a digit profile family by zero away from the specified Galois automorphism. -/
def singleAutomorphismProfile {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
/-- Assigns the first box to the identity and the second to the chosen automorphism, adding their multiplicities when those indices coincide. -/
def galoisIndexedStepBoxes {g : IsScaledIntegral} (σ : L ≃ₐ[ℚ] L) (A B : StepBoxUnion g) : (L ≃ₐ[ℚ] L) → StepBoxUnion g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    step_weight_le_one := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

open Finset DigitProbability DigitProbabilityLemmas
open DigitFiltrationStabilizerProjection hiding uniform_event_prob_mono determined_by_refl
open PrimeWeightDistribution

namespace FiniteEventUnion

theorem fin_prob_exists_le_sum {ι : Type} [Fintype ι] (A : ι → DigitSampleSpace → Prop) :
    uniformEventProb (fun o => ∃ i, A i o) ≤ ∑ i, uniformEventProb (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (univ : Finset ι), {o | A i o} := by ext; simp
  unfold uniformEventProb
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end FiniteEventUnion

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

/-- A family of approximate projective lifts indexed by the Galois automorphisms. -/
abbrev GaloisProjectiveLiftFamily (sc : DigitApproximationScales) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.HasApproximateProjectivePair sc τ' q (a τ')

/-- Box-convolves the projective lifts of a single modular basis variable over all Galois automorphisms. -/
def boxGaloisLifts {sc : DigitApproximationScales} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.GaloisProjectiveLiftFamily sc q a)
    (X : DigitSampleSpace → modularBasisCoordinates w.D q) : w.W.M.F :=
  finsetBoxFold Finset.univ fun τ' => (J τ').Y X

/-- Box-convolves the Galois lift assembly of each member of a finite family. -/
def boxGaloisLiftFamilies {σ : Type} [Fintype σ] {sc : DigitApproximationScales} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (a α)) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) :
    w.W.M.F :=
  finsetBoxFold Finset.univ fun α => w.boxGaloisLifts (J α) (X α)

theorem lift_basis_variable_eq_galois_smul (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : DigitSampleSpace → modularBasisCoordinates w.D q) (o : DigitSampleSpace) :
    w.liftBasisVariable τ X o = τ • w.liftBasisVariable 1 X o := by
  simp only [liftBasisVariable]
  rw [lift_galois_basis_eq_smul w.toExt τ, lift_galois_basis_eq_smul w.toExt 1, one_smul]

/-- At a coordinate prime, simultaneous evaluation at all conjugate prime-power residues is bijective. -/
theorem bijective_coordinate_prime_galois_eval {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n : ℕ) :
    Function.Bijective (evalResidueCoordinates (w.binaryFormBasisPolynomial 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.primePowerResidueHom P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  bijective_galois_residue_coordinates (w.coordinate_prime_discriminant_coprime P hP) (w.primePowerResidueHom P hP n) (w.binaryFormBasisPolynomial 1)

/-- Jointly uniform basis variables have a jointly uniform approximate Galois residue family with error bounded by the basis size times the modulus ratio. -/
theorem exists_uniform_galois_digit_reductions {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateGaloisResidueFamily P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.liftBasisVariable 1 (X α)) := by
  classical
  let m := (P : ℕ) ^ n
  let _ : NeZero m := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨R, hu, he⟩ := exists_uniform_approx_mod_reduction (σ := Σ _ : ν, w.D)
    (q := fun k ↦ q k.1) (X := fun k o ↦ X k.1 o k.2)
    (locally_uniform_comp_equiv hX (Equiv.piCurry fun i (_ : w.D) ↦ ZMod (q i)).symm)
    (m := m) fun k ↦ hPQ.trans (hQ k.1)
  let Y := fun o (i : ν) (j : w.D) ↦ R ⟨i,j⟩ o
  have hY : IsLocallyUniform Y :=
    locally_uniform_comp_equiv hu (Equiv.piCurry fun (_ : ν) (_ : w.D) ↦ ZMod m)
  let ρ := fun τ ↦ (w.primePowerResidueHom P hP n).comp
    (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
  refine ⟨fun i o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) ρ (Y o i.1) i.2,
    ?_, fun i τ ↦ ?_⟩
  · convert joint_uniform_residue_coordinates (σ := ν) _ ρ (w.bijective_coordinate_prime_galois_eval hP n) hY
  refine (uniform_event_prob_mono
    (B := fun o ↦ ∃ j, Y o i j ≠ (((X i o j).val : ℤ) : ZMod m)) ?_).trans
    ((FiniteEventUnion.fin_prob_exists_le_sum _).trans ?_)
  · intro o ho
    by_contra! hc
    apply ho
    dsimp only
    rw [show Y o i = _ from funext hc, w.prime_power_residue_eq_tower_hom hP]
    simp only [evalResidueCoordinates, ρ, liftBasisVariable, ShuktaAnalysis.Field.liftModularBasisVector,
      RingHom.comp_apply, MulSemiringAction.toRingHom_apply, smul_sum, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm τ (((X i o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ ((m : ℝ) / Q) (fun j _ ↦ (he ⟨i,j⟩).trans ?_)).trans ?_
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr ((NeZero.pos m).trans_le hPQ)) (Nat.cast_le.mpr (hQ i))
  rw [card_univ, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalyticData

def HasAdjustedDegreeBoxEstimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g → ∀ (indexedStep : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → StepBoxUnion g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BoundedLevel (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate) (R D ε : ℝ), w.HasRationalDigitBoxApproximation J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (LiftedFiltration L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : LiftedFiltration L → 𝓞 L) (𝔫 : LiftedFiltration L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → LiftedFiltration L → ℝ) (primeWeightCap : LiftedFiltration L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ primeWeightCap p) →
      (∀ p, 0 ≤ primeWeightCap p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (auxiliaryFiberFamily : σ → Type) [∀ α, Fintype (auxiliaryFiberFamily α)] [∀ α, Nonempty (auxiliaryFiberFamily α)] [∀ α, DecidableEq (auxiliaryFiberFamily α)],
      (∀ α, Real.log (Fintype.card (auxiliaryFiberFamily α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, DigitSampleSpace → modularBasisCoordinates w.D (q k.1)) (Rx : ∀ k : σ × Fin N, DigitSampleSpace → auxiliaryFiberFamily k.1),
      IsLocallyUniform (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.PrimeLocalPointFamily, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • kernelPartitionFiltration w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.liftBasisVariable indexedStep (X k) o), optionalClassCode (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.boxDigitPatternLifts (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.fieldConstant * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.localPointAdjustedFiltrationDegree ν y ≤ N * (D - ∑ p ∈ Ps, w.normalizedPrimeLogWeight p * ∑ α, ((S α).valuationFiltrationPairingSum (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.fieldConstant * ε * primeWeightCap p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def HasLocalDigitIncrementEstimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (p : LiftedFiltration L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → StepBoxUnion g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (X : DigitSampleSpace → modularBasisCoordinates w.D N) (T₀ : DigitSampleSpace → FirstLabelType) (T₁ : DigitSampleSpace → SecondLabelType),
      (Fintype.card FirstLabelType : ℝ) ≤ Real.exp sc.T → (Fintype.card SecondLabelType : ℝ) ≤ Real.exp sc.T →
      IsLocallyUniform (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (U : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)),
      (∀ γ, IsLocallyUniform (U γ)) → (∀ a, IsDeterminedBy (U (.inl a)) T₀) → (∀ b, IsDeterminedBy (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ coordinateModuli γ ∧ (Fintype.card w.D : ℝ) * Real.log (coordinateModuli γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun γ => w.liftBasisVariable 1 (U γ))) →
      (coordinateModuli (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : DigitSampleSpace → 𝓞 L), Loc V₀ → Loc V₀' →
      uniformEventProb (fun o => V₀ o ≠ w.liftBasisVariable 1 X o + u * w.liftBasisVariable 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      uniformEventProb (fun o => V₀' o ≠ w.liftBasisVariable 1 X o + u' * w.liftBasisVariable 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.HasCenteredDigitBoxLift sc (fun i => (S i).prefixAggregate) (fun α => α.elim V₀ fun γ => w.liftBasisVariable 1 (U γ)) x →
      w.HasCenteredDigitBoxLift sc (fun i => (S i).prefixAggregate) (fun α => α.elim V₀' fun γ => w.liftBasisVariable 1 (U γ)) x' →
      dist ((w.toPlaceEmbedding p).centeredFiltrationLift (g.β.toNNReal • x)) ((w.toPlaceEmbedding p).centeredFiltrationLift (g.β.toNNReal • x')) ≤ g.β / sc.T

/-- Asserts a uniform local shift estimate for separated step profiles at places where the chosen Galois automorphism acts by Frobenius. -/
def HasFrobeniusDigitShiftEstimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA tileEnd : κ → ℕ), (∀ α, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K) →
    ∀ (S : κ → StepBoxUnion g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α), IsLocallyUniform (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (LiftedFiltration L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.fieldConstant < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((tileEnd α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → LiftedFiltration L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (correctionSampleType : Type) (_ : Fintype correctionSampleType) (_ : DecidableEq correctionSampleType) (Z : DigitSampleSpace → correctionSampleType) (BucketPayloadArray : w.W.M.F),
      IsLocallyUniform (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ IsNonpositiveOnFixedPoints BucketPayloadArray ∧ IsFixedOverVariable Z BucketPayloadArray ∧ radialNorm BucketPayloadArray ≤ sc.T ^ 4 ∧
      w.HasNearbyRationalFiltration BucketPayloadArray (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.toPlaceEmbedding p).b ((w.boxGaloisLiftFamilies J X ⊞₂ BucketPayloadArray) ⊞₂ kernelPartitionFiltration w.W (fun o α => V α o))
          ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (fun α o => (p.1.ι (w.liftBasisVariable 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def HasPrimeGridEstimateFromDigitLifts (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  HasUnboundedShuktaWitnesses L → HasStepDigitPatternLifts L → HasEquivariantProfileDecomposition L → HasAdjustedDegreeBoxEstimate L → HasLocalDigitIncrementEstimate L → HasFrobeniusDigitShiftEstimate L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HasTruncatedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ

open Real

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

theorem reduced_subspace_hom_eq_reduce {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (y : w.W.M.F) : w.reducedSubspaceHom P y = w.reduceFiltration (w.selectedPair P hP) y := by
  simp [reducedSubspaceHom, selectedPair, hP]

theorem dist_reduced_subspace_hom_le (P : Nat.Primes) (y z : w.W.M.F) : dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) ≤ dist y z := by
  unfold reducedSubspaceHom
  split
  · exact NumberFieldLocalShuktaData.reduceFiltration_inner_eq _ _ y z
  · simp

theorem reduced_subspace_hom_smul (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.reducedSubspaceHom P (t • y) = t • w.reducedSubspaceHom P y := by
  unfold reducedSubspaceHom
  split
  · exact SubspaceReduction.reduceFiltration_box_eq _ t y
  · exact (smul_cone_origin t).symm

theorem reduced_subspace_hom_centered (P : Nat.Primes) (y : w.W.M.F) : w.reducedSubspaceHom P y.centerBySlopeMoment = (w.reducedSubspaceHom P y).centerBySlopeMoment := by
  unfold reducedSubspaceHom
  split
  · exact SubspaceReduction.reduce_filtration_center_eq _ y
  · exact ValuedFiltration.centered_filtration_zero.symm

theorem reduced_subspace_hom_zero (P : Nat.Primes) : w.reducedSubspaceHom P 0 = 0 := by
  simpa only [zero_smul_cone_point] using w.reduced_subspace_hom_smul P 0 0

section AtCoordinatePrime
variable {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace)
include hP

theorem reduced_subspace_hom_renaming (g : DigitRenamingGroup) (y : w.W.M.F) : w.reducedSubspaceHom P (g • y) = g • w.reducedSubspaceHom P y := by
  simp only [w.reduced_subspace_hom_eq_reduce hP]
  exact NumberFieldLocalShuktaData.reduceFiltration_dist_eq _ _ g y

/-- At a coordinate prime, reduction preserves both the filtration mean and the radial norm. -/
theorem reduced_subspace_hom_mean_norm (y : w.W.M.F) : (w.reducedSubspaceHom P y).slopeMoment = y.slopeMoment ∧ radialNorm (w.reducedSubspaceHom P y) = radialNorm y := by
  rw [w.reduced_subspace_hom_eq_reduce hP]
  exact NumberFieldLocalShuktaData.reduceFiltration_mean_eq _ _ y

theorem reduced_subspace_hom_preserves_level {y : w.W.M.F} {R : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration y R) : PolynomialFiltrations.IsBoundedIntegralFiltration (w.reducedSubspaceHom P y) R := by
  rw [w.reduced_subspace_hom_eq_reduce hP]
  exact SubspaceReduction.reduce_preserves_finite_level _ h

theorem reduction_realization_step (x : IndexedPartitionFiltration RichIndex) (hx : x.HasFiniteFiltrationSupport) : w.reducedSubspaceHom P (w.W.F x) = (w.A.res P).F x := by
  rw [w.reduced_subspace_hom_eq_reduce hP]
  exact NumberFieldLocalShuktaData.reduce_realized_filtration _ _ x hx

theorem reduced_subspace_hom_partition {Γ : Type} {Z : DigitSampleSpace → Γ} (h : Loc Z) : w.reducedSubspaceHom P (kernelPartitionFiltration w.W Z) = kernelPartitionFiltration (w.A.res P) Z :=
  w.reduction_realization_step hP _ (DigitFiltrations.kernel_partition_admissible_of_local h)

theorem reduced_subspace_hom_support_compl (I : Finset RichIndex) : w.reducedSubspaceHom P (digitSupportComplement w.W I) = digitSupportComplement (w.A.res P) I :=
  w.reduction_realization_step hP _ (DigitFiltrations.digit_complement_input_admissible I)

end AtCoordinatePrime

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : DigitRenamingGroup) : w.IsRat (g • y) R B := by
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]
  exact h.actOnFiltration g

theorem card_basis_index_pos : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem card_basis_index_le_field_constant : (Fintype.card w.D : ℝ) ≤ w.fieldConstant :=
  w.uniform_field_degree_estimates.generated_integral_le_generic_pairing

theorem card_basis_index_eq_finrank : Fintype.card w.D = Module.finrank ℚ L :=
  (Module.finrank_eq_card_basis w.b).symm

theorem one_le_card_basis_index : 1 ≤ Fintype.card w.D := w.card_basis_index_pos

section ShiftScaleData
variable {ω : PrimeWeightDistribution} {S G : ℝ} (h : w.ShiftScaleData ω S G)
include h

theorem ShiftScaleData.field_constant_le_scale : w.fieldConstant ≤ S := by
  have h1 : (1 : ℝ) ≤ w.fieldConstant := le_trans (by norm_num) w.uniform_field_degree_estimates.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem ShiftScaleData.prime_window_upper_bound : (Fintype.card w.D : ℝ) ≤ S :=
  le_trans w.card_basis_index_le_field_constant h.field_constant_le_scale

theorem ShiftScaleData.card_basis_mul_sqrt_scale_le : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.uniform_field_degree_estimates.hundred
  have hS := h.2.2
  have h4 : 4 * w.fieldConstant ^ 2 ≤ S := by
    nlinarith [sq_nonneg w.fieldConstant, pow_le_pow_left₀ (by norm_num) hc 8,
      show w.fieldConstant ^ 10 = w.fieldConstant ^ 8 * w.fieldConstant ^ 2 by ring]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  have hss := sq_sqrt hS0
  have h2 : 2 * w.fieldConstant ≤ sqrt S := by nlinarith [sqrt_nonneg S]
  nlinarith [w.card_basis_index_le_field_constant, sqrt_nonneg S]

end ShiftScaleData

section ShiftData
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem ShiftData.toRationalShuktaData (h : w.ShiftData ω S n q) : ShuktaAnalysis.ShiftData ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  exact le_trans (le_mul_of_one_le_left (log_natCast_nonneg _) hd) (h α).1

end ShiftData

/-- A uniform weighted bound over local places controls the prime weight where the corresponding coordinate-place value is large. -/
theorem exceptional_weight_of_local_weight_sum {ω : PrimeWeightDistribution} (hω : w.HasFiniteSupportBound ω) (f : LiftedFiltration L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (LiftedFiltration L), ∑ q ∈ T, f q * w.normalizedPrimeLogWeight q ≤ B) (hK : 0 < K) :
    ω.HasSmallExceptionalPrimeWeight ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.CoordinateSubspace, f (w.selectedPair P hP) < K := by
  classical
  have hDenominatorCondition : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
  let g : Nat.Primes → ℝ := fun P ↦ if hP : P ∈ w.CoordinateSubspace then f (w.selectedPair P hP) else 0
  have hg (P) : 0 ≤ g P := by
    unfold g
    split
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → LiftedFiltration L := fun P ↦ w.selectedPair P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : LiftedFiltration L ↦ p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * log P ≤ (Fintype.card w.D : ℝ) * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB (ω.S.attach.image φ)) hDenominatorCondition.le)
    rw [← sum_attach ω.S (fun P ↦ g P * log P), sum_image hinj, mul_sum]
    refine sum_le_sum fun P _ ↦ ?_
    simp only [g, φ, dite_eq_left (hω P.2), Ext.normalizedPrimeLogWeight, selectedPair]
    field_simp
    exact le_rfl
  refine HasSmallExceptionalPrimeWeight.mono ω
    (ω.exceptional_weight_le_of_log_sum g hg hK hsum) le_rfl fun P _ hlt hP ↦ ?_
  simpa only [g, dite_eq_left hP] using hlt

end ShuktaAnalyticData

private theorem two_le_triple_fiber_card (w : ShuktaAnalyticData L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.tripleFiberCard Y N' := by
  have h := Nat.le_self_pow w.card_basis_index_pos.ne' (Y * N')
  have hd := Nat.div_le_div_right (c := Y) h
  rw [Nat.mul_div_cancel_left _ (by omega)] at hd
  exact hN.trans hd

namespace ShearEncodingCardinality

theorem entropy_modulus_mono {τ τ' h h' : ℝ} (hτ : 0 ≤ τ) (hTauInvolutive : τ ≤ τ') (hh : 0 ≤ h) (hUpperParameterBound : h ≤ h') :
    entropyMismatchRadius τ h ≤ entropyMismatchRadius τ' h' := by
  unfold entropyMismatchRadius
  apply sqrt_le_sqrt
  gcongr
  linarith

theorem card_analytic_support_alphabet {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) {Y N' : ℕ} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') :
    Fintype.card ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) = Y * (w.tripleFiberCard Y N' * w.tripleFiberCard Y N') :=
  card_rich_index_alphabet_product hY (two_le_triple_fiber_card w hY hN)

/-- The size of the lifted coordinate and label alphabet is bounded by the size available in the support encoding. -/
theorem lift_alphabet_card_le_support_card {Y N' P n c₁ d r : ℕ} (hd : 1 ≤ d) (hY : 1 ≤ Y) (hImageMonotone : Y < P)
    (hr : r * P ^ (n + 1) = (c₁ * P ^ (n + 1)) ^ d) (hc : c₁ * P ^ (n + 1) ≤ Y * N') :
    P ^ (n + 1) * (P ^ n * (r * r)) ≤ Y * ((Y * N') ^ d / Y * ((Y * N') ^ d / Y)) := by
  have hdvd : Y ∣ (Y * N') ^ d := Dvd.dvd.pow (dvd_mul_right Y N') (by omega)
  have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left hc d) 2
  rw [← hr, ← Nat.mul_div_cancel' hdvd] at h
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < P)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hImageMonotone.le)
  rw [pow_succ P n] at h ⊢
  nlinarith only [h]

theorem log_mul_sq_le_twice_log_mul {Y M : ℕ} (hY : 1 ≤ Y) (hM : 1 ≤ M) :
    Real.log ((Y * (M * M) : ℕ) : ℝ) ≤ 2 * Real.log ((Y : ℝ) * M) := by
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith [log_natCast_nonneg Y]

end ShearEncodingCardinality

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)

private theorem triple_coordinates_uniform (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (k : ℕ) (hk : 0 ≠ k) :
    IsLocallyUniform (fun o ↦ T.windowBump β N' (tensorFunctional Y 0 o, tensorFunctional (w.tripleFiberCard Y N') k o)) := by
  have hM := two_le_triple_fiber_card w hY hN
  let _ : NeZero (w.tripleFiberCard Y N') := ⟨by omega⟩
  exact locally_uniform_comp_equiv (locally_uniform_pair_iff.2
    ⟨coordinate_digit_uniform hY 0, coordinate_digit_uniform hM k,
      indep_coordinate_digits_of_ne (fun e ↦ hk (congrArg Prod.snd e))⟩) (T.windowBump β N')

private theorem lifts_eq_of_support_eq (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    {o o' : DigitSampleSpace} (h : restrictDigitCoordinates (w.fieldTripleSupport Y N') o =
      restrictDigitCoordinates (w.fieldTripleSupport Y N') o') :
    T.U β N' o = T.U β N' o' ∧ T.U' β N' o = T.U' β N' o' := by
  have e (m) (hm : m ∈ w.fieldTripleSupport Y N') : o m = o' m := congrFun h ⟨m, hm⟩
  have e0 := e (digitCoordinate Y 0) (by simp [fieldTripleSupport, tripleTensorSupport])
  have e1 := e (digitCoordinate (w.tripleFiberCard Y N') 1) (by simp [fieldTripleSupport, tripleTensorSupport])
  have e2 := e (digitCoordinate (w.tripleFiberCard Y N') 2) (by simp [fieldTripleSupport, tripleTensorSupport])
  simp [U, U', liftBasisVariable, firstTripleCoordinates, secondTripleCoordinates, tensorFunctional, e0, e1, e2]

theorem triple_shift_variables_local (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  refine (local_restrict_digit_coordinates (w.fieldTripleSupport Y N')).local_of_determined_by fun o o' h ↦ ?_
  obtain ⟨h1,h2⟩ := T.lifts_eq_of_support_eq β h
  fin_cases i <;> simp [V, h1, h2]

theorem encoded_window_factors_through_support (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : IsDeterminedBy (T.timeBitLength β N' l) (restrictDigitCoordinates (w.fieldTripleSupport Y N')) := by
  intro o o' h
  obtain ⟨h1,h2⟩ := T.lifts_eq_of_support_eq β h
  unfold timeBitLength tripleWindowVariable tripleDifferenceQuotient
  rw [h1, h2]

open PrimeLocalFiltrationGeometry.PartitionEntropy in
/-- The partition filtration of an encoded window variable has radial norm bounded by the square root of twice the log tensor alphabet size. -/
theorem radial_norm_window_partition_le {K : Type} [Field K] (W : FilteredSubspaceSystem K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    radialNorm (kernelPartitionFiltration W (T.timeBitLength β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) := by
  have hl := local_restrict_digit_coordinates (w.fieldTripleSupport Y N')
  have hf := T.encoded_window_factors_through_support β hY hN l
  refine (le_abs_self _).trans (abs_le_sqrt ?_)
  rw [norm_sq_partitionFiltration (hl.local_of_determined_by hf)]
  refine (entropy_le_of_fiber_imp hl hf).trans ((entropy_le_log_card_of_local hl).trans ?_)
  rw [ShearEncodingCardinality.card_analytic_support_alphabet w hY hN]
  have := two_le_triple_fiber_card w hY hN
  exact ShearEncodingCardinality.log_mul_sq_le_twice_log_mul (by omega) (by omega)

private theorem exists_disjoint_label_involution (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] :
    ∃ g : DigitRenamingGroup, renameDigits g (T.V β N' 0) = (fun o ↦ T.V β N' 0 o + T.V β N' 1 o) ∧
      renameDigits g (T.V β N' 1) = fun o ↦ -T.V β N' 1 o := by
  classical
  set M := w.tripleFiberCard Y N'
  let τ : ℕ → Equiv.Perm ℕ := fun k ↦ if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, permuteDigitIndex τ (permuteDigitIndex τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2 <;> simp [permuteDigitIndex, τ, h] <;> rfl
  have fix : ∀ n ∉ ({digitCoordinate M 1, digitCoordinate M 2} : Finset RichIndex), permuteDigitIndex τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst a
      have h1 : b ≠ 1 := by rintro rfl; exact hn (mem_insert_self _ _)
      have h2 : b ≠ 2 := by rintro rfl; exact hn (mem_insert_of_mem (mem_singleton_self _))
      simp [permuteDigitIndex, τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rfl
    simp [permuteDigitIndex, τ, h]
    rfl
  let g : DigitRenamingGroup := ⟨digitCoordinatePermutation τ, ⟨_, renaming_of_coordinate_involution inv fix⟩⟩
  have act (q i j : ℕ) (h : permuteDigitIndex τ (digitCoordinate q i) = digitCoordinate q j) (o : DigitSampleSpace) :
      tensorFunctional q i (g.1.symm o) = tensorFunctional q j o :=
    congrArg (fun m ↦ ((o m : ℕ) : ZMod q)) h
  have h1 := act M 1 2 (by simp [permuteDigitIndex, digitCoordinate, τ]; rfl)
  have h2 := act M 2 1 (by simp [permuteDigitIndex, digitCoordinate, τ]; rfl)
  have h0 := act Y 0 0 (by
    by_cases h : Y - 2 = M - 2 <;> simp [permuteDigitIndex, digitCoordinate, τ, h, Equiv.swap_apply_def] <;> rfl)
  subst M
  refine ⟨g, ?_, ?_⟩ <;> funext o <;>
    simp only [renameDigits, Function.comp_apply, V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      U, U', liftBasisVariable, firstTripleCoordinates, secondTripleCoordinates, h0, h1, h2] <;> ring

theorem exists_approx_uniform_reduction (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.CoordinateSubspace) (hImageMonotone : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform (commonRefinement (E 0) (E 1)) ∧
      Indep (E 1) (commonRefinement (T.V β N' 0) (E 0)) ∧
      ∀ i, uniformEventProb (fun o => E i o ≠ w.readIndexedCoordinate P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := two_le_triple_fiber_card w hY hN
  let _ : NeZero (w.tripleFiberCard Y N') := ⟨by omega⟩
  let _ : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  let M := w.tripleFiberCard Y N'
  obtain ⟨_, hu, he⟩ := w.exists_approx_uniform_reduction hP (n := n) (β := β)
    (T.triple_coordinates_uniform β hY hN 1 (by decide))
  have hr := (T.triple_shift_variables_local β (N' := N') 0).comp (w.readIndexedCoordinate P n)
  obtain ⟨freshFirstResidue, fresh, hdis, hFreshFirstResidueUniform, -, hFreshFirstResidueError, hFreshResidueFactorsThrough⟩ :=
    DigitProbability.exists_indep_approx_with_fresh_support (Z := fun _ : DigitSampleSpace ↦ ()) hr hu (indep_const_of_local hu.1) (w.fieldTripleSupport Y N')
  set W := commonRefinement (commonRefinement (tensorFunctional Y 0) (tensorFunctional M 1)) (restrictDigitCoordinates fresh)
  have hCond := depends_on_pair_union
    (depends_on_pair_union (coordinate_digit_dependsOn_singleton Y 0)
      (coordinate_digit_dependsOn_singleton M 1)) (depends_on_restrict_digit_coordinates fresh)
  have hJointSideVariableLocal : Loc W := ⟨_, hCond⟩
  have h2U : digitCoordinate M 2 ∉ fresh := disjoint_left.1 hdis (by simp [fieldTripleSupport, tripleTensorSupport, M])
  have hInputSideIndep : Indep (tensorFunctional M 2) W := by
    refine indep_of_disjoint_coordinate_support (coordinate_digit_dependsOn_singleton M 2) hCond ?_
    rw [disjoint_singleton_left]
    simp only [mem_union, mem_singleton, not_or]
    exact ⟨⟨fun h ↦ (by decide : (2:ℕ) ≠ 0) (congrArg Prod.snd h),
      fun h ↦ (by decide : (2:ℕ) ≠ 1) (congrArg Prod.snd h)⟩, h2U⟩
  let lift := fun x ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' x)
  let f := fun x ↦ w.readIndexedCoordinate P n (lift x)
  have hZW : IsDeterminedBy (commonRefinement (T.V β N' 0) freshFirstResidue) W := by
    intro o o' e
    have hv : T.V β N' 0 o = T.V β N' 0 o' := congrArg lift (congrArg Prod.fst e)
    have ht := congrArg Prod.snd e
    exact Prod.ext hv (hFreshResidueFactorsThrough o o' (Prod.ext
      (Prod.ext rfl (congrArg (w.readIndexedCoordinate P n) hv)) ht))
  obtain ⟨E, hE, hI, hErr⟩ := ConditionalResidueCoupling.exists_uniform_indep_conditional_output
    hJointSideVariableLocal (coordinate_digit_uniform hM 2) hInputSideIndep hZW
    (fun v t ↦ f (v.1.1, t) - f v.1)
    (fun v S ↦ ConditionalResidueCoupling.window_coset_residue_prob_le T β hY hN hP hImageMonotone v.1.1 (f v.1) S)
  have hb : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by gcongr; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (P : ℕ)) n]
  refine ⟨![freshFirstResidue, E], locally_uniform_pair_iff.2 ⟨hFreshFirstResidueUniform, hE,
    (indep_of_right_factor hI (determined_by_pair_right _ _)).symm⟩, hI, fun i ↦ ?_⟩
  fin_cases i
  · refine (hFreshFirstResidueError.trans he).trans (le_trans ?_ hb)
    push_cast
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ Y by omega))
  · refine le_trans (le_of_eq ?_) (hErr.trans hb)
    refine DigitProbabilityLemmas.fin_prob_congr fun o ↦ ?_
    simp only [V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub]
    rfl

/-- The two variables from the triple divisor construction form a regular shift pair under the given window and modulus bounds. -/
theorem triple_variable_is_regular_shift_pair (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (hWindowBaseLeFromScale : S ^ 5 ≤ (Y : ℝ)) (hIn : w.HasFiniteSupportBound ω) (hShortPrimeSupport : ω.HasShortIntervalPrimeSupport Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.IsRegularDigitShiftPair ω S n (T.V β N') β (Y * N') := by
  refine ⟨T.triple_shift_variables_local β, ⟨T.firstTripleCoordinates β N',
    T.triple_coordinates_uniform β hY hN 1 (by decide), rfl⟩, T.exists_disjoint_label_involution β, ?_⟩
  intro P hP
  obtain ⟨hlt, hp⟩ := hShortPrimeSupport P hP
  have hp2 : (P : ℝ) ≤ 2 * Y := by nlinarith [Nat.cast_nonneg (α := ℝ) Y]
  have hs : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
    refine (pow_le_pow_right₀ hS (show 20 ≤ 25 by decide)).trans ?_
    rw [show 25 = 5 * 5 by rfl, pow_mul]
    gcongr
  have hb : 2 * (P : ℝ) ^ n * S ^ 20 ≤ N' := by
    push_cast at hq
    rw [pow_add] at hq
    calc
      _ ≤ 2 * (2 * (Y : ℝ)) ^ n * Y ^ 5 := by gcongr
      _ ≤ N' := by
        apply le_of_mul_le_mul_left _ (by positivity : 0 < (Y : ℝ))
        refine le_trans ?_ hq
        nlinarith [show 0 ≤ (2 * (Y : ℝ)) ^ n * Y ^ 6 by positivity]
  have hm : (P : ℕ) ^ n ≤ N' := by
    have := one_le_pow₀ hS (n := 20)
    exact_mod_cast (show (P : ℝ) ^ n ≤ N' by nlinarith [show 0 ≤ (P : ℝ) ^ n by positivity])
  obtain ⟨E, hu, hi, he⟩ := T.exists_approx_uniform_reduction β hY hN (hIn hP) hlt hm
  refine ⟨E, ⟨?_, fun i ↦ (he i).trans ?_⟩, hi⟩
  · rw [PairedProfileSymmetry.fin_two_family_eq_pair E]
    exact joint_uniform_fin_two_iff_pair.2 hu
  rw [matrixDefectLogSum, div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hb

end ShuktaAnalyticData.TripleDivisorWitness

namespace ResidueWrapBounds

/-- A bounded shift of a uniform residue exits the complete blocks with probability at most the shift and remainder budget divided by the modulus. -/
theorem uniform_shifted_residue_wrap_prob_le {q : ℕ} [NeZero q] {X : DigitSampleSpace → ZMod q} (hX : IsLocallyUniform X) {s : DigitSampleSpace → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    uniformEventProb (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  let M := q / Q * Q
  let f := ⌊a⌋₊
  refine (uniform_event_prob_mono (B := fun o ↦ (X o).val < f ∨ M ≤ (X o).val + f) ?_).trans ?_
  · intro o h
    have hf : (f : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
    have hi : s o ≤ (f : ℤ) := by rw [hf]; exact Int.le_floor.mpr ((le_abs_self _).trans (hs o))
    have lo : -s o ≤ (f : ℤ) := by
      rw [hf, Int.le_floor, Int.cast_neg]
      exact (neg_le_abs _).trans (hs o)
    omega
  rw [FiniteResidueProbabilities.modular_approximation_bound hX (fun v ↦ v < f ∨ M ≤ v + f)]
  have hc : ((range q).filter fun v ↦ v < f ∨ M ≤ v + f).card ≤ 2 * f + Q := by
    refine (card_le_card (t := range f ∪ Ico (M - f) q) ?_).trans
      ((card_union_le ..).trans ?_)
    · intro v hv
      simp at hv ⊢
      omega
    rw [card_range, Nat.card_Ico]
    have : q % Q + M = q := Nat.mod_add_div' q Q
    have := Nat.mod_lt q hQ
    omega
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  gcongr
  exact Nat.floor_le ha

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}

/-- The probability that either shifted basis vector leaves the complete residue blocks is bounded by summing the coordinate estimates. -/
theorem paired_basis_wrap_prob_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.binaryFormBasisPolynomial β).repr (u * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.binaryFormBasisPolynomial β).repr (u' * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    uniformEventProb (fun o => ¬ ∀ j, (0 ≤ (w.binaryFormBasisPolynomial β).repr (T.tripleWindowVariable β N' (false, u) o) j ∧
             (w.binaryFormBasisPolynomial β).repr (T.tripleWindowVariable β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.binaryFormBasisPolynomial β).repr (T.tripleWindowVariable β N' (true, u') o) j ∧
        (w.binaryFormBasisPolynomial β).repr (T.tripleWindowVariable β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  let b := w.binaryFormBasisPolynomial β
  let a := t * ((Y : ℝ) * N')
  let r := (2 * a + Q) / ((Y * N' : ℕ) : ℝ)
  simp_rw [not_forall]
  refine (FiniteEventUnion.fin_prob_exists_le_sum _).trans
    ((sum_le_card_nsmul _ _ (r + r) (fun j _ ↦ ?_)).trans ?_)
  · obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure digitProductMeasure
    have ha : 0 ≤ a := (abs_nonneg _).trans (hb o j).1
    have wrap {X : DigitSampleSpace → modularBasisCoordinates w.D (Y * N')} (hX : IsLocallyUniform X)
        (v : 𝓞 L) (hs : ∀ o, (|b.repr (v * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ a) :=
      uniform_shifted_residue_wrap_prob_le (q := Y * N')
        (uniform_coordinate_of_joint_uniform (E := fun i o ↦ X o i) hX j)
        (s := fun o ↦ b.repr (v * T.tripleDifferenceQuotient β N' o) j) ha hQ hs
    refine eventProb_le_add_of_covered
      (wrap (T.triple_coordinates_uniform β hY hN 1 (by decide)) u fun o ↦ (hb o j).1)
      (wrap (T.triple_coordinates_uniform β hY hN 2 (by decide)) u' fun o ↦ (hb o j).2) ?_
    intro x h1 h2
    simp only [ShuktaAnalyticData.TripleDivisorWitness.tripleWindowVariable, Bool.false_eq_true,
      ↓reduceIte, ShuktaAnalyticData.TripleDivisorWitness.U, ShuktaAnalyticData.TripleDivisorWitness.U',
      ShuktaAnalyticData.liftBasisVariable, map_add, Finsupp.add_apply, basis_repr_lift_modular_vector]
    exact not_not.mpr ⟨not_not.mp h1, not_not.mp h2⟩
  rw [card_univ, nsmul_eq_mul]
  dsimp [r, a]
  push_cast
  field_simp
  linarith

end ResidueWrapBounds

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L) {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem local_lift_modular_basis_variable {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : Loc X) : Loc (w.liftBasisVariable β X) :=
  hX.comp (liftModularBasisVector (w.binaryFormBasisPolynomial β))

theorem card_modular_basis_coordinates [NeZero q] : Fintype.card (modularBasisCoordinates w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem house_lift_modular_basis_vector_le [NeZero q] (x : modularBasisCoordinates w.D q) :
    NumberField.house ((liftModularBasisVector (w.binaryFormBasisPolynomial β) x : 𝓞 L) : L) ≤ w.fieldConstant * Fintype.card w.D * q := by
  refine ((w.uniform_field_degree_estimates.house β _).2).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_)
    (by linarith [w.uniform_field_degree_estimates.hundred])
  rw [basis_repr_lift_modular_vector, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (x j)).le

end ShuktaAnalyticData

namespace PairedInputRecovery
open ShuktaAnalyticData.TripleDivisorWitness
variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}

/-- Equality of both paired input values determines equality of the underlying support coordinates. -/
theorem support_coordinates_eq_of_paired_inputs (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : DigitSampleSpace}
    (h₁ : T.tripleWindowVariable β N' (false, u) o = T.tripleWindowVariable β N' (false, u) o')
    (h₂ : T.tripleWindowVariable β N' (true, u + T.u P) o = T.tripleWindowVariable β N' (true, u + T.u P) o') :
    restrictDigitCoordinates (w.fieldTripleSupport Y N') o = restrictDigitCoordinates (w.fieldTripleSupport Y N') o' := by
  simp only [tripleWindowVariable, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  have hdiv : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 :=
    fun h ↦ T.perturbed_divisor_mod_prime_sq_ne_zero P hP (by rw [h, map_zero])
  have hy : T.tripleDifferenceQuotient β N' o = T.tripleDifferenceQuotient β N' o' := by
    apply mul_left_cancel₀ hdiv
    have e := T.divisor_mul_difference_quotient β N' o
    have e' := T.divisor_mul_difference_quotient β N' o'
    linear_combination e - e' + (T.m₀ : 𝓞 L) * (h₂ - h₁)
  rw [hy] at h₁ h₂
  have hM := two_le_triple_fiber_card w hY hN
  let _ : NeZero (w.tripleFiberCard Y N') := ⟨by omega⟩
  -- Once the shifts agree, reduction recovers both original coordinate pairs.
  have e := congrArg (reduceBasisCoords (w.binaryFormBasisPolynomial β) (Y * N')) (add_right_cancel h₁)
  have e' := congrArg (reduceBasisCoords (w.binaryFormBasisPolynomial β) (Y * N')) (add_right_cancel h₂)
  simp only [U, U', ShuktaAnalyticData.liftBasisVariable, reduce_basis_coords_lift, firstTripleCoordinates, secondTripleCoordinates,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq, digit_variable_eq_coordinate_equiv hY,
    digit_variable_eq_coordinate_equiv hM] at e e'
  funext ⟨m, hm⟩
  simp only [ShuktaAnalyticData.fieldTripleSupport, tripleTensorSupport, mem_insert, mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · exact e.1
  · exact e.2
  · exact e'.2

end PairedInputRecovery

section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem ShuktaAnalyticData.HasWeightedRationalDigitLift.mono {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → DigitSampleSpace → 𝓞 L} {R R' B B' e e' : ℝ} (h : w.HasWeightedRationalDigitLift ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.HasWeightedRationalDigitLift ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.mono {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → DigitSampleSpace → 𝓞 L} {B B' e e' : ℝ} (h : w.HasCubicRadiusDigitLift ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.HasCubicRadiusDigitLift ω S n a V B' e' :=
  ShuktaAnalyticData.HasWeightedRationalDigitLift.mono h le_rfl hB he

theorem ShuktaAnalyticData.valuation_witness_zero_profiles (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → DigitSampleSpace → 𝓞 L) :
    w.HasCubicRadiusDigitLift ω S n 0 V 0 0 := by
  refine ⟨0, fun _ ↦ 0, (Ext.IsRat.inducedConstruction).mono (pow_nonneg hS 3) le_rfl, fun _ ↦ le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 := ω.seven_le_supported_prime P hP
  have hz := w.toRationalShuktaData.multidigit_assembly_zero_profile P h7 hE.1
  simp only [Pi.zero_apply, hz, w.reduced_subspace_hom_zero]
  exact (dist_self _).le

/-- The paired theta iterate yields a single-coordinate valuation table entry after one additional transfer step. -/
theorem ShuktaAnalyticData.valuation_table_entry_theta_iterate (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {V : Fin 2 → DigitSampleSpace → 𝓞 L} {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.HasDigitLiftAveragingEstimate ω S G n V)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hSingleCoordinateTransfer : w.HasDigitLiftProjectionEstimate ω S G n V β q)
    (hPrimaryStepRepresentation : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.HasCubicRadiusDigitLift ω S n (fun _ => ![geometricIteration γ e r, geometricIteration γ e r]) V B e' →
        w.HasCubicRadiusDigitLift ω S n (fun _ => ![backwardAverageProfile γ e (geometricIteration γ e r), forwardAverageProfile e (geometricIteration γ e r)]) V (B + h) (e' + 2 / S)) :
    w.HasValuationTableEntry ω S n (fun _ (_ : Unit) => geometricIteration γ e N) β (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30)
      ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith
  have hT := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.HasCubicRadiusDigitLift ω S n (fun _ ↦ ![geometricIteration γ e r, geometricIteration γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [theta_iterate_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div]
      convert w.valuation_witness_zero_profiles ω hS.le n V using 1
      funext P i
      fin_cases i <;> rfl
    | succ r ih =>
      intro hr
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
      have hBN := (mul_le_mul_of_nonneg_right hr1 hT).trans hG
      have hScalePowThirtyBound := pow_nonneg hS.le 30
      have h2 := hPrimaryStepRepresentation r hr _ _ (mul_nonneg (Nat.cast_nonneg r) hT)
        (by linarith) le_rfl (ih (by omega))
      have hzr := hz r hr
      have h3 := hswap _ _ _ _ (upper_theta_iterate_profile_bounded hDigitWeightMeasurable hγ he₀ hi₀ hzr)
        (lower_theta_iterate_profile_bounded hDigitWeightMeasurable hγ he₀ hi₀ hzr)
        (fun i μ ↦ by
          rw [coe_upper_theta_profile_apply]
          refine (AdjacentProfileAveraging.backward_average_le_weight_bound_add_one
            (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he₀ r) (hγ μ) he₀ (by positivity) i).trans ?_
          linarith)
        (lower_theta_iterate_le_upper he₀ r) (by linarith) (by rw [← add_div, div_le_one hS]; linarith) h2
      rw [theta_profile_average_eq_next_iterate] at h3
      convert h3 using 1 <;> push_cast <;> ring
  have hst := theta_iterate_bounded_digit_profile hDigitWeightMeasurable hγ he₀ hi₀ (theta_iterate_support_succ_of_history he₀ hz)
  rw [add_div]
  refine hSingleCoordinateTransfer _ _ _ _ hst hst ?_ le_rfl hG (by rw [div_le_one hS]; linarith) (key N le_rfl)
  intro i μ
  rw [coe_theta_iterate_apply]
  linarith [AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he₀ N i]

private theorem inv_gap {S : ℝ} (hs : 100 ≤ S) {i j : ℕ} (h : i < j) :
    S⁻¹ ^ j ≤ S⁻¹ ^ i / 100 := by
  have hp : 0 < S := by linarith
  have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs
  refine (pow_le_pow_of_le_one (by positivity) (by linarith) (show i + 1 ≤ j from h)).trans ?_
  rw [pow_succ, div_eq_mul_one_div]
  gcongr

private theorem defect_small {S : ℝ} (hs : 100 ≤ S) : matrixDefectLogSum S ≤ 1 / 100 := by
  simpa [matrixDefectLogSum] using inv_gap hs (show 0 < 20 by decide)

private theorem defect_nonneg (S : ℝ) : 0 ≤ matrixDefectLogSum S :=
  Even.pow_nonneg (by norm_num : Even 20) _

private theorem entropy_budget {S t : ℝ} {n : ℕ} {P : Nat.Primes} (hs : 100 ≤ S)
    (hc : (Fintype.card σ : ℝ) ≤ S) (hl : (n : ℝ) * Real.log P ≤ S)
    (ht : 0 ≤ t) (ht' : t ≤ 5 * matrixDefectLogSum S) :
    4 * S * Fintype.card σ * entropyMismatchRadius t (n * Real.log P) ≤ S⁻¹ ^ 4 :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) (sqrt_nonneg _)).trans
    (entropy_mismatch_budget_le_inv_pow hs ht ht' (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) hl)

private theorem reduced_subspace_hom_clip (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (A : ℝ≥0) (y : w.W.M.F) :
    w.reducedSubspaceHom P (y.truncateRange A) = (w.reducedSubspaceHom P y).truncateRange A := by
  simp only [w.reduced_subspace_hom_eq_reduce hP]
  exact SubspaceReduction.reduceFiltration_smul_eq _ A y

private theorem clip_radius_le {S ν e : ℝ} (hs : 100 ≤ S) (hn : 1 ≤ ν) (hb : ν ≤ S ^ 2) (he : e ≤ S + 1) :
    20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
  have hi : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hs
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
    mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith [gaussian_clip_threshold_le_budget hs hn hb]

theorem ShuktaAnalyticData.exists_global_witness_of_fiber_approx (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (hNormCapLeScaleSq : ν ≤ S ^ 2)
    (hNormPreservation : ∀ P ∈ ω.S, ∀ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), (IsLocallyUniform fun o α => E α o) →
      radialNorm (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.IsApproximateUniformResidueFamily P n (4 * matrixDefectLogSum S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hDepthLeOutside : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hQuantitativeConclusion : ω.HasSmallExceptionalPrimeWeight (S⁻¹ ^ 9) fun P => dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.HasWeightedRationalDigitLift ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  let A := 20 * ν * sqrt (1 + log (ν * S))
  have hA : 0 ≤ A := by unfold A; positivity
  have hr := clip_radius_le hS hν hNormCapLeScaleSq he
  have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hj : 0 < S⁻¹ := by positivity
  have small (k : ℕ) (hk : 1 < k) : S⁻¹ ^ k ≤ S⁻¹ / 100 := by simpa using inv_gap hS hk
  have hthird : 1 / (3 * S) = S⁻¹ / 3 := by field_simp
  let box (P : Nat.Primes) := w.toRationalShuktaData.assembleDigitBox P n (a P)
  have hclip (P) (hp : P ∈ ω.S) (Z : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hu : IsLocallyUniform fun o i ↦ Z i o) :
      max (dist ((w.reducedSubspaceHom P y).truncateRange A.toNNReal).centerBySlopeMoment (box P Z))
          |(y.truncateRange A.toNNReal).slopeMoment| ≤ dist (w.reducedSubspaceHom P y) (box P Z) + 1 / (3 * S) := by
    have h7 := ω.seven_le_supported_prime P hp
    have hb := (htP P hp).1
    have hm := w.toRationalShuktaData.multidigit_assembly_mean_zero P h7 hb hu
    rw [← (w.reduced_subspace_hom_mean_norm (hIn hp) (y.truncateRange A.toNNReal)).1,
      reduced_subspace_hom_clip w (hIn hp)]
    refine (max_le_iff.mpr (centered_dist_le_dist
      (IsGridStep.total_valuation_eq_one _) _ hm)).trans ?_
    refine (dist_triangle _ ((box P Z).truncateRange A.toNNReal) _).trans (add_le_add ?_ ?_)
    · have h1 := (ValuedFiltration.lipschitzWith_truncate_range A.toNNReal).dist_le_mul
        (w.reducedSubspaceHom P y) (box P Z)
      rw [NNReal.coe_one, one_mul] at h1
      exact h1
    rw [dist_comm]
    exact dist_slope_clip_le_of_gaussian_moments
      (fun k ↦ w.toRationalShuktaData.multidigit_assembly_even_moments P h7 hb hu k)
      hS hν hNormCapLeScaleSq (hNormPreservation P hp Z hu)
  have h9 := small 9 (by decide)
  obtain ⟨p, hp, hand, hp'⟩ := HasSmallExceptionalPrimeWeight.exists_le_weighted_average
    ω hQuantitativeConclusion (by linarith) g hg hDepthLeOutside
  have hp0 : g p ≤ e * (1 + 1 / S) := by
    refine hp'.trans ?_
    rw [div_le_iff₀ (by linarith), one_div, mul_assoc]
    have he0 := (sum_nonneg fun P _ ↦ mul_nonneg (ω.nonneg P) (hg P)).trans hDepthLeOutside
    apply le_mul_of_one_le_right he0
    nlinarith
  have hyr : w.IsRat (y.truncateRange A.toNNReal).centerBySlopeMoment (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (hy.truncateRange A.toNNReal).mono ?_ le_rfl
    rw [coe_toNNReal _ hA]
    have hm := (max_le_iff.mp (hclip p hp (E p) (hE p hp).1)).2
    unfold box at hm
    linarith [small 2 (by decide), one_div S]
  let Q (P) := dist (w.reducedSubspaceHom P y) (box P (E P)) ≤ g P + S⁻¹ ^ 2
  let c := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨_, fun P ↦ g P + c + (if Q P then 0 else 2 * S ^ 3), hyr, ?_, ?_, ?_⟩
  · intro P
    have := hg P
    dsimp only
    split <;> positivity
  · refine (weighted_sum_add_exception_penalty_le ω (Q := Q) (by positivity) hQuantitativeConclusion).trans ?_
    have h6 : 2 * S ^ 3 * S⁻¹ ^ 9 = 2 * S⁻¹ ^ 6 := by field_simp
    unfold c
    linarith [small 2 (by decide), small 4 (by decide), small 6 (by decide), one_div S]
  intro P hP Z hZ
  have hu := hZ.1
  dsimp only
  by_cases hq : Q P
  · rw [ite_eq_left hq, add_zero, w.reduced_subspace_hom_centered, reduced_subspace_hom_clip w (hIn hP)]
    have h0 : 0 ≤ 5 * matrixDefectLogSum S := by unfold matrixDefectLogSum; positivity
    have hd := w.toRationalShuktaData.dist_digit_box_le_of_mismatch_prob P (htP P hP).1 (ϱ := S)
      (htP P hP).2.1 (hE P hP).1 hu h0 (by linarith [defect_small hS]) (fun i ↦
        (IsSplitCodimOne.uniform_prob_ne_triangle _ (fun o ↦ w.readIndexedCoordinate P n (V i o)) _).trans
          ((add_le_add ((hE P hP).2 i) (hZ.2 i)).trans (by linarith)))
    have h3 := hd.trans (entropy_budget hS hcard (htP P hP).2.2.1 h0 le_rfl)
    refine (max_le_iff.mp (hclip P hP Z hu)).1.trans ?_
    have h4 := (dist_triangle ..).trans (add_le_add (show dist (w.reducedSubspaceHom P y) _ ≤ _ from hq) h3)
    unfold c box at *
    linarith
  rw [ite_eq_right hq]
  refine (dist_le_radial_norm_sum ..).trans ?_
  rw [(w.reduced_subspace_hom_mean_norm (hIn hP) _).2]
  have hy' := (hyr.range.radial_norm_le_support_radius w.W.mass).1
  refine (add_le_add (hy'.trans hr) (hNormPreservation P hP Z hu)).trans ?_
  linarith [hg P, pow_le_pow_right₀ (by linarith : 1 ≤ S) (show 2 ≤ 3 by decide)]

theorem ShuktaAnalyticData.regular_shifted_fiber_norm_le (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    radialNorm (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.toRationalShuktaData.radial_norm_digit_box_le P (ω.seven_le_supported_prime P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ ↦ by rw [← NNReal.coe_le_coe, coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [coe_toNNReal _ hS0] at h
  rw [sq]
  refine h.trans (mul_le_mul_of_nonneg_left ((sqrt_le_iff).2 ⟨hS0, ?_⟩) hS0)
  rw [mul_assoc, sq]
  exact mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) hS0

/-- A small weighted local error gives a global witness whose slope cutoff is bounded by the Gaussian threshold plus two. -/
theorem ShuktaAnalyticData.global_witness_with_bounded_clip_error (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (hNormCapLeScaleSq : ν ≤ S ^ 2)
    (hNormPreservation : ∀ P ∈ ω.S, ∀ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), (IsLocallyUniform fun o α => E α o) →
      radialNorm (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.IsApproximateUniformResidueFamily P n (4 * matrixDefectLogSum S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (hDepthLeOutside : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hQuantitativeConclusion : ω.HasSmallExceptionalPrimeWeight (S⁻¹ ^ 9) fun P => dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.HasWeightedRationalDigitLift ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hOneDivScaleEqInv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.exists_global_witness_of_fiber_approx hreg ht hy hν hNormCapLeScaleSq hNormPreservation E hE hg (by linarith) hDepthLeOutside hQuantitativeConclusion
  refine hc.mono ?_ le_rfl le_rfl
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

/-- A rational filtration with controlled weighted reduction errors yields a valuation witness with the same degree bound and the stated error increment. -/
theorem ShuktaAnalyticData.valuation_witness_of_approx_reductions (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.IsApproximateUniformResidueFamily P n (4 * matrixDefectLogSum S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hDepthLeOutside : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hQuantitativeConclusion : ω.HasSmallExceptionalPrimeWeight (S⁻¹ ^ 9) fun P => dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.HasCubicRadiusDigitLift ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hcap : 1 ≤ S ^ 2 := by nlinarith
  exact (w.exists_global_witness_of_fiber_approx hreg ht hy hcap le_rfl
    (fun _ hp _ hu ↦ w.regular_shifted_fiber_norm_le ht hp hu) E hE hg he hDepthLeOutside hQuantitativeConclusion).mono
    (clip_radius_le hS hcap le_rfl he) le_rfl le_rfl

private theorem dist_box_right {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
    {x y : X} {r : ℝ} (h : dist x y ≤ r) (z : X) : dist (x ⊞₂ z) (y ⊞₂ z) ≤ r :=
  (dist_box_le_sum_dist ..).trans (by simpa using h)

private theorem modular_coupling_move {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ}
    {τ : ℝ} {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformResidueFamily P n τ E V)
    (hV : ∀ α, Loc (V α)) (g : DigitRenamingGroup) : w.IsApproximateUniformResidueFamily P n τ (fun α ↦ renameDigits g (E α)) (fun α ↦ renameDigits g (V α)) := by
  refine ⟨h.1.renameDigits g, fun i ↦ ?_⟩
  have hl := (h.1.1.comp fun x ↦ x i).commonRefinement ((hV i).comp (w.readIndexedCoordinate P n))
  exact (digit_event_prob_rename g (hl.comp fun p ↦ p.1 ≠ p.2)).trans_le (h.2 i)

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.move {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) (hω : w.HasFiniteSupportBound ω) {V : σ → DigitSampleSpace → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.HasCubicRadiusDigitLift ω S n a V B e) (g : DigitRenamingGroup) : w.HasCubicRadiusDigitLift ω S n a (fun α => renameDigits g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨w.W.actOnFiltration g y, f, hy.actOnFiltration g, hf, hs, fun P hP E hE ↦ ?_⟩
  have hSp := hω hP
  have hPointwiseCompatibility := modular_coupling_move hE (fun i ↦ (hV i).renameDigits g) g⁻¹
  simp only [← rename_digits_mul, inv_mul_cancel] at hPointwiseCompatibility
  have hm := w.toRationalShuktaData.move_multidigit_assembly P (ω.seven_le_supported_prime P hP)
    (hst.1 P hP).1 g hPointwiseCompatibility.1
  simp only [rename_digits_mul_inv_cancel] at hm
  change dist (w.reducedSubspaceHom P (g • y)) _ ≤ _
  rw [w.reduced_subspace_hom_renaming hSp, ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ hPointwiseCompatibility)

/-- A witness for lifted modular basis variables yields a valuation table entry for their moduli. -/
theorem ShuktaAnalyticData.valuation_table_entry_of_lifted_witness {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) (hω : w.HasFiniteSupportBound ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q α)} (hX : IsLocallyUniform fun o α => X α o) {B e : ℝ}
    (h : w.HasCubicRadiusDigitLift ω S n a (fun α => w.liftBasisVariable β (X α)) B e) : w.HasValuationTableEntry ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := IsLocallyUniform.conj hX hX'
  convert ShuktaAnalyticData.HasCubicRadiusDigitLift.move hst hω
    (fun i ↦ w.local_lift_modular_basis_variable β (hX.1.comp fun v ↦ v i)) h g using 1
  funext i o
  exact congrArg (liftModularBasisVector (w.binaryFormBasisPolynomial β)) (congrFun (congrFun hg.symm o) i)

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.of_reindexing {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) {V : σ → DigitSampleSpace → 𝓞 L} {B e : ℝ} (h : w.HasCubicRadiusDigitLift ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.HasCubicRadiusDigitLift ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE ↦ ?_⟩
  have h7 := ω.seven_le_supported_prime P hP
  convert hd P hP (E ∘ eq) ⟨IsLocallyUniform.of_reindexing hE.1 eq.injective,
    fun i ↦ by simpa using hE.2 (eq i)⟩ using 2
  simp only [w.toRationalShuktaData.multidigit_assembly_eq_core_image P h7]
  congr 1
  obtain ⟨_, hflat, hmem, -, -⟩ := (w.toRationalShuktaData.sys P h7).exists_flat_cone_orthogonal_digit_parts
    (E := fun i o ↦ E i o) hE.1
  unfold Cone.assembleDigitBox
  rw [← map_univ_equiv eq, hflat.finset_box_map_embedding eq.toEmbedding]
  · simp; rfl
  · exact fun i _ ↦ hmem _ _ (Cone.prime_power_assembly_mem_cone _ ((hst.1 P hP).1 _))

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.scaleFiltration {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (hInitialScaleLeFinal : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} {B e : ℝ} (h : w.HasCubicRadiusDigitLift ω S₁ n a V B e) :
    w.HasCubicRadiusDigitLift ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy.mono (by gcongr) le_rfl, hf, hs, fun P hp E hE ↦
    hd P hp E ⟨hE.1, fun i ↦ (hE.2 i).trans ?_⟩⟩
  unfold matrixDefectLogSum
  have : 0 < S := by linarith
  gcongr

open ShuktaAnalysis.PairedProfileSymmetry

private theorem bounded_pair {ω : PrimeWeightDistribution} {n : ℕ} {S : ℝ} (hS : 100 ≤ S)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hs : ∀ j μ, (a j μ : ℝ) ≤ S) (hle : ∀ j μ, c j μ ≤ a j μ) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ ↦ ![a, c]) := by
  refine ⟨fun _ _ ↦ ⟨fun i ↦ ?_, fun i j μ ↦ ?_⟩, by norm_num; linarith, hn⟩
  · fin_cases i
    · exact ha
    · exact hc
  · fin_cases i
    · exact hs j μ
    · exact (NNReal.coe_le_coe.2 (hle j μ)).trans (hs j μ)

/-- Regular paired shift data and local digit bounds imply the profile-swap estimate. -/
theorem regular_pair_data_implies_swap_transfer (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {V : Fin 2 → DigitSampleSpace → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.IsRegularDigitShiftPair ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.HasDigitLiftAveragingEstimate ω S G n V := by
  obtain ⟨hloc, -, ⟨g, hg0, hg1⟩, hSplitApproximation⟩ := hR
  have hsupport := hreg.2.1
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, hpow50, hlogG, hLambda⟩ := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hSG : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hpow50
  have hG := hS.trans hSG
  have hfield := hreg.field_constant_le_scale
  have hfieldG := hfield.trans hSG
  have hst := bounded_pair hS hn ha hc haS hca
  have hcard := hst.2.1
  choose! E hE hI using hSplitApproximation
  have hmoved := ShuktaAnalyticData.HasCubicRadiusDigitLift.move hst hsupport hloc h g
  obtain ⟨y, f, hy, hf_nonneg, hfe, hfy⟩ := h
  obtain ⟨y2, f2, hy2, hf2_nonneg, hf2sum, hfy2⟩ := hmoved
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul (1 / 2 : ℝ≥0)
  have hy2h := hy2.smul (1 / 2 : ℝ≥0)
  rw [hhalf] at hyh hy2h
  have hcube : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith
  have hcubeG := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans hpow50
  have hLambdaComparison : G ^ 10 ≤ ω.Λ :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hLambda
  obtain ⟨z, hz, -, hgood⟩ := exists_rational_box_approx w ω hsupport (S := G) (δ := G⁻¹) hG hfieldG (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) hLambdaComparison hyh hy2h
  have hb := bounded_profile_average ha hc
  have havg : w.IsRegularShiftedSystem ω S n (fun _ ↦ ![averageDigitProfile a c, averageDigitProfile a c]) V := by
    refine ⟨hloc, hcard, fun P hp ↦ ⟨fun i ↦ ?_, fun i j μ ↦ ?_, hn P hp, E P, hE P hp⟩⟩
    · fin_cases i <;> exact hb
    have hl := NNReal.coe_le_coe.2 (hca j μ)
    fin_cases i <;> simp [averageDigitProfile] <;> linarith [haS j μ]
  have hWeightNonneg := defect_nonneg S
  have htau : 3 * matrixDefectLogSum S ≤ 1 := by linarith [defect_small hS]
  have hinv : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hpow50)
  have hmean_nonneg P := div_nonneg (add_nonneg (hf_nonneg P) (hf2_nonneg P)) (by norm_num : (0 : ℝ) ≤ 2)
  have hweighted : ∑ P ∈ ω.S, ω.w P * ((f P + f2 P) / 2) ≤ e := by
    simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
    linarith
  have hradius : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  refine (w.valuation_witness_of_approx_reductions hreg havg hz hradius E
    (fun P hp ↦ ⟨(hE P hp).1, fun i ↦ ((hE P hp).2 i).trans (by linarith)⟩)
    hmean_nonneg (by linarith) hweighted ?_).mono ?_ (by gcongr; norm_num)
  swap
  · have hLogArgumentGeOne : 0 ≤ log G := log_nonneg (by linarith)
    have hA : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
    have h1 : 10 * w.fieldConstant ≤ S ^ 2 := by nlinarith
    have h2 : 10 * w.fieldConstant * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * log G ≤ S ^ 2 * S ^ 4 * S := by
      gcongr
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  refine HasSmallExceptionalPrimeWeight.mono ω hgood hinv ?_
  rintro P hP ⟨hbox, -⟩
  have h7 := ω.seven_le_supported_prime P hP
  have hres := hE P hP
  let E0 := E P 0
  let E1 := E P 1
  have hPair := fin_two_family_eq_pair (E P)
  have hjoint := hres.1
  rw [hPair] at hjoint
  let β : (ZMod ((P : ℕ) ^ n))ˣ := 1
  let shear := fun o ↦ (β : ZMod ((P : ℕ) ^ n)) * E1 o + 1 * E0 o
  have d1 := hfy P hP (E P) hres
  rw [hPair, ← pair_assembly_ordered_shear_eq w.toRationalShuktaData h7 ha hc hca hjoint β 1] at d1
  let G' := fun i ↦ renameDigits g (E P i)
  have hres_moved := modular_coupling_move hres hloc g
  have hdist_moved := hfy2 P hP G' hres_moved
  let F' := ![shear, fun o ↦ -E1 o]
  have hF : IsLocallyUniform fun o α ↦ F' α o := by
    convert locally_uniform_comp_equiv hjoint (add_scaled_second_neg_equiv β) using 1
    funext o α
    fin_cases α <;> rfl
  have hpr (i) : uniformEventProb (fun o ↦ G' i o ≠ F' i o) ≤ 3 * matrixDefectLogSum S := by
    refine le_trans (eventProb_le_add_of_covered (hres_moved.2 i)
      (event_prob_or_le_add (hres.2 0)
        (hres.2 1)) ?_) (by linarith)
    intro o h1 h2
    simp only [not_or, not_ne_iff] at h1 h2 ⊢
    unfold G'
    rw [h1]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hg0, hg1] <;>
      simp [F', shear, β, E0, E1, h2.1, h2.2, add_comm]
  obtain ⟨hab, hbnd⟩ := hst.1 P hP
  have hassembly := (w.toRationalShuktaData.dist_digit_box_le_of_mismatch_prob P hab hbnd
    hres_moved.1 hF (by positivity) htau hpr).trans
      (entropy_budget hS hcard (hn P hP) (by positivity) (by linarith))
  have hs := pair_assembly_ordered_shear_eq w.toRationalShuktaData h7 ha hc hca hF β 1
  have hback : (fun o ↦ (β : ZMod ((P : ℕ) ^ n)) * -E1 o + 1 * shear o) = E0 := by
    funext o
    simp [shear]
  rw [hback] at hs
  unfold F' at hassembly
  rw [← hs, pair_assembly_swap_coordinates w.toRationalShuktaData h7] at hassembly
  have d2 := (dist_triangle ..).trans (add_le_add hdist_moved hassembly)
  have hshear : IsLocallyUniform fun o α ↦ ![E0, shear] α o := by
    convert locally_uniform_comp_equiv hjoint (firstAddScaledSecondEquiv β) using 1
    funext o α
    fin_cases α <;> rfl
  have havg_eq := half_box_swapped_pair_eq_average w.toRationalShuktaData h7 ha hc hshear
  rw [hPair, ← pair_assembly_ordered_shear_eq w.toRationalShuktaData h7
    hb hb (fun _ _ ↦ le_rfl) hjoint β 1, ← havg_eq]
  refine (dist_triangle ..).trans ((add_le_add hbox (dist_box_le_sum_dist ..)).trans ?_)
  rw [w.reduced_subspace_hom_smul, w.reduced_subspace_hom_smul]
  erw [dist_scale_cone_points, dist_scale_cone_points]
  rw [hhalf]
  linarith [inv_gap hS (show 2 < 9 by decide), inv_gap hS (show 2 < 4 by decide), sq_nonneg S⁻¹]

/-- Sample a rational projection once. The distance bound applies to any input
whose projection agrees with that of the retained coordinates. -/
private theorem project_witness {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution}
    {S G B : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L}
    (ha : w.IsRegularShiftedSystem ω S n a V) (hB : B ≤ 4 * G) {y : w.W.M.F} (hy : w.IsRat y (S ^ 3) B) :
    ∃ (u : w.W.M.F) (Q : Nat.Primes → Prop), w.IsRat u (S ^ 3 + 1) (B + S ^ 30) ∧
      dist u (projFixedOverVariable (fun o i ↦ V i o) u) ≤ 1 / S ∧
      ω.HasSmallExceptionalPrimeWeight (S⁻¹ ^ 9) Q ∧
      ∀ P (hp : P ∈ ω.S), Q P → ∀ E, w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V →
        ∀ x : (w.core P).W'.M.F, projFixedOverVariable (fun o i ↦ V i o) x =
          projFixedOverVariable (fun o i ↦ V i o) (Cone.assembleDigitBox (w.sys P (ω.seven_le_supported_prime P hp)) n (a P) fun o i ↦ E i o) →
        dist (w.reducedSubspaceHom P u) (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤
          dist (w.reducedSubspaceHom P y) ((w.core P).levelSliceRel x) + S⁻¹ ^ 2 := by
  obtain ⟨hs, hg, hg2, hgi, hcub, h4, h20, hw⟩ := regular_scale_numeric_bounds hreg.1
  have hS := hreg.1.1
  have hs1 : 1 ≤ S := by linarith
  have hc := hreg.field_constant_le_scale
  have hN : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity), one_le_pow₀ (n := 20) hs1]
  have h9 := pow_le_one₀ (n := 9) (inv_nonneg.mpr hs.le) (inv_le_one_of_one_le₀ hs1)
  let Z := fun o i ↦ V i o
  have hZ : Loc Z := Loc.indexedSubspaceProduct ha.1
  obtain ⟨u, hu, hdu, hgood⟩ := w.exists_rational_projection_comparison ω hreg.2.1 hg2
    (hc.trans ((le_self_pow₀ hs1 (by norm_num)).trans hcub)) hgi (by linarith) hcub (hB.trans h4)
    hZ hy (Nat.ceil_pos.mpr (by positivity)) (hN.trans h20)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) hw
  rw [add_halves] at hgood
  refine ⟨u, _, hu.mono (by linarith) (add_le_add le_rfl ?_), ?_, hgood, ?_⟩
  · have hl : log (G ^ 2) ≤ 2 * S := by
      rw [log_pow]; push_cast; linarith [hreg.1.2.2.1]
    have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by linarith [one_le_pow₀ (n := 3) hs1]
    have hlog := log_nonneg (one_le_pow₀ (n := 2) hg)
    calc
      _ ≤ 400 * S * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
      _ = 3200 * S ^ 25 := by ring
      _ ≤ S ^ 5 * S ^ 25 := by gcongr; exact (by norm_num : (3200 : ℝ) ≤ 100 ^ 5).trans (by gcongr)
      _ = S ^ 30 := by ring
  · have hK := fixed_over_variable_is_closed_cone (X := w.W.M.F) Z
    exact (CompleteCAT0Space.dist_proj_le_dist_of_mem (hK.1.is_nonempty_closed_geodesic_convex hK.2)
      u (proj_closed_cone_properties hK.1 hK.2 y).1).trans
        (hdu.trans (uniform_sampling_error_le_inv_scale hS (Nat.le_ceil _)))
  · intro P hp hq E hE x hx
    obtain ⟨hst, hb, hl, -⟩ := ha.2.2 P hp
    have h7 := ω.seven_le_supported_prime P hp
    let z := Cone.assembleDigitBox (w.sys P h7) n (a P) fun o i ↦ E i o
    have hd := defect_nonneg S
    have ht : matrixDefectLogSum S ≤ 1 / 4 := by linarith [defect_small hS]
    have hproj : dist z (projFixedOverVariable Z z) ≤ S⁻¹ ^ 4 := by
      refine (multidigit_projection_dist_le_coupling (w.sys P h7) hst (ϱ := S.toNNReal)
        (fun i j μ ↦ (le_toNNReal_iff_coe_le hs.le).2 (hb i j μ)) hE.1 hZ
        (f := fun i v ↦ w.readIndexedCoordinate P n (v i)) hd ht hE.2).trans ?_
      rw [coe_toNNReal _ hs.le]
      exact entropy_budget hS ha.2.1 hl (by positivity) (by linarith)
    have h1 := hq x
    rw [hx] at h1
    rw [w.toRationalShuktaData.multidigit_assembly_as_core_level_slice h7]
    change dist _ ((w.core P).levelSliceRel z) ≤ _
    refine (dist_triangle _ ((w.core P).levelSliceRel (projFixedOverVariable Z z)) _).trans ?_
    rw [(w.core P).isometry_core_filtration_map.dist_eq, dist_comm _ z]
    refine (add_le_add h1 le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (projection_sampling_error_le_inv_sq hS (Nat.le_ceil _) hproj)

end

section
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.drop {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L}
    {V' : σ' → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.IsRegularShiftedSystem ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (E' : σ' → DigitSampleSpace → ZMod ((P : ℕ) ^ n)),
      w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (commonRefinement (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.HasCubicRadiusDigitLift ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.HasCubicRadiusDigitLift ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨y, f, hy, hf, hsum, hd⟩ := h
  obtain ⟨u, Q, hu, -, hgood, hcomp⟩ := project_witness hreg ha hB hy
  choose! E E' hjoin using hind
  have hS := hreg.1.1
  have hE (P) (hp : P ∈ ω.S) : w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) (E P) V :=
    ⟨(uniform_sum_family_split (hjoin P hp).1.1).1, fun i ↦ (hjoin P hp).1.2 (.inl i)⟩
  have h0 := defect_nonneg S
  refine w.valuation_witness_of_approx_reductions hreg ha hu ?_ E
    (fun P hp ↦ ⟨(hE P hp).1, fun i ↦ ((hE P hp).2 i).trans (by linarith)⟩) hf (by linarith) hsum ?_
  · have hs : 1 ≤ S := by linarith
    nlinarith [one_le_pow₀ (n := 3) hs, pow_le_pow_right₀ hs (by decide : 4 ≤ 7)]
  · refine HasSmallExceptionalPrimeWeight.mono ω hgood le_rfl fun P hp hq ↦ ?_
    obtain ⟨hj, hi⟩ := hjoin P hp
    have h7 := ω.seven_le_supported_prime P hp
    have hproj := project_sum_assembly_drop_indep (w.sys P h7) (ha.2.2 P hp).1
      (A' := a' P) (fun i ↦ (ht.2.2 P hp).1 (.inr i)) hj.1 hi
    have hdist := hd P hp _ hj
    beta_reduce at hdist
    rw [w.toRationalShuktaData.multidigit_assembly_as_core_level_slice h7] at hdist
    exact (hcomp P hp hq _ (hE P hp) _ hproj).trans (add_le_add hdist le_rfl)

/-- A valuation witness can be chosen nearly fixed by the reference partition projection with controlled degree and weighted reduction error. -/
theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.exists_nearly_projected_valuation_witness {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ha : w.IsRegularShiftedSystem ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.HasCubicRadiusDigitLift ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (projFixedOverVariable (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V →
        dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ f P := by
  classical
  obtain ⟨y, f, hy, hf, hsum, hd⟩ := h
  obtain ⟨u, Q, hu, hdu, hgood, hcomp⟩ := project_witness hreg ha hB hy
  have hS := hreg.1.1
  have hs : 0 < S := by linarith
  have hc : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P ↦ f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), hu, hdu, ?_, ?_, ?_⟩
  · intro P
    have := hf P
    beta_reduce
    split <;> positivity
  · refine (weighted_sum_add_exception_penalty_le ω hc hgood).trans ?_
    rw [show (S ^ 3 + 1 + S ^ 2) * S⁻¹ ^ 9 = S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 by field_simp, one_div]
    linarith [inv_gap hS (show 1 < 2 by decide), inv_gap hS (show 1 < 6 by decide),
      inv_gap hS (show 1 < 7 by decide), inv_gap hS (show 1 < 9 by decide), inv_pos.mpr hs]
  · intro P hp E hE
    beta_reduce
    split
    · rename_i hq
      rw [add_zero]
      have hdist := hd P hp E hE
      rw [w.toRationalShuktaData.multidigit_assembly_as_core_level_slice (ω.seven_le_supported_prime P hp)] at hdist
      exact (hcomp P hp hq E hE _ rfl).trans (add_le_add hdist le_rfl)
    · have hnorm := (w.reduced_subspace_hom_mean_norm (hreg.2.1 hp) u).2.trans_le
        (hu.range.radial_norm_le_support_radius w.W.mass).1
      exact (dist_triangle_right _ _ 0).trans
        ((add_le_add hnorm (w.regular_shifted_fiber_norm_le ha hp hE.1)).trans (le_add_of_nonneg_left (by have := hf P; positivity)))

/-- Uniform residue codes for any finite family, retaining independence of a side variable.
The decoding bound controls both the coordinates and their residues. -/
private theorem residue_codes {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    (β : L ≃ₐ[ℚ] L) (hS : 100 ≤ S) {P : Nat.Primes} (hP : P ∈ ω.S) (hp : P ∈ w.CoordinateSubspace)
    {q : σ → ℕ} [∀ i, NeZero (q i)] (hq : w.ShiftData ω S n q)
    {X : (i : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q i)} (hX : IsLocallyUniform fun o i ↦ X i o)
    {Δ : Type} {Z : DigitSampleSpace → Δ} (hZ : Loc Z) (hi : Indep (fun o i ↦ X i o) Z) :
    ∃ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S / 4) E (fun i ↦ w.liftBasisVariable β (X i)) ∧
      Indep (commonRefinement (fun o i ↦ X i o) (fun o i ↦ E i o)) Z ∧
      ∃ (Θ : σ → Type) (_ : ∀ i, Fintype (Θ i)) (Q : (i : σ) → DigitSampleSpace → Θ i)
        (dec : (i : σ) → ZMod ((P : ℕ) ^ n) × Θ i → modularBasisCoordinates w.D (q i)),
      IsLocallyUniform (fun o i ↦ (E i o, Q i o)) ∧ (∀ i, Function.Injective (dec i)) ∧
      ∀ i, uniformEventProb (fun o ↦ X i o ≠ dec i (E i o, Q i o)) ≤ matrixDefectLogSum S / 4 := by
  have hl (i) : 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q i := by
    rw [Nat.cast_pow]
    exact (hq i).2 P hP
  obtain ⟨Θ, _, _, _, E, Q, dec, hinj, hrec, hu, hind, herr⟩ :=
    exists_uniform_remainder_quotient_split w (β := β) hX hZ hi hp (n := n)
      fun i ↦ IsSplitCodimOne.nat_le_modulus_of_scale_gap hS (hl i)
  have he (i) := (herr i).trans
    (IsSplitCodimOne.modulus_ratio_le_defect_log_sum (by linarith) (Nat.cast_nonneg _) (hl i))
  refine ⟨E, ⟨uniform_dependent_pair_fst hu, fun i ↦ ?_⟩, ?_, Θ, inferInstance, Q, dec, hu, hinj, he⟩
  · refine (uniform_event_prob_mono ?_).trans (he i)
    intro o ho heq
    exact ho (by simp only [ShuktaAnalyticData.liftBasisVariable, heq, hrec])
  · exact hind.mono (fun _ _ h ↦ congrArg (fun p ↦ (p.1, p.2.1)) h) (determined_by_refl _)

theorem ShuktaAnalyticData.HasValuationTableEntry.drop {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.ShiftData ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.HasValuationTableEntry ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.HasValuationTableEntry ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  have ha : HasBoundedPrimeDigitProfiles ω S n a := by
    refine ⟨fun P hp ↦ ⟨fun i ↦ (hs.1 P hp).1 (.inl i), fun i ↦ (hs.1 P hp).2 (.inl i)⟩,
      le_trans ?_ hs.2.1, hs.2.2⟩
    simp [Fintype.card_sum]
  have hl : w.ShiftData ω S n q := fun i ↦ hq (.inl i)
  have hr : w.ShiftData ω S n q' := fun i ↦ hq (.inr i)
  obtain ⟨Y, hY, hYX⟩ := exists_uniform_indep_of_local ((i : σ') → modularBasisCoordinates w.D (q' i)) hX.1
  let join := (Equiv.sumPiEquivProdPi fun i ↦ modularBasisCoordinates w.D (Sum.elim q q' i)).symm
  let U := fun i o ↦ join (fun j ↦ X j o, Y o) i
  have hU : IsLocallyUniform fun o i ↦ U i o :=
    locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hX, hY, hYX.symm⟩) join
  let V := fun i ↦ w.liftBasisVariable β (X i)
  let V' := fun i ↦ w.liftBasisVariable β (fun o ↦ Y o i)
  have hv : (fun i ↦ w.liftBasisVariable β (U i)) = Sum.elim V V' := by funext i; cases i <;> rfl
  have ht := split_mismatch_prob_le_ratio w (β := β) (by linarith) hreg.2.1 hs hq (X := U) hU
  rw [hv] at ht
  refine ShuktaAnalyticData.HasCubicRadiusDigitLift.drop hreg ht
    (split_mismatch_prob_le_ratio w (by linarith) hreg.2.1 ha hl hX) ?_ hB he ?_
  · intro P hP
    have hp := hreg.2.1 hP
    -- Decode the right block last so its residues stay independent of both
    -- the left input and its decoded residues.
    obtain ⟨E, hE, hi, -⟩ := residue_codes β hS hP hp hl hX hY.1 hYX.symm
    obtain ⟨E', hE', hi', -⟩ := residue_codes β hS hP hp hr (X := fun i o ↦ Y o i)
      hY (hX.1.commonRefinement hE.1.1) hi.symm
    have hI := hi'.mono (determined_by_pair_right _ _) (determined_by_refl _)
    have hd := div_le_self (defect_nonneg S) (by norm_num : (1 : ℝ) ≤ 4)
    refine ⟨E, E', ⟨uniform_sum_family_of_indep hE.1 hE'.1
      (hI.mono (determined_by_refl _) (determined_by_pair_right _ _)).symm, ?_⟩, ?_⟩
    · rintro (i | i)
      · exact (hE.2 i).trans hd
      · exact (hE'.2 i).trans hd
    · refine hI.mono (determined_by_refl _) fun o o' e ↦ ?_
      simp only [Prod.mk.injEq] at e
      refine Prod.ext (funext fun i ↦ ?_) e.2
      exact congrArg (liftModularBasisVector (w.binaryFormBasisPolynomial β)) (congrFun e.1 i)
  · rw [← hv]
    exact h U hU

end


namespace PairedProfileSymmetry
theorem modular_coupling_mono_tolerance {σ : Type} [Fintype σ] [DecidableEq σ] {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ}
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformResidueFamily P n τ E V) (hτ : τ ≤ τ') :
    w.IsApproximateUniformResidueFamily P n τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩
end PairedProfileSymmetry

open ShuktaAnalysis.PairedProfileSymmetry

/-- Regular paired shift data and local digit bounds imply the single-coordinate transfer estimate. -/
theorem regular_pair_data_implies_drop_transfer (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {V : Fin 2 → DigitSampleSpace → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.IsRegularDigitShiftPair ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.HasDigitLiftProjectionEstimate ω S G n V β q := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, -, hSplitApproximation⟩ := hR
  intro a c B e ha hc haS hca hB he h
  have hS := hreg.1.1
  have hst := bounded_pair hS hn ha hc haS hca
  have hRealPartFormula := ShuktaAnalyticData.HasCubicRadiusDigitLift.of_reindexing hst h finTwoUnitSumEquiv
  have pair {α : Type} (f : Fin 2 → α) : f ∘ finTwoUnitSumEquiv.symm =
      Sum.elim (fun _ : Unit ↦ f 0) fun _ : Unit ↦ f 1 := by
    funext i
    cases i <;> rfl
  simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hRealPartFormula
  choose! E hu hi using hSplitApproximation
  let left (P) := fun _ : Unit ↦ E P 0
  let right (P) := fun _ : Unit ↦ E P 1
  have hpair (P) (hp : P ∈ ω.S) : w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S)
      (Sum.elim (left P) (right P)) (Sum.elim (fun _ : Unit ↦ V 0) fun _ : Unit ↦ V 1) := by
    unfold left right
    rw [← pair, ← pair]
    exact ⟨IsLocallyUniform.of_reindexing (hu P hp).1 finTwoUnitSumEquiv.symm.injective,
      fun i ↦ (hu P hp).2 _⟩
  have hRestricted : w.IsRegularShiftedSystem ω S n (fun _ ↦ Sum.elim (fun _ : Unit ↦ a) fun _ : Unit ↦ c)
      (Sum.elim (fun _ : Unit ↦ V 0) fun _ : Unit ↦ V 1) := by
    refine ⟨?_, by norm_num; linarith, fun P hp ↦ ?_⟩
    · rintro (_ | _)
      · exact hloc 0
      · exact hloc 1
    refine ⟨?_, ?_, hn P hp, _, hpair P hp⟩
    · rintro (_ | _)
      · exact ha
      · exact hc
    · rintro (_ | _) j μ
      · exact haS j μ
      · exact (NNReal.coe_le_coe.2 (hca j μ)).trans (haS j μ)
  have hs : HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) ↦ a) :=
    ⟨fun _ _ ↦ ⟨fun _ ↦ ha, fun _ ↦ haS⟩, by norm_num; linarith, hn⟩
  have hsub : w.IsRegularShiftedSystem ω S n (fun _ _ ↦ a) fun _ : Unit ↦ V 0 := by
    refine ⟨fun _ ↦ hloc 0, hs.2.1, fun P hp ↦ ?_⟩
    have hj := hpair P hp
    exact ⟨fun _ ↦ ha, fun _ ↦ haS, hn P hp, left P, (uniform_sum_family_split hj.1).1, fun i ↦ hj.2 (.inl i)⟩
  have hdrop := ShuktaAnalyticData.HasCubicRadiusDigitLift.drop hreg hRestricted hsub
    (fun P hp ↦ ⟨_, _, hpair P hp, (hi P hp).mono
      (fun _ _ e ↦ funext fun _ ↦ e) (fun _ _ e ↦ Prod.ext (funext fun _ ↦ congrArg Prod.fst e)
        (funext fun _ ↦ congrArg Prod.snd e))⟩)
    (by linarith [hreg.1.2.1, pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50]) (by linarith) hRealPartFormula
  rw [hV0] at hdrop
  exact ShuktaAnalyticData.valuation_table_entry_of_lifted_witness hs hreg.2.1 (X := fun _ ↦ U)
    (locally_uniform_comp_equiv hU (Equiv.funUnique Unit _).symm) hdrop

set_option maxHeartbeats 800000 in
open Classical in
/-- A rational filtration of controlled range and degree approximates the projective node construction outside a set of small prime weight. -/
private theorem exists_rat_approx_of_projective_nodes (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.HasFiniteSupportBound ω)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) {k : ℕ} (hk : 1 ≤ k)
    (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {Hn : ℕ} (hHn : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) (log_node_abs_le_sq : Real.log Hn ≤ S)
    (hoff : ∀ v, integralNodeMatrices v 0 1 ≠ 0) {u : w.W.M.F} {finiteFamilyBound initialDegree : ℝ} (hu : w.IsRat u finiteFamilyBound initialDegree) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (hrho : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (hsandwich : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.fieldConstant * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.fieldConstant * (k * t) * (finiteFamilyBound + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin k → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
        (∀ v, mappedFirstRowForm (w.ι P hP) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) → ∀ s : OnePoint (primeFieldAlgClosure P),
        (PolynomialFiltrations.toRealCoordinates s).1 = 0 → ∀ z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F,
          dist (w.reducedSubspaceHom P x) (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.reducedSubspaceHom P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).slopeMoment| := by
  have hIndexPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmassW : totalValuation (w.W.M.Sub Unit) = 1 := w.W.mass
  have hR0 : 0 ≤ R := RoundedConvolutionBounds.bounded_slope_radius_nonneg_of_mass_one hmassW (hy ⟨0, hk⟩).range
  have hbase0 : 0 ≤ finiteFamilyBound := RoundedConvolutionBounds.bounded_slope_radius_nonneg_of_mass_one hmassW hu.range
  have hS0 : 0 < S := by linarith
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hfield0 : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hd := w.card_basis_index_le_field_constant.trans hc
  let R' := ⌈R⌉₊ + 2
  have hRangeAddTwoLeGrid : R + 2 * 1 ≤ (R' : ℝ) := by
    simp [R', Nat.le_ceil]
  have hGridRangeLeAddThree : (R' : ℝ) ≤ R + 3 := by
    unfold R'
    push_cast
    linarith [Nat.ceil_lt_add_one hR0]
  choose z hfin hgrid hdegree happrox hmean_grid hshift using
    fun v ↦ exists_rational_slope_grid_approx w (hy v) one_pos hRangeAddTwoLeGrid
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let nd := fun v ↦ IntegralMatrixNodes.firstRowKernelPoint (algebraMap (𝓞 L) L) (integralNodeMatrices v)
  have hnd (v) := IntegralMatrixNodes.first_row_form_at_kernel_point_eq_zero (algebraMap (𝓞 L) L) (integralNodeMatrices v)
  have hinj := IntegralMatrixNodes.injective_first_row_kernel_point hap
  let Z := z ∘ Function.invFun nd
  have hz (v) : Z (nd v) = z v := congrArg z (Function.leftInverse_invFun hinj v)
  simp only [mul_one, ← hz] at hfin hgrid hdegree hmean_grid hshift happrox
  have hzint (v) := RoundedConvolutionBounds.integral_slope_bound_of_unit_grid (hgrid v)
  let pt : OnePoint L := ((0 : L) : OnePoint L)
  have hpt : PolynomialFiltrations.toRealCoordinates pt = (0, 1) := rfl
  have hoff_zero (v) : integralNodeMatrices v 0 0 * 0 + integralNodeMatrices v 0 1 * 1 ≠ 0 := by simpa using hoff v
  have hH1 : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
  have hhouse (i : ℤ) (hi : (↑|i| : ℝ) ≤ Hn) := (NumberField.house_intCast (K := L) i).le.trans hi
  have h0 := hhouse 0 (by simp)
  have h1 := hhouse 1 (by simpa using hH1)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  have hcop : IsCoprime (0 : 𝓞 L) 1 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨hfg, hrange, hmean, excess, hnonneg, hsum, hdist⟩ :=
    rounded_conv_local_defect_bounds w (p := (0, 1)) integralNodeMatrices hMatrixDetNeZero hap
      hHn hH hcop h0 h1 hoff_zero nd hnd Z (R := R') hfin hzint pt (by simp [hpt])
  let F := specializedLineFiltration nd Z R' pt
  let E : w.IntegralNumberFieldNodeFamily k :=
    { integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ Z (nd v)) R' hzint with
      integralNodeMatrices := integralNodeMatrices
      cast := fun _ ↦ rfl
      one := hMatrixDetNeZero
      fin := hfin
      H := Hn
      one_le := hHn
      bound := hH }
  have hoff0 : E.IsOffDivisor (0, 1) := by
    simpa using integral_frame_eval_point_admissible w (p := (0, 1)) hMatrixDetNeZero hap hcop
      hoff_zero (fun v ↦ Z (nd v)) R' hzint
  have hFE : F = E.evaluationFiber (0, 1) :=
    rounded_conv_eq_integral_frame_eval w hMatrixDetNeZero hap (p := (0, 1)) hcop
      hoff_zero (nd := nd) hnd (N := univ.image nd) (fun u ↦ by simp) Z
      (R := R') hzint (s := pt) (by simp [hpt])
  have ht0 : 0 < t := by linarith
  let t' : ℝ≥0 := ⟨t, ht0.le⟩
  have hNNScaleNeZero : t' ≠ 0 := (show 0 < t' from ht0).ne'
  let roundedRadius := ⌈t * ρ₀⌉₊ + 2
  have hceil_lo : t * ρ₀ + 2 ≤ (roundedRadius : ℝ) := by simp [roundedRadius, Nat.le_ceil]
  have hceil_hi : (roundedRadius : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    unfold roundedRadius
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀), one_le_mul_of_one_le_of_one_le ht hrho]
  have hstep : ∀ a, (t' • u).step a = u.step (a / t) := ValuedFiltration.smul_filtration_step hNNScaleNeZero u
  -- Scale the base filtration once for the two sides of the sandwich.
  have hbase := hu.smul t'
  have hdeg := frame_eval_zero_degree_le_of_sandwich w hk E hoff0 (R := t * finiteFamilyBound)
    (ρ := roundedRadius) (by unfold roundedRadius; omega) hbase.fin hbase.range
    (fun v a ↦ by
      rw [ValuedFiltration.step_translate_levels, hstep]
      refine (u.anti ?_).trans ((hsandwich v (a + 2)).1.trans (hshift v a).1)
      field_simp
      linarith)
    (fun v a ↦ by
      rw [ValuedFiltration.step_translate_levels, hstep]
      refine (hshift v a).2.trans ((hsandwich v (a - 2)).2.trans (u.anti ?_))
      field_simp
      linarith)
  rw [← hFE] at hdeg
  have hb := sum_le_sum (s := univ) fun v _ ↦ hdegree v
  have hcost := IntegralFrameHeightBounds.scaled_frame_degree_budget_le (k := (k : ℝ)) hfield0
    (by exact_mod_cast hk) ht hrho hbase0 hH1 hceil_lo hceil_hi
  have hm : |F.slopeMoment| ≤ 2 * k := by
    rw [hmean]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun v _ ↦ hmean_grid v).trans ?_)
    simp [mul_comm]
  have hscale := mul_le_mul_of_nonneg_left hGridRangeLeAddThree hIndexPos.le
  refine ⟨F.centerBySlopeMoment, (Ext.IsRat.centerBySlopeMoment hfg hrange).mono (by linarith) ?_, ?_⟩
  · rw [add_assoc]
    rw [add_assoc] at hdeg
    exact hdeg.trans (add_le_add hb hcost)
  -- Exclude primes where a minor or an off-diagonal entry vanishes,
  -- then account for the local rounding defect.
  let pairs := (univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 ≠ p.2
  let cr (nodePair : Fin k × Fin k) := integralNodeMatrices nodePair.1 0 0 * integralNodeMatrices nodePair.2 0 1 - integralNodeMatrices nodePair.1 0 1 * integralNodeMatrices nodePair.2 0 0
  have hminor : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := exceptional_weight_finset_forall ω pairs (fun _ ↦ (Fintype.card w.D : ℝ) * log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun nodePair P ↦ ∀ hP : P ∈ w.CoordinateSubspace, w.ι P hP (cr nodePair) ≠ 0)
    fun nodePair hvw ↦ w.exceptional_weight_residue_vanishing hω (hap (mem_filter.1 hvw).2)
      (IntegralFrameHeightBounds.house_first_row_minor_le (hH nodePair.1) (hH nodePair.2)) hminor
  have hoff_good := exceptional_weight_finset_forall ω univ (fun _ ↦ (Fintype.card w.D : ℝ) * log Hn / ω.Λ)
    (fun v P ↦ ∀ hP : P ∈ w.CoordinateSubspace, w.ι P hP (integralNodeMatrices v 0 1) ≠ 0) fun v _ ↦ w.exceptional_weight_residue_vanishing hω (hoff v) (hH v 0 1) hH1
  have hGridRadiusPos : (0 : ℝ) < R' := by linarith
  let K := δ ^ 2 / (4 * k * R')
  have hK : 0 < K := by unfold K; positivity
  have hdefect_good := w.exceptional_weight_of_local_weight_sum hω excess hnonneg hsum hK
  have hm := HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hm1 hoff_good) hdefect_good
  refine HasSmallExceptionalPrimeWeight.mono ω hm ?_ ?_
  · have hkS : (k : ℝ) ≤ S := by nlinarith [mul_nonneg hIndexPos.le hR0]
    have hkR := hscale.trans hρ
    have hs1 : 1 ≤ S := by linarith
    have h3 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hs1 (by decide)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hs1 (by decide)
    refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) (show δ / 3 + δ / 3 + δ / 3 ≤ δ by linarith)
    · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply RoundedConvolutionBounds.defect_div_prime_weight_le_third hS hδ hΛ
      have hcard : (pairs.card : ℝ) ≤ S ^ 2 := by
        have h1 : pairs.card ≤ k ^ 2 := (card_filter_le _ _).trans (by simp [sq])
        exact (Nat.cast_le.mpr h1).trans (by push_cast; gcongr)
      have hlog := log_nonneg hminor
      have hl : log (2 * (Hn : ℝ) ^ 2) ≤ 1 + 2 * S := by
        rw [log_mul (by norm_num) (by positivity), log_pow]
        push_cast
        linarith [log_two_lt_d9]
      calc
        _ ≤ S ^ 2 * (S * (1 + 2 * S)) := by gcongr
        _ ≤ _ := by linarith [pow_pos hS0 7]
    · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, card_univ, Fintype.card_fin]
      apply RoundedConvolutionBounds.defect_div_prime_weight_le_third hS hδ hΛ
      have := log_nonneg hH1
      calc
        _ ≤ S * (S * S) := by gcongr
        _ ≤ _ := by linarith [pow_pos hS0 7]
    have hp := mul_pos hIndexPos hGridRadiusPos
    have hl : log (2 * Hn * k * (R' : ℝ)) ≤ 2 * S + 1 := by
      rw [mul_assoc, log_mul (by positivity) hp.ne', log_mul (by norm_num) (by positivity)]
      linarith [log_two_lt_d9, log_le_sub_one_of_pos hp]
    unfold K
    rw [mul_assoc (4 : ℝ), mul_assoc (2 : ℝ)]
    apply IntegralFrameHeightBounds.weighted_defect_ratio_le_third hS hδ hΛ hp hkR (Nat.cast_nonneg _) hd
    have hD := hb.trans hB
    have hlog : 0 ≤ log (2 * Hn * k * (R' : ℝ)) := by
      apply log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h1) (by linarith)
    calc
      _ ≤ S + S * S ^ 2 * (2 * S + 1) := by gcongr
      _ ≤ _ := by linarith [le_self_pow₀ hs1 (by decide : (4 : ℕ) ≠ 0)]
  · rintro P - ⟨⟨hP1, hP2⟩, hdefect⟩ hP targetNodes hinj hCoordinateFormula s hs1 target
    let Z' := fun x ↦ w.reducedSubspaceHom P (Z (nd (Function.invFun targetNodes x)))
    have hz' (v) : Z' (targetNodes v) = w.reducedSubspaceHom P (Z (nd v)) := by
      simp only [Z', Function.leftInverse_invFun hinj v]
    have hlocal := hdist (w.selectedPair P hP)
      (fun v v' h ↦ hP1 (v, v') (mem_filter.2 ⟨mem_univ _, h⟩) hP)
      (fun v ↦ by simpa using! hP2 v (mem_univ _) hP) targetNodes hCoordinateFormula Z'
      (fun v ↦ by rw [hz', w.reduced_subspace_hom_eq_reduce hP]) s
      (by simpa using! hs1)
    have hint : projectiveConv (P : ℕ) (univ.image targetNodes) Z' s = specializedLineFiltration targetNodes Z' R' s := by
      refine projective_conv_eq_rounded (P : ℕ) _ Z' s fun x hx ↦ ?_
      obtain ⟨v, -, rfl⟩ := mem_image.1 hx
      rw [hz']
      exact w.reduced_subspace_hom_preserves_level hP (hzint v)
    have hred : dist (w.reducedSubspaceHom P F) (projectiveConv (P : ℕ) (univ.image targetNodes) Z' s) ≤ δ := by
      rw [w.reduced_subspace_hom_eq_reduce hP, hint]
      have h := hdefect hP
      unfold K at h
      rw [lt_div_iff₀ (by positivity), mul_comm] at h
      exact le_of_sq_le_sq (hlocal.trans h.le) hδpos.le
    let G := projectiveConv (P : ℕ) (univ.image targetNodes) target s
    have hmass : totalValuation ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.reduced_subspace_hom_centered P]
    refine (dist_triangle _ G.centerBySlopeMoment G).trans
      ((add_le_add (ValuedFiltration.centered_dist_le_dist hmass _ _) (Lift.dist_centered_eq_abs_mean hmass G).le).trans ?_)
    unfold G
    rw [degree_projective_conv, sum_image hinj.injOn]
    apply add_le_add_left
    refine (dist_triangle ..).trans ((add_le_add hred (dist_projective_conv_le (P : ℕ) _ Z' target s)).trans ?_)
    rw [sum_image hinj.injOn, add_comm δ]
    apply add_le_add_left
    have e : 2 * (k : ℝ) = ∑ _ : Fin k, (2 : ℝ) := by simp [mul_comm]
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    rw [hz', add_comm]
    exact (dist_triangle ..).trans (add_le_add ((w.dist_reduced_subspace_hom_le P _ _).trans
      (happrox v)) le_rfl)

open AdjacentProfileAveraging

private theorem regular_shifted_system_theta_step (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S : ℝ}
    {n : ℕ} {V : Fin 2 → DigitSampleSpace → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : IsBoundedDecreasingDigitProfile i₀ om) (hProfileLeScaleSubOne : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : w.IsRegularShiftedSystem ω S n (fun _ ↦ ![om, om]) V) :
    w.IsRegularShiftedSystem ω S n (fun _ ↦ ![backwardAverageProfile γ e om, forwardAverageProfile e om]) V := by
  let u := fun μ j ↦ (om j μ : ℝ)
  have hm (j) : Measurable (fun μ ↦ u μ j) := (hom.1 j).coe_nnreal_real
  have ha (μ) : Antitone (u μ) :=
    antitone_nat_of_succ_le fun j ↦ NNReal.coe_le_coe.2 (hom.2.2.1 j μ)
  have hz (μ j) (hj : i₀ ≤ j) : u μ j = 0 := by simp [u, hom.2.2.2 j hj]
  have hs := (om 0 0).2.trans (hProfileLeScaleSubOne 0 0)
  have hb (μ j) : u μ j ≤ S - 1 := hProfileLeScaleSubOne j μ
  let l := fun μ ↦ AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (u μ)
  let r := fun μ ↦ AdjacentProfileAveraging.forwardAverageProfile e (u μ)
  have hl (i μ) : l μ i ≤ S := by
    simpa using backward_average_le_weight_bound_add_one (hb μ) (hγ μ) he₀ hs i
  have hr (i μ) : r μ i ≤ S := by
    simpa using forward_average_le_weight_bound_add_one (hb μ) he₀ hs i
  refine ⟨ht.1, ht.2.1, fun P hp ↦ ⟨fun i ↦ ?_, fun i j μ ↦ ?_, (ht.2.2 P hp).2.2⟩⟩
  · fin_cases i
    · refine bounded_profile_of_real_slices (g := l) ?_ hl
        (fun μ i ↦ upper_theta_profile_antitone_step (ha μ) i)
        (fun μ i hi ↦ upper_theta_profile_vanishes_past he₀ (hz μ) (hi₀.trans hi))
      intro i
      unfold l AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
      split_ifs <;> fun_prop
    · refine bounded_profile_of_real_slices (g := r) ?_ hr
        (fun μ i ↦ lower_theta_profile_antitone_step (ha μ) i)
        (fun μ i hi ↦ lower_theta_profile_vanishes_past he₀ (hz μ) (by omega))
      intro i
      unfold r AdjacentProfileAveraging.forwardAverageProfile
      fun_prop
  · fin_cases i
    · change ((l μ j).toNNReal : ℝ) ≤ S
      rw [coe_toNNReal' ]
      exact max_le (hl j μ) (by linarith)
    · change ((r μ j).toNNReal : ℝ) ≤ S
      rw [coe_toNNReal' ]
      exact max_le (hr j μ) (by linarith)

private theorem theta_step_overhead_le_pow_thirty {S G σ lam ρ₀ c : ℝ} (hS : 100 ≤ S) (hWitnessProperty : c ≤ S) (hG : 1 ≤ G)
    (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (hConstructionWitness : 1 ≤ lam) (hLambdaLeG : lam ≤ G) (hRadiusLowerForCost : 4 ≤ ρ₀)
    (hρ : ρ₀ ≤ 200 * S ^ 2) :
    2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have hLogGNonneg : 0 ≤ log G := log_nonneg hG
  have hZeroTermFiniteOrScalePos : 0 ≤ log (48 * lam * ρ₀) := log_nonneg (by nlinarith)
  have hL : log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [log_mul (by positivity) (by linarith), log_mul (by norm_num) (by linarith)]
    have a1 : log 48 ≤ 48 - 1 := log_le_sub_one_of_pos (by norm_num)
    have a2 : log lam ≤ log G := log_le_log (by linarith) hLambdaLeG
    have a3 : log ρ₀ ≤ ρ₀ - 1 := log_le_sub_one_of_pos (by linarith)
    linarith
  have hs : 1 ≤ S := by linarith
  have h3 : 100 * S ^ 2 ≤ S ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hS (sq_nonneg S)]
  have h2 : 100 * S ≤ S ^ 2 := by nlinarith
  have ha : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by linarith
  have hb : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by linarith
  have hl : log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by linarith
  have hg : log G ≤ S ^ 2 := by linarith
  have ht : σ + 1 ≤ 2 * S ^ 5 := by linarith [le_self_pow₀ hs (by decide : 5 ≠ 0)]
  calc
    _ ≤ 2 * S * (2 * S ^ 5) + 40 * S * (4 * S ^ 3) * S ^ 2 + S * (17 * S ^ 3) * (202 * S ^ 2) := by gcongr
    _ = 3598 * S ^ 6 := by ring
    _ ≤ S ^ 24 * S ^ 6 := by
      gcongr
      exact (by norm_num : (3598 : ℝ) ≤ 100 ^ 24).trans (by gcongr)
    _ = S ^ 30 := by ring

open Classical in
/-- Bounds on the proportion of bad choices and the average good loss yield a choice with controlled weighted loss. -/
private lemma exists_weighted_loss_le_of_average {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : PrimeWeightDistribution) (good : Θ → Nat.Primes → Prop)
    (loss : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ ↦ ¬ good θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if good θ P then loss θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if good θ P then loss θ P else K) ≤ (1 + K) * o := by
  have ht : (0 : ℝ) < Fintype.card Θ := by positivity
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if good θ P then loss θ P else K) ≤ ∑ _ : Θ, (1 + K) * o := by
    rw [sum_const, card_univ, nsmul_eq_mul, sum_comm]
    refine le_trans (b := ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o))) ?_
      (by rw [← sum_mul, ω.prime_weights_sum_one, one_mul])
    refine sum_le_sum fun P hp ↦ ?_
    rw [← mul_sum, sum_ite, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (ω.nonneg P)
    have he := (div_le_iff₀ ht).mp (h2 P hp)
    rw [← sum_filter] at he
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp (h1 P hp)) hK]
  obtain ⟨θ, -, hloss⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨θ, hloss⟩

set_option maxHeartbeats 800000 in
/-- A two-coordinate approximation yields one for the updated profiles with explicit degree growth and an additional error of two divided by the scale. -/
theorem ShuktaAnalyticData.approximation_of_theta_step (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {V : Fin 2 → DigitSampleSpace → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (hPrimaryStepRepresentation : w.PositiveSpreadFiltration ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (hInitialStepLeLambda : t₀ ≤ lam)
    (hConstructionWitness : lam ≤ G)
    (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (hScaledSizeComparison : Real.log Hn ≤ S) (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : IsBoundedDecreasingDigitProfile i₀ om) (hProfileLeScaleSubOne : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (profile_gap_bounds : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : w.IsRegularShiftedSystem ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (hBasisEmbeddingOrPos : e' ≤ 3 / 2)
    (h : w.HasCubicRadiusDigitLift ω S n (fun _ => ![om, om]) V B e') :
    w.HasCubicRadiusDigitLift ω S n (fun _ => ![ShuktaAnalysis.backwardAverageProfile γ e om, ShuktaAnalysis.forwardAverageProfile e om]) V
      (B + S ^ 30 + 4 * w.fieldConstant * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn))
      (e' + 2 / S) := by
  classical
  obtain ⟨hHundredLeS, hpow50, hlogG, hpow1000⟩ := hreg.1
  have hsupport := hreg.2.1
  have hfield := hreg.field_constant_le_scale
  have hc0 := (Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hSG := (le_self_pow₀ hS1 (by decide : 50 ≠ 0)).trans hpow50
  have hG1 := hS1.trans hSG
  obtain ⟨y, f, hy, hf_nonneg, hfsum, hf⟩ := h
  set radius : ℝ := 40 * σ * (1 + log (σ * G ^ 2)) + 4 with hradius_def
  have hLogSigmaGSqNonneg : 0 ≤ log (σ * G ^ 2) := log_nonneg (by nlinarith)
  have hradius4 : 4 ≤ radius := by nlinarith
  have hradius : radius ≤ 200 * S ^ 2 :=
    ThetaStepEstimates.log_shift_radius_le_two_hundred_sq hHundredLeS hG1 hlogG hσ hSigmaFixesCompl
  have ht' := regular_shifted_system_theta_step w hDigitWeightMeasurable hγ he₀ hi₀ hom hProfileLeScaleSubOne ht
  obtain ⟨Θ, _, _, D, hD⟩ := hPrimaryStepRepresentation om hom (fun i μ ↦ by linarith [hProfileLeScaleSubOne i μ]) profile_gap_bounds hlip
  choose! E hE using fun P (hp : P ∈ ω.S) ↦ (hD P hp).2
  let K := S ^ 3 + radius + 5 + S ^ 2
  have hK0 : 0 ≤ K := by unfold K; positivity
  let loss θ P := dist ((D θ).projectiveNodeAverage P (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] (E P)))
    (w.toRationalShuktaData.assembleDigitBox P n ![backwardAverageProfile γ e om, forwardAverageProfile e om] (E P))
  obtain ⟨θ, hloss⟩ := exists_weighted_loss_le_of_average ω (fun θ P ↦ (D θ).IsDiscriminantCoprimePrime P)
    loss hK0 (fun P hp ↦ (hD P hp).1) (fun P hp ↦ (hE P hp).2)
  let nodes := D θ
  have ht1 := (one_le_pow₀ hS1).trans ht₀
  have ht0 : 0 < t₀ := by linarith
  have hlam : 0 < lam := by linarith
  have hkt := nodes.node_count_mul_step_eq_scale
  have hk0 : 0 < (nodes.k : ℝ) :=
    pos_of_mul_pos_left (hkt.trans_gt hlam) ht0.le
  have hk1 : 1 ≤ nodes.k := by exact_mod_cast hk0
  have hkG :=
    (le_mul_of_one_le_right hk0.le ht1).trans (hkt.trans_le hConstructionWitness)
  have hH1 : 1 ≤ Hn := by
    let v : Fin nodes.k := ⟨0, hk1⟩
    have h := (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe _)
      (fun h ↦ nodes.read v (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))).trans (nodes.pi_house_le_bound v 0 1)
    exact_mod_cast h
  obtain ⟨y', hy', hgood_steps⟩ := w.exists_rational_double_partition_steps hreg hkG hσ hSigmaFixesCompl
    nodes.discretized_realization_degree_bound nodes.secondNodeCorrection nodes.plus
    nodes.radial_norm_le_support_radius hy le_rfl hB
  set B' : ℝ := B + 2 * w.fieldConstant * (σ + 1) + 40 * w.fieldConstant * (S ^ 3 + radius + 1) * log G with hBdef
  have htcoe := coe_toNNReal _ ht0.le
  have htne := (toNNReal_pos.mpr ht0).ne'
  let ℓ := fun v ↦ t₀.toNNReal • y' v
  have hscaled (v) := (hy' v).1.smul t₀.toNNReal
  have hStepsBetweenShifts (v a) := (hy' v).2.smul_filtration_step htne a
  simp only [htcoe] at hscaled hStepsBetweenShifts
  obtain ⟨hG3, hdelta, -, hheight, hrange, -⟩ := ThetaStepEstimates.shift_parameters_le_cube
    hHundredLeS hpow50 hlogG hσ hSigmaFixesCompl hScaledSizeComparison hk0.le hkG
    ht1 hkt hConstructionWitness hradius4 hradius hB₀ hB
  have hover := theta_step_overhead_le_pow_thirty hHundredLeS hfield hG1
    hlogG hσ hSigmaFixesCompl (ht1.trans hInitialStepLeLambda)
    hConstructionWitness hradius4 hradius
  have hdegree : lam * B' ≤ G ^ 3 := by
    have h50 : S ^ 30 ≤ G := (pow_le_pow_right₀ hS1 (by decide : 30 ≤ 50)).trans hpow50
    have h100 := hHundredLeS.trans hSG
    have hlog : 0 ≤ log (48 * lam * radius) := log_nonneg (by nlinarith)
    have hcost : 0 ≤ w.fieldConstant * (S ^ 3 + 8 * radius) * log (48 * lam * radius) := by positivity
    rw [pow_succ', pow_two]
    exact (mul_le_mul_of_nonneg_left (show B' ≤ G * G by rw [hBdef]; nlinarith) hlam.le).trans (by gcongr)
  have hEnlargedRadiusBound : (1 : ℝ) ≤ 40 * σ * (1 + log (σ * G ^ 2)) + 3 := by linarith
  have hdegreeSum : ∑ _v : Fin nodes.k, t₀ * B' ≤ G ^ 3 := by
    simpa [← mul_assoc, hkt] using hdegree
  have hLambda : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hG1 (by norm_num)).trans hpow1000
  have hfieldG := (hfield.trans hSG).trans (le_self_pow₀ hG1 (by decide : 3 ≠ 0))
  obtain ⟨w1, hw1, hgood_nodes⟩ := exists_rat_approx_of_projective_nodes w ω hG3 hsupport hfieldG hdelta hk1 nodes.integralNodeMatrices nodes.det_eq
    (fun v v' hvv' ↦ sub_ne_zero.mpr (nodes.pairwise_distinct_directions hvv')) hH1 nodes.pi_house_le_bound hheight nodes.read hy ht1
    hEnlargedRadiusBound (y := ℓ) hscaled hStepsBetweenShifts hrange hdegreeSum hLambda
  have hlam_inv : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, coe_toNNReal _ hlam.le]
  have hk' : (nodes.k : ℝ) = lam / t₀ := by rw [eq_div_iff ht0.ne']; exact hkt
  set w2 := lam.toNNReal⁻¹ • w1 with hw2_def
  have hw2 : w.IsRat w2 (S ^ 3 + radius + 5)
      (B + S ^ 30 + 4 * w.fieldConstant * lam * radius ^ 2 * log (2 * Hn)) := by
    have h2 := IsRat.smul_with_scaled_bounds hw1 lam.toNNReal⁻¹
    rw [hlam_inv, add_assoc _ (3 : ℝ), show (3 : ℝ) + 1 = 4 by norm_num, ← hradius_def,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine h2.mono ?_ ?_
    · field_simp
      nlinarith
    · rw [div_mul_cancel₀ _ ht0.ne', ← mul_assoc (lam / t₀), div_mul_cancel₀ _ ht0.ne',
          inv_mul_le_iff₀ hlam, hBdef]
      linarith only [mul_le_mul_of_nonneg_left hover hlam.le]
  have hWeightNonneg := defect_nonneg S
  let c P := if nodes.IsDiscriminantCoprimePrime P then loss θ P else K
  have hpos P : 0 ≤ c P := by unfold c; split; exact dist_nonneg; exact hK0
  obtain ⟨havg, hbad, hscaled_err, hrange_le⟩ := ThetaStepEstimates.theta_step_error_bounds (k := (nodes.k : ℝ)) hHundredLeS hpow50 ho ht₀ hInitialStepLeLambda hk0.le
    hkG hradius4 hradius
  have hweighted : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    simp only [mul_add, sum_add_distrib]
    exact add_le_add hfsum (le_trans hloss havg)
  rw [show e' + 2 / S = e' + 1 / S + 1 / S by ring]
  refine w.valuation_witness_of_approx_reductions hreg ht' hw2 hrange_le E
    (fun P hp ↦ ⟨(hE P hp).1.1, fun i ↦ ((hE P hp).1.2 i).trans (by linarith)⟩)
    (fun P ↦ add_nonneg (hf_nonneg P) (hpos P))
    (by linarith [one_div_le_one_div_of_le (by norm_num) hHundredLeS]) hweighted ?_
  refine HasSmallExceptionalPrimeWeight.mono ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hgood_steps hgood_nodes) hbad ?_
  rintro P hP ⟨h1, h2⟩
  have hSp := hsupport hP
  by_cases hcop : nodes.IsDiscriminantCoprimePrime P
  · set nd := nodes.chartTransformedFamily P with hnd
    have hinj := hcop.1
    have hResidueMapEqEmbedding : ∀ a, w.coordinateResidueOrZero P a = w.ι P hSp a := fun a ↦ by simp [ShuktaAnalyticData.coordinateResidueOrZero, hSp]
    have hCoordinateFormula : ∀ v, mappedFirstRowForm (w.ι P hSp) (nodes.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0 := by
      intro v
      simp only [hnd, ProjectiveNodeData.chartTransformedFamily, hResidueMapEqEmbedding]
      exact IntegralMatrixNodes.first_row_form_at_kernel_point_eq_zero (w.ι P hSp) _
    let mm : (w.A.res P).M.F := w.toRationalShuktaData.assembleDigitBox P n ![om, om] (E P)
    let node := fun v ↦ t₀.toNNReal •
      ((mm ⊞₂ (w.A.res P).F (nodes.discretized_realization_degree_bound v)) ⊞₂
        (w.A.res P).F (nodes.secondNodeCorrection v))
    let z := fun x ↦ if h : ∃ v, nd v = x then node h.choose else 0
    have hz (v) : z (nd v) = node v := by
      have hex : ∃ i, nd i = nd v := ⟨v, rfl⟩
      simp only [z, dite_eq_left hex]
      exact congrArg node (hinj hex.choose_spec)
    have hconv := h2 hSp nd hinj hCoordinateFormula ((0 : primeFieldAlgClosure P) : OnePoint _) rfl z
    have hm : mm.slopeMoment = 0 := w.toRationalShuktaData.multidigit_assembly_mean_zero P
      (ω.seven_le_supported_prime P hP) (ht.2.2 P hP).1 (hE P hP).1.1
    have hmean : ∑ v, (z (nd v)).slopeMoment = 0 := by
      refine sum_eq_zero fun v _ ↦ ?_
      simp [hz, node, ValuedFiltration.slope_moment_smul, ValuedFiltration.slope_moment_box_add, hm,
        (FilteredSubspaceSystem.realization_mean_zero_and_norm (w.A.res P) (nodes.plus v).1).1,
        (FilteredSubspaceSystem.realization_mean_zero_and_norm (w.A.res P) (nodes.plus v).2).1]
    -- Compare directly with the model at each node before taking the convolution.
    have herr : ∑ v, dist (w.reducedSubspaceHom P (ℓ v)) (z (nd v)) ≤ lam * (4 * G⁻¹ ^ 2 + f P) := by
      refine (sum_le_card_nsmul _ _ (t₀ * (4 * G⁻¹ ^ 2 + f P)) fun v _ ↦ ?_).trans
        (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hkt])
      rw [hz]
      simp only [ℓ, node, w.reduced_subspace_hom_smul, dist_scale_cone_points, htcoe]
      exact mul_le_mul_of_nonneg_left ((dist_triangle ..).trans (add_le_add (h1 v)
        (dist_box_right (dist_box_right (hf P hP _ (hE P hP).1) _) _))) ht0.le
    rw [hmean, abs_zero, add_zero] at hconv
    have hmodel : dist (w.reducedSubspaceHom P w2) (nodes.projectiveNodeAverage P (w.A.res P) mm) ≤
        S⁻¹ ^ 2 + f P := by
      rw [hw2_def, w.reduced_subspace_hom_smul, ProjectiveNodeData.projectiveNodeAverage,
        dist_scale_cone_points, hlam_inv]
      refine (mul_le_mul_of_nonneg_left (hconv.trans (add_le_add (add_le_add herr le_rfl) le_rfl))
        (inv_nonneg.mpr hlam.le)).trans ?_
      rw [hk']
      field_simp at hscaled_err ⊢
      linarith
    simp only [c, loss, ite_eq_left hcop]
    exact (dist_triangle _ (nodes.projectiveNodeAverage P (w.A.res P) mm) _).trans
      ((add_le_add hmodel le_rfl).trans (le_of_eq (by ring)))
  · simp only [c, loss, ite_eq_right hcop]
    have hu := (w.reduced_subspace_hom_mean_norm hSp w2).2.trans_le
      (hw2.range.radial_norm_le_support_radius w.W.mass).1
    have hm := w.regular_shifted_fiber_norm_le ht' hP (hE P hP).1.1
    exact (dist_triangle_right _ _ 0).trans ((add_le_add hu hm).trans
      ((le_add_of_nonneg_left (hf_nonneg P)).trans (le_add_of_nonneg_right (by positivity))))

variable {σ : Type} [Fintype σ] [DecidableEq σ]
open ShuktaAnalysis.IsSplitCodimOne

private theorem determines_of_ker {Γ Δ : Type} {X : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Δ}
    (h : Setoid.ker X = Setoid.ker Y) : IsDeterminedBy Y X :=
  fun a b e ↦ (show Setoid.ker Y a b by rw [← h]; exact e)

/-- Decode each coordinate of a uniform block. The partition changes only if some
coordinate fails to decode. -/
private theorem dist_decoded_partition {K : Type} [Field K] (W : FilteredSubspaceSystem K)
    {Γ Θ : σ → Type} [∀ i, Fintype (Γ i)] {m : ℕ} {S : ℝ} (hS : 100 ≤ S)
    (hc : (Fintype.card σ : ℝ) ≤ S)
    {Z : DigitSampleSpace → (i : σ) → Γ i} (hZ : IsLocallyUniform Z) (hH : H Z ≤ S ^ 2)
    {F : DigitSampleSpace → σ → ZMod m} {Q : DigitSampleSpace → (i : σ) → Θ i}
    (hU : Loc (commonRefinement F Q)) {dec : (i : σ) → ZMod m × Θ i → Γ i}
    (hi : ∀ i, Function.Injective (dec i))
    (he : ∀ i, uniformEventProb (fun o ↦ Z o i ≠ dec i (F o i, Q o i)) ≤ matrixDefectLogSum S / 4) :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W (commonRefinement F Q)) ≤ S⁻¹ ^ 6 := by
  let G := fun o i ↦ dec i (F o i, Q o i)
  have hk : Setoid.ker (commonRefinement F Q) = Setoid.ker G := by
    ext a b
    change (F a, Q a) = (F b, Q b) ↔ G a = G b
    simp only [G, funext_iff, (hi _).eq_iff, Prod.mk.injEq, forall_and]
  have heq : kernelPartitionFiltration W (commonRefinement F Q) = kernelPartitionFiltration W G := by
    unfold kernelPartitionFiltration
    rw [hk]
  rw [heq]
  have hg : Loc G := hU.comp fun x i ↦ dec i (x.1 i, x.2 i)
  have hr (Y : DigitSampleSpace → (i : σ) → Γ i) : (Set.range Y).ncard ≤ Fintype.card ((i : σ) → Γ i) :=
    (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  rw [hZ.H] at hH
  have hs : 0 < S := by linarith
  refine (dist_partition_le_of_mismatch_prob W hZ.1 hg (hr Z) (hr G) (τ' := S⁻¹ ^ 19)
    (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))) ?_).trans
    (twice_entropy_error_le_inv_pow_six hS (by positivity) le_rfl (log_natCast_nonneg _) hH)
  refine (uniform_event_prob_mono (B := fun o ↦ ∃ i, Z o i ≠ G o i)
    (fun o ho ↦ Function.ne_iff.mp ho)).trans ((FiniteEventUnion.fin_prob_exists_le_sum _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ (fun i _ ↦ he i)).trans ?_
  rw [card_univ, nsmul_eq_mul]
  exact IsSplitCodimOne.mul_quarter_defect_le_inv_pow_nineteen hS (Nat.cast_nonneg _) hc

private theorem entropy_basis {D : Type} [Fintype D] [DecidableEq D]
    {q : σ → ℕ} [∀ i, NeZero (q i)] {Z : DigitSampleSpace → (i : σ) → modularBasisCoordinates D (q i)}
    (hZ : IsLocallyUniform Z) {S : ℝ} (hs : 0 ≤ S)
    (hq : ∀ i, (Fintype.card D : ℝ) * Real.log (q i) ≤ S) (hc : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 := by
  rw [hZ.H, Fintype.card_pi, Nat.cast_prod, log_prod fun i _ ↦ Nat.cast_ne_zero.2 Fintype.card_ne_zero]
  refine (sum_le_card_nsmul _ _ S (fun i _ ↦ ?_)).trans ?_
  · simp [modularBasisCoordinates, ZMod.card, log_pow, hq]
  · rw [card_univ, nsmul_eq_mul, sq]
    exact mul_le_mul_of_nonneg_right hc hs

theorem ShuktaAnalyticData.HasValuationTableEntry.split {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.ShiftData ω S n q) (hq' : w.ShiftData ω S n q')
    (hScaleGrowthBound : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    {β : L ≃ₐ[ℚ] L} (h : w.HasValuationTableEntry ω S n a β q B e) :
    w.HasValuationTableEntry ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ)) β
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have hS := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hsupport := hreg.2.1
  have hD := hreg.prime_window_upper_bound
  have hcard := ha.2.1
  have hd0 := defect_nonneg S
  have hdS := le_mul_of_one_le_left hd0 (show 1 ≤ S by linarith)
  have hd1 : S * matrixDefectLogSum S ≤ 1 / 100 := by
    rw [show S * matrixDefectLogSum S = S⁻¹ ^ 19 by unfold matrixDefectLogSum; field_simp]
    simpa using inv_gap hS (show 0 < 19 by decide)
  let T := S.toNNReal
  have hTS : (T : ℝ) = S := coe_toNNReal _ hS0.le
  let b := w.binaryFormBasisPolynomial β
  obtain ⟨Z, I, -, hZ, kZ⟩ := exists_fresh_uniform_block ((i : σ) → modularBasisCoordinates w.D (q i)) ∅
  obtain ⟨X', I', hd, hX, kX⟩ := exists_fresh_uniform_block ((i : σ) → modularBasisCoordinates w.D (q' i)) I
  have hind := indep_of_disjoint_coordinate_support (depends_on_of_realizes_base_block kZ)
    (depends_on_of_realizes_base_block kX) hd
  have hZI := determines_of_ker kZ
  have hXI := determines_of_ker kX
  have hst' := admissible_profiles_split_at ha hσ θ
  have hqsum : w.ShiftData ω S n (Sum.elim q q') := Sum.rec hq hq'
  let join := (Equiv.sumPiEquivProdPi fun i ↦ modularBasisCoordinates w.D (Sum.elim q q' i)).symm
  let X := fun i o ↦ join (Z o, X' o) i
  have hu : IsLocallyUniform fun o i ↦ X i o :=
    locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hZ, hX, hind⟩) join
  refine ShuktaAnalyticData.valuation_table_entry_of_lifted_witness hst' hsupport (X := X) hu ?_
  let Y := fun i o ↦ translateModularCoords b (Z o i) (liftModularBasisVector b (X' o i))
  have hY : IsLocallyUniform fun o i ↦ Y i o :=
    (Indep.shearTransform hZ hind fun x ↦ Equiv.addRight fun i ↦
      reduceBasisCoords b (q i) (liftModularBasisVector b (x i))).1
  obtain ⟨y0, f0, hy0, hf0, hfe, hdist⟩ := h Y hY
  have hHZ := entropy_basis hZ hS0.le (fun i ↦ (hq i).1) hcard
  have hHX := entropy_basis hX hS0.le (fun i ↦ (hq' i).1) hcard
  obtain ⟨y, hy, hgood⟩ := w.exists_rat_approx_four_partition_boxes hreg hy0 hB hZ.1 hX.1 hHZ hHX
    ((entropy_le_of_fiber_imp hZ.1 hZI).trans hHZ) ((entropy_le_of_fiber_imp hX.1 hXI).trans hHX) hθ hTS.le
  -- Choose the residues once on the disjoint sum. Split the codes only for the two partitions.
  choose! E hcodes using fun P (hp : P ∈ ω.S) ↦
    residue_codes β hS hp (hsupport hp) hqsum (X := X) hu ⟨∅, fun _ _ _ ↦ rfl⟩ (indep_const_of_local hu.1)
  refine w.valuation_witness_of_approx_reductions hreg
    (split_mismatch_prob_le_ratio w (by linarith) hsupport hst' hqsum (X := X) hu) hy le_rfl E
    (fun P hp ↦ ⟨(hcodes P hp).1.1, fun i ↦ ((hcodes P hp).1.2 i).trans (by linarith)⟩)
    hf0 (by linarith) hfe (HasSmallExceptionalPrimeWeight.mono ω hgood le_rfl ?_)
  intro P hP hbox
  have hSp := hsupport hP
  have h7 := ω.seven_le_supported_prime P hP
  let m := (P : ℕ) ^ n
  obtain ⟨⟨hE, hres⟩, -, Θ, _, Q, dec, hcode, hinj, hdec⟩ := hcodes P hP
  let F := fun o (i : σ) ↦ E P (.inl i) o
  let F' := fun o (i : σ) ↦ E P (.inr i) o
  let R := fun o (i : σ) ↦ Q (.inl i) o
  let R' := fun o (i : σ) ↦ Q (.inr i) o
  have hU : IsLocallyUniform (commonRefinement (commonRefinement F R) (commonRefinement F' R')) :=
    locally_uniform_comp_equiv hcode ((Equiv.sumPiEquivProdPi fun i ↦ ZMod m × Θ i).trans
      (Equiv.prodCongr (Equiv.arrowProdEquivProdArrow σ (fun _ ↦ ZMod m) fun i ↦ Θ (.inl i))
        (Equiv.arrowProdEquivProdArrow σ (fun _ ↦ ZMod m) fun i ↦ Θ (.inr i))))
  obtain ⟨hleft, hright, hi⟩ := locally_uniform_pair_iff.1 hU
  have hsum :=
    (Indep.shearTransform (locally_uniform_fst_of_pair hright)
      (hi.mono (determined_by_pair_left F R) (determined_by_pair_left F' R')).symm Equiv.addLeft).1
  obtain ⟨hprof, hbound, hlog, E', hmodel⟩ :=
    (split_mismatch_prob_le_ratio w (β := β) (by linarith) hsupport ha hq (X := Y) hY).2.2 P hP
  have hlog0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (log_natCast_nonneg (P : ℕ))
  -- A mismatch can come from the model, either decoder, or a carry.
  have hsumError (i) : uniformEventProb (fun o ↦ E' i o ≠ F o i + F' o i) ≤
      matrixDefectLogSum S + (matrixDefectLogSum S / 4 + matrixDefectLogSum S / 4 + S * matrixDefectLogSum S) := by
    have hw := prob_lift_translate_ne_add_le b (((locally_uniform_pi_iff (E := fun i o ↦ Z o i)).1 hZ).1 i)
      (t := fun o ↦ liftModularBasisVector b (X' o i))
      (hind.mono (fun o o' e ↦ congrFun e i) fun o o' e ↦ by rw [e]) (B := q' i)
      (fun o ↦ Finset.sup_le fun j _ ↦ by
        rw [basis_repr_lift_modular_vector, Int.natAbs_natCast]
        exact (ZMod.val_lt _).le)
    rw [mul_div_assoc] at hw
    have hc := hw.trans (mul_le_mul hD (ratio_le_matrix_defect_of_pow_gap hS0
      (Nat.cast_pos.mpr (NeZero.pos _)) (hScaleGrowthBound i)) (by positivity) hS0.le)
    refine (uniform_prob_ne_triangle _ (fun o ↦ w.readIndexedCoordinate P n (liftModularBasisVector b (Y i o))) _).trans
      (add_le_add (hmodel.2 i) (eventProb_le_add_of_covered
        (event_prob_or_le_add (hres (.inl i)) (hres (.inr i))) hc ?_))
    intro o hnot hcarry
    simp only [not_or, not_ne_iff] at hnot
    change ¬ (E P (.inl i) o + E P (.inr i) o ≠ w.readIndexedCoordinate P n (liftModularBasisVector b (Y i o)))
    rw [not_ne_iff, hnot.1, hnot.2]
    simp only [w.prime_power_residue_eq_tower_hom hSp]
    exact (map_add (w.primePowerResidueHom P hSp n) _ _).symm.trans (congrArg _ (not_not.mp hcarry).symm)
  have h1 : dist (w.reducedSubspaceHom P y0) (w.toRationalShuktaData.assembleDigitBox P n (a P)
      (fun i o ↦ F o i + F' o i)) ≤ f0 P + S⁻¹ ^ 4 := by
    refine (dist_triangle ..).trans (add_le_add (hdist P hP E' hmodel) ?_)
    refine (w.toRationalShuktaData.dist_digit_box_le_of_mismatch_prob P hprof hbound hmodel.1
      hsum (by positivity) (by linarith) hsumError).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (sqrt_nonneg _)).trans ?_
    exact SplitEntropyBounds.scaled_entropy_error_le_inv_pow_four hS (by positivity) (by linarith) hlog0 hlog
  have hT (i j μ) : a P i j μ ≤ T := (le_toNNReal_iff_coe_le hS0.le).2 (hbound i j μ)
  have h3 := w.toRationalShuktaData.dist_split_digits_le_of_prob_bounds P h7
    (θ := θ) hprof (fun i μ ↦ hT i 0 μ) hT hd hZ.1 hX.1 (determines_of_ker (Eq.symm kZ)) hZI (determines_of_ker (Eq.symm kX)) hXI hU
    (dist_decoded_partition _ hS hcard hZ hHZ hleft.1 (dec := fun i ↦ dec (.inl i))
      (fun i ↦ hinj _) (fun i ↦ hdec (.inl i)))
    (dist_decoded_partition _ hS hcard hX hHX hright.1 (dec := fun i ↦ dec (.inr i))
      (fun i ↦ hinj _) (fun i ↦ hdec (.inr i)))
    (f := fun i z ↦ w.readIndexedCoordinate P n (liftModularBasisVector b (z i))) (f' := fun i z ↦ w.readIndexedCoordinate P n (liftModularBasisVector b (z i)))
    (τ' := matrixDefectLogSum S / 4) (by positivity) (by linarith) (fun i ↦ hres (.inl i)) (fun i ↦ hres (.inr i))
  rw [hTS] at h3
  rw [w.toRationalShuktaData.assemble_digit_box_sum_index P h7 (hst'.1 P hP).1 hE]
  refine le_trans ((dist_triangle4 ..).trans (add_le_add (add_le_add hbox ?_) (h3.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))))) (card_mul_inv_T_pow_five_le hS θ.2 hθ)
  · exact dist_box_right (dist_box_right (dist_box_right (dist_box_right h1 _) _) _) _
  · exact entropy_budget hS hcard hlog (by positivity) (by linarith)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
