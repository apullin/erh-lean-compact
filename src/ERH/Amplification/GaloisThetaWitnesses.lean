module

public import ERH.NumberFieldTransfer.BasisResidueDecoding
public import Shukta.DigitFiltration.ShearedFourierStepKernels
public import ERH.Amplification.NodePairingErrorBounds

/-! Constructs Galois-indexed digit reductions and paired theta witnesses and proves that convolution and scaling yield single-coordinate valuation table estimates. -/

section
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
  unfold uniformEventProb
  rw [show {o | ∃ i, A i o} = ⋃ i ∈ (univ : Finset ι), {o | A i o} by ext; simp]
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
  refine (sum_le_card_nsmul _ _ ((m : ℝ) / Q) fun j _ ↦ (he ⟨i,j⟩).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr ((NeZero.pos m).trans_le hPQ)) (Nat.cast_le.mpr (hQ i)))).trans ?_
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

theorem card_basis_index_pos : 0 < Fintype.card w.D :=
  Module.finrank_eq_card_basis w.b ▸ Module.finrank_pos

theorem card_basis_index_le_field_constant : (Fintype.card w.D : ℝ) ≤ w.fieldConstant :=
  w.uniform_field_degree_estimates.generated_integral_le_generic_pairing

theorem card_basis_index_eq_finrank : Fintype.card w.D = Module.finrank ℚ L :=
  (Module.finrank_eq_card_basis w.b).symm

theorem one_le_card_basis_index : 1 ≤ Fintype.card w.D := w.card_basis_index_pos

section ShiftScaleData
variable {ω : PrimeWeightDistribution} {S G : ℝ} (h : w.ShiftScaleData ω S G)
include h

theorem ShiftScaleData.field_constant_le_scale : w.fieldConstant ≤ S :=
  (le_self_pow₀ (by linarith [w.uniform_field_degree_estimates.hundred]) (by norm_num)).trans h.2.2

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

theorem ShiftData.toRationalShuktaData (h : w.ShiftData ω S n q) : ShuktaAnalysis.ShiftData ω S n q := fun α ↦
  ⟨(le_mul_of_one_le_left (log_natCast_nonneg _) (by exact_mod_cast w.one_le_card_basis_index)).trans (h α).1, (h α).2⟩

end ShiftData

/-- A uniform weighted bound over local places controls the prime weight where the corresponding coordinate-place value is large. -/
theorem exceptional_weight_of_local_weight_sum {ω : PrimeWeightDistribution} (hω : w.HasFiniteSupportBound ω) (f : LiftedFiltration L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (LiftedFiltration L), ∑ q ∈ T, f q * w.normalizedPrimeLogWeight q ≤ B) (hK : 0 < K) :
    ω.HasSmallExceptionalPrimeWeight ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.CoordinateSubspace, f (w.selectedPair P hP) < K := by
  classical
  let g : Nat.Primes → ℝ := fun P ↦ if hP : P ∈ w.CoordinateSubspace then f (w.selectedPair P hP) else 0
  have hD : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
  have hsum : ∑ P ∈ ω.S, g P * log P ≤ (Fintype.card w.D : ℝ) * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB (ω.S.attach.image fun P ↦ w.selectedPair P.1 (hω P.2))) hD.le)
    rw [← sum_attach ω.S fun P ↦ g P * log P, sum_image fun P _ Q _ h ↦ Subtype.ext (congrArg (fun p : LiftedFiltration L ↦ p.1.P) h), mul_sum]
    refine sum_le_sum fun P _ ↦ ?_
    simp only [g, dite_eq_left (hω P.2), Ext.normalizedPrimeLogWeight, selectedPair]
    field_simp
    exact le_rfl
  exact HasSmallExceptionalPrimeWeight.mono ω (ω.exceptional_weight_le_of_log_sum g (fun P ↦ by unfold g; split <;> simp [hf]) hK hsum) le_rfl
    fun P _ hlt hP ↦ by simpa only [g, dite_eq_left hP] using hlt

end ShuktaAnalyticData

private theorem two_le_triple_fiber_card (w : ShuktaAnalyticData L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.tripleFiberCard Y N' := by
  have hd := Nat.div_le_div_right (c := Y) (Nat.le_self_pow w.card_basis_index_pos.ne' (Y * N'))
  rw [Nat.mul_div_cancel_left _ (by omega)] at hd
  exact hN.trans hd

namespace ShearEncodingCardinality

theorem entropy_modulus_mono {τ τ' h h' : ℝ} (hτ : 0 ≤ τ) (hTauInvolutive : τ ≤ τ') (hh : 0 ≤ h) (hUpperParameterBound : h ≤ h') :
    entropyMismatchRadius τ h ≤ entropyMismatchRadius τ' h' := by
  unfold entropyMismatchRadius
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
  have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left hc d) 2
  rw [← hr, ← Nat.mul_div_cancel' ((dvd_mul_right Y N').pow (by omega)), pow_succ P n] at h
  refine Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hImageMonotone.le).trans' ?_) (by omega : 0 < P)
  rw [pow_succ P n]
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
      Shukta.DigitFiltrations.DigitProbability.indep_coordinate_digits_of_ne (fun e ↦ hk (congrArg Prod.snd e))⟩) (T.windowBump β N')

private theorem lifts_eq_of_support_eq (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    {o o' : DigitSampleSpace} (h : restrictDigitCoordinates (w.fieldTripleSupport Y N') o =
      restrictDigitCoordinates (w.fieldTripleSupport Y N') o') :
    T.U β N' o = T.U β N' o' ∧ T.U' β N' o = T.U' β N' o' := by
  have e (m) (hm : m ∈ w.fieldTripleSupport Y N' := by simp [fieldTripleSupport, tripleTensorSupport]) : o m = o' m := congrFun h ⟨m, hm⟩
  simp [U, U', liftBasisVariable, firstTripleCoordinates, secondTripleCoordinates, tensorFunctional, e (digitCoordinate Y 0),
    e (digitCoordinate (w.tripleFiberCard Y N') 1), e (digitCoordinate (w.tripleFiberCard Y N') 2)]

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

theorem exists_approx_uniform_reduction (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.CoordinateSubspace) (hImageMonotone : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform (commonRefinement (E 0) (E 1)) ∧
      Indep (E 1) (commonRefinement (T.V β N' 0) (E 0)) ∧
      ∀ i, uniformEventProb (fun o => E i o ≠ w.readIndexedCoordinate P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  have hM := two_le_triple_fiber_card w hY hN
  let _ : NeZero (w.tripleFiberCard Y N') := ⟨by omega⟩
  let _ : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  let M := w.tripleFiberCard Y N'
  obtain ⟨_, hu, he⟩ := w.exists_approx_uniform_reduction hP (n := n) (β := β)
    (T.triple_coordinates_uniform β hY hN 1 (by decide))
  obtain ⟨freshFirstResidue, fresh, hdis, hFreshFirstResidueUniform, -, hFreshFirstResidueError, hFreshResidueFactorsThrough⟩ :=
    DigitProbability.exists_indep_approx_with_fresh_support (Z := fun _ : DigitSampleSpace ↦ ()) ((T.triple_shift_variables_local β (N' := N') 0).comp (w.readIndexedCoordinate P n)) hu (indep_const_of_local hu.1) (w.fieldTripleSupport Y N')
  set W := commonRefinement (commonRefinement (tensorFunctional Y 0) (tensorFunctional M 1)) (restrictDigitCoordinates fresh)
  have hCond := depends_on_pair_union
    (depends_on_pair_union (coordinate_digit_dependsOn_singleton Y 0)
      (coordinate_digit_dependsOn_singleton M 1)) (depends_on_restrict_digit_coordinates fresh)
  let lift := fun x ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' x)
  let f := fun x ↦ w.readIndexedCoordinate P n (lift x)
  have hZW : IsDeterminedBy (commonRefinement (T.V β N' 0) freshFirstResidue) W := fun o o' e ↦
    have hv : T.V β N' 0 o = T.V β N' 0 o' := congrArg lift (congrArg Prod.fst e)
    have ht := congrArg Prod.snd e
    Prod.ext hv (hFreshResidueFactorsThrough o o' (Prod.ext (Prod.ext rfl (congrArg (w.readIndexedCoordinate P n) hv)) ht))
  obtain ⟨E, hE, hI, hErr⟩ := ConditionalResidueCoupling.exists_uniform_indep_conditional_output
    ⟨_, hCond⟩ (coordinate_digit_uniform hM 2) (indep_of_disjoint_coordinate_support (coordinate_digit_dependsOn_singleton M 2) hCond (by rw [disjoint_singleton_left]; simp only [mem_union, mem_singleton, not_or]; exact ⟨⟨fun h ↦ (by decide : (2:ℕ) ≠ 0) (congrArg Prod.snd h),
      fun h ↦ (by decide : (2:ℕ) ≠ 1) (congrArg Prod.snd h)⟩, disjoint_left.1 hdis (by simp [fieldTripleSupport, tripleTensorSupport, M])⟩)) hZW
    (fun v t ↦ f (v.1.1, t) - f v.1)
    (fun v S ↦ ConditionalResidueCoupling.window_coset_residue_prob_le T β hY hN hP hImageMonotone v.1.1 (f v.1) S)
  have hb : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by gcongr; exact le_mul_of_one_le_left (by positivity) one_le_two
  refine ⟨![freshFirstResidue, E], locally_uniform_pair_iff.2 ⟨hFreshFirstResidueUniform, hE,
    (indep_of_right_factor hI (determined_by_pair_right _ _)).symm⟩, hI, fun i ↦ ?_⟩
  fin_cases i
  · refine (hFreshFirstResidueError.trans he).trans (hb.trans' ?_)
    push_cast
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_cast; omega)
  · refine (DigitProbabilityLemmas.fin_prob_congr fun o ↦ ?_).trans_le (hErr.trans hb)
    simp only [V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub]
    rfl

/-- The two variables from the triple divisor construction form a regular shift pair under the given window and modulus bounds. -/
theorem triple_variable_is_regular_shift_pair (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (hWindowBaseLeFromScale : S ^ 5 ≤ (Y : ℝ)) (hIn : w.HasFiniteSupportBound ω) (hShortPrimeSupport : ω.HasShortIntervalPrimeSupport Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.IsRegularDigitShiftPair ω S n (T.V β N') β (Y * N') := by
  refine ⟨T.triple_shift_variables_local β, ⟨T.firstTripleCoordinates β N',
    T.triple_coordinates_uniform β hY hN 1 (by decide), rfl⟩, ?_, ?_⟩
  · set M := w.tripleFiberCard Y N'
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
  intro P hP
  obtain ⟨hlt, hp⟩ := hShortPrimeSupport P hP
  have hp2 : (P : ℝ) ≤ 2 * Y := by nlinarith [Nat.cast_nonneg (α := ℝ) Y]
  have hs : S ^ 20 ≤ (Y : ℝ) ^ 5 := (pow_le_pow_right₀ hS (by norm_num : 20 ≤ 25)).trans (by rw [show 25 = 5 * 5 by rfl, pow_mul]; gcongr)
  have hb : 2 * (P : ℝ) ^ n * S ^ 20 ≤ N' := by
    push_cast at hq
    rw [pow_add] at hq
    calc
      _ ≤ 2 * (2 * (Y : ℝ)) ^ n * Y ^ 5 := by gcongr
      _ ≤ N' := by
        apply le_of_mul_le_mul_left _ (by positivity : 0 < (Y : ℝ))
        refine hq.trans' ?_
        nlinarith [show 0 ≤ (2 * (Y : ℝ)) ^ n * Y ^ 6 by positivity]
  have hm : (P : ℕ) ^ n ≤ N' := by exact_mod_cast (show (P : ℝ) ^ n ≤ N' by nlinarith [one_le_pow₀ hS (n := 20), show 0 ≤ (P : ℝ) ^ n by positivity])
  obtain ⟨E, hu, hi, he⟩ := T.exists_approx_uniform_reduction β hY hN (hIn hP) hlt hm
  refine ⟨E, ⟨?_, fun i ↦ (he i).trans ?_⟩, hi⟩
  · rw [PairedProfileSymmetry.fin_two_family_eq_pair E]
    exact joint_uniform_fin_two_iff_pair.2 hu
  rwa [matrixDefectLogSum, div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]

end ShuktaAnalyticData.TripleDivisorWitness

namespace ResidueWrapBounds

/-- A bounded shift of a uniform residue exits the complete blocks with probability at most the shift and remainder budget divided by the modulus. -/
theorem uniform_shifted_residue_wrap_prob_le {q : ℕ} [NeZero q] {X : DigitSampleSpace → ZMod q} (hX : IsLocallyUniform X) {s : DigitSampleSpace → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    uniformEventProb (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  let M := q / Q * Q
  let f := ⌊a⌋₊
  refine (uniform_event_prob_mono (B := fun o ↦ (X o).val < f ∨ M ≤ (X o).val + f) fun o h ↦ ?_).trans ?_
  · have := abs_le.1 (show |s o| ≤ (f : ℤ) by rw [Int.natCast_floor_eq_floor ha, Int.le_floor]; exact_mod_cast hs o)
    omega
  rw [FiniteResidueProbabilities.modular_approximation_bound hX (fun v ↦ v < f ∨ M ≤ v + f)]
  have hc : ((range q).filter fun v ↦ v < f ∨ M ≤ v + f).card ≤ 2 * f + Q := by
    refine (card_le_card (t := range f ∪ Ico (M - f) q) fun v hv ↦ ?_).trans ((card_union_le ..).trans ?_)
    · simp at hv ⊢
      omega
    rw [card_range, Nat.card_Ico]
    have : q % Q + M = q := Nat.mod_add_div' q Q
    have := Nat.mod_lt q hQ
    omega
  refine div_le_div_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (Nat.cast_nonneg _)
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
  let a := t * ((Y : ℝ) * N')
  let r := (2 * a + Q) / ((Y * N' : ℕ) : ℝ)
  simp_rw [not_forall]
  refine (FiniteEventUnion.fin_prob_exists_le_sum _).trans
    ((sum_le_card_nsmul _ _ (r + r) (fun j _ ↦ ?_)).trans ?_)
  · obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure digitProductMeasure
    have ha : 0 ≤ a := (abs_nonneg _).trans (hb o j).1
    refine eventProb_le_add_of_covered
      (uniform_shifted_residue_wrap_prob_le (uniform_coordinate_of_joint_uniform (T.triple_coordinates_uniform β hY hN 1 (by decide)) j) ha hQ fun o ↦ (hb o j).1)
      (uniform_shifted_residue_wrap_prob_le (uniform_coordinate_of_joint_uniform (T.triple_coordinates_uniform β hY hN 2 (by decide)) j) ha hQ fun o ↦ (hb o j).2) fun x h1 h2 ↦ ?_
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
  refine (w.uniform_field_degree_estimates.house β _).2.trans ?_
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
    linear_combination T.divisor_mul_difference_quotient β N' o - T.divisor_mul_difference_quotient β N' o' + (T.m₀ : 𝓞 L) * (h₂ - h₁)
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
  simp [ShuktaAnalyticData.fieldTripleSupport, tripleTensorSupport] at hm
  rcases hm with rfl | rfl | rfl
  exacts [e.1, e.2, e'.2]

end PairedInputRecovery

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.mono {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → DigitSampleSpace → 𝓞 L} {B B' e e' : ℝ} (h : w.HasCubicRadiusDigitLift ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.HasCubicRadiusDigitLift ω S n a V B' e' :=
  let ⟨y, f, hy, hf, hs, hd⟩ := h
  ⟨y, f, hy.mono le_rfl hB, hf, hs.trans he, hd⟩

theorem ShuktaAnalyticData.valuation_witness_zero_profiles (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → DigitSampleSpace → 𝓞 L) :
    w.HasCubicRadiusDigitLift ω S n 0 V 0 0 := by
  refine ⟨0, fun _ ↦ 0, (Ext.IsRat.inducedConstruction).mono (pow_nonneg hS 3) le_rfl, fun _ ↦ le_rfl, by simp, fun P hP E hE ↦ ?_⟩
  simp only [Pi.zero_apply, w.toRationalShuktaData.multidigit_assembly_zero_profile P (ω.seven_le_supported_prime P hP) hE.1, w.reduced_subspace_hom_zero]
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
  have hS : 0 < S := by linarith
  have := pow_nonneg hS.le 30
  have key : ∀ r ≤ N,
      w.HasCubicRadiusDigitLift ω S n (fun _ ↦ ![geometricIteration γ e r, geometricIteration γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro
      simp only [theta_iterate_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div]
      convert w.valuation_witness_zero_profiles ω hS.le n V using 1
      funext P i
      fin_cases i <;> rfl
    | succ r ih =>
      intro hr
      have hr1 : (r : ℝ) + 1 ≤ N := mod_cast hr
      have := (mul_le_mul_of_nonneg_right hr1 (by positivity)).trans hG
      have h3 := hswap _ _ _ _ (upper_theta_iterate_profile_bounded hDigitWeightMeasurable hγ he₀ hi₀ (hz r hr))
        (lower_theta_iterate_profile_bounded hDigitWeightMeasurable hγ he₀ hi₀ (hz r hr))
        (fun i μ ↦ by
          rw [coe_upper_theta_profile_apply]
          linarith [AdjacentProfileAveraging.backward_average_le_weight_bound_add_one
            (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he₀ r) (hγ μ) he₀ (by positivity) i])
        (lower_theta_iterate_le_upper he₀ r) (by linarith) (by rw [← add_div, div_le_one hS]; linarith)
        (hPrimaryStepRepresentation r hr _ _ (by positivity) (by linarith) le_rfl (ih (by omega)))
      rw [theta_profile_average_eq_next_iterate] at h3
      convert h3 using 1 <;> push_cast <;> ring
  have hst := theta_iterate_bounded_digit_profile hDigitWeightMeasurable hγ he₀ hi₀ (theta_iterate_support_succ_of_history he₀ hz)
  rw [add_div]
  refine hSingleCoordinateTransfer _ _ _ _ hst hst (fun i μ ↦ ?_) le_rfl hG (by rw [div_le_one hS]; linarith) (key N le_rfl)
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

theorem ShuktaAnalyticData.regular_shifted_fiber_norm_le (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    radialNorm (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨hst, hb, hnl, -⟩ := ht.2.2 P hP
  have hS0 : 0 ≤ S := (Nat.cast_nonneg _).trans ht.2.1
  have h := w.toRationalShuktaData.radial_norm_digit_box_le P (ω.seven_le_supported_prime P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ ↦ (le_toNNReal_iff_coe_le hS0).2 (hb α 0 μ)) hE
  rw [coe_toNNReal _ hS0] at h
  rw [sq]
  refine h.trans (mul_le_mul_of_nonneg_left ((sqrt_le_iff).2 ⟨hS0, ?_⟩) hS0)
  rw [mul_assoc, sq]
  exact mul_le_mul ht.2.1 hnl (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) hS0

private theorem fiber_approx (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (hνS : ν ≤ S ^ 2)
    (hN : ∀ P ∈ ω.S, ∀ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), (IsLocallyUniform fun o α => E α o) →
      radialNorm (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.IsApproximateUniformResidueFamily P n (4 * matrixDefectLogSum S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hDepthLeOutside : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hQuantitativeConclusion : ω.HasSmallExceptionalPrimeWeight (S⁻¹ ^ 9) fun P => dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2)
    {r : ℝ} (hr' : min (20 * ν * sqrt (1 + log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) (S ^ 3) ≤ r) :
    w.HasWeightedRationalDigitLift ω S n a V r B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  have ⟨_, hcard, htP⟩ := ht
  let A := 20 * ν * sqrt (1 + log (ν * S))
  have hA : 0 ≤ A := by unfold A; positivity
  have hr : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have hi : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
    have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
    show 20 * ν * sqrt (1 + log (ν * S)) + _ ≤ _
    nlinarith [gaussian_clip_threshold_le_budget hS hν hνS]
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
    rw [← (w.reduced_subspace_hom_mean_norm (hIn hp) (y.truncateRange A.toNNReal)).1,
      reduced_subspace_hom_clip w (hIn hp)]
    refine (max_le_iff.mpr (centered_dist_le_dist
      (IsGridStep.total_valuation_eq_one _) _ (w.toRationalShuktaData.multidigit_assembly_mean_zero P h7 hb hu))).trans
      ((dist_triangle _ ((box P Z).truncateRange A.toNNReal) _).trans (add_le_add ?_ ?_))
    · have h1 := (ValuedFiltration.lipschitzWith_truncate_range A.toNNReal).dist_le_mul
        (w.reducedSubspaceHom P y) (box P Z)
      rw [NNReal.coe_one, one_mul] at h1
      exact h1
    rw [dist_comm]
    exact dist_slope_clip_le_of_gaussian_moments
      (w.toRationalShuktaData.multidigit_assembly_even_moments P h7 hb hu) hS hν hνS (hN P hp Z hu)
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
  refine ⟨_, fun P ↦ g P + c + (if Q P then 0 else 2 * S ^ 3), hyr.mono ((le_min le_rfl hr).trans hr') le_rfl, ?_, ?_, ?_⟩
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
    have h3 := (w.toRationalShuktaData.dist_digit_box_le_of_mismatch_prob P (htP P hP).1 (ϱ := S)
      (htP P hP).2.1 (hE P hP).1 hu h0 (by linarith [defect_small hS]) (fun i ↦
        (IsSplitCodimOne.uniform_prob_ne_triangle _ (fun o ↦ w.readIndexedCoordinate P n (V i o)) _).trans
          ((add_le_add ((hE P hP).2 i) (hZ.2 i)).trans (by linarith)))).trans
      (entropy_budget hS hcard (htP P hP).2.2.1 h0 le_rfl)
    refine (max_le_iff.mp (hclip P hP Z hu)).1.trans ?_
    have h4 := (dist_triangle ..).trans (add_le_add (show dist (w.reducedSubspaceHom P y) _ ≤ _ from hq) h3)
    unfold c box at *
    linarith
  rw [ite_eq_right hq]
  refine (dist_le_radial_norm_sum ..).trans ?_
  rw [(w.reduced_subspace_hom_mean_norm (hIn hP) _).2]
  refine (add_le_add ((hyr.range.radial_norm_le_support_radius w.W.mass).1.trans hr) (hN P hP Z hu)).trans ?_
  linarith [hg P, pow_le_pow_right₀ (by linarith : 1 ≤ S) (show 2 ≤ 3 by decide)]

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
  have hi : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  exact fiber_approx w hreg ht hy hν hNormCapLeScaleSq hNormPreservation E hE hg (by linarith) hDepthLeOutside hQuantitativeConclusion
    (min_le_of_left_le (by linarith [mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ 1 / S)]))

/-- A rational filtration with controlled weighted reduction errors yields a valuation witness with the same degree bound and the stated error increment. -/
theorem ShuktaAnalyticData.valuation_witness_of_approx_reductions (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.IsApproximateUniformResidueFamily P n (4 * matrixDefectLogSum S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hDepthLeOutside : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hQuantitativeConclusion : ω.HasSmallExceptionalPrimeWeight (S⁻¹ ^ 9) fun P => dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.HasCubicRadiusDigitLift ω S n a V B (e + 1 / S) :=
  fiber_approx w hreg ht hy (by nlinarith [hreg.1.1]) le_rfl (fun _ hp _ hu ↦ w.regular_shifted_fiber_norm_le ht hp hu) E hE hg he hDepthLeOutside
    hQuantitativeConclusion (min_le_right ..)

private theorem dist_box_right {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
    {x y : X} {r : ℝ} (h : dist x y ≤ r) (z : X) : dist (x ⊞₂ z) (y ⊞₂ z) ≤ r :=
  (dist_box_le_sum_dist ..).trans (by simpa using h)

private theorem modular_coupling_move {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ}
    {τ : ℝ} {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformResidueFamily P n τ E V)
    (hV : ∀ α, Loc (V α)) (g : DigitRenamingGroup) : w.IsApproximateUniformResidueFamily P n τ (fun α ↦ renameDigits g (E α)) (fun α ↦ renameDigits g (V α)) :=
  ⟨h.1.renameDigits g, fun i ↦ (digit_event_prob_rename g (((h.1.1.comp fun x ↦ x i).commonRefinement
    ((hV i).comp (w.readIndexedCoordinate P n))).comp fun p ↦ p.1 ≠ p.2)).trans_le (h.2 i)⟩

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.move {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) (hω : w.HasFiniteSupportBound ω) {V : σ → DigitSampleSpace → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.HasCubicRadiusDigitLift ω S n a V B e) (g : DigitRenamingGroup) : w.HasCubicRadiusDigitLift ω S n a (fun α => renameDigits g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨_, f, hy.actOnFiltration g, hf, hs, fun P hP E hE ↦ ?_⟩
  have hPointwiseCompatibility := modular_coupling_move hE (fun i ↦ (hV i).renameDigits g) g⁻¹
  simp only [← rename_digits_mul, inv_mul_cancel] at hPointwiseCompatibility
  have hm := w.toRationalShuktaData.move_multidigit_assembly P (ω.seven_le_supported_prime P hP)
    (hst.1 P hP).1 g hPointwiseCompatibility.1
  simp only [rename_digits_mul_inv_cancel] at hm
  change dist (w.reducedSubspaceHom P (g • y)) _ ≤ _
  rw [w.reduced_subspace_hom_renaming (hω hP), ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ hPointwiseCompatibility)

/-- A witness for lifted modular basis variables yields a valuation table entry for their moduli. -/
theorem ShuktaAnalyticData.valuation_table_entry_of_lifted_witness {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) (hω : w.HasFiniteSupportBound ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q α)} (hX : IsLocallyUniform fun o α => X α o) {B e : ℝ}
    (h : w.HasCubicRadiusDigitLift ω S n a (fun α => w.liftBasisVariable β (X α)) B e) : w.HasValuationTableEntry ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := hX.conj hX'
  convert h.move hst hω (fun i ↦ w.local_lift_modular_basis_variable β (hX.1.comp fun v ↦ v i)) g using 1
  funext i o
  exact congrArg _ (congrFun (congrFun hg.symm o) i)

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.of_reindexing {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) {V : σ → DigitSampleSpace → 𝓞 L} {B e : ℝ} (h : w.HasCubicRadiusDigitLift ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.HasCubicRadiusDigitLift ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE ↦ ?_⟩
  have h7 := ω.seven_le_supported_prime P hP
  convert hd P hP (E ∘ eq) ⟨hE.1.of_reindexing eq.injective,
    fun i ↦ by simpa using hE.2 (eq i)⟩ using 2
  simp only [w.toRationalShuktaData.multidigit_assembly_eq_core_image P h7]
  congr 1
  obtain ⟨_, hflat, hmem, -, -⟩ := (w.toRationalShuktaData.sys P h7).exists_flat_cone_orthogonal_digit_parts hE.1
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
  refine ⟨fun _ _ ↦ ⟨fun i ↦ ?_, fun i j μ ↦ ?_⟩, by norm_num; linarith, hn⟩ <;> fin_cases i
  exacts [ha, hc, hs j μ, (NNReal.coe_le_coe.2 (hle j μ)).trans (hs j μ)]

/-- Regular paired shift data and local digit bounds imply the profile-swap estimate. -/
theorem regular_pair_data_implies_swap_transfer (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {V : Fin 2 → DigitSampleSpace → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.IsRegularDigitShiftPair ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.HasDigitLiftAveragingEstimate ω S G n V := by
  obtain ⟨hloc, -, ⟨g, hg0, hg1⟩, hSplitApproximation⟩ := hR
  have hsupport := hreg.2.1
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, hpow50, hlogG, hLambda⟩ := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hSG := (le_self_pow₀ hS1 (by norm_num)).trans hpow50
  have hfield := hreg.field_constant_le_scale
  have hst := bounded_pair hS hn ha hc haS hca
  have hcard := hst.2.1
  choose! E hE hI using hSplitApproximation
  obtain ⟨y2, f2, hy2, hf2_nonneg, hf2sum, hfy2⟩ := h.move hst hsupport hloc g
  obtain ⟨y, f, hy, hf_nonneg, hfe, hfy⟩ := h
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul (1 / 2)
  have hy2h := hy2.smul (1 / 2)
  rw [hhalf] at hyh hy2h
  have hcube : S ^ 3 + 1 ≤ S ^ 4 := by nlinarith [one_le_pow₀ (n := 3) hS1]
  have hcubeG := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans hpow50
  obtain ⟨z, hz, -, hgood⟩ := exists_rational_box_approx w ω hsupport (hS.trans hSG)
    (hfield.trans hSG) (one_div G).le (inv_le_one_of_one_le₀ (by linarith)) (by linarith) (by linarith)
    (by linarith) (by linarith) ((pow_le_pow_right₀ (by linarith) (by norm_num)).trans hLambda) hyh hy2h
  have hb := bounded_profile_average ha hc
  have havg : w.IsRegularShiftedSystem ω S n (fun _ ↦ ![averageDigitProfile a c, averageDigitProfile a c]) V := by
    refine ⟨hloc, hcard, fun P hp ↦ ⟨fun i ↦ by fin_cases i <;> exact hb, fun i j μ ↦ ?_, hn P hp, _, hE P hp⟩⟩
    fin_cases i <;> simp [averageDigitProfile] <;> linarith [haS j μ, NNReal.coe_le_coe.2 (hca j μ)]
  have hWeightNonneg := defect_nonneg S
  have hweighted : ∑ P ∈ ω.S, ω.w P * ((f P + f2 P) / 2) ≤ e := by
    simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
    linarith
  refine (w.valuation_witness_of_approx_reductions hreg havg hz
    (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ G), pow_le_pow_right₀ hS1 (by norm_num : 4 ≤ 7)]) E
    (fun P hp ↦ ⟨(hE P hp).1, fun i ↦ by linarith [(hE P hp).2 i]⟩)
    (fun P ↦ div_nonneg (add_nonneg (hf_nonneg P) (hf2_nonneg P)) zero_le_two) (by linarith) hweighted ?_).mono
    ?_ (by gcongr; norm_num)
  swap
  · have := log_nonneg (by linarith : 1 ≤ G)
    have : 10 * w.fieldConstant * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * log G ≤ S ^ 2 * S ^ 4 * S := by
      gcongr <;> nlinarith
    linarith [pow_le_pow_right₀ hS1 (by norm_num : 7 ≤ 30)]
  have hinv : G⁻¹ ≤ S⁻¹ ^ 9 :=
    inv_pow S 9 ▸ inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans hpow50)
  refine HasSmallExceptionalPrimeWeight.mono ω hgood hinv ?_
  rintro P hP ⟨hbox, -⟩
  have h7 := ω.seven_le_supported_prime P hP
  have hres := hE P hP
  let E0 := E P 0
  let E1 := E P 1
  have hPair := fin_two_family_eq_pair (E P)
  have hjoint := hPair ▸ hres.1
  let β : (ZMod ((P : ℕ) ^ n))ˣ := 1
  let shear := fun o ↦ ↑β * E1 o + 1 * E0 o
  have d1 := hfy P hP _ hres
  rw [hPair, ← pair_assembly_ordered_shear_eq w.toRationalShuktaData h7 ha hc hca hjoint β 1] at d1
  have hres_moved := modular_coupling_move hres hloc g
  let F' := ![shear, fun o ↦ -E1 o]
  have hF : IsLocallyUniform fun o α ↦ F' α o := by
    convert locally_uniform_comp_equiv hjoint (add_scaled_second_neg_equiv β) using 1
    funext o α
    fin_cases α <;> rfl
  have hpr (i) : uniformEventProb (fun o ↦ renameDigits g (E P i) o ≠ F' i o) ≤ 3 * matrixDefectLogSum S := by
    refine le_trans (eventProb_le_add_of_covered (hres_moved.2 i)
      (event_prob_or_le_add (hres.2 0)
        (hres.2 1)) ?_) (by linarith)
    intro o h1 h2
    simp only [not_or, not_ne_iff] at h1 h2 ⊢
    rw [h1]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hg0, hg1] <;>
      simp [F', shear, β, E0, E1, h2.1, h2.2, add_comm]
  obtain ⟨hab, hbnd⟩ := hst.1 P hP
  have hassembly := (w.toRationalShuktaData.dist_digit_box_le_of_mismatch_prob P hab hbnd
    hres_moved.1 hF (by positivity) (by linarith [defect_small hS]) hpr).trans
      (entropy_budget hS hcard (hn P hP) (by positivity) (by linarith))
  have hs := pair_assembly_ordered_shear_eq w.toRationalShuktaData h7 ha hc hca hF β 1
  have hback : (fun o ↦ ↑β * -E1 o + 1 * shear o) = E0 := by
    funext o
    simp [shear]
  rw [hback] at hs
  unfold F' at hassembly
  rw [← hs, pair_assembly_swap_coordinates w.toRationalShuktaData h7] at hassembly
  have d2 := (dist_triangle ..).trans (add_le_add (hfy2 P hP _ hres_moved) hassembly)
  have hshear : IsLocallyUniform fun o α ↦ ![E0, shear] α o := by
    convert locally_uniform_comp_equiv hjoint (firstAddScaledSecondEquiv β) using 1
    funext o α
    fin_cases α <;> rfl
  rw [hPair, ← pair_assembly_ordered_shear_eq w.toRationalShuktaData h7
    hb hb (fun _ _ ↦ le_rfl) hjoint β 1, ← half_box_swapped_pair_eq_average w.toRationalShuktaData h7 ha hc hshear]
  refine (dist_triangle ..).trans ((add_le_add hbox (dist_box_le_sum_dist ..)).trans ?_)
  simp only [w.reduced_subspace_hom_smul]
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
      _ ≤ S ^ 30 := by nlinarith [pow_le_pow_left₀ (by norm_num) hS 5, pow_pos hs 25]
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
  have hl (i) : 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q i := by exact_mod_cast (hq i).2 P hP
  obtain ⟨Θ, _, _, _, E, Q, dec, hinj, hrec, hu, hind, herr⟩ :=
    exists_uniform_remainder_quotient_split w (β := β) hX hZ hi hp
      fun i ↦ IsSplitCodimOne.nat_le_modulus_of_scale_gap hS (hl i)
  have he (i) := (herr i).trans
    (IsSplitCodimOne.modulus_ratio_le_defect_log_sum (by linarith) (Nat.cast_nonneg _) (hl i))
  refine ⟨E, ⟨uniform_dependent_pair_fst hu, fun i ↦ (uniform_event_prob_mono fun o ho heq ↦ ho ?_).trans (he i)⟩,
    hind.mono (fun _ _ h ↦ congrArg (fun p ↦ (p.1, p.2.1)) h) (determined_by_refl _), Θ, inferInstance, Q, dec, hu, hinj, he⟩
  simp only [ShuktaAnalyticData.liftBasisVariable, heq, hrec]

theorem ShuktaAnalyticData.HasValuationTableEntry.drop {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.ShiftData ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.HasValuationTableEntry ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.HasValuationTableEntry ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  have hS := hreg.1.1
  have hl : w.ShiftData ω S n q := fun i ↦ hq (.inl i)
  obtain ⟨Y, hY, hYX⟩ := exists_uniform_indep_of_local ((i : σ') → modularBasisCoordinates w.D (q' i)) hX.1
  let join := (Equiv.sumPiEquivProdPi fun i ↦ modularBasisCoordinates w.D (Sum.elim q q' i)).symm
  let U := fun i o ↦ join (fun j ↦ X j o, Y o) i
  have hU : IsLocallyUniform fun o i ↦ U i o :=
    locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hX, hY, hYX.symm⟩) join
  have hv : (fun i ↦ w.liftBasisVariable β (U i)) = Sum.elim (fun i ↦ w.liftBasisVariable β (X i))
    fun i ↦ w.liftBasisVariable β fun o ↦ Y o i := by funext i; cases i <;> rfl
  refine ShuktaAnalyticData.HasCubicRadiusDigitLift.drop hreg
    (hv ▸ split_mismatch_prob_le_ratio w (β := β) (by linarith) hreg.2.1 hs hq (X := U) hU)
    (split_mismatch_prob_le_ratio w (by linarith) hreg.2.1 ⟨fun P hp ↦ ⟨fun i ↦ (hs.1 P hp).1 (.inl i),
      fun i ↦ (hs.1 P hp).2 (.inl i)⟩, le_trans (by simp) hs.2.1, hs.2.2⟩ hl hX) (fun P hP ↦ ?_) hB he (hv ▸ h U hU)
  have hp := hreg.2.1 hP
  obtain ⟨E, hE, hi, -⟩ := residue_codes β hS hP hp hl hX hY.1 hYX.symm
  obtain ⟨E', hE', hi', -⟩ := residue_codes β hS hP hp (fun i ↦ hq (.inr i)) (X := fun i o ↦ Y o i)
    hY (hX.1.commonRefinement hE.1.1) hi.symm
  have hI := hi'.mono (determined_by_pair_right _ _) (determined_by_refl _)
  have hd := div_le_self (defect_nonneg S) (by norm_num : (1 : ℝ) ≤ 4)
  exact ⟨E, E', ⟨uniform_sum_family_of_indep hE.1 hE'.1
    (hI.mono (determined_by_refl _) (determined_by_pair_right _ _)).symm,
    Sum.rec (fun i ↦ (hE.2 i).trans hd) fun i ↦ (hE'.2 i).trans hd⟩,
    hI.mono (determined_by_refl _) fun o o' e ↦ by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (funext fun i ↦ congrArg (liftModularBasisVector (w.binaryFormBasisPolynomial β)) (congrFun e.1 i)) e.2⟩


namespace PairedProfileSymmetry
theorem modular_coupling_mono_tolerance {σ : Type} [Fintype σ] [DecidableEq σ] {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ}
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformResidueFamily P n τ E V) (hτ : τ ≤ τ') :
    w.IsApproximateUniformResidueFamily P n τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩
end PairedProfileSymmetry

/-- Regular paired shift data and local digit bounds imply the single-coordinate transfer estimate. -/
theorem regular_pair_data_implies_drop_transfer (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {V : Fin 2 → DigitSampleSpace → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.IsRegularDigitShiftPair ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.HasDigitLiftProjectionEstimate ω S G n V β q := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, -, hSplitApproximation⟩ := hR
  intro a c B e ha hc haS hca hB he h
  have hS := hreg.1.1
  have hRealPartFormula := h.of_reindexing (bounded_pair hS hn ha hc haS hca) finTwoUnitSumEquiv
  have pair {α : Type} (f : Fin 2 → α) : f ∘ finTwoUnitSumEquiv.symm =
      Sum.elim (fun _ : Unit ↦ f 0) fun _ : Unit ↦ f 1 := by
    funext i
    cases i <;> rfl
  simp only [pair] at hRealPartFormula
  choose! E hu hi using hSplitApproximation
  have hpair (P) (hp : P ∈ ω.S) : w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S)
      (Sum.elim (fun _ : Unit ↦ E P 0) fun _ : Unit ↦ E P 1) (Sum.elim (fun _ : Unit ↦ V 0) fun _ : Unit ↦ V 1) := by
    rw [← pair, ← pair]
    exact ⟨(hu P hp).1.of_reindexing finTwoUnitSumEquiv.symm.injective,
      fun i ↦ (hu P hp).2 _⟩
  have hRestricted : w.IsRegularShiftedSystem ω S n (fun _ ↦ Sum.elim (fun _ : Unit ↦ a) fun _ : Unit ↦ c)
      (Sum.elim (fun _ : Unit ↦ V 0) fun _ : Unit ↦ V 1) := by
    refine ⟨?_, by norm_num; linarith, fun P hp ↦ ⟨?_, ?_, hn P hp, _, hpair P hp⟩⟩
    · rintro (_ | _) <;> exact hloc _
    · rintro (_ | _) <;> assumption
    rintro (_ | _) j μ
    exacts [haS j μ, (NNReal.coe_le_coe.2 (hca j μ)).trans (haS j μ)]
  have hs : HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) ↦ a) :=
    ⟨fun _ _ ↦ ⟨fun _ ↦ ha, fun _ ↦ haS⟩, by norm_num; linarith, hn⟩
  have hsub : w.IsRegularShiftedSystem ω S n (fun _ _ ↦ a) fun _ : Unit ↦ V 0 :=
    ⟨fun _ ↦ hloc 0, hs.2.1, fun P hp ↦ ⟨fun _ ↦ ha, fun _ ↦ haS, hn P hp, _,
      (uniform_sum_family_split (hpair P hp).1).1, fun i ↦ (hpair P hp).2 (.inl i)⟩⟩
  have hdrop := hRealPartFormula.drop hreg hRestricted hsub
    (fun P hp ↦ ⟨_, _, hpair P hp, (hi P hp).mono
      (fun _ _ e ↦ funext fun _ ↦ e) (fun _ _ e ↦ Prod.ext (funext fun _ ↦ congrArg Prod.fst e)
        (funext fun _ ↦ congrArg Prod.snd e))⟩)
    (by linarith [(regular_scale_numeric_bounds hreg.1).2.1]) (by linarith)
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
  have hRangeAddTwoLeGrid : R + 2 * 1 ≤ (R' : ℝ) := by simp [R', Nat.le_ceil]
  have hGridRangeLeAddThree : (R' : ℝ) ≤ R + 3 := by
    unfold R'
    push_cast
    linarith [Nat.ceil_lt_add_one hR0]
  choose z hfin hgrid hdegree happrox hmean_grid hshift using
    fun v ↦ exists_rational_slope_grid_approx w (hy v) one_pos hRangeAddTwoLeGrid
  have := Fin.pos_iff_nonempty.1 hk
  let nd := fun v ↦ IntegralMatrixNodes.firstRowKernelPoint (algebraMap (𝓞 L) L) (integralNodeMatrices v)
  have hnd (v) := IntegralMatrixNodes.first_row_form_at_kernel_point_eq_zero (algebraMap (𝓞 L) L) (integralNodeMatrices v)
  have hinj := IntegralMatrixNodes.injective_first_row_kernel_point hap
  let Z := z ∘ Function.invFun nd
  have hz (v) : Z (nd v) = z v := congrArg z (Function.leftInverse_invFun hinj v)
  simp only [mul_one, ← hz] at hfin hgrid hdegree hmean_grid hshift happrox
  have hzint (v) := RoundedConvolutionBounds.integral_slope_bound_of_unit_grid (hgrid v)
  let pt : OnePoint L := (0 : L)
  have hpt : PolynomialFiltrations.toRealCoordinates pt = (0, 1) := rfl
  have hoff_zero (v) : integralNodeMatrices v 0 0 * 0 + integralNodeMatrices v 0 1 * 1 ≠ 0 := by simpa using hoff v
  have hH1 : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
  have hhouse (i : ℤ) (hi : (↑|i| : ℝ) ≤ Hn) := (NumberField.house_intCast (K := L) i).le.trans hi
  have h0 := hhouse 0 (by simp)
  have h1 := hhouse 1 (by simpa using hH1)
  push_cast at h0 h1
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
  let roundedRadius := ⌈t * ρ₀⌉₊ + 2
  have hceil_lo : t * ρ₀ + 2 ≤ (roundedRadius : ℝ) := by simp [roundedRadius, Nat.le_ceil]
  have hceil_hi : (roundedRadius : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    unfold roundedRadius
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀), one_le_mul_of_one_le_of_one_le ht hrho]
  have hstep : ∀ a, (t' • u).step a = u.step (a / t) := ValuedFiltration.smul_filtration_step (show 0 < t' from ht0).ne' u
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
  refine ⟨F.centerBySlopeMoment, (Ext.IsRat.centerBySlopeMoment hfg hrange).mono (by linarith) (by rw [add_assoc] at hdeg ⊢; exact hdeg.trans (add_le_add hb hcost)), ?_⟩
  -- Exclude primes where a minor or an off-diagonal entry vanishes,
  -- then account for the local rounding defect.
  let pairs := (univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 ≠ p.2
  have hminor : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := exceptional_weight_finset_forall ω pairs _ _ fun nodePair hvw ↦ w.exceptional_weight_residue_vanishing hω (hap (mem_filter.1 hvw).2)
      (IntegralFrameHeightBounds.house_first_row_minor_le (hH _) (hH _)) hminor
  have hoff_good := exceptional_weight_finset_forall ω univ _ _ fun v _ ↦ w.exceptional_weight_residue_vanishing hω (hoff v) (hH v 0 1) hH1
  have hGridRadiusPos : (0 : ℝ) < R' := by linarith
  refine HasSmallExceptionalPrimeWeight.mono ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hm1 hoff_good) (w.exceptional_weight_of_local_weight_sum hω excess hnonneg hsum (show 0 < δ ^ 2 / (4 * k * R') by positivity))) ?_ ?_
  · have hkS : (k : ℝ) ≤ S := by nlinarith [mul_nonneg hIndexPos.le hR0]
    have hkR := hscale.trans hρ
    have hs1 : 1 ≤ S := by linarith
    have h3 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hs1 (by decide)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hs1 (by decide)
    refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) (show δ / 3 + δ / 3 + δ / 3 ≤ δ by linarith)
    · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply RoundedConvolutionBounds.defect_div_prime_weight_le_third hS hδ hΛ
      have hcard : (pairs.card : ℝ) ≤ S ^ 2 := (Nat.cast_le.mpr ((card_filter_le _ _).trans (by simp [sq]) : pairs.card ≤ k ^ 2)).trans (by push_cast; gcongr)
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
    rw [mul_assoc (4 : ℝ), mul_assoc (2 : ℝ)]
    apply IntegralFrameHeightBounds.weighted_defect_ratio_le_third hS hδ hΛ hp hkR (Nat.cast_nonneg _) hd
    have hD := hb.trans hB
    have hlog : 0 ≤ log (2 * Hn * k * (R' : ℝ)) := log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hk)) (by linarith))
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
    have hred : dist (w.reducedSubspaceHom P F) (projectiveConv (P : ℕ) (univ.image targetNodes) Z' s) ≤ δ := by
      rw [w.reduced_subspace_hom_eq_reduce hP, projective_conv_eq_rounded (P : ℕ) (univ.image targetNodes) Z' s fun x hx ↦ by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hx
        exact hz' v ▸ w.reduced_subspace_hom_preserves_level hP (hzint v)]
      have h := hdefect hP
      rw [lt_div_iff₀ (by positivity), mul_comm] at h
      exact le_of_sq_le_sq (hlocal.trans h.le) hδpos.le
    have hmass : totalValuation ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.reduced_subspace_hom_centered P]
    refine (dist_triangle _ (projectiveConv (P : ℕ) (univ.image targetNodes) target s).centerBySlopeMoment _).trans
      ((add_le_add (ValuedFiltration.centered_dist_le_dist hmass _ _) (Lift.dist_centered_eq_abs_mean hmass _).le).trans ?_)
    rw [degree_projective_conv, sum_image hinj.injOn]
    apply add_le_add_left
    refine (dist_triangle ..).trans ((add_le_add hred (dist_projective_conv_le (P : ℕ) _ Z' target s)).trans ?_)
    rw [sum_image hinj.injOn, add_comm δ]
    apply add_le_add_left
    rw [show 2 * (k : ℝ) = ∑ _ : Fin k, (2 : ℝ) by simp [mul_comm], ← sum_add_distrib]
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
  have hm j : Measurable (u · j) := (hom.1 j).coe_nnreal_real
  have ha μ : Antitone (u μ) :=
    antitone_nat_of_succ_le fun j ↦ NNReal.coe_le_coe.2 (hom.2.2.1 j μ)
  have hz μ j (hj : i₀ ≤ j) : u μ j = 0 := by simp [u, hom.2.2.2 j hj]
  have hs := (om 0 0).2.trans (hProfileLeScaleSubOne 0 0)
  let l := fun μ ↦ AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (u μ)
  let r := fun μ ↦ AdjacentProfileAveraging.forwardAverageProfile e (u μ)
  have hl i μ : l μ i ≤ S := by
    simpa using backward_average_le_weight_bound_add_one (hProfileLeScaleSubOne · μ) (hγ μ) he₀ hs i
  have hr i μ : r μ i ≤ S := by
    simpa using forward_average_le_weight_bound_add_one (hProfileLeScaleSubOne · μ) he₀ hs i
  refine ⟨ht.1, ht.2.1, fun P hp ↦ ⟨fun i ↦ ?_, fun i j μ ↦ ?_, (ht.2.2 P hp).2.2⟩⟩ <;> fin_cases i
  · refine bounded_profile_of_real_slices (g := l) (fun i ↦ ?_) hl
      (fun μ ↦ upper_theta_profile_antitone_step (ha μ))
      fun μ i hi ↦ upper_theta_profile_vanishes_past he₀ (hz μ) (by omega)
    unfold l AdjacentProfileAveraging.backwardAverageProfile finPredSaturating
    split_ifs <;> fun_prop
  · refine bounded_profile_of_real_slices (g := r) (fun i ↦ ?_) hr
      (fun μ ↦ lower_theta_profile_antitone_step (ha μ))
      fun μ i hi ↦ lower_theta_profile_vanishes_past he₀ (hz μ) (by omega)
    unfold r AdjacentProfileAveraging.forwardAverageProfile
    fun_prop
  · exact (coe_toNNReal' _).trans_le (max_le (hl j μ) (by linarith))
  · exact (coe_toNNReal' _).trans_le (max_le (hr j μ) (by linarith))

private theorem theta_step_overhead_le_pow_thirty {S G σ lam ρ₀ c : ℝ} (hS : 100 ≤ S) (hWitnessProperty : c ≤ S) (hG : 1 ≤ G)
    (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (hConstructionWitness : 1 ≤ lam) (hLambdaLeG : lam ≤ G) (hRadiusLowerForCost : 4 ≤ ρ₀)
    (hρ : ρ₀ ≤ 200 * S ^ 2) :
    2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hs : 0 < S := by linarith
  have h2 : 100 * S ≤ S ^ 2 := by nlinarith
  have h3 : 100 * S ^ 2 ≤ S ^ 3 := by nlinarith
  have := log_nonneg hG
  have := log_nonneg (by nlinarith : 1 ≤ 48 * lam * ρ₀)
  have : log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by
    rw [log_mul (by positivity) (by linarith), log_mul (by norm_num) (by linarith)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48), log_le_log (by linarith) hLambdaLeG, log_le_sub_one_of_pos (by linarith : 0 < ρ₀)]
  calc
    _ ≤ 2 * S * (2 * S ^ 5) + 40 * S * (4 * S ^ 3) * S ^ 2 + S * (17 * S ^ 3) * (202 * S ^ 2) := by gcongr <;> linarith [le_self_pow₀ (by linarith : 1 ≤ S) (by decide : 5 ≠ 0)]
    _ ≤ S ^ 30 := by nlinarith [pow_le_pow_left₀ (by norm_num) hS 24, pow_pos hs 6]

open Classical in
/-- Bounds on the proportion of bad choices and the average good loss yield a choice with controlled weighted loss. -/
private lemma exists_weighted_loss_le_of_average {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : PrimeWeightDistribution) (good : Θ → Nat.Primes → Prop)
    (loss : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ ↦ ¬ good θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if good θ P then loss θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if good θ P then loss θ P else K) ≤ (1 + K) * o := by
  by_contra! h
  have := sum_lt_sum_of_nonempty univ_nonempty fun θ _ ↦ h θ
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm, ← one_mul (_ * ((1 + K) * o)), ← ω.prime_weights_sum_one, sum_mul] at this
  refine not_lt.2 (sum_le_sum fun P hp ↦ ?_) this
  rw [← mul_sum, sum_ite, sum_const, nsmul_eq_mul, ω.prime_weights_sum_one]
  apply mul_le_mul_of_nonneg_left _ (ω.nonneg P)
  have he := (div_le_iff₀ (by positivity)).mp (h2 P hp)
  rw [← sum_filter] at he
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp (h1 P hp)) hK]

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
  have hSG := (le_self_pow₀ hS1 (by norm_num)).trans hpow50
  have hG1 := hS1.trans hSG
  obtain ⟨y, f, hy, hf_nonneg, hfsum, hf⟩ := h
  set radius := 40 * σ * (1 + log (σ * G ^ 2)) + 4 with hradius_def
  have : 0 ≤ log (σ * G ^ 2) := log_nonneg (by nlinarith)
  have hradius4 : 4 ≤ radius := by nlinarith
  have hradius :=
    ThetaStepEstimates.log_shift_radius_le_two_hundred_sq hHundredLeS hG1 hlogG hσ hSigmaFixesCompl
  have ht' := regular_shifted_system_theta_step w hDigitWeightMeasurable hγ he₀ hi₀ hom hProfileLeScaleSubOne ht
  obtain ⟨Θ, _, _, D, hD⟩ := hPrimaryStepRepresentation om hom (fun i μ ↦ by linarith [hProfileLeScaleSubOne i μ]) profile_gap_bounds hlip
  choose! E hE using fun P hp ↦ (hD P hp).2
  let K := S ^ 3 + radius + 5 + S ^ 2
  have hK0 : 0 ≤ K := by unfold K; positivity
  let loss θ P := dist ((D θ).projectiveNodeAverage P (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] (E P)))
    (w.toRationalShuktaData.assembleDigitBox P n ![backwardAverageProfile γ e om, forwardAverageProfile e om] (E P))
  obtain ⟨θ, hloss⟩ := exists_weighted_loss_le_of_average ω (fun θ ↦ (D θ).IsDiscriminantCoprimePrime)
    loss hK0 (fun P hp ↦ (hD P hp).1) (fun P hp ↦ (hE P hp).2)
  let nodes := D θ
  have ht1 := (one_le_pow₀ hS1).trans ht₀
  have ht0 : 0 < t₀ := by linarith
  have hlam : 0 < lam := by linarith
  have hkt := nodes.node_count_mul_step_eq_scale
  have hk0 : 0 < (nodes.k : ℝ) :=
    pos_of_mul_pos_left (hkt.trans_gt hlam) ht0.le
  have hk1 : 1 ≤ nodes.k := mod_cast hk0
  have hkG :=
    (le_mul_of_one_le_right hk0.le ht1).trans (hkt.trans_le hConstructionWitness)
  have hH1 : 1 ≤ Hn :=
    mod_cast (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe _)
      (fun h ↦ nodes.read ⟨0, hk1⟩ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))).trans (nodes.pi_house_le_bound ⟨0, hk1⟩ 0 1)
  obtain ⟨y', hy', hgood_steps⟩ := w.exists_rational_double_partition_steps hreg hkG hσ hSigmaFixesCompl
    nodes.discretized_realization_degree_bound nodes.secondNodeCorrection nodes.plus
    nodes.radial_norm_le_support_radius hy le_rfl hB
  set B' := B + 2 * w.fieldConstant * (σ + 1) + 40 * w.fieldConstant * (S ^ 3 + radius + 1) * log G with hBdef
  have htcoe := coe_toNNReal _ ht0.le
  let ℓ v := t₀.toNNReal • y' v
  have hscaled v := (hy' v).1.smul t₀.toNNReal
  have hStepsBetweenShifts v a := (hy' v).2.smul_filtration_step (toNNReal_pos.mpr ht0).ne' a
  simp only [htcoe] at hscaled hStepsBetweenShifts
  obtain ⟨hG3, hdelta, -, hheight, hrange, -⟩ := ThetaStepEstimates.shift_parameters_le_cube
    hHundredLeS hpow50 hlogG hσ hSigmaFixesCompl hScaledSizeComparison hk0.le hkG
    ht1 hkt hConstructionWitness hradius4 hradius hB₀ hB
  have hover := theta_step_overhead_le_pow_thirty hHundredLeS hfield hG1
    hlogG hσ hSigmaFixesCompl (ht1.trans hInitialStepLeLambda)
    hConstructionWitness hradius4 hradius
  have hdegree : lam * B' ≤ G ^ 3 := by
    have h50 : S ^ 30 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num)).trans hpow50
    have h100 := hHundredLeS.trans hSG
    have hlog : 0 ≤ log (48 * lam * radius) := log_nonneg (by nlinarith)
    have hcost : 0 ≤ w.fieldConstant * (S ^ 3 + 8 * radius) * log (48 * lam * radius) := by positivity
    rw [pow_succ', pow_two]
    exact (mul_le_mul_of_nonneg_left (show B' ≤ G * G by rw [hBdef]; nlinarith) hlam.le).trans (by gcongr)
  obtain ⟨w1, hw1, hgood_nodes⟩ := exists_rat_approx_of_projective_nodes w ω hG3 hsupport ((hfield.trans hSG).trans (le_self_pow₀ hG1 (by norm_num))) hdelta hk1 nodes.integralNodeMatrices nodes.det_eq
    (fun v v' hvv' ↦ sub_ne_zero.mpr (nodes.pairwise_distinct_directions hvv')) hH1 nodes.pi_house_le_bound hheight nodes.read hy ht1
    (by linarith) (y := ℓ) hscaled hStepsBetweenShifts hrange (by simpa [← mul_assoc, hkt] using hdegree)
    (by rw [← pow_mul]; exact (pow_le_pow_right₀ hG1 (by norm_num)).trans hpow1000)
  have hlam_inv : (↑lam.toNNReal⁻¹ : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, coe_toNNReal _ hlam.le]
  have hk' : (nodes.k : ℝ) = lam / t₀ := (eq_div_iff ht0.ne').2 hkt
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
  let c P := if nodes.IsDiscriminantCoprimePrime P then loss θ P else K
  have hpos P : 0 ≤ c P := ite_nonneg dist_nonneg hK0
  obtain ⟨havg, hbad, hscaled_err, hrange_le⟩ := ThetaStepEstimates.theta_step_error_bounds (k := (nodes.k : ℝ)) hHundredLeS hpow50 ho ht₀ hInitialStepLeLambda hk0.le
    hkG hradius4 hradius
  rw [show e' + 2 / S = e' + 1 / S + 1 / S by ring]
  refine w.valuation_witness_of_approx_reductions hreg ht' hw2 hrange_le E
    (fun P hp ↦ ⟨(hE P hp).1.1, fun i ↦ ((hE P hp).1.2 i).trans (by linarith [defect_nonneg S])⟩)
    (fun P ↦ add_nonneg (hf_nonneg P) (hpos P))
    (by linarith [one_div_le_one_div_of_le (by norm_num) hHundredLeS])
    (by simp only [mul_add, sum_add_distrib]; exact add_le_add hfsum (hloss.trans havg)) ?_
  refine HasSmallExceptionalPrimeWeight.mono ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hgood_steps hgood_nodes) hbad ?_
  rintro P hP ⟨h1, h2⟩
  have hSp := hsupport hP
  by_cases hcop : nodes.IsDiscriminantCoprimePrime P
  · set nd := nodes.chartTransformedFamily P
    have hinj := hcop.1
    let mm : (w.A.res P).M.F := w.toRationalShuktaData.assembleDigitBox P n ![om, om] (E P)
    let node v := t₀.toNNReal •
      ((mm ⊞₂ (w.A.res P).F (nodes.discretized_realization_degree_bound v)) ⊞₂
        (w.A.res P).F (nodes.secondNodeCorrection v))
    let z x := if h : ∃ v, nd v = x then node h.choose else 0
    have hz v : z (nd v) = node v := by
      have hex : ∃ i, nd i = nd v := ⟨v, rfl⟩
      simp only [z, dite_eq_left hex]
      exact congrArg node (hinj hex.choose_spec)
    have hconv := h2 hSp nd hinj (fun v ↦ by
      simp only [nd, ProjectiveNodeData.chartTransformedFamily, ShuktaAnalyticData.coordinateResidueOrZero, dif_pos hSp]
      exact IntegralMatrixNodes.first_row_form_at_kernel_point_eq_zero (w.ι P hSp) _) ((0 : primeFieldAlgClosure P) : OnePoint _) rfl z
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
        (by positivity)).trans ?_
      rw [hk']
      field_simp at hscaled_err ⊢
      linarith
    simp only [c, loss, ite_eq_left hcop]
    exact (dist_triangle _ _ _).trans ((add_le_add hmodel le_rfl).trans_eq (by ring))
  · simp only [c, loss, ite_eq_right hcop]
    have hu := (w.reduced_subspace_hom_mean_norm hSp w2).2.trans_le
      (hw2.range.radial_norm_le_support_radius w.W.mass).1
    have hm := w.regular_shifted_fiber_norm_le ht' hP (hE P hP).1.1
    exact (dist_triangle_right _ _ 0).trans ((add_le_add hu hm).trans
      ((le_add_of_nonneg_left (hf_nonneg P)).trans (le_add_of_nonneg_right (by positivity))))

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
  have hs : 0 < S := by linarith
  rw [show kernelPartitionFiltration W (commonRefinement F Q) = kernelPartitionFiltration W G by
    unfold kernelPartitionFiltration; rw [hk]]
  rw [hZ.H] at hH
  refine (dist_partition_le_of_mismatch_prob W hZ.1 (hU.comp fun x i ↦ dec i (x.1 i, x.2 i))
    ((Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le) ((Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le) (τ' := S⁻¹ ^ 19)
    (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))) ?_).trans
    (twice_entropy_error_le_inv_pow_six hS (by positivity) le_rfl (log_natCast_nonneg _) hH)
  refine (uniform_event_prob_mono fun _ ↦ Function.ne_iff.mp).trans ((FiniteEventUnion.fin_prob_exists_le_sum _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun i _ ↦ he i).trans ?_
  rw [card_univ, nsmul_eq_mul]
  exact IsSplitCodimOne.mul_quarter_defect_le_inv_pow_nineteen hS (Nat.cast_nonneg _) hc

private theorem entropy_basis {D : Type} [Fintype D] [DecidableEq D]
    {q : σ → ℕ} [∀ i, NeZero (q i)] {Z : DigitSampleSpace → (i : σ) → modularBasisCoordinates D (q i)}
    (hZ : IsLocallyUniform Z) {S : ℝ} (hs : 0 ≤ S)
    (hq : ∀ i, (Fintype.card D : ℝ) * Real.log (q i) ≤ S) (hc : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 := by
  rw [hZ.H, Fintype.card_pi, Nat.cast_prod, log_prod]
  exact (sum_le_card_nsmul _ _ S fun i _ ↦ by simp [modularBasisCoordinates, ZMod.card, log_pow, hq]).trans (by simp; nlinarith)
  simp [NeZero.ne]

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
  refine ShuktaAnalyticData.valuation_table_entry_of_lifted_witness hst' hsupport hu ?_
  let Y := fun i o ↦ translateModularCoords b (Z o i) (liftModularBasisVector b (X' o i))
  have hY : IsLocallyUniform fun o i ↦ Y i o :=
    (Indep.shearTransform hZ hind fun x ↦ Equiv.addRight fun i ↦
      reduceBasisCoords b (q i) (liftModularBasisVector b (x i))).1
  obtain ⟨y0, f0, hy0, hf0, hfe, hdist⟩ := h Y hY
  have hHZ := entropy_basis hZ hS0.le (fun i ↦ (hq i).1) hcard
  have hHX := entropy_basis hX hS0.le (fun i ↦ (hq' i).1) hcard
  obtain ⟨y, hy, hgood⟩ := w.exists_rat_approx_four_partition_boxes hreg hy0 hB hZ.1 hX.1 hHZ hHX
    ((entropy_le_of_fiber_imp hZ.1 hZI).trans hHZ) ((entropy_le_of_fiber_imp hX.1 hXI).trans hHX) hθ hTS.le
  choose! E hcodes using fun P (hp : P ∈ ω.S) ↦
    residue_codes β hS hp (hsupport hp) hqsum hu ⟨∅, fun _ _ _ ↦ rfl⟩ (indep_const_of_local hu.1)
  refine w.valuation_witness_of_approx_reductions hreg
    (split_mismatch_prob_le_ratio w (by linarith) hsupport hst' hqsum hu) hy le_rfl E
    (fun P hp ↦ PairedProfileSymmetry.modular_coupling_mono_tolerance (hcodes P hp).1 (by linarith))
    hf0 (by linarith) hfe (HasSmallExceptionalPrimeWeight.mono ω hgood le_rfl ?_)
  intro P hP hbox
  have hSp := hsupport hP
  have h7 := ω.seven_le_supported_prime P hP
  obtain ⟨⟨hE, hres⟩, -, Θ, _, Q, dec, hcode, hinj, hdec⟩ := hcodes P hP
  let F := fun o (i : σ) ↦ E P (.inl i) o
  let F' := fun o (i : σ) ↦ E P (.inr i) o
  let R := fun o (i : σ) ↦ Q (.inl i) o
  let R' := fun o (i : σ) ↦ Q (.inr i) o
  have hU : IsLocallyUniform (commonRefinement (commonRefinement F R) (commonRefinement F' R')) :=
    locally_uniform_comp_equiv hcode ((Equiv.sumPiEquivProdPi _).trans
      (Equiv.prodCongr (Equiv.arrowProdEquivProdArrow _ _ _) (Equiv.arrowProdEquivProdArrow _ _ _)))
  obtain ⟨hleft, hright, hi⟩ := locally_uniform_pair_iff.1 hU
  obtain ⟨hprof, hbound, hlog, E', hmodel⟩ :=
    (split_mismatch_prob_le_ratio w (β := β) (by linarith) hsupport ha hq hY).2.2 P hP
  -- A mismatch can come from the model, either decoder, or a carry.
  have hsumError (i) : uniformEventProb (fun o ↦ E' i o ≠ F o i + F' o i) ≤
      matrixDefectLogSum S + (matrixDefectLogSum S / 4 + matrixDefectLogSum S / 4 + S * matrixDefectLogSum S) := by
    have hw := prob_lift_translate_ne_add_le b (((locally_uniform_pi_iff (E := fun i o ↦ Z o i)).1 hZ).1 i)
      (t := fun o ↦ liftModularBasisVector b (X' o i))
      (hind.mono (fun _ _ e ↦ congrFun e i) fun _ _ e ↦ by rw [e]) (B := q' i)
      (fun o ↦ Finset.sup_le fun j _ ↦ by
        rw [basis_repr_lift_modular_vector, Int.natAbs_natCast]
        exact (ZMod.val_lt _).le)
    rw [mul_div_assoc] at hw
    refine (uniform_prob_ne_triangle _ (fun o ↦ w.readIndexedCoordinate P n (liftModularBasisVector b (Y i o))) _).trans
      (add_le_add (hmodel.2 i) (eventProb_le_add_of_covered
        (event_prob_or_le_add (hres (.inl i)) (hres (.inr i))) (hw.trans (mul_le_mul hreg.prime_window_upper_bound
          (ratio_le_matrix_defect_of_pow_gap hS0 (Nat.cast_pos.mpr (NeZero.pos _)) (hScaleGrowthBound i))
          (by positivity) hS0.le)) fun o hnot hcarry ↦ ?_))
    simp only [not_or, not_ne_iff] at hnot
    simp only [F, F', not_ne_iff, hnot.1, hnot.2, w.prime_power_residue_eq_tower_hom hSp]
    exact (map_add (w.primePowerResidueHom P hSp n) _ _).symm.trans (congrArg _ (not_not.mp hcarry).symm)
  have h1 : dist (w.reducedSubspaceHom P y0) (w.toRationalShuktaData.assembleDigitBox P n (a P)
      (fun i o ↦ F o i + F' o i)) ≤ f0 P + S⁻¹ ^ 4 :=
    (dist_triangle ..).trans (add_le_add (hdist P hP E' hmodel)
      ((w.toRationalShuktaData.dist_digit_box_le_of_mismatch_prob P hprof hbound hmodel.1
      (Indep.shearTransform (locally_uniform_fst_of_pair hright)
        (hi.mono (determined_by_pair_left F R) (determined_by_pair_left F' R')).symm Equiv.addLeft).1
      (by positivity) (by linarith) hsumError).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (sqrt_nonneg _)).trans
      (SplitEntropyBounds.scaled_entropy_error_le_inv_pow_four hS (by positivity) (by linarith) (by positivity) hlog))))
  have hT (i j μ) : a P i j μ ≤ T := (le_toNNReal_iff_coe_le hS0.le).2 (hbound i j μ)
  have h3 := w.toRationalShuktaData.dist_split_digits_le_of_prob_bounds P h7
    (θ := θ) hprof (fun i μ ↦ hT i 0 μ) hT hd hZ.1 hX.1 (determines_of_ker kZ.symm) hZI (determines_of_ker kX.symm) hXI hU
    (dist_decoded_partition _ hS hcard hZ hHZ hleft.1 (dec := fun i ↦ dec (.inl i))
      (fun i ↦ hinj _) (fun i ↦ hdec (.inl i)))
    (dist_decoded_partition _ hS hcard hX hHX hright.1 (dec := fun i ↦ dec (.inr i))
      (fun i ↦ hinj _) (fun i ↦ hdec (.inr i)))
    (f := fun i z ↦ w.readIndexedCoordinate P n (liftModularBasisVector b (z i))) (f' := fun i z ↦ w.readIndexedCoordinate P n (liftModularBasisVector b (z i)))
    (τ' := matrixDefectLogSum S / 4) (by positivity) (by linarith) (fun i ↦ hres (.inl i)) (fun i ↦ hres (.inr i))
  rw [hTS] at h3
  rw [w.toRationalShuktaData.assemble_digit_box_sum_index P h7 (hst'.1 P hP).1 hE]
  exact le_trans ((dist_triangle4 ..).trans (add_le_add (add_le_add hbox
    (dist_box_right (dist_box_right (dist_box_right (dist_box_right h1 _) _) _) _)) (h3.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (entropy_budget hS hcard hlog (by positivity) (by linarith))
      (by norm_num)))))) (card_mul_inv_T_pow_five_le hS θ.2 hθ)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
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
    bound) hsg
  have hc := hreg.field_constant_le_scale w
  have : S ≤ S ^ 3 := by
    bound
  have hg : 1 ≤ G := by linarith
  have := inv_le_one_of_one_le₀ hg

  choose y f hy hf hfe H using h
  choose x g hx hg' hge K using h'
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
  bound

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
  bound

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.joinVal {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L}
    (ha : ∀ i ∈ s, w.IsRegularShiftedSystem ω S n (a i) V) (hsum : w.IsRegularShiftedSystem ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ}
    (hB : ∀ i ∈ s, B i ≤ G) (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1)
    (h : ∀ i ∈ s, w.HasCubicRadiusDigitLift ω S n (a i) V (B i) (e i)) :
    w.HasCubicRadiusDigitLift ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  choose hS hsg hl hL using hreg.1
  have h3 : S ^ 3 ≤ G := le_trans (by
    bound) hsg
  have hc := hreg.field_constant_le_scale w
  have : S ≤ S ^ 3 := by
    bound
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


private theorem prime_weight_support_nonempty {ω : PrimeWeightDistribution} : ω.S.Nonempty := by
  by_contra! h
  simpa [h] using ω.prime_weights_sum_one

private theorem uniform_comp_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) (e : Γ ≃ Δ) :
    IsLocallyUniform fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by aesop⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    aesop
  rw [h1, hp, Fintype.card_congr e]

private theorem bounded_decreasing_profile_min_const_aux {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  aesop

private theorem bounded_decreasing_profile_sub_const {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  aesop

private theorem admissible_profiles_sum_elim {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : HasBoundedPrimeDigitProfiles ω S n x)
    (hy : HasBoundedPrimeDigitProfiles ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (x P) (y P) := by
  simp_all [HasBoundedPrimeDigitProfiles]

private theorem admissible_profiles_min_const {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasBoundedPrimeDigitProfiles ω S n a) (θ : ℝ≥0) : HasBoundedPrimeDigitProfiles ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => bounded_decreasing_profile_min_const_aux ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

private theorem admissible_profiles_tsub_const {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasBoundedPrimeDigitProfiles ω S n a) (θ : ℝ≥0) : HasBoundedPrimeDigitProfiles ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => bounded_decreasing_profile_sub_const ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

private theorem shift_data_sum_elim {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : w.ShiftData ω S n q) (hq' : w.ShiftData ω S n q') : w.ShiftData ω S n (Sum.elim q q') := by grind [ShuktaAnalyticData.ShiftData]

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

private theorem valuation_scale_bounds_of_regular {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hG := hreg.1.2.1
  exact ⟨hS, (pow_le_pow_right₀ hS (by norm_num)).trans hG, by bound,
    (by positivity : (0 : ℝ) ≤ S ^ 50).trans hG⟩

theorem ShuktaAnalyticData.HasValuationTableEntry.shiftedProjection {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ShiftData ω S n q)
    (hModulusDominatesPrimePowers : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) :
    w.HasValuationTableEntry ω S n (fun P α i μ => min (a P α i μ) θ) β q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hAbsorbIntoPowThirty, hS', hRequiredSideCondition⟩ := valuation_scale_bounds_of_regular hreg
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := prime_weight_support_nonempty
  have hScalePowerLowerBound : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have hSmallerModulusPrimeBound : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have hPositiveMargin := hModulusDominatesPrimePowers α P hP
    have hPrimePowerComparison : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
    have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have hLocalDivisibility : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ hScalePowerLowerBound]
      nlinarith
    nlinarith
  have hSmallerModuliPos : ∀ α, (0 : ℝ) < q' α := fun α => by
    have hpos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    exact lt_of_lt_of_le (by positivity) (hSmallerModulusPrimeBound α P₀ hP₀)
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := hSmallerModuliPos α
                                                      simp_all⟩
  have hScaleGrowthBound := fun α =>
    (le_div_iff₀ hScalePowerLowerBound).mp (Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity))
  have hq' : w.ShiftData ω S n q' := fun α => by
    refine ⟨?_, hSmallerModulusPrimeBound α⟩
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hSmallerModuliPos α) (by
      have := hScaleGrowthBound α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (hSmallerModuliPos α).le (one_le_pow₀ hS1)
      linarith)) (Nat.cast_nonneg _)).trans (hq α).1
  have hst := admissible_profiles_sum_elim (admissible_profiles_min_const ha θ) (admissible_profiles_tsub_const ha θ) (by linarith)
  have hd := ShuktaAnalyticData.HasValuationTableEntry.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (shift_data_sum_elim hq hq') (by linarith) (by linarith) (ShuktaAnalyticData.HasValuationTableEntry.split hreg ha hσ hq hq' hScaleGrowthBound hθ (by linarith) (by linarith) h)
  grind

theorem ShuktaAnalyticData.HasValuationTableEntry.restrictToDigitInterval {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.ShiftData ω S n q) (hq' : w.ShiftData ω S n q') (hScaleGrowthBound : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) :
    w.HasValuationTableEntry ω S n (fun P α i μ => a P α i μ - θ) β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hAbsorbIntoPowThirty, hS', hRequiredSideCondition⟩ := valuation_scale_bounds_of_regular hreg
  have hd := ShuktaAnalyticData.HasValuationTableEntry.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) (admissible_profiles_sum_elim (admissible_profiles_tsub_const ha θ) (admissible_profiles_min_const ha θ) (by linarith))
    (shift_data_sum_elim hq' hq) (by linarith) (by linarith) (valuation_entry_sum_swap (admissible_profiles_sum_elim (admissible_profiles_min_const ha θ) (admissible_profiles_tsub_const ha θ) (by linarith)) (ShuktaAnalyticData.HasValuationTableEntry.split hreg ha hσ hq hq' hScaleGrowthBound hθ (by linarith) (by linarith) h))
  grind

theorem ShuktaAnalyticData.HasValuationTableEntry.exists_three_step_width_amplification {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.ShiftData ω S n q) (hq' : w.ShiftData ω S n q') (hScaleGrowthBound : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.HasValuationTableEntry ω S n a β q B e) : w.HasValuationTableEntry ω S n a β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := ShuktaAnalyticData.HasValuationTableEntry.restrictToDigitInterval hreg ha hσ hq hq' hScaleGrowthBound (θ := 0) (by rw [NNReal.coe_zero]
                                                                                                                                linarith) hB he h
  simp_all


theorem ShuktaAnalyticData.HasValuationTableEntry.add {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a)
    (hb : HasBoundedPrimeDigitProfiles ω S n b) (hab : HasBoundedPrimeDigitProfiles ω S n (a + b)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ShiftData ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (hBasisEmbeddingOrPos : e' ≤ 1)
    (h : w.HasValuationTableEntry ω S n a β q B e) (h' : w.HasValuationTableEntry ω S n b β q B' e') :
    w.HasValuationTableEntry ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact ShuktaAnalyticData.HasCubicRadiusDigitLift.add hreg (split_mismatch_prob_le_ratio w hS hreg.2.1 ha hq hX) (split_mismatch_prob_le_ratio w hS hreg.2.1 hb hq hX)
    (split_mismatch_prob_le_ratio w hS hreg.2.1 hab hq hX) hB hB' he hBasisEmbeddingOrPos (h X hX) (h' X hX)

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
  have tl : t ≤ lam := by nlinarith
  have l0 := t0.trans_le tl
  have sl := st.trans tl
  have l1 := p1.trans sl
  have sY := sl.trans ((le_self_pow₀ l1 (by omega)).trans ly)
  have y1 := p1.trans sY
  obtain ⟨P, hP⟩ : ω.S.Nonempty := prime_weight_support_nonempty
  have logBounds p (hp : p ∈ ω.S) : (n : ℝ) * log p ≤ z ∧ 20 * log S ≤ z := by
    have p0 := mod_cast p.2.pos
    have h := (log_le_log (by positivity) ((qd ()).2 p hp)).trans qz
    simp (disch := positivity) [log_mul] at h
    constructor <;> linarith only [h, show 0 ≤ log 4 by positivity, log_nonneg s1,
      show 0 ≤ (n : ℝ) * log p by positivity]
  have yp : (Y : ℝ) ≤ P := mod_cast (short.exists_short_interval_prime_support w P hP).1.le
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
  have d0 : 0 ≤ d := by positivity
  have deg := w.uniform_field_degree_estimates
  have dl := ThetaDegreeBounds.dim_mul_log_modulus_le_half_scale d0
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
  have e1 : e ≤ 1 := by bound
  have meas := measurable_step_weight t lam
  have weight := step_weight_le_one2 (t := t) l0
  have bounded r {m} (hm : B ≤ m := by omega) : IsBoundedDecreasingDigitProfile m (a r) :=
    ThetaIterationBounds.theta_iterate_bounded_digit_profile meas weight (by omega) r hm
  have depth p (hp : p ∈ ω.S) : (n : ℝ) * log p ≤ S :=
    by grind
  have N1 : (1 : ℝ) ≤ N := mod_cast N0
  have N4 : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have castN {r} (hr : r ≤ N) : (r : ℝ) ≤ N := mod_cast hr
  have small {r} (hr : r ≤ N) i μ : (a r i μ : ℝ) ≤ S - 1 := by
    linarith only [theta_profile_le_quarter_iterations weight e0 r i μ, castN hr, N4, N1]
  have c1 : 1 ≤ w.fieldConstant := by linarith [deg.hundred]
  let U := min T S
  have u2 : 2 ≤ U := by grind
  have costMin :=
    ThetaDegreeBounds.total_degree_cost_le N1 s100 ((one_le_pow₀ s1).trans sg) u2
      (le_min Ts (by grind)) (le_min Tg gs)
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
        (by norm_num [log_pow]
            linarith) meas weight e0 e1
        cut (bounded r le_rfl) (small hr.le) (theta_profile_le_succ_add_pos_part γ e0 r)
        (fun i _ _ hμ hν => (theta_profile_log_lipschitz t0 tl e0 r i hμ hν).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))) (⟨R.1, by simp
                                                                               linarith, fun p hp => ⟨
            fun i => by fin_cases i <;> exact bounded r,
            fun i j μ => by fin_cases i <;> exact (small hr.le j μ).trans (by linarith),
            depth p hp, (R.2.2.2 p hp).imp fun _ h => h.1⟩⟩)
        hb hG (hf.trans ((div_le_iff₀ s0).2 (by linarith))) h)
  case cost_pos =>
    bound
  case budget => linarith only [cG, pow_pos s0 30]
  have entries := iter.exists_three_step_width_amplification reg
    (admissible_const_unit_profile (bounded N) (fun i μ => (small le_rfl i μ).trans (by linarith)) s1 depth)
    (by simp
        linarith)
    (fun _ => ⟨by linarith, fun p hp => ((qd ()).2 p hp).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ s1)).trans enlarged)⟩)
    qd (fun _ => enlarged) (by linarith only [cG, pow_pos s0 30])
    (by bound)
  rw [theta_profile_eq_of_step_div (mod_cast k1) l0 e0 N, kt]
  refine fun X hX => (entries X hX).mono (cost29.trans ?_) ?_
  · grw [show U ≤ T from min_le_left _ _]
    gcongr <;> first | omega | linarith
  · rw [← add_div]
    bound

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
end
