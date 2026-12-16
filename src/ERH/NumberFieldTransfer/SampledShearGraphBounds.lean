module

public import ERH.Amplification.SplitPrimeSampling
public import ERH.Amplification.GaloisThetaWitnesses
public import ERH.Amplification.NodePairingErrorBounds
public import ERH.Amplification.FrobeniusProjectiveDerivativeBounds
public import ERH.Amplification.TwistedCarryPairingBounds

/-! Constructs sampled shear graphs from integral residue nodes and proves kernel norm, random tuple failure, approximation, and prime-system mixing bounds. -/

section
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

structure CertificateTransfer {p : ℕ} [Fact p.Prime] (W : PrimeFiberFilteredSystem p) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (I₀ : Finset RichIndex)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → DigitSampleSpace → ℤ) : Prop where
  endpoint_family_nonempty : Nonempty Θ
  edge_family_nonempty : Nonempty J
  eq_of_matching_invariants : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (PrimePowerShearEdge W n (sl (a j)) firstDigitInput secondDigitInput I₀ (Lv (a j)) (Lv (a' j)) η)
  endpointBounds : ∀ θ, ∃ (v : ℤ) (L' : DigitSampleSpace → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ (Lv (ν θ)) L' η) ∨ Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ ↦ ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  label_partition_norm_le : ∀ l, radialNorm (kernelPartitionFiltration W (Lv l)) ≤ M
  endpoint_lift_at_prime_power : ∀ θ, ∃ (v : ℤ) (L' : DigitSampleSpace → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L' (Lv (ν θ)) η))

/-- An injective partial encoding with controlled disagreement and exceptional mass yields a prime-power shear edge. -/
theorem exists_shear_edge_of_partial_encoding {p : ℕ} [Fact p.Prime] (W : PrimeFiberFilteredSystem p) {n : ℕ} {I₀ : Finset RichIndex} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)}
    (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {ExceptionalInteractionIndex : Set ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))} (hφ : Set.InjOn φ ExceptionalInteractionIndex)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))))
    (ℓ localPrime : ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (hUniformFamilyEstimate : Function.Injective dec) (hℓ : ∀ x ∈ ExceptionalInteractionIndex, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (hAuxiliaryConstraint : ∀ x ∈ ExceptionalInteractionIndex, localPrime x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ₀)
    (hCoordinateApproximation : uniformEventProb (fun o ↦ (firstDigitInput o, secondDigitInput o) ≠ ((((φ (restrictDigitCoordinates I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (restrictDigitCoordinates I₀ o)).2.1, (φ (restrictDigitCoordinates I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * uniformEventProb (fun o ↦ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) ≤ 1) :
    Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ (fun o ↦ ℓ (restrictDigitCoordinates I₀ o)) (fun o ↦ localPrime (restrictDigitCoordinates I₀ o))
      (2 * entropyMismatchRadius (4 * τ₀ + 2 * uniformEventProb (fun o ↦ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex))
        (Real.log (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))) + 2))) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t ↦ (appendPrimeDigit p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_prod, ZMod.card]; ring⟩
    rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
    simp only [G, Prod.mk.injEq] at h
    have := @append_prime_digit_injective p n _ (x, d) (x₂, d₂) h.1
    simp_all
  let hResultingRelation := Equiv.ofBijective G hG
  obtain ⟨V, hAuxiliaryConstructionDef⟩ : ∃ V, V = fun o ↦ hResultingRelation.symm (φ (restrictDigitCoordinates I₀ o)) := ⟨_, rfl⟩
  have hConditionalOutputEqResidue : ∀ o, G (V o) = φ (restrictDigitCoordinates I₀ o) := by
    intro o
    rw [hAuxiliaryConstructionDef]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' := (Fintype.card_congr hResultingRelation).trans_le hc
  have hJointReferenceLocal : Loc V := by
    rw [hAuxiliaryConstructionDef]
    exact (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀).comp fun x ↦ hResultingRelation.symm (φ x)
  have hBaseShearedPairUniform :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hDualEntire
      ⟨fun first_second_ne ↦ (first_second_ne.1 + (v : ZMod (p ^ n)) * first_second_ne.2, first_second_ne.2), fun first_second_ne ↦ (first_second_ne.1 - (v : ZMod (p ^ n)) * first_second_ne.2, first_second_ne.2),
        fun first_second_ne ↦ by simp, fun first_second_ne ↦ by simp⟩
  have h0 : uniformEventProb (fun o ↦ (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (DigitProbability.uniform_event_prob_mono ?_) hCoordinateApproximation
    intro o hSideCondition heq
    apply hSideCondition
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 := (congrArg Prod.fst (hConditionalOutputEqResidue o)).symm
    have g2 := (congrArg (fun t ↦ t.2.1) (hConditionalOutputEqResidue o)).symm
    refine Prod.ext ?_ ?_
    · show firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o = (V o).1.1
      rw [ha, hb, g1, reduce_append_prime_digit]
      ring
    aesop
  obtain ⟨Z, integerNodeProjectiveConv, hCombinedProfilePairing⟩ := exists_uniform_second_of_event_bound hJointReferenceLocal (by
    intro A
    rw [hAuxiliaryConstructionDef]
    exact pushforward_prob_le_uniform_add_bad (locally_uniform_restrict_digits I₀) (fun x ↦ hResultingRelation.symm (φ x)) (hResultingRelation.symm.injective.comp_injOn hφ) hc' A) hBaseShearedPairUniform h0
  obtain ⟨e, he, hUniformExtensionIndep⟩ := exists_uniform_indep_of_local (ZMod p) integerNodeProjectiveConv.1
  have hShearedCoordinatesAndNoiseUniform : IsLocallyUniform (commonRefinement (commonRefinement (fun o ↦ (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o)) Z) e) :=
    locally_uniform_pair_iff.2 ⟨integerNodeProjectiveConv, he, hUniformExtensionIndep.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t ↦ (appendPrimeDigit p n t.1.1.1 t.1.2.1, appendPrimeDigit p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_prod, ZMod.card]; ring⟩
    rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
    simp only [F, Prod.mk.injEq] at h
    have := @append_prime_digit_injective p n _ (x, d) (x₂, d₂) h.1
    have := @append_prime_digit_injective p n _ (y, d') (y₂, d₂') h.2.1
    simp_all
  have hEdgeJointUniform := DigitProbabilityLemmas.locally_uniform_comp_equiv hShearedCoordinatesAndNoiseUniform (Equiv.ofBijective F hF)
  have key : ∀ A : DigitSampleSpace → Prop, (∀ o, (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) = (V o).1 → Z o = (V o).2 →
      restrictDigitCoordinates I₀ o ∈ ExceptionalInteractionIndex → ¬ A o) → uniformEventProb A ≤ 4 * τ₀ + 2 * uniformEventProb (fun o ↦ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
    intro A hA
    have s1 : uniformEventProb A ≤ uniformEventProb (fun o ↦ (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) ≠ (V o).1) +
        uniformEventProb (fun o ↦ Z o ≠ (V o).2 ∨ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
      refine DigitProbability.eventProb_le_add_of_covered ?_
      simp_all
    have s2 : uniformEventProb (fun o ↦ Z o ≠ (V o).2 ∨ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) ≤
        uniformEventProb (fun o ↦ Z o ≠ (V o).2) + uniformEventProb (fun o ↦ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
      refine DigitProbability.eventProb_le_add_of_covered ?_
      simp_all
    linarith
  have hDecodeLiftOfAgreement : ∀ o, (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) = (V o).1 → Z o = (V o).2 →
      (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1, secondDigitInput o, (Z o).2.1, (Z o).2.2) =
        φ (restrictDigitCoordinates I₀ o) := by
    grind
  have hτ' : 0 ≤ 4 * τ₀ + 2 * uniformEventProb (fun o ↦ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
    linarith [DigitProbability.uniform_event_prob_nonneg (fun o ↦ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex)]
  have log_node_abs_le_sq : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))) + 2 := by
    intro k hk
    have := Real.log_natCast_nonneg (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))))
    rcases Nat.eq_zero_or_pos k with rfl | hIndexPos
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · linarith [Real.log_le_log (by exact_mod_cast hIndexPos) (Nat.cast_le.mpr hk)]
  have r₀ := Classical.arbitrary ρ'
  have hDecodedAlphabetCardLe : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' ↦ (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    grind
  have hDecoderEntropyBound : ∀ f : ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))) + 2 :=
    by grind
  refine ⟨{
    ρ := ρ'
    E₁ := fun o ↦ appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1
    E₂ := fun o ↦ appendPrimeDigit p n (secondDigitInput o) (e o)
    R := fun o ↦ (Z o).2.1
    R' := fun o ↦ (Z o).2.2
    unitIntervalMeasure := hEdgeJointUniform
    triple_residue_compat := fun o ↦ reduce_append_prime_digit _ _
    triple_support_relation := fun o ↦ reduce_append_prime_digit _ _
    first_label_factors_through_support := fun o o' h ↦ congrArg ℓ h
    second_label_factors_through_support := fun o o' h ↦ congrArg localPrime h
    tendsto_of_approximation := ?_
    opposite_approx_dist_le := ?_
    joint_partition_dist_le := ?_ }⟩
  · refine partition_dist_le_of_two_predictors W (show Loc fun o ↦ ℓ (restrictDigitCoordinates I₀ o) from (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀).comp ℓ)
      (DigitProbability.loc_map_pair hShearedCoordinatesAndNoiseUniform.1 (DigitProbability.local_const_variable ()) fun t _ ↦ (appendPrimeDigit p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o ↦ Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ ↦ Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hDecoderEntropyBound ℓ) (log_node_abs_le_sq _ (by rw [Finset.card_univ]; exact hDecodedAlphabetCardLe))
    · grind
    · intro o hA hB hG hSideCondition
      apply hSideCondition
      have h1 : ℓ (restrictDigitCoordinates I₀ o) = dec (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1, (Z o).2.1) := by
        grind
      rw [h1, Function.leftInverse_invFun hUniformFamilyEstimate]
  · refine partition_dist_le_of_two_predictors W ((DigitProbabilityLemmas.local_restrict_digit_coordinates I₀).comp localPrime)
      (DigitProbability.loc_map_pair hShearedCoordinatesAndNoiseUniform.1 (DigitProbability.local_const_variable ()) fun t _ ↦ (appendPrimeDigit p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image localPrime) Finset.univ
      (fun o ↦ Finset.mem_image_of_mem localPrime (Finset.mem_univ _)) (fun _ ↦ Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hDecoderEntropyBound localPrime) (log_node_abs_le_sq _ (by rw [Finset.card_univ]; exact hDecodedAlphabetCardLe))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n (secondDigitInput o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((secondDigitInput o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [mul_prime_append_digit_eq (Y := ((secondDigitInput o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : localPrime (restrictDigitCoordinates I₀ o) = dec (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n (secondDigitInput o) (e o), (Z o).2.2) := by
        rw [hAuxiliaryConstraint _ hG, ← hDecodeLiftOfAgreement o hA hB, hm]
      intro hSideCondition
      apply hSideCondition
    · exact h1
    · show _ = Function.invFun dec (localPrime (restrictDigitCoordinates I₀ o))
      rw [h1, Function.leftInverse_invFun hUniformFamilyEstimate]
  · refine partition_dist_le_of_two_predictors W (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀)
      (DigitProbability.loc_map_pair hShearedCoordinatesAndNoiseUniform.1 hDualEntire.1 fun t e' ↦ (appendPrimeDigit p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ ExceptionalInteractionIndex) φ Finset.univ Finset.univ
      (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (log_node_abs_le_sq _ (by rw [Finset.card_univ])) (log_node_abs_le_sq _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG hSideCondition
      apply hSideCondition
      have hx := hDecodeLiftOfAgreement o hA hB
      show _ = Function.invFunOn φ ExceptionalInteractionIndex
        (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1, secondDigitInput o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG hSideCondition
      exact hSideCondition (hDecodeLiftOfAgreement o hA hB)


variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}

open Classical in
def finiteResidueNodes {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p ↦ (c : OnePoint (ZMod p))

def admissibleResidueClasses (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (PrimeFieldClosure p)) :=
  {s | ∃ c : ZMod p, s = primePointEmbedding (K := PrimeFieldClosure p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def residueClassAtSample (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup DigitRenamingGroup) (x : Θ × G) : OnePoint (PrimeFieldClosure p) :=
  primePointEmbedding (K := PrimeFieldClosure p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def sampleStepFiltration (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset RichIndex)
    (G : Subgroup DigitRenamingGroup) {Θ : Type} (lv : Θ → DigitSampleSpace → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : DigitRenamingGroup) • digitSupportComplement W I₀))

/-- Collects the profile estimates, labeled shear lifts, and projection bounds needed for the random tuple argument. -/
structure ShearGraphEstimateData (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset RichIndex) (G : Subgroup DigitRenamingGroup) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → DigitSampleSpace → ℤ)
    (ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ) where
  hw : HasExplicitDigitIntervalCriteria
  hyps : HasShiftProfileConditions t lam e S k i₀ n om
  unitIntervalMeasure : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)
  T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om (finiteResidueNodes N') ε₁ δ'
  base_error_le_comparison_error : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  support_partition_norm_add_one_le : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin (S + n + 2)
  lifts : CertificateTransfer W n firstDigitInput secondDigitInput I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
  three_le_node_count : 3 ≤ k
  node_count_mul_scale_le_prime : k * t ≤ p
  hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀
  hpr : ∀ s : ZMod p, dist (Lift.projectSubgroupFixedPoints G (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀))
    (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀)) ≤ stabilityMargin
  hη : 0 ≤ η
  support_error_nonneg : 0 ≤ stabilityMargin
  combined_error_le_total_sq : stabilityMargin + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  total_error_nonneg : 0 ≤ δ
  base_error_nonneg : 0 ≤ δ'
  window_error_nonneg : 0 ≤ ζ


open Filter in
/-- For sufficiently large auxiliary support, local couplings and labeled shear lifts provide the required graph estimate data. -/
theorem eventually_exists_shear_graph_data (exteriorLabel : FiltrationMatrixInput D) (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {I₀ : Finset RichIndex} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hU : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {V : Fin 2 → DigitSampleSpace → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set RichIndex)) {τ₀ : ℝ} (prime_power_error_le_tau_eighth : IsApproximateUniformResidueFamily τ₀ ![firstDigitInput, secondDigitInput] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → DigitSampleSpace → ℤ} {η δ ζ ρ : ℝ} (hL : CertificateTransfer W n firstDigitInput secondDigitInput I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (hProfilePairingLower : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (window_error_nonneg : 0 ≤ ζ) (three_le_node_count : 3 ≤ k) (node_count_mul_scale_le_prime : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (support_error_nonneg : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (combined_error_le_total_sq : δ ^ 2 / 4 + 2 * η + TripleWindowEstimates.reciprocalBlockError S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (total_error_nonneg : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.projectionAuxiliary (restrictDigitCoordinates I₀) I)],
      Nonempty (ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ (Lift.projectionAuxiliary (restrictDigitCoordinates I₀) I) N' ν a a' sl Lv
        (TripleWindowEstimates.reciprocalBlockError S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have hIndexPos : (0 : ℝ) < k := by positivity
  have hLocalShearApproxFromCoupling := local_shear_approx_of_coupling exteriorLabel hV prime_power_error_le_tau_eighth hτ (by positivity : (0 : ℝ) ≤ S + n + 2)
  have hFintypeCardFormula : (finiteResidueNodes N').card = k := by
    classical
    unfold finiteResidueNodes
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    simp_all
  obtain ⟨T⟩ := exists_node_comparison_data (exteriorLabel := exteriorLabel) hw h hU (N' := finiteResidueNodes N') (by omega) (by positivity : (0 : ℝ) < 1 / k) hS hn hnp le_rfl ht
  have eT : 10 * S ^ 2 * (((finiteResidueNodes N').card : ℝ)⁻¹ + 1 / k) = TripleWindowEstimates.reciprocalBlockError S k := by
    aesop
  rw [eT] at T
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
  have hki := inv_nonneg.2 hIndexPos.le
  exact (eventually_all.2 fun s : ZMod p ↦ Lift.finite_stabilizer_project_eventually_le (DigitProbabilityLemmas.local_restrict_digit_coordinates _) _ (by positivity)).mono fun I hI ↦
    ⟨⟨hw, h, hU, T, by simp [TripleWindowEstimates.reciprocalBlockError, one_div]; nlinarith, hS, hn, hnp, le_rfl, hProfilePairingLower, ht,
      fun a c ha hc ha' hc' v ↦ (hLocalShearApproxFromCoupling a c ha hc ha' hc' v).mono support_error_nonneg, hL, hcard, hζ, three_le_node_count,
      node_count_mul_scale_le_prime, fun g hg ↦ hg.1, hI, hη, by positivity, combined_error_le_total_sq, hδ1, total_error_nonneg.le, by positivity, window_error_nonneg⟩⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open scoped NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace AnalyticSupportNorms

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Enlarging the auxiliary window costs at most the basis cardinality times the original log size plus a constant. -/
theorem log_enlarged_window_le (w : ShuktaAnalyticData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have key : Real.log ((Y : ℝ) * w.tripleFiberCard Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.tripleFiberCard Y N') with h0 | hpos
    · have hReindexedWeightCondition : (Y : ℝ) * w.tripleFiberCard Y N' = 0 := by exact_mod_cast h0
      rw [hReindexedWeightCondition, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast Nat.mul_pos (by omega) (by omega)))
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast (by
    unfold ShuktaAnalyticData.tripleFiberCard
    exact Nat.mul_div_le _ _)
  linarith

theorem two_le_triple_fiber_card (w : ShuktaAnalyticData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.tripleFiberCard Y N' := by
  unfold ShuktaAnalyticData.tripleFiberCard
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.card_basis_index_pos).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := by bound
  nlinarith

end AnalyticSupportNorms
namespace NodeHeightBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ}
  (T : w.TripleDivisorWitness ω Y ζ)


theorem basis_repr_sampling_box_point (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [ShuktaAnalyticData.basisSamplingBoxPoint, Module.Basis.repr_sum_self]

theorem house_grid_basis_element_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.fieldConstant) :
    NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ w.fieldConstant * (Fintype.card w.D * H') := by
  refine (w.uniform_field_degree_estimates.house β (w.basisSamplingBoxPoint β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [basis_repr_sampling_box_point]
        have hj := (j c).isLt
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem house_scaled_grid_basis_element_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.fieldConstant)
    (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant) :
    NumberField.house ((T.m₀ : L) * (w.basisSamplingBoxPoint β j : L)) ≤ w.fieldConstant ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  calc (T.m₀ : ℝ) * NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L)
        ≤ w.fieldConstant * (w.fieldConstant * (Fintype.card w.D * H')) := mul_le_mul T.divisor_multiplier_le_field_constant (house_grid_basis_element_le (w := w) β j hc) (NumberField.house_nonneg _) hc
    _ ≤ w.fieldConstant * (w.fieldConstant * (w.fieldConstant * H')) := by gcongr
    _ = w.fieldConstant ^ 3 * H' := by ring

theorem house_window_shift_le : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.fieldConstant * w.idealNormRoot Y := (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ (T.emb φ).2

theorem node_value_eq_flag_shift_add_grid (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.basisSamplingBoxPoint β b.2 : L) := by
  aesop

end NodeHeightBounds

namespace ProjectiveNodeScaling

open Classical in
/-- Scaling all finite node coordinates by the same nonzero factor leaves convolution at zero unchanged. -/
theorem projective_conv_zero_scale_nodes {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    projectiveConv p (Finset.univ.image fun j ↦ ((κ * c j : K) : OnePoint K))
        (fun v ↦ if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      projectiveConv p (Finset.univ.image fun j ↦ ((c j : K) : OnePoint K))
        (fun v ↦ if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp_all)
  have hDigitWeightMeasurable : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, hDigitWeightMeasurable]
    simp
  rw [← (projective_conv_gl_action (p := p) (N := Finset.univ.image fun j ↦ ((c j : K) : OnePoint K))
    (z := fun v ↦ if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ), hγ, mul_zero]
  have hN : (Finset.univ.image fun j ↦ ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j ↦ ((κ * c j : K) : OnePoint K) := by
    aesop
  rw [hN]
  apply projective_conv_congr_nodes
  intro v statusFlagWeight
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 statusFlagWeight
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp_all

end ProjectiveNodeScaling

namespace ShearEdgeConstruction

theorem prime_mul_lift_reduction_eq (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  grind

theorem reduce_shear_sub_cancel (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd := pow_dvd_pow p (Nat.le_succ n)
  simp_all

end ShearEdgeConstruction

namespace GridEndpointBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_sub_le_add_house (a b : 𝓞 L) : NumberField.house ((a - b : 𝓞 L) : L) ≤ NumberField.house (a : L) + NumberField.house (b : L) := by
  simpa [NumberField.house] using norm_sub_le (NumberField.canonicalEmbedding L a) (NumberField.canonicalEmbedding L b)

end GridEndpointBounds

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)
variable {H' k : ℕ} {G : Subgroup DigitRenamingGroup} [Fintype G]

/-- Embeds an index as a constant basis-coordinate vector in the larger grid. -/
def constantGridIndex (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ ↦ ⟨i, lt_of_lt_of_le i.2 hk⟩

/-- Uses the constant grid vectors, the false flag, and the identity group element to form a canonical tuple. -/
def canonicalNodeTuple (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i ↦ ((false, w.constantGridIndex hk i), 1)

theorem house_shear_matrix_entry_le {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have hVanishing : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [(by simpa using NumberField.house_pow (1 : L) 0), hVanishing, hneg] <;> push_cast <;> linarith

end ShuktaAnalyticData

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)
variable {H' k : ℕ} {G : Subgroup DigitRenamingGroup} [Fintype G]

open Classical in
/-- Keeps a tuple with distinct arithmetic node values and replaces any other tuple by the canonical tuple. -/
def repairNodeTuple (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i ↦ T.chartTransformedFamily (w.taggedBasisBoxPoint β (x i).1)) then x else w.canonicalNodeTuple hk

theorem repaired_node_values_injective (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i ↦ T.chartTransformedFamily (w.taggedBasisBoxPoint β (T.repairNodeTuple β hk x i).1)) := by
  unfold repairNodeTuple
  split_ifs with h
  · simp_all
  · intro i j hij
    have hs : ∑ c, w.binaryFormBasisPolynomial β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.binaryFormBasisPolynomial β).linearIndependent (fun _ ↦ (1 : ℤ)) (by simp_all) c
      simp_all
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.divisor_multiplier_pos.ne'
    simp only [canonicalNodeTuple, constantGridIndex, taggedBasisBoxPoint, basisSamplingBoxPoint, chartTransformedFamily, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    aesop

theorem node_encoding_local (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.tripleWindowVariable β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.triple_shift_variables_local β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.triple_shift_variables_local β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy ↦ ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    aesop
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [V] using h₁ (fun i hi ↦ hxy i (by simp_all))
  unfold tripleWindowVariable tripleDifferenceQuotient
  grind

theorem encoded_node_filtration_norm_le (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    radialNorm (w.W.F (IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  rw [show Setoid.ker (T.tripleWindowVariable β N' l) = Setoid.ker (T.timeBitLength β N' l) from Setoid.ext fun _ _ ↦ (ringIntegersIntoInt L).injective.eq_iff.symm]
  exact (T.radial_norm_window_partition_le w.W β hY hN l).trans (Real.sqrt_le_sqrt (AnalyticSupportNorms.log_enlarged_window_le w hY hN))

theorem analytic_compl_has_finite_support {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : DigitRenamingGroup) :
    (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move g.1).HasFiniteFiltrationSupport := NodeHeightBounds.moved_support_compl_has_finite_support Y (w.tripleFiberCard Y N') hθ g

theorem analytic_compl_norm_le_log_card {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : DigitRenamingGroup) :
    radialNorm (w.W.F (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := interval_partitions_and_compl_norm_le w.W hY (AnalyticSupportNorms.two_le_triple_fiber_card w hY hN)
  have hs : ((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).HasFiniteFiltrationSupport :=
    isAdmissibleClass_finiteSupport.scale (digit_complement_input_admissible _) (by simp_all)
  rw [(FilteredSubspaceSystem.realization_mean_zero_and_norm _ (analytic_compl_has_finite_support (w := w) (Y := Y) (N' := N') hθ g)).2, hs.norm_move_eq g.2, (digit_complement_input_admissible _).norm_scale_eq_mul (by simp_all),
    ← (FilteredSubspaceSystem.realization_mean_zero_and_norm w.W (digit_complement_input_admissible _)).2]
  calc (θ : ℝ) * radialNorm (w.W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')))
      ≤ 1 * radialNorm (w.W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N'))) :=
        mul_le_mul_of_nonneg_right (by simp_all) dist_nonneg
    _ = radialNorm (digitSupportComplement w.W (w.fieldTripleSupport Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) := by aesop
    _ ≤ _ := Real.sqrt_le_sqrt (AnalyticSupportNorms.log_enlarged_window_le w hY hN)

/-- Builds the integral matrices and filtration inputs for a sampled configuration, using the fallback tuple when needed. -/
def sampledNodeData (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hHouseEstimate : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hUpdatedPushFromSelector : ∀ b : Bool × (w.D → Fin H'), T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    ProjectiveNodeData w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  integralNodeMatrices i := !![1, -T.chartTransformedFamily (w.taggedBasisBoxPoint β (T.repairNodeTuple β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  pairwise_distinct_directions i j hij h := hij (T.repaired_node_values_injective β hD hk x (by simpa [eq_comm] using h))
  pi_house_le_bound v i j := house_shear_matrix_entry_le (L := L) (by omega) (hHouseEstimate _) i j
  node_count_mul_step_eq_scale := rfl
  discretized_realization_degree_bound i := IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' (w.taggedBasisBoxPoint β (T.repairNodeTuple β hk x i).1)))
  secondNodeCorrection i := ((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move ((T.repairNodeTuple β hk x i).2 : DigitRenamingGroup).1
  plus i := ⟨kernel_partition_admissible_of_local (T.node_encoding_local β _), analytic_compl_has_finite_support (w := w) (Y := Y) (N' := N') hθ _⟩
  radial_norm_le_support_radius i := ⟨T.encoded_node_filtration_norm_le β hY hN _, analytic_compl_norm_le_log_card (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using hUpdatedPushFromSelector _

theorem house_sampled_interval_node_le (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (h2 : 2 * w.fieldConstant * w.idealNormRoot Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) :
    NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.fieldConstant := by linarith
  have hCardMulLoEq := mul_nonneg hc (by nlinarith)
  have hm := NodeHeightBounds.house_scaled_grid_basis_element_le T β b.2 hc hd
  have hPullbackComparison := mul_le_mul_of_nonneg_left h3 hc
  rw [NodeHeightBounds.node_value_eq_flag_shift_add_grid]
  rcases b with ⟨_ | _, j⟩ <;> simp
  · linarith
  · linarith [NodeHeightBounds.house_window_shift_le T, NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.basisSamplingBoxPoint β j : L))]

theorem sampled_interval_node_ne_zero (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) :
    T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0 := by
  have hc0 : 0 ≤ w.fieldConstant := by linarith
  obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow⟩ := b
  obtain ⟨c0⟩ := (w.binaryFormBasisPolynomial β).index_nonempty
  have hn : 1 ≤ w.fieldSamplingBoxWidth Y S := by
    have := (two_mul_denom_lt_pow c0).isLt
    omega
  have hu0 : w.basisSamplingBoxPoint β two_mul_denom_lt_pow ≠ 0 := by
    intro h
    have h' := NodeHeightBounds.basis_repr_sampling_box_point β two_mul_denom_lt_pow c0
    grind
  cases val_table_size_le_pow
  · simpa [ShuktaAnalyticData.TripleDivisorWitness.chartTransformedFamily, ShuktaAnalyticData.taggedBasisBoxPoint] using mul_ne_zero (Nat.cast_ne_zero.2 T.divisor_multiplier_pos.ne') hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L ↦ (x : L)) h0
    rw [NodeHeightBounds.node_value_eq_flag_shift_add_grid] at hz
    have hNormNonneg : (T.H : L) + (T.m₀ : L) * (w.basisSamplingBoxPoint β two_mul_denom_lt_pow : L) = 0 := by simp_all
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have hFirstCoordinateFormula : (T.H : L) = -((T.m₀ : L) * (w.basisSamplingBoxPoint β two_mul_denom_lt_pow : L)) := by grind
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S := by
      rw [hFirstCoordinateFormula, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (NodeHeightBounds.house_scaled_grid_basis_element_le T β two_mul_denom_lt_pow hc0 hd)
    have hr : 0 ≤ w.idealNormRoot Y := by nlinarith
    have hn' : (1 : ℝ) ≤ w.fieldSamplingBoxWidth Y S := by exact_mod_cast hn
    have hWindowScalePos : 0 < w.idealNormRoot Y := by nlinarith
    have hTotalPositive : 0 < S := by linarith
    have hPositiveOrNonneg := inv_nonneg.2 hTotalPositive.le
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hPositiveOrNonneg (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have hProfileCoeffUpperBound := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.fieldConstant ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.fieldConstant ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := (by field_simp)
        _ < 1 := hinv
    have e2 : w.fieldConstant ^ 4 * (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.fieldConstant ^ 4 * (w.idealNormRoot Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))) (by positivity)
    nlinarith

theorem local_scale_cast_ne_zero {P : Nat.Primes} {n : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    (((T.localScaleFactor P n).val : ℕ) : primeFieldAlgClosure P) ≠ 0 := by
  obtain ⟨u, hu⟩ := (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
  have hcop := ZMod.val_coe_unit_coprime u
  rw [hu] at hcop
  rw [Ne, CharP.cast_eq_zero_iff (primeFieldAlgClosure P) (P : ℕ)]
  exact fun h ↦ P.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop).symm h)

/-- The sampled node package has discriminant coprime to the prime exactly when the repaired tuple has valid residue classes. -/
theorem sampled_discriminant_coprime_iff_valid (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hHouseEstimate : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hUpdatedPushFromSelector : ∀ b : Bool × (w.D → Fin H'), T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.HasFiniteSupportBound ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.sampledNodeData β N' t θ hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P ↔
      IsValidClassTuple (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G) (DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) N'') (T.repairNodeTuple β hk x) := by
  classical
  set D := T.sampledNodeData β N' t θ hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x
  set y := T.repairNodeTuple β hk x
  have hZeroComparison : ∀ i, D.integralNodeMatrices i = !![1, -T.chartTransformedFamily (w.taggedBasisBoxPoint β (y i).1); 0, 1] := fun _ ↦ rfl
  have hSp := hIn hP
  have hι : ∀ x, w.coordinateResidueOrZero P x = w.ι P hSp x := fun x ↦ by simp [ShuktaAnalyticData.coordinateResidueOrZero, hSp]
  set κ : primeFieldAlgClosure P := (((T.localScaleFactor P n).val : ℕ) : primeFieldAlgClosure P) with hκ
  have hEnergyOrPenaltyNonneg : κ ≠ 0 := T.local_scale_cast_ne_zero hIn hP hn
  let f : Fin D.k → ZMod (P : ℕ) := fun i ↦ ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (primeFieldAlgClosure P) := fun c ↦
    ((κ * algebraMap (ZMod (P : ℕ)) (primeFieldAlgClosure P) c : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))
  have he : Function.Injective e := fun a b h ↦
    (algebraMap (ZMod (P : ℕ)) (primeFieldAlgClosure P)).injective (mul_right_injective₀ hEnergyOrPenaltyNonneg (OnePoint.coe_injective h))
  have transportSlotNode : D.chartTransformedFamily P = e ∘ f := by
    funext i
    simp only [ProjectiveNodeData.chartTransformedFamily, hZeroComparison i, f]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero, if_false, div_one, neg_neg, T.window_coefficient_residue_factor hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (PrimeFieldClosure (P : ℕ)) := fun c ↦ primePointEmbedding (K := PrimeFieldClosure (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h ↦ OnePoint.coe_injective ((primePointEmbedding (K := PrimeFieldClosure (P : ℕ)) (P : ℕ)).injective h)
  have hd : DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G ∘ y = r ∘ f := rfl
  unfold ProjectiveNodeData.IsDiscriminantCoprimePrime IsValidClassTuple
  rw [transportSlotNode, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i ↦ ?_)
  have h0 : ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = e 0 := by aesop
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    aesop

theorem repair_node_tuple_eq_of_valid (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : IsValidClassTuple (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G) (DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) N'') x) :
    T.repairNodeTuple β hk x = x := by
  unfold repairNodeTuple
  rw [if_pos]
  intro i j hij
  apply hx.1
  simp [Function.comp, DigitFiltrationRelations.residueClassAtSample, assemblePairingCoordinates, hij]


/-- The reduced two-coordinate assembly is the box sum of the core images of the first and rescaled second assemblies. -/
theorem reduced_pair_assembly_eq_core_boxes {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform (commonRefinement (E 0) (E 1))) :
    w.toRationalShuktaData.assembleDigitBox P n ![a, c] E =
      (w.core P).levelSliceRel (assemblePrimePowerDigitFiltration (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).levelSliceRel (assemblePrimePowerDigitFiltration (w.sys P h7) n c (T.rescaleDifferenceResidue P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1.mul ?_
    exact isUnit_iff_exists_inv.2 ⟨T.divisorResidue P n, by rw [mul_comm]
                                                            exact ZMod.mul_inv_of_unit _ (T.divisor_residue_is_unit (n := n) hIn hP)⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.rescaleDifferenceResidue P n (E 1) = fun o ↦ (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    aesop
  rw [h2, Cone.assemble_prime_power_unit_mul (w.sys P h7) hc u (IsLocallyUniform.snd hE)]
  simp only [ShuktaAnalyticData.assembleDigitBox, FiniteDigitModels.finset_box_fold_split_two, ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]
  rfl

/-- The reduced evaluation of the sampled data at zero agrees with convolution on the corresponding prime-fiber steps. -/
theorem reduce_sampled_eval_zero_eq_conv (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : IsBoundedDecreasingDigitProfile n om)
    {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform (commonRefinement (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (hHouseEstimate : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hUpdatedPushFromSelector : ∀ b : Bool × (w.D → Fin H'), T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (hTermBitBound : (T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P) :
    (T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).projectiveNodeAverage P (w.A.res P)
        (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E) =
      (w.core P).levelSliceRel (((k : ℝ) * t).toNNReal⁻¹ •
        (tupleClassFourierKernel (P : ℕ) (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G)
          (DigitFiltrationRelations.sampleStepFiltration (w.sys P h7) n om (E 0) (T.rescaleDifferenceResidue P n (E 1)) t e (w.fieldTripleSupport Y N') G (T.timeBitLength β N' ∘ w.taggedBasisBoxPoint β))
          (T.repairNodeTuple β hk x)).evaluationFiber ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) := by
  set D := T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x with hPowerConstantDef
  set x' := T.repairNodeTuple β hk x with hx'
  have hSelectedWitnessCondition := hIn hP
  set c : Fin k → ℤ := fun j ↦ T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β (x' j).1) with hc
  set residueNodeScale : primeFieldAlgClosure P := (((T.localScaleFactor P n).val : ℕ) : primeFieldAlgClosure P) with hResidueNodeScaleDef
  have hZeroComparison : ∀ j, D.integralNodeMatrices j = !![1, -T.chartTransformedFamily (w.taggedBasisBoxPoint β (x' j).1); 0, 1] := by aesop
  have transportSlotNode : ∀ j, D.chartTransformedFamily P j = ((residueNodeScale * ((c j : ℤ) : primeFieldAlgClosure P) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := by
    simp [ProjectiveNodeData.chartTransformedFamily, hZeroComparison, coordinateResidueOrZero, hSelectedWitnessCondition, T.window_coefficient_residue_factor hIn hP hn, hResidueNodeScaleDef, hc]
  have hEnergyOrPenaltyNonneg : residueNodeScale ≠ 0 := T.local_scale_cast_ne_zero hIn hP hn
  have hinj : Function.Injective fun j ↦ ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hTermBitBound.1
    grind
  have hu := T.reduced_pair_assembly_eq_core_boxes h7 hIn hP hn hom hom hE
  have hRealSplitScaleFormula := NNReal.coe_pos.2 hθ
  have hReducedSupportStepEq : ∀ j, (w.A.res P).F (D.secondNodeCorrection j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : DigitRenamingGroup) • digitSupportComplement (w.A.res P) (w.fieldTripleSupport Y N')) := by
    intro j
    show (w.A.res P).F (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : DigitRenamingGroup).1) = _
    obtain ⟨I, hI⟩ := digit_complement_input_admissible (w.fieldTripleSupport Y N')
    have hps : ((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).HasFiniteFiltrationSupport := ⟨I, hI.scaleFiltration hRealSplitScaleFormula⟩
    rw [← FilteredSubspaceSystem.act_on_realized_test_function _ _ hps, FilteredSubspaceSystem.scale _ _ _ hθ.ne' ⟨I, hI⟩, FilteredSubspaceSystem.filtration_action_nnreal_smul,
      FilteredSubspaceSystem.smul_eq_act_on_filtration]
    rfl
  have hKernelCondition : ∀ l, Setoid.ker (T.timeBitLength β N' l) = Setoid.ker (T.tripleWindowVariable β N' l) := fun _ ↦
    Setoid.ext fun _ _ ↦ (ringIntegersIntoInt L).injective.eq_iff
  have hFullFiltrationConvolution : ∀ l, (w.core P).levelSliceRel (kernelPartitionFiltration (w.core P).W' (T.timeBitLength β N' l)) =
      (w.A.res P).F (IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' l))) := by
    intro l
    have h := Core.core_map_partitionFiltration (w.core P) (T.node_encoding_local β (N' := N') l)
    unfold kernelPartitionFiltration at h ⊢
    rw [hKernelCondition]
    exact h
  have hpj : ∀ j, D.discretized_realization_degree_bound j = IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' (w.taggedBasisBoxPoint β (x' j).1))) := fun j ↦ rfl
  have hReducedNodesScaledLabels := funext transportSlotNode
  unfold ProjectiveNodeData.projectiveNodeAverage tupleClassFourierKernel
  rw [eval_projective_support_eq_section, Core.core_map_smul]
  congr 1
  rw [hReducedNodesScaledLabels]
  refine (ProjectiveNodeScaling.projective_conv_zero_scale_nodes (P : ℕ) residueNodeScale hEnergyOrPenaltyNonneg (fun j ↦ ((c j : ℤ) : primeFieldAlgClosure P)) hinj
    (fun j ↦ t.toNNReal • ((w.toRationalShuktaData.assembleDigitBox P n ![om, om] E ⊞₂ (w.A.res P).F (D.discretized_realization_degree_bound j)) ⊞₂
      (w.A.res P).F (D.secondNodeCorrection j)))).trans ?_
  refine (projective_conv_zero_eq_integer_conv (P : ℕ) (fun j ↦ (((c j : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) c (fun j ↦ rfl)
    (fun j ↦ t.toNNReal • ((w.toRationalShuktaData.assembleDigitBox P n ![om, om] E ⊞₂ (w.A.res P).F (D.discretized_realization_degree_bound j)) ⊞₂
      (w.A.res P).F (D.secondNodeCorrection j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).levelSliceRel (projective_conv_zero_eq_integer_conv (P : ℕ)
    (fun j ↦ DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G (x' j)) c (by
    intro j
    simp [DigitFiltrationRelations.residueClassAtSample, primePointEmbedding, hc]) fun j ↦
      DigitFiltrationRelations.sampleStepFiltration (w.sys P h7) n om (E 0) (T.rescaleDifferenceResidue P n (E 1)) t e (w.fieldTripleSupport Y N') G (T.timeBitLength β N' ∘ w.taggedBasisBoxPoint β)
        (x' j))).symm
  rw [level_slice_integer_node_conv (w.core P) c hinj]
  exact congrArg (fun z ↦ integerNodeProjectiveConv (P : ℕ) c z 0) (by
    funext j
    rw [hReducedSupportStepEq j, hu, hpj j, ← hFullFiltrationConvolution]
    simp only [DigitFiltrationRelations.sampleStepFiltration, equalProfilePairFiltration, Core.core_map_smul, Core.core_map_box, Core.core_map_action, level_slice_support_complement]
    rfl)


/-- The arithmetic interval nodes satisfy the shear-lift relation with quantitative endpoint averaging and residue atom bounds. -/
theorem interval_nodes_satisfy_shear_lift_law (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hImageMonotone : Y < (P : ℕ))
    (hWindowBaseLtPrime : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S)
    (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : w.IsApproximateUniformResidueFamily P n (TripleWindowEstimates.originEvaluationDefectSum P n N') E (T.V β N'))
    (hτ : w.fieldTripleMismatchBudget S P n Y N' ≤ 1) (hParameterLowerBound : 1 ≤ w.fieldSamplingBoxWidth Y S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (hSamplingBoxNormLtPrime : (2 * w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.fieldSamplingBoxWidth Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (hNormPreservation : Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) ≤ S) :
    DigitFiltrationRelations.CertificateTransfer (w.core P).W' n (E 0) (T.rescaleDifferenceResidue P n (E 1)) (w.fieldTripleSupport Y N') (T.unusedGridResidues β P n (w.fieldSamplingBoxWidth Y S) k)
      (w.fieldTripleEntropyRadius S P n Y N') (w.gridTranslationError Y S) (1 / (w.fieldSamplingBoxWidth Y S : ℝ)) S
      (w.taggedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (w.unshiftedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (T.shiftedBasisBoxPoint β P (H' := w.fieldSamplingBoxWidth Y S))
      (T.assemblePairingCoordinates P n) (T.timeBitLength β N') := by
  have hBoundedInputLift : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S →
      Nonempty (PrimePowerShearEdge (w.core P).W' n (T.assemblePairingCoordinates P n (false, u)) (E 0) (T.rescaleDifferenceResidue P n (E 1)) (w.fieldTripleSupport Y N')
        (T.timeBitLength β N' (false, u)) (T.timeBitLength β N' (true, u + T.u P)) (w.fieldTripleEntropyRadius S P n Y N')) := open Shukta.DigitFiltrations.DigitProbabilityLemmas in by
    intro u hu
    clear hc1 hd hParameterLowerBound h3 hSamplingBoxNormLtPrime hk hNormPreservation
    classical
    have hSelectedWitnessCondition := hIn hP
    have hP0 := P.2.pos
    haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
    have hEvaluationScalePos : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
    have hLocalComponentIdentity : 1 ≤ Y := by omega
    obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
    have hBlockMultiplierPos := hc₁ ▸ Nat.div_pos hQ hEvaluationScalePos
    haveI : NeZero c₁ := ⟨hBlockMultiplierPos.ne'⟩
    have hcle := hc₁ ▸ Nat.div_mul_le_self _ _
    have hd := Fintype.card_pos_iff.mpr (w.binaryFormBasisPolynomial β).index_nonempty
    obtain ⟨ρ', hPrependLiftShearMatched, secondStageEnd, iN, triple_shift_estimate, hCoordinateEquivReduction⟩ := ModularKernelCoordinates.exists_matrix_splitting_of_exactness w β hSelectedWitnessCondition n c₁
    obtain ⟨hVectorLimitIdentity, hFirstInputIdentity⟩ : ∃ f, f = T.tripleWindowVariable β N' (false, u) := ⟨_, rfl⟩
    obtain ⟨Lt, hShiftedInputIdentity⟩ : ∃ f, f = T.tripleWindowVariable β N' (true, u + T.u P) := ⟨_, rfl⟩
    have hInputPartitionEncoding : ∀ (l : Bool × 𝓞 L) (o : DigitSampleSpace),
        T.tripleWindowVariable β N' l (extendFromDenseImage (w.fieldTripleSupport Y N') (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)) = T.tripleWindowVariable β N' l o := by
      intro l o
      exact (ringIntegersIntoInt L).injective (T.encoded_window_factors_through_support β hY hN l _ o (restrict_digits_fill_eq _ _))
    obtain ⟨modularCoordinatesOfInteger, hFirstIndexLtFrame⟩ : ∃ f : 𝓞 L → modularBasisCoordinates w.D (c₁ * (P : ℕ) ^ (n + 1)),
        f = reduceBasisCoords (w.binaryFormBasisPolynomial β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
    have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.binaryFormBasisPolynomial β).repr z j ∧
        (w.binaryFormBasisPolynomial β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → liftModularBasisVector (w.binaryFormBasisPolynomial β) (modularCoordinatesOfInteger z) = z := by
      intro z hz
      refine (w.binaryFormBasisPolynomial β).ext_elem fun j ↦ ?_
      rw [basis_repr_lift_modular_vector, hFirstIndexLtFrame]
      simp only [reduceBasisCoords]
      rw [ZMod.val_intCast]
      exact Int.emod_eq_of_lt (hz j).1 (hz j).2
    obtain ⟨kernelLabelOfInteger, hBlockRestrictions⟩ : ∃ f, f = fun z ↦ (triple_shift_estimate.symm (modularCoordinatesOfInteger z)).2 := ⟨_, rfl⟩
    have hMaskCodecLaws : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.binaryFormBasisPolynomial β).repr z j ∧
        (w.binaryFormBasisPolynomial β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → triple_shift_estimate (w.readIndexedCoordinate P (n + 1) z, kernelLabelOfInteger z) = modularCoordinatesOfInteger z := by
      grind
    obtain ⟨dec, hEdgeDecoderDef⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
        f = fun ar ↦ ringIntegersIntoInt L (liftModularBasisVector (w.binaryFormBasisPolynomial β) (triple_shift_estimate ar)) := ⟨_, rfl⟩
    have hLiftRecoversBoundedInteger : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.binaryFormBasisPolynomial β).repr z j ∧
        (w.binaryFormBasisPolynomial β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.readIndexedCoordinate P (n + 1) z, kernelLabelOfInteger z) = ringIntegersIntoInt L z := by
      grind
    have hUniformFamilyEstimate : Function.Injective dec := by
      intro a b h
      rw [hEdgeDecoderDef] at h
      exact triple_shift_estimate.injective (ShuktaAnalysis.Field.lift_modular_basis_vector_injective (w.binaryFormBasisPolynomial β) ((ringIntegersIntoInt L).injective h))
    have hShiftedInputReductionAdd : ∀ o, w.readIndexedCoordinate P (n + 1) (Lt o) = w.readIndexedCoordinate P (n + 1) (hVectorLimitIdentity o) +
        ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
          ((((T.normalizedDifferenceResidue β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
      intro o
      rw [ShearEdgeConstruction.prime_mul_lift_reduction_eq, hShiftedInputIdentity, hFirstInputIdentity, T.triple_window_residue_eq_affine β hIn hP hn, T.triple_window_residue_eq_affine β hIn hP hn, T.normalized_coefficient_add_prime hIn hP hn]
      ring
    obtain ⟨good, hTermBitBound⟩ : ∃ g, g = fun o ↦ ∀ j,
        (0 ≤ (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity o) j ∧ (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
        (0 ≤ (w.binaryFormBasisPolynomial β).repr (Lt o) j ∧ (w.binaryFormBasisPolynomial β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
      ⟨_, rfl⟩
    obtain ⟨φ, hFirstMellinNormDef⟩ : ∃ f : ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) →
        ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
        f = fun x ↦ (w.readIndexedCoordinate P (n + 1) (hVectorLimitIdentity (extendFromDenseImage _ x)),
          (((T.normalizedDifferenceResidue β N' P n (extendFromDenseImage _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
          kernelLabelOfInteger (hVectorLimitIdentity (extendFromDenseImage _ x)), kernelLabelOfInteger (Lt (extendFromDenseImage _ x))) := ⟨_, rfl⟩
    obtain ⟨ExceptionalInteractionIndex, hOriginalTagsValid⟩ : ∃ G : Set ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))),
        G = {x | good (extendFromDenseImage _ x)} := ⟨_, rfl⟩
    have hGoodSupportCoordinatesInRange : ∀ x ∈ ExceptionalInteractionIndex, ∀ j,
        (0 ≤ (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity (extendFromDenseImage _ x)) j ∧
          (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity (extendFromDenseImage _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
        (0 ≤ (w.binaryFormBasisPolynomial β).repr (Lt (extendFromDenseImage _ x)) j ∧
          (w.binaryFormBasisPolynomial β).repr (Lt (extendFromDenseImage _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
      grind
    have hφ : Set.InjOn φ ExceptionalInteractionIndex := by
      intro x hx x' hx' h
      have hx1 := hGoodSupportCoordinatesInRange x hx
      have hx2 := hGoodSupportCoordinatesInRange x' hx'
      rw [hFirstMellinNormDef] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hFirstInputEqualOnFiber : hVectorLimitIdentity (extendFromDenseImage _ x) = hVectorLimitIdentity (extendFromDenseImage _ x') := by
        grind
      have hSecondInputEqualOnFiber : Lt (extendFromDenseImage _ x) = Lt (extendFromDenseImage _ x') := by
        grind
      rw [hFirstInputIdentity] at hFirstInputEqualOnFiber
      rw [hShiftedInputIdentity] at hSecondInputEqualOnFiber
      have := PairedInputRecovery.support_coordinates_eq_of_paired_inputs T β hY hN hP u hFirstInputEqualOnFiber hSecondInputEqualOnFiber
      rwa [restrict_digits_fill_eq, restrict_digits_fill_eq] at this
    obtain ⟨ℓ, hLogParameterSpec⟩ : ∃ f : ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ,
        f = fun x ↦ ringIntegersIntoInt L (hVectorLimitIdentity (extendFromDenseImage _ x)) := ⟨_, rfl⟩
    obtain ⟨localPrime, hSecondSupportEncoderDef⟩ : ∃ f : ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ,
        f = fun x ↦ ringIntegersIntoInt L (Lt (extendFromDenseImage _ x)) := ⟨_, rfl⟩
    have hℓ : ∀ x ∈ ExceptionalInteractionIndex, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
      grind
    have hAuxiliaryConstraint : ∀ x ∈ ExceptionalInteractionIndex, localPrime x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
      grind
    have hSupportAlphabetCardEq := ShearEncodingCardinality.card_analytic_support_alphabet w hY hN
    have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
        Fintype.card ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, hSupportAlphabetCardEq]
      exact ShearEncodingCardinality.lift_alphabet_card_le_support_card hd hLocalComponentIdentity hImageMonotone (by
        have h := Fintype.card_congr triple_shift_estimate
        rw [Fintype.card_prod, ZMod.card, card_modular_basis_coordinates] at h
        rw [mul_comm]
        exact h) hcle
    have hTransportedCoupling := T.residue_approx_normalized_triple β hIn hP hn hE
    have hDualEntire : IsLocallyUniform (commonRefinement (E 0) (T.rescaleDifferenceResidue P n (E 1))) :=
      locally_uniform_comp_equiv hTransportedCoupling.1 (piFinTwoEquiv fun _ ↦ ZMod ((P : ℕ) ^ n))
    have hCoordinateReductionFormula : ∀ (i : Fin 2) (o : DigitSampleSpace),
        T.normalizedTripleResiduePair β N' P n i (extendFromDenseImage (w.fieldTripleSupport Y N') (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)) = T.normalizedTripleResiduePair β N' P n i o :=
      fun i o ↦ apply_fill_restrict_of_depends_on (T.normalized_triple_depends_on_support β hY hN i) o
    have hCoordinateApproximation : uniformEventProb (fun o ↦ (E 0 o, T.rescaleDifferenceResidue P n (E 1) o) ≠
        ((((φ (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
          ((T.assemblePairingCoordinates P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)).2.1,
          (φ (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)).2.1)) ≤ 2 * TripleWindowEstimates.originEvaluationDefectSum P n N' := by
      have h0 := hTransportedCoupling.2 0
      have h1 := hTransportedCoupling.2 1
      calc _ ≤ uniformEventProb (fun o ↦ E 0 o ≠ reduceIntVariable ((P : ℕ) ^ n) (T.normalizedTripleResiduePair β N' P n 0) o) +
            uniformEventProb (fun o ↦ T.rescaleDifferenceResidue P n (E 1) o ≠ reduceIntVariable ((P : ℕ) ^ n) (T.normalizedTripleResiduePair β N' P n 1) o) := by
            refine DigitProbability.eventProb_le_add_of_covered fun o h1 h2 ho ↦ ho ?_
            rw [not_not.1 h1, not_not.1 h2, hFirstMellinNormDef]
            simp only [reduceIntVariable]
            rw [← hCoordinateReductionFormula 0 o, ← hCoordinateReductionFormula 1 o]
            simp only [normalizedTripleResiduePair, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
            rw [hFirstInputIdentity, T.triple_window_residue_eq_affine β hIn hP hn, ShearEdgeConstruction.reduce_shear_sub_cancel]
        _ ≤ TripleWindowEstimates.originEvaluationDefectSum P n N' + TripleWindowEstimates.originEvaluationDefectSum P n N' := add_le_add h0 h1
        _ = 2 * TripleWindowEstimates.originEvaluationDefectSum P n N' := by ring
    have hFiltrationLawMass : uniformEventProb (fun o ↦ restrictDigitCoordinates (w.fieldTripleSupport Y N') o ∉ ExceptionalInteractionIndex) ≤
        2 * Fintype.card w.D * (2 * (4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
      have hb := ResidueWrapBounds.paired_basis_wrap_prob_le T β hY hN hEvaluationScalePos hQ (t := 4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200) (u := u)
        (u' := u + T.u P) (fun o j ↦ WindowShiftHeights.basis_repr_shift_products_le T β hP hY hN hS hζ hu o j)
      rw [← hc₁] at hb
      refine le_trans (DigitProbability.uniform_event_prob_mono ?_) hb
      intro o ho hg
      apply ho
      rw [hOriginalTagsValid, Set.mem_setOf_eq, hTermBitBound, hFirstInputIdentity, hShiftedInputIdentity]
      grind
    have hMismatchToleranceNonneg : 0 ≤ TripleWindowEstimates.originEvaluationDefectSum P n N' := by unfold TripleWindowEstimates.originEvaluationDefectSum
                                                                                                     positivity
    have hCellWeightUpperEstimate : 4 * TripleWindowEstimates.originEvaluationDefectSum P n N' + 2 * uniformEventProb (fun o ↦ restrictDigitCoordinates (w.fieldTripleSupport Y N') o ∉ ExceptionalInteractionIndex) ≤ w.fieldTripleMismatchBudget S P n Y N' := by
      unfold fieldTripleMismatchBudget
      grind
    have hτ' := hCellWeightUpperEstimate.trans hτ
    obtain ⟨M⟩ := DigitFiltrationRelations.exists_shear_edge_of_partial_encoding (w.core P).W' hDualEntire φ hφ hcard ℓ localPrime dec hUniformFamilyEstimate hℓ hAuxiliaryConstraint (T.assemblePairingCoordinates P n (false, u)) hMismatchToleranceNonneg hCoordinateApproximation hτ'
    simp only [hLogParameterSpec, hSecondSupportEncoderDef, hFirstInputIdentity, hShiftedInputIdentity, hInputPartitionEncoding] at M
    refine ⟨{ M with tendsto_of_approximation := M.tendsto_of_approximation.trans ?h, opposite_approx_dist_le := M.opposite_approx_dist_le.trans ?h, joint_partition_dist_le := M.joint_partition_dist_le.trans ?h }⟩
    have hM1 := one_le_two.trans (AnalyticSupportNorms.two_le_triple_fiber_card w hY hN)
    unfold fieldTripleEntropyRadius
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply ShearEncodingCardinality.entropy_modulus_mono (by have := uniform_event_prob_nonneg (fun o ↦ restrictDigitCoordinates (w.fieldTripleSupport Y N') o ∉ ExceptionalInteractionIndex)
                                                            positivity) hCellWeightUpperEstimate
    · positivity
    · rw [hSupportAlphabetCardEq]
      linarith [ShearEncodingCardinality.log_mul_sq_le_twice_log_mul hLocalComponentIdentity hM1]
  have zmod_reduce_int_add_congruence {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ} (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) : ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
    have := congrArg (ZMod.castHom hd (ZMod m)) h
    simpa [map_add] using this
  have house_grid_and_translated_grid_le (j : w.D → Fin (w.fieldSamplingBoxWidth Y S)) : NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ∧
        NumberField.house ((w.basisSamplingBoxPoint β j - T.u P : 𝓞 L) : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S := by
    have hr : 0 ≤ w.idealNormRoot Y := by unfold idealNormRoot
                                          positivity
    have hfl : w.idealNormRoot Y * S⁻¹ ^ 200 < (w.fieldSamplingBoxWidth Y S : ℝ) + 1 := by
      unfold fieldSamplingBoxWidth
      bound
    have hSizeComparedToOne : (1 : ℝ) ≤ w.fieldSamplingBoxWidth Y S := by simp_all
    have hInversePowerBound : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.fieldSamplingBoxWidth Y S := by
      calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.idealNormRoot Y := T.local_perturbation_house_le P hP
        _ ≤ 2 * w.fieldSamplingBoxWidth Y S := by nlinarith
    have hc0 : 0 ≤ w.fieldConstant := by linarith
    have shift_scale_tendsto_atTop := NodeHeightBounds.house_grid_basis_element_le β j hc0
    have hcd := mul_le_mul_of_nonneg_left hd hc0
    have hJ2 : NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ 2 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S := by
      nlinarith
    have hGridScaleComparison : 2 * (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    exact ⟨by linarith, by linarith [GridEndpointBounds.house_sub_le_add_house (w.basisSamplingBoxPoint β j) (T.u P)]⟩
  have h0 := hParameterLowerBound
  have hCrossBlockCase : ∀ u : 𝓞 L, ((T.assemblePairingCoordinates P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.assemblePairingCoordinates P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.normalized_coefficient_add_prime hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have hFlagSlopeCongruenceModPrime : ∀ u : 𝓞 L, ((T.assemblePairingCoordinates P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.assemblePairingCoordinates P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := zmod_reduce_int_add_congruence (dvd_pow_self _ (by omega)) (hCrossBlockCase u)
    rwa [ZMod.natCast_self, add_zero] at e
  have hFlagSlopeCongruenceModPrimePow : ∀ u : 𝓞 L, ((T.assemblePairingCoordinates P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.assemblePairingCoordinates P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := zmod_reduce_int_add_congruence (pow_dvd_pow _ (Nat.le_succ n)) (hCrossBlockCase u)
    simp_all
  have hSecondEndpointEdgesExist : ∀ j : w.D → Fin (w.fieldSamplingBoxWidth Y S), Nonempty (PrimePowerShearEdge (w.core P).W' n
      (T.assemblePairingCoordinates P n (false, w.basisSamplingBoxPoint β j - T.u P)) (E 0) (T.rescaleDifferenceResidue P n (E 1)) (w.fieldTripleSupport Y N')
      (T.timeBitLength β N' (false, w.basisSamplingBoxPoint β j - T.u P)) (T.timeBitLength β N' (true, w.basisSamplingBoxPoint β j)) (w.fieldTripleEntropyRadius S P n Y N')) := by
    intro j
    have e := hBoundedInputLift _ (house_grid_and_translated_grid_le j).2
    simp_all
  refine
    { endpoint_family_nonempty := ⟨(false, fun _ ↦ ⟨0, h0⟩)⟩
      edge_family_nonempty := ⟨fun _ ↦ ⟨0, h0⟩⟩
      eq_of_matching_invariants := ?_, edge := ?_, endpointBounds := ?_, law := ?_, atom := ?_, off := ?_, label_partition_norm_le := ?_, endpoint_lift_at_prime_power := ?_ }
  · intro j
    have e := hFlagSlopeCongruenceModPrime (w.basisSamplingBoxPoint β j + T.u P)
    rw [add_sub_cancel_right] at e
    simpa
  · intro j
    exact hBoundedInputLift _ (house_grid_and_translated_grid_le j).1
  · rintro ⟨_ | _, j⟩
    · exact ⟨_, _, rfl, .inl (hBoundedInputLift _ (house_grid_and_translated_grid_le j).1)⟩
    · exact ⟨_, _, (hFlagSlopeCongruenceModPrime _).symm, .inr (hSecondEndpointEdgesExist j)⟩
  · intro f C hf
    exact T.expect_tagged_grid_le_shifted_expect β hIn hP hS hc hζ hParameterLowerBound f C hf
  · intro c
    exact T.normalized_grid_residue_fiber_le β hIn hP hn hParameterLowerBound (by linarith) hSamplingBoxNormLtPrime c
  · intro θ
    exact (T.unused_grid_residues_card_and_avoid β P n (w.fieldSamplingBoxWidth Y S) k hk).2 θ
  · intro l
    exact (T.radial_norm_window_partition_le (w.core P).W' β hY hN l).trans hNormPreservation
  · rintro ⟨_ | _, j⟩
    · exact ⟨_, _, .inl ⟨rfl, hBoundedInputLift _ (house_grid_and_translated_grid_le j).1⟩⟩
    · exact ⟨_, _, .inr ⟨(hFlagSlopeCongruenceModPrimePow _).symm, hSecondEndpointEdgesExist j⟩⟩

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing CompletedFamilyFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → DigitSampleSpace → ℤ} {ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ}

namespace ShearGraphNormBounds

theorem abs_fourier_pairing_le_norm_mul s z (w : FrobeniusFamilyFiltration p W.M) :
    |asymptoticJetPairing s z w| ≤ radialNorm z * radialNorm w := by
  simpa only [completed_filtration_pairing_zero, radialNorm, sub_zero] using
    (abs_sub_le_iff.2 ⟨slope_pairing_sub_le_dist_mul_norm w s z 0,
      dist_comm 0 z ▸ slope_pairing_sub_le_dist_mul_norm w s 0 z⟩)

variable (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ)
include F

theorem bounded_base_digit_profile : IsBoundedDecreasingDigitProfile n om :=
  DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth F.hyps.prefixAggregate (by
    have := F.hyps.entropy_drop_pos
    have h : 0 ≤ 1 / (2 * e) := by positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith [F.hyps.depth_ge_cutoff_add_error_margin]))

theorem node_box_norm_le_of_profile_caps {b c X Y}
    (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c)
    (h₁ : ∀ i μ, (b i μ : ℝ) ≤ S + n + 2) (h₂ : ∀ i μ, (c i μ : ℝ) ≤ S + n + 2)
    (hU : IsLocallyUniform (commonRefinement X Y)) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n b X ⊞₂
      assemblePrimePowerDigitFiltration exteriorLabel n c Y) ≤ 6 * M ^ 2 := by
  have hcap : S + n + 2 ≤ 4 * M := by linarith [F.hSM, F.hn, F.hM]
  exact box_assemblies_norm_le_six_mul_sq exteriorLabel F.hw F.hM F.hn F.hnp hb hc
    (fun i μ ↦ (h₁ i μ).trans hcap) (fun i μ ↦ (h₂ i μ).trans hcap) hU

theorem augmented_pair_step_norm_le (x : Λ × G) :
    radialNorm (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G Lv x) ≤ 8 * t * M ^ 2 := by
  unfold sampleStepFiltration
  set u := equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput
  set v := kernelPartitionFiltration W (Lv x.1)
  set z := (1 / 2 + e.toNNReal) • ((x.2 : DigitRenamingGroup) • digitSupportComplement W I₀)
  have ht := F.hyps.interval_scale_pos.le
  rw [radial_norm_smul, Real.coe_toNNReal _ ht, mul_comm 8 t, mul_assoc]
  gcongr
  have hv : radialNorm v ≤ M := F.lifts.label_partition_norm_le x.1
  have h := bounded_base_digit_profile F
  have hb (i μ) : (om i μ : ℝ) ≤ S + n + 2 := by
    linarith [F.hyps.profile_height_le_scale i μ, Nat.cast_nonneg (α := ℝ) n]
  have hu : radialNorm u ≤ 6 * M ^ 2 := node_box_norm_le_of_profile_caps F h h hb hb F.unitIntervalMeasure
  have hz : radialNorm z ≤ M := by
    have hnorm := (sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1
      ((digit_complement_moments_norm_sq (W := W) I₀).2.trans
        (norm_sq_partitionFiltration (W := W) (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀)).symm)
    dsimp [z]
    rw [radial_norm_smul, ProjectiveLiftEstimates.renaming_preserves_filtration_norm, hnorm]
    refine (mul_le_of_le_one_left (radial_norm_nonneg _) ?_).trans ?_
    · push_cast
      rw [Real.coe_toNNReal _ F.hyps.entropy_drop_pos.le]
      linarith [F.hyps.error_le_scale_bound]
    · linarith [F.support_partition_norm_add_one_le]
  nlinarith [IsGridStep.projection_comparison_le (u ⊞₂ v) z,
    IsGridStep.projection_comparison_le u v, F.hM]

theorem comparison_kernel_norm_le : radialNorm F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.prime_point_eval_dist_le .infty
  have hb := shift_envelopes_bounded_decreasing F.hyps
  have hbox := node_box_norm_le_of_profile_caps F hb.1 hb.2.1
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).1)
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).2.1)
    (Shukta.DigitFiltrations.projective_pair_uniform_and_equivalent F.unitIntervalMeasure (.infty : OnePoint (ZMod p))).1
  have h := (IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add hbox hs)
  rw [norm_completed_filtration_eval] at h
  nlinarith [F.combined_error_le_total_sq, F.hδ1, F.hη, F.support_error_nonneg, F.hM]

end ShearGraphNormBounds

open ShearGraphNormBounds

theorem sample_step_norm_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (θ : Θ × G) : radialNorm (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ) ≤ 8 * t * M ^ 2 := augmented_pair_step_norm_le F (ν θ.1, θ.2)

theorem node_fourier_score_sub_le_dist (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) s w w' :
    nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η s w - nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold nodeFourierScore
  have hb := (shift_envelopes_bounded_decreasing F.hyps).2.2
  have hz := node_box_norm_le_of_profile_caps F hb.1 hb.2
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).2.2.1)
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).2.2.2.1)
    (Shukta.DigitFiltrations.projective_pair_uniform_and_equivalent F.unitIntervalMeasure
      (Function.invFun (primePointEmbedding p) s)).1
  have ht := F.hyps.interval_scale_pos.le
  have hz' := (radial_norm_smul t.toNNReal _).le.trans (mul_le_mul_of_nonneg_left hz t.toNNReal.2)
  rw [Real.coe_toNNReal _ ht] at hz'
  have hjet := (completed_pairing_sub_le_family_dist w w' s _).trans
    (mul_le_mul_of_nonneg_right hz' dist_nonneg)
  have hcone := MetricCone.cone_pairing_sub_le_norm_mul_dist F.T.β.η w' w
  rw [dist_comm w' w] at hcone
  simp only [projectiveDigitPair, indexedStep]
  linarith [mul_le_mul_of_nonneg_left
    (hcone.trans (mul_le_mul_of_nonneg_right (comparison_kernel_norm_le F) dist_nonneg)) ht]

open Classical Finset CompletedFamilyFiltration Real in
theorem expect_node_pairing_sub_score_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (w : FrobeniusFamilyFiltration p W.M) (hw : radialNorm w ≤ k * (8 * t * M ^ 2)) A'
    (hA' : A' ⊆ admissibleResidueClasses p N') :
    (𝔼 θ : Θ × G, if residueClassAtSample p (sl ∘ ν) G θ ∈ A' then
        asymptoticJetPairing (residueClassAtSample p (sl ∘ ν) G θ) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ) w -
          nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (residueClassAtSample p (sl ∘ ν) G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have ht := F.hyps.interval_scale_pos.le
  have hwn := radial_norm_nonneg w
  have := F.lifts.edge_family_nonempty
  have hδ := F.total_error_nonneg
  let s (l : Λ) : OnePoint (ZMod p) := ((sl l : ℤ) : ZMod p)
  let emb := primePointEmbedding (K := PrimeFieldClosure p) p
  let score (l : Λ) := nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (emb (s l))
  let avg (l : Λ) := supportComplementSlopeAverage I₀ G (s l) t.toNNReal w (1 / 2 + e.toNNReal)
    (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W (Lv l))
  let f (l : Λ) := if emb (s l) ∈ A' then avg l - score l w else 0
  refine le_trans (b := 𝔼 x, f (ν x)) (le_of_eq ?_) ?_
  · rw [← univ_product_univ, expect_product]
    refine expect_congr rfl fun x _ ↦ ?_
    simp only [f, emb, s, residueClassAtSample, Function.comp_apply]
    split_ifs with h <;> simp [h, expect_sub_distrib] <;> rfl
  have hBound (l) : |f l| ≤ 21 * t * M ^ 2 * radialNorm w := by
    have ha : |avg l| ≤ 8 * t * M ^ 2 * radialNorm w := by
      unfold avg supportComplementSlopeAverage
      refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun g _ ↦ ?_)
      exact (abs_fourier_pairing_le_norm_mul _ _ _).trans
        (mul_le_mul_of_nonneg_right (augmented_pair_step_norm_le F (l, g)) hwn)
    have zero_score : score l 0 = 0 := by
      dsimp [score, nodeFourierScore]
      rw [← zero_smul_cone_point w, completed_filtration_pairing_smul, cone_pairing_smul_right]
      simp
    have hs : |score l w| ≤ 13 * t * M ^ 2 * radialNorm w := by
      change _ ≤ _ * dist w 0
      rw [← sub_zero (score l w), ← zero_score]
      exact abs_sub_le_iff.2 ⟨node_fourier_score_sub_le_dist F _ w 0,
        dist_comm 0 w ▸ node_fourier_score_sub_le_dist F _ 0 w⟩
    grind
  have hlaw := F.lifts.law f _ hBound
  have hsq := (sqrt_le_sqrt F.combined_error_le_total_sq).trans_eq (sqrt_sq hδ)
  have hj : (𝔼 j : J, (f (a j) + f (a' j)) / 2) ≤ t * radialNorm w * (100 * M ^ 2 * δ) := by
    refine expect_le univ_nonempty fun j _ ↦ ?_
    have hs : s (a' j) = s (a j) := congrArg OnePoint.some (F.lifts.eq_of_matching_invariants j)
    simp only [f, hs]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hnl := adapted_jet_le_of_proportional_rows exteriorLabel F.hw F.hyps F.unitIntervalMeasure F.T F.base_error_le_comparison_error F.hM F.hn F.hnp F.hSM F.ht (by
        change s (a j) ∉ _
        rw [emb.injective hc]
        simpa [finiteResidueNodes] using hcb) (F.lifts.edge j).some F.hη F.support_error_nonneg
        (by linarith [F.combined_error_le_total_sq, F.hδ1]) F.hH le_rfl F.hG w F.support_partition_norm_add_one_le (F.hpr _)
      simp only [equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure (bounded_base_digit_profile F)] at hnl
      have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ t * radialNorm w * (100 * M ^ 2) by positivity)
      simp only [avg, score, hs, s, emb, nodeFourierScore, ProjectiveDigit.invFun_prime_field_point_apply,
        equalProfilePairFiltration]
      linarith
    · simp only [add_zero, zero_div]
      positivity
  rw [F.hyps.long_scale_eq_count_mul_short]
  have hζ := F.window_error_nonneg
  have h := mul_le_mul hw (show 100 * δ + 21 * ζ ≤ 1250 * (δ + ζ) by linarith)
    (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ t * M ^ 2 by positivity)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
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
end
