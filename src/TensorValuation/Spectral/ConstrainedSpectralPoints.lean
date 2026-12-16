module

public import TensorRestriction.Spectral.GeodesicDistanceSpectrum

/-! Constructs spectral points satisfying prescribed comparison bounds from multiplicatively closed families of weighted tensors. -/

@[expose] public section

open Finset TensorRestrictionTheory LiftedFiltration

namespace Shukta.TensorValuationExtension

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

/-- A multiplicatively closed family of positively weighted tensors bounds every contraction under the given spectral functional. -/
structure IsAdmissibleWeightFamily (φ : FiniteAlphabetTensor K V → ℝ) (𝒲 : Set (FiniteAlphabetTensor K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (ofFiniteTensor (weightedVertexContraction f w.1.f)) ≤ w.2

noncomputable def lift (φ : FiniteAlphabetTensor K V → ℝ) (𝒲 : Set (FiniteAlphabetTensor K (V ⊕ J) × ℝ)) (U : FiniteAlphabetTensor K (V ⊕ J)) :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (ofFiniteTensor (weightedVertexContraction f (tensorProductLocalFactorization U.f w.1.f))) / w.2}

variable {φ : FiniteAlphabetTensor K V → ℝ} {𝒲 : Set (FiniteAlphabetTensor K (V ⊕ J) × ℝ)}

private lemma tensor_one_value (y : V ⊕ J → Unit) : (1 : FiniteAlphabetTensor K (V ⊕ J)).f y = 1 := rfl

private lemma tensor_mul_value (S T : FiniteAlphabetTensor K (V ⊕ J)) : (S * T).f = tensorProductLocalFactorization S.f T.f := rfl

theorem IsAdmissibleWeightFamily.small (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) U (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (ofFiniteTensor (weightedVertexContraction f (tensorProductLocalFactorization U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := weighted_contraction_preserves_restriction ((hU.mul (SpectralResolution.reductionChain_refl w.1.f)).trans
    (SpectralResolution.sub' (fun _ z ↦ z.2) fun x ↦ one_mul _)) f
  (h.transportData hf).trans (hw.le w hm f')

/-- Every admissible weighted contraction is bounded by the lifted functional times its weight. -/
theorem IsAdmissibleWeightFamily.contract_le_lift_mul_weight (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) (U : FiniteAlphabetTensor K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (ofFiniteTensor (weightedVertexContraction f (tensorProductLocalFactorization U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.comparison_bound_of_compatibility
      (fun y ↦ weightedVertexContraction f (tensorProductLocalFactorization (fun x ↦ if x = y then U.f y else 0) w.1.f))
      (fun x ↦ by simp only [weightedVertexContraction, tensorProductLocalFactorization]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y ↦ hw.small h (ofFiniteTensor fun x ↦ if x = y then U.f y else 0)
        (single_config_restriction_of_nonzero U.f y (1 : FiniteAlphabetTensor K (V ⊕ J)).f (fun _ ↦ ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma actOnFiltration (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) {X} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : SpectralResolution S (tensorProductLocalFactorization U.f w.1.f)) f : φ (ofFiniteTensor (weightedVertexContraction f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := weighted_contraction_preserves_restriction hS f; (h.transportData hf).trans (hw.contract_le_lift_mul_weight h U hm f')

theorem IsAdmissibleWeightFamily.ranked_lift_le_iff (hw : IsAdmissibleWeightFamily φ 𝒲) U {b}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (ofFiniteTensor (weightedVertexContraction f (tensorProductLocalFactorization U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

/-- Forms the direct sum of edge equality tensors with alphabet sizes determined by the exponential of inverse weighted edge lengths. -/
theorem IsAdmissibleWeightFamily.edgeSumTensor (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) : IsTensorValuation (lift φ 𝒲) :=
  ⟨fun S T hST ↦ hw.ranked_lift_le_iff S fun w hm ↦ actOnFiltration hw h T hm (hST.mul (SpectralResolution.reductionChain_refl _)),
    fun X _ F G ↦ hw.ranked_lift_le_iff _ fun w hm f ↦ ((h.transportData (SpectralResolution.sub' (fun _ x ↦ x) fun x ↦ by
      simp [weightedVertexContraction, tensorProductLocalFactorization, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.contract_le_lift_mul_weight h (ofFiniteTensor F) hm f) (hw.contract_le_lift_mul_weight h (ofFiniteTensor G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ ↦ le_antisymm (hw.ranked_lift_le_iff _ fun w hm f ↦ by
      simp [show weightedVertexContraction f (tensorProductLocalFactorization 0 w.1.f) = 0 from funext fun _ ↦ by simp [weightedVertexContraction, tensorProductLocalFactorization], h.zero])
      (by simpa using (h.toIsTensorValuation.entropyProfile_nonneg _).trans
            (hw.contract_le_lift_mul_weight h (ofFiniteTensor (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem IsAdmissibleWeightFamily.lift_one_eq_one (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.ranked_lift_le_iff 1 fun w hm f ↦ (hw.small h 1 (SpectralResolution.reductionChain_refl _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.one_le_of_nonzero_evaluation _ (fun _ ↦ ((), ())) (by
    simp [weightedVertexContraction, tensorProductLocalFactorization, tensor_one_value, show Fintype.card (1 : FiniteAlphabetTensor K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.contract_le_lift_mul_weight h 1 hw.one fun _ _ ↦ 1)

theorem IsAdmissibleWeightFamily.lift_mul_le_weight_mul (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) {w} (hm : w ∈ 𝒲) (U : FiniteAlphabetTensor K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.ranked_lift_le_iff _ fun w' hm' f ↦ (actOnFiltration hw h (1 * U) (hw.mul w hm w' hm')
    (SpectralResolution.sub' (fun _ z ↦ (((), z.1.2), z.1.1, z.2)) fun x ↦ by simp only [tensorProductLocalFactorization, tensor_mul_value, tensor_one_value]; ring)
    f).trans_eq (by dsimp only; ring)

theorem IsAdmissibleWeightFamily.lift_embed_mul_le (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) T (U : FiniteAlphabetTensor K (V ⊕ J)) :
    lift φ 𝒲 (ofFiniteTensor (extendTensorByUnusedVertices J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.ranked_lift_le_iff _ fun w hm f ↦ by
    obtain ⟨f', hf⟩ := weighted_contraction_preserves_restriction (S := tensorProductLocalFactorization (ofFiniteTensor (extendTensorByUnusedVertices J T.f) * U).f w.1.f)
      (T := tensorProductLocalFactorization (extendTensorByUnusedVertices J T.f) (tensorProductLocalFactorization (1 * U).f w.1.f))
      (SpectralResolution.sub' (fun _ z ↦ (z.1.1, ((), z.1.2), z.2)) fun x ↦ by
        simp only [tensorProductLocalFactorization, tensor_mul_value, tensor_one_value, extendTensorByUnusedVertices]; ring) f
    rw [weighted_contraction_of_extended_prod] at hf
    exact (h.transportData hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.contract_le_lift_mul_weight h (1 * U) hm _)
      (h.toIsTensorValuation.entropyProfile_nonneg T)).trans_eq (mul_assoc ..).symm)

theorem IsAdmissibleWeightFamily.le_lift_embed_mul (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) T (U : FiniteAlphabetTensor K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (ofFiniteTensor (extendTensorByUnusedVertices J T.f) * U) := by
  classical
  rcases (h.toIsTensorValuation.entropyProfile_nonneg T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.edgeSumTensor h).entropyProfile_nonneg _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 ↦
    h0.ne' (show φ (ofFiniteTensor T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.ranked_lift_le_iff _ fun w hm f ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s ↦ if s.1 = t default then f j s.2 else 0
  rw [show tensorProductLocalFactorization T.f (weightedVertexContraction f (tensorProductLocalFactorization (1 * U).f w.1.f)) = weightedVertexContraction F (tensorProductLocalFactorization (extendTensorByUnusedVertices J T.f) (tensorProductLocalFactorization (1 * U).f w.1.f)) by
    rw [weighted_contraction_of_extended_prod]; congr 2; ext j u; simp [F]]
  exact actOnFiltration hw h _ hm (SpectralResolution.sub' (fun _ z ↦ ((z.1, z.2.1.2), z.2.2)) fun x ↦ by
    simp only [tensorProductLocalFactorization, tensor_mul_value, tensor_one_value, extendTensorByUnusedVertices]; ring) F

open Set in
/-- There is a spectral point satisfying the prescribed comparison constraints. -/
theorem IsAdmissibleWeightFamily.exists_constrained_spectral_point (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) : ∃ φ' : FiniteAlphabetTensor K (V ⊕ J) → ℝ, CoordinateSubspace φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : FiniteAlphabetTensor K V, φ' (ofFiniteTensor (extendTensorByUnusedVertices J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.edgeSumTensor h).finiteCoordinateSubmodule (hw.lift_one_eq_one h)
    ((range fun w : 𝒲 ↦ (1, w.1.1, w.1.2, 1)) ∪
      range (fun T ↦ (φ T, 1, 1, ofFiniteTensor (extendTensorByUnusedVertices J T.f))) ∪
      range fun T ↦ (1, ofFiniteTensor (extendTensorByUnusedVertices J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.lift_mul_le_weight_mul h hm U
      · simpa using hw.le_lift_embed_mul h T U
      · simpa using hw.lift_embed_mul_le h T U)
  exact ⟨φ', h', fun w hm ↦ by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T ↦
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem embed_contract_restricts {X} [Fintype X] f (W : (V ⊕ J → X) → K) :
    SpectralResolution (extendTensorByUnusedVertices J (weightedVertexContraction f W)) W := by
  classical
  refine ⟨fun u x y ↦ Sum.elim (fun _ ↦ if y = x then 1 else 0) (fun j ↦ f j y) u, fun z ↦ ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v ↦ z (.inl v))]
  · simp [Fintype.prod_sum_type, extendTensorByUnusedVertices, weightedVertexContraction]; rfl
  · intro a ha
    obtain ⟨v, statusFlagWeight⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ ↦ by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [statusFlagWeight]), zero_mul, zero_mul]

end Shukta.TensorValuationExtension
