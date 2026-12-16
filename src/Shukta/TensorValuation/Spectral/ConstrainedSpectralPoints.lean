module

public import Shukta.TensorRestriction.Spectral.GeodesicDistanceSpectrum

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

variable {φ : FiniteAlphabetTensor K V → ℝ} {𝒲 : Set (FiniteAlphabetTensor K (V ⊕ J) × ℝ)}

open Set in
/-- There is a spectral point satisfying the prescribed comparison constraints. -/
theorem IsAdmissibleWeightFamily.exists_constrained_spectral_point (hw : IsAdmissibleWeightFamily φ 𝒲) (h : CoordinateSubspace φ) : ∃ φ' : FiniteAlphabetTensor K (V ⊕ J) → ℝ, CoordinateSubspace φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : FiniteAlphabetTensor K V, φ' (ofFiniteTensor (extendTensorByUnusedVertices J T.f)) = φ T := by
  have transport {X Y : Type} [Fintype X] [Fintype Y]
      {S : (V ⊕ J → X) → K} {T : (V ⊕ J → Y) → K} (H : SpectralResolution S T) f {b}
      (hb : ∀ g, φ (ofFiniteTensor (weightedVertexContraction g T)) ≤ b) :
      φ (ofFiniteTensor (weightedVertexContraction f S)) ≤ b :=
    let ⟨g, hg⟩ := weighted_contraction_preserves_restriction H f
    (h.transportData hg).trans (hb g)

  let ψ (U : FiniteAlphabetTensor K (V ⊕ J)) :=
    sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (ofFiniteTensor (weightedVertexContraction f (U * w.1).f)) / w.2}

  have upper U {b}
      (H : ∀ w ∈ 𝒲, ∀ f, φ (ofFiniteTensor (weightedVertexContraction f (U * w.1).f)) ≤ b * w.2) : ψ U ≤ b :=
    csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
      rintro _ ⟨w, hm, f, rfl⟩
      exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

  have bound U {w} (hm : w ∈ 𝒲) (f) :
      φ (ofFiniteTensor (weightedVertexContraction f (U * w.1).f)) ≤ ψ U * w.2 :=
    (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
      classical
      rintro _ ⟨w, hm, f, rfl⟩
      exact (div_le_iff₀ (hw.pos w hm)).2 <| h.comparison_bound_of_compatibility
        (fun y ↦ weightedVertexContraction f (tensorProductLocalFactorization (fun x ↦ if x = y then U.f y else 0) w.1.f))
        (fun x ↦ by
          change weightedVertexContraction f (tensorProductLocalFactorization _ _) x = _
          simp only [weightedVertexContraction, tensorProductLocalFactorization]
          rw [sum_comm]
          simp [ite_mul, mul_ite])
        fun y ↦ transport ((SpectralResolution.mul
          (single_config_restriction_of_nonzero U.f y (fun _ : V ⊕ J → Unit ↦ 1) (fun _ ↦ ()) one_ne_zero)
          (.reductionChain_refl w.1.f)).trans (.sub' (fun _ z ↦ z.2) fun _ ↦ one_mul _)) f
          (hw.le w hm)⟩ ⟨w, hm, f, rfl⟩

  have hv : IsTensorValuation ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro S T hST
      exact upper S fun w hm f ↦
        transport (hST.mul (.reductionChain_refl _)) f (bound T hm)
    · intro X _ F G
      refine upper _ fun w hm f ↦ ?_
      rw [add_mul]
      refine (h.subtractProfiles (fun _ x ↦ x) ?_).trans ((h.add ..).trans
        (add_le_add (bound (ofFiniteTensor F) hm f) (bound (ofFiniteTensor G) hm f)))
      intro x
      change weightedVertexContraction f (tensorProductLocalFactorization _ _) x = _
      simp [weightedVertexContraction, tensorProductLocalFactorization, add_mul, mul_add, sum_add_distrib]
      rfl
    · intro X _
      refine le_antisymm (upper _ fun w hm f ↦ ?_) ?_
      · rw [zero_mul]
        refine (h.subtractProfiles (fun _ x ↦ x) ?_).trans_eq (h.zero _)
        intro x
        change weightedVertexContraction f (tensorProductLocalFactorization 0 w.1.f) x = 0
        simp [weightedVertexContraction, tensorProductLocalFactorization]
      · simpa using (h.entropyProfile_nonneg _).trans
          (bound (ofFiniteTensor (0 : (V ⊕ J → X) → K)) hw.one 0)

  have h1 : ψ 1 = 1 := by
    refine le_antisymm (upper 1 fun w hm f ↦ by
      rw [one_mul]
      exact transport (.sub' (fun _ z ↦ z.2) fun _ ↦ one_mul _) f (hw.le w hm)) ?_
    simpa using (h.one_le_of_nonzero_evaluation _ (fun _ ↦ ((), ())) (by
      change (∑ _ : J → Unit × Unit, (∏ _ : J, (1 : K)) * (1 * 1)) ≠ 0
      simp [Fintype.card_unique])).trans
      (bound 1 hw.one fun _ _ ↦ 1)

  let E (T : FiniteAlphabetTensor K V) := ofFiniteTensor (extendTensorByUnusedVertices J T.f)
  have embed T U :
      ψ (E T * U) = φ T * ψ U := by
    apply le_antisymm
    · refine upper _ fun w hm f ↦ ?_
      refine transport (.sub' (T := tensorProductLocalFactorization
        (extendTensorByUnusedVertices J T.f) (U * w.1).f)
        (fun _ z ↦ (z.1.1, z.1.2, z.2)) fun _ ↦ mul_assoc ..) f fun g ↦ ?_
      rw [weighted_contraction_of_extended_prod, h.mul', mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound U hm _) (h.entropyProfile_nonneg T)
    · classical
      change φ T • ψ U ≤ _
      conv_lhs => unfold ψ
      rw [← Real.sSup_smul_of_nonneg (h.entropyProfile_nonneg T)]
      refine csSup_le (Set.Nonempty.smul_set ⟨_, (1, 1), hw.one, 0, rfl⟩) ?_
      rintro _ ⟨_, ⟨w, hm, f, rfl⟩, rfl⟩
      change φ T * _ ≤ _
      rw [← mul_div_assoc, div_le_iff₀ (hw.pos w hm), ← h.mul' T.f]
      let F : J → T.X × _ → K := fun j s ↦ if s.1 = Classical.choice ⟨s.1⟩ then f j s.2 else 0
      convert (transport (.sub' (S := tensorProductLocalFactorization
        (extendTensorByUnusedVertices J T.f) (U * w.1).f)
        (fun _ z ↦ ((z.1, z.2.1), z.2.2)) fun _ ↦ (mul_assoc ..).symm) F
        (bound (E T * U) hm)) using 3
      ext x
      rw [weighted_contraction_of_extended_prod]
      congr 3
      ext j u
      -- The configuration supplies a witness that the left alphabet is inhabited.
      change f j u = ∑ s, if s = Classical.choice ⟨(x default).1⟩ then f j u else 0
      simp
  have unit U : ψ (1 * U) = ψ U :=
    (embed 1 U).trans (by rw [h.one, one_mul])
  obtain ⟨φ', h', hR⟩ := hv.finiteCoordinateSubmodule h1
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨
      ∃ T, r = (φ T, 1, 1, E T) ∨ r = (1, E T, φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U
      · simp only [one_mul, unit]
        refine upper _ fun w' hm' f ↦ (transport
          (.sub' (fun _ z ↦ (z.1.2, z.1.1, z.2)) fun _ ↦ (mul_assoc ..).trans (mul_left_comm ..)) f
          (bound U (hw.mul w hm w' hm'))).trans_eq (by
            dsimp
            ac_rfl)
      all_goals simp [unit, embed])
  exact ⟨φ', h', fun w hm ↦ by simpa [h'.one] using hR _ (.inl ⟨w, hm, rfl⟩), fun T ↦
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, .inr rfl⟩))
      (by simpa [h'.one] using hR _ (.inr ⟨T, .inl rfl⟩))⟩

theorem embed_contract_restricts {X} [Fintype X] f (W : (V ⊕ J → X) → K) :
    SpectralResolution (extendTensorByUnusedVertices J (weightedVertexContraction f W)) W := by
  classical
  refine ⟨fun u x y ↦ Sum.elim (fun _ ↦ unitStep (y = x)) (fun j ↦ f j y) u, fun z ↦ ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [Fintype.prod_sum_type, prod_prop_indicator, ← funext_iff,
    extendTensorByUnusedVertices, weightedVertexContraction, mul_assoc]
  rfl

end Shukta.TensorValuationExtension
