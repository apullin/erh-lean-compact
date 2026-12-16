module

public import TensorValuation.Defects.TransportHeight
public import TensorValuation.Gaussian.DirectionalLaws
public import TensorValuation.Defects.AdelicPrimeBounds

/-! Transfers comparisons of admissible joins to additive lifts on scale classes and proves that these lifts inherit prime defect bounds. -/

@[expose] public section

namespace Shukta.TensorValuations.AdditiveMinorants
open FiltrationMatrixInput Matrix

variable {ρ κ : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {q J : FiltrationFunctional BinaryIndex} {ℓ : ℕ}

/-- A bound on every admissible join gives a uniform translate bound on scale classes. -/
theorem scale_class_rel_of_join_le_add (hq : IsDegreeMonotoneUnderMatrixChange I E q)
    (a b : AdmissibleFiltrationInput I E) {c : ℝ}
    (h : ∀ t : AdmissibleFiltrationInput I E, q (a.s.joinVal t.s) - q (b.s.joinVal t.s) ≤ c) :
    HasUniformTranslateBound (evalScaleClassFunctional q) (inducedValuation a.valid) (inducedValuation b.valid) c :=
  fun u ↦ u.unitStep fun ht ↦ by
    simpa only [scale_class_add_eq_join, eval_scale_class_of_admissible hq, ← sub_le_iff_le_add'] using h ⟨ht⟩

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} in
theorem real_ultralimit_compatible_bound (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : ∃ (x : ρ → IndexedPartitionFiltration BinaryIndex) (β : ρ → ℝ)
    (hx : ∀ j, PrimeLocalData I E (x j)),
    ∀ q : FiltrationFunctional BinaryIndex, IsDegreeMonotoneUnderMatrixChange I E q → HasUniformTranslateBound (evalScaleClassFunctional q) (inducedValuation (diag_input_valid hx β)) (inducedValuation hs) 0 := by
  choose g hg using hs.2
  have hd := diag_input_valid (fun j ↦ hs.1 (g j)) (s.β ∘ g)
  refine ⟨_, _, hd.1, fun q hq ↦ scale_class_rel_of_join_le_add hq ⟨hd⟩ ⟨hs⟩ fun t ↦ ?_⟩
  simpa only [sub_nonpos] using ChainFromFiltration.le (e := .sumCongr (.refl _) (.refl _))
    hq (hd.joinVal t.valid) (hs.joinVal t.valid) (ChainFromFiltration.joinVal (e := id) (g := g)
      ⟨fun j i ↦ one_apply.trans (hg i j).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩ (.reductionChain_refl _))

variable {Δ : IsScaleClass I E →+ ℝ} (hΔ : ∀ a b c, HasUniformTranslateBound (evalScaleClassFunctional q) a b c → Δ a ≤ Δ b + c)

theorem lift_scale_class_functional_additive (Δ : IsScaleClass I E →+ ℝ) : IsDegreeJoinAdditive I E (liftScaleClassFunctional Δ) :=
  fun s s' hs hs' ↦ by
    simpa only [scale_class_add_eq_join, ← lift_scale_class_functional_apply Δ] using
      Δ.map_add (inducedValuation hs) (inducedValuation hs')

include hΔ

/-- A compatible additive lift is bounded above by the original functional on admissible inputs. -/
theorem lift_scale_class_le_functional (hq : IsDegreeMonotoneUnderMatrixChange I E q) (hsub : IsDegreeJoinSubadditive I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : liftScaleClassFunctional Δ s ≤ q s := by
  simpa only [map_zero, zero_add, ← lift_scale_class_functional_apply Δ] using
    hΔ (inducedValuation hs) 0 (q s) fun u ↦ u.unitStep fun ht ↦ by
      simpa [scale_class_add_eq_join, eval_scale_class_of_admissible hq, add_comm] using hsub _ _ hs ht

attribute [local simp] scale_class_add_eq_join sub_eq_iff_eq_add' in
/-- A compatible additive lift inherits the original prime defect bounds under the subadditivity hypothesis. -/
theorem prime_defect_bounds_of_additive_lift (hq : HasPrimeDegreeLaws I E q J ℓ) (hsub : IsDegreeJoinSubadditive I E q) : HasPrimeDegreeLaws I E (liftScaleClassFunctional Δ) J ℓ := by
  let A := AdmissibleFiltrationInput I E
  have lift_le a b c h :=
    sub_le_iff_le_add'.mpr (hΔ _ _ c (scale_class_rel_of_join_le_add hq.mono a b h))
  have lift_eq (a b : A) {c : ℝ} (h : ∀ t : A, q (a.s.joinVal t.s) - q (b.s.joinVal t.s) = c)
      (u : IsScaleClass I E) : Δ (inducedValuation a.valid + u) - Δ (inducedValuation b.valid + u) = c := by
    have h₁ := lift_le a b c fun t ↦ (h t).le
    have h₂ := lift_le b a (-c) fun t ↦ by linarith [h t]
    simp only [map_add, add_sub_add_right_eq_sub]
    linarith
  let withColumnData (a : A) x β (hx : ∀ i, PrimeLocalData I E (x i)) : A :=
    { s := ⟨a.s.v, x, β⟩, valid := ⟨hx, a.valid.2⟩ }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun s hs ↦
    (lift_scale_class_le_functional hΔ hq.mono hsub hs).trans (hq.le s hs)⟩
  · refine fun s s' p p' m hs hs' h₁ h₂ hv hm ↦ ?_
    classical
    simpa [← lift_scale_class_functional_apply Δ] using
      lift_le ⟨hs'⟩ ⟨hs⟩ 0 fun t ↦ sub_nonpos.mpr (by
        refine hq.mono _ _ (fromBlocks p 0 0 1) (fromBlocks p' 0 0 1) (fromBlocks m 0 0 1)
          (hs.joinVal t.valid) (hs'.joinVal t.valid) ?_ ?_ ?_ ?_
        iterate 3 simp [fromBlocks_multiply, h₁, h₂, joinVal, initialIndicatorProfile, hv]
        rintro (i | i) (j | j) h <;> simp [one_apply] at h
        · exact hm i j h
        · subst j
          exact ⟨rfl, le_rfl⟩)
  · refine fun s u s' hs hs' hu ↦ ?_
    simpa [← lift_scale_class_functional_apply Δ] using
      lift_le ⟨hs.joinVal hs'⟩ ⟨hu⟩ 0 fun t ↦ sub_nonpos.mpr (by
        have ht := t.valid
        have hu' := hu.joinVal ht
        let upper := s.initialIndicatorProfile (fromCols u 0) (s'.joinVal t.s)
        have H : ShiftedSystemIso ((s.initialIndicatorProfile u s').joinVal t.s) upper :=
          ⟨.sumAssoc .., .sumAssoc .., by constructor <;> aesop⟩
        have ht' := hs'.joinVal ht
        have hv : upper.IsAdmissibleInput (PrimeLocalData I E) := by
          obtain ⟨e, g, h⟩ := H
          exact ⟨fun i ↦ by simpa [h.x] using hu'.1 (g.symm i),
            fun j ↦ (hu'.2 (e.symm j)).imp' g fun i hi k ↦ by simpa [h.v] using hi (e.symm k)⟩
        rw [(join_inputs_iso_assoc s s' t.s).eq hq.mono ((hs.joinVal hs').joinVal ht) (hs.joinVal ht'),
          H.eq hq.mono hu' hv]
        exact hq.upperTriangularBound _ _ _ hs ht' hv)
  · refine fun s i hs hi ↦ ?_
    simpa [← lift_scale_class_functional_apply Δ] using
      lift_eq ⟨hi⟩ ⟨hs⟩ (c := 0) (by
        intro t
        classical
        have e : (s.scaleColAndShift i ℓ 1).joinVal t.s = (s.joinVal t.s).scaleColAndShift (.inl i) ℓ 1 := by
          unfold joinVal initialIndicatorProfile scaleColAndShift
          congr 1
          · ext ⟨⟩ ⟨⟩ <;> simp [fromBlocks]
          · ext ⟨⟩ <;> simp
        rw [sub_eq_zero, e]
        exact hq.prime _ _ (hs.joinVal t.valid) (e ▸ hi.joinVal t.valid)) 0
  · refine fun s s' g hs hs' hg ↦ ?_
    let hm := withColumnData ⟨hs⟩ _ s.β fun i ↦ prime_local_data_renaming (hs.1 i) hg
    simpa [← lift_scale_class_functional_apply Δ, hm, withColumnData, mapFiltrations] using
      lift_eq hm ⟨hs⟩ (fun t ↦ sub_eq_zero.mpr (hq.move s t.s g hs t.valid hg)) (inducedValuation hs')
  · refine fun s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂ ↦ ?_
    let hm := withColumnData ⟨hs⟩ _ s.β fun i ↦ prime_local_data_add (hs.1 i) hx'
    simpa [← lift_scale_class_functional_apply Δ, hm, withColumnData, mapFiltrations] using
      lift_eq hm ⟨hs⟩ (fun t ↦ sub_eq_zero.mpr (hq.context s t.s I₁ I₂ x' hs t.valid h₁ hx' h₂ hI hI₁ hI₂)) (inducedValuation hs')
  · refine fun s s' c hs hs' ↦ ?_
    let shifted := withColumnData ⟨hs⟩ s.x (fun i ↦ s.β i + c) hs.1
    simpa [← lift_scale_class_functional_apply Δ, shifted, withColumnData, withShifts] using
      lift_eq shifted ⟨hs⟩ (fun t ↦ sub_eq_iff_eq_add'.mpr (hq.raise s t.s c hs t.valid)) (inducedValuation hs')

end Shukta.TensorValuations.AdditiveMinorants
