module

public import TensorValuation.Defects.TransportHeight
public import TensorValuation.Gaussian.DirectionalLaws
public import TensorValuation.Defects.AdelicPrimeBounds

/-! Transfers comparisons of admissible joins to additive lifts on scale classes and proves that these lifts inherit prime defect bounds. -/

@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.AdditiveMinorants

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {q J : FiltrationFunctional BinaryIndex} {ℓ : ℕ}

private theorem ShiftedSystemIso.valid [DecidableEq ρ] [DecidableEq ρ'] {Q}
    {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hI : ShiftedSystemIso s s') (hs : s.IsAdmissibleInput Q) : s'.IsAdmissibleInput Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i ↦ by simpa [h.x] using hs.1 (g.symm i), fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' ↦ by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}

/-- A uniform inequality over admissible joins induces the corresponding translated comparison of scale classes. -/
theorem scale_class_rel_of_join_le_add (hq : IsDegreeMonotoneUnderMatrixChange I E q) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : FiltrationMatrixInput BinaryIndex ρ₁ κ₁), t.IsAdmissibleInput (PrimeLocalData I E) → q (s.joinVal t) ≤ q (s'.joinVal t) + c) :
    HasUniformTranslateBound (evalScaleClassFunctional q) (inducedValuation hs) (inducedValuation hs') c := fun u ↦ IsScaleClass.unitStep u fun ht ↦ by
  rw [scale_class_add_eq_join, scale_class_add_eq_join, eval_scale_class_of_admissible hq, eval_scale_class_of_admissible hq]
  exact h _ ht

theorem real_ultralimit_compatible_bound (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : ∃ (x : ρ → IndexedPartitionFiltration BinaryIndex) (β : ρ → ℝ)
    (hx : ∀ j, PrimeLocalData I E (x j)),
    ∀ q : FiltrationFunctional BinaryIndex, IsDegreeMonotoneUnderMatrixChange I E q → HasUniformTranslateBound (evalScaleClassFunctional q) (inducedValuation (diag_input_valid hx β)) (inducedValuation hs) 0 := by
  choose g hg using hs.2
  have hA : ChainFromFiltration (FiltrationMatrixInput.diagonalEmbedding (fun j ↦ s.x (g j)) fun j ↦ s.β (g j)) s id g :=
    ⟨fun j i ↦ ((hg i j).trans Matrix.one_apply.symm).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨fun j ↦ s.x (g j), fun j ↦ s.β (g j), fun j ↦ hs.1 (g j),
    fun q hq ↦ scale_class_rel_of_join_le_add hq _ hs fun t ht ↦ ?_⟩
  rw [add_zero]
  exact ChainFromFiltration.le (e := .sumCongr (.refl _) (.refl _)) hq
    (joinVal_input_valid (diag_input_valid (fun j ↦ hs.1 (g j)) _) ht) (joinVal_input_valid hs ht) (hA.joinVal (.reductionChain_refl t))

open Matrix in
theorem rel_le_of_le_of_ge (hq : IsDegreeMonotoneUnderMatrixChange I E q) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (statusFlagWeight : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    HasUniformTranslateBound (evalScaleClassFunctional q) (inducedValuation hs') (inducedValuation hs) 0 := by
  refine scale_class_rel_of_join_le_add hq hs' hs fun t ht ↦ ?_
  classical
  rw [add_zero]
  refine hq _ _ (fromBlocks p 0 0 1) (fromBlocks p' 0 0 1)
    (fromBlocks m 0 0 1) (joinVal_input_valid hs ht) (joinVal_input_valid hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [fromBlocks_multiply, h₁, h₂, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, statusFlagWeight]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra hSideCondition; exact h (one_apply_ne hSideCondition)
      exact ⟨rfl, le_rfl⟩

/-- The joined input is bounded by its initial indicator profile in the translated comparison relation. -/
theorem join_le_initial_indicator_profile (hq : IsDegreeMonotoneUnderMatrixChange I E q) (hDistanceComparison : HasTriangularDegreeBound I E q) (hs : s.IsAdmissibleInput (PrimeLocalData I E))
    (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) {u : Matrix ρ κ' ℤ} (hu : (s.initialIndicatorProfile u s').IsAdmissibleInput (PrimeLocalData I E)) :
    HasUniformTranslateBound (evalScaleClassFunctional q) (inducedValuation (joinVal_input_valid hs hs')) (inducedValuation hu) 0 := by
  refine scale_class_rel_of_join_le_add hq _ hu fun t ht ↦ ?_
  have hA : ShiftedSystemIso ((s.initialIndicatorProfile u s').joinVal t) (s.initialIndicatorProfile (Matrix.fromCols u 0) (s'.joinVal t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (joinVal_input_valid hu ht)
  rw [add_zero, ShiftedSystemIso.eq hq (joinVal_input_valid (joinVal_input_valid hs hs') ht) (joinVal_input_valid hs (joinVal_input_valid hs' ht))
    (join_inputs_iso_assoc s s' t), ShiftedSystemIso.eq hq (joinVal_input_valid hu ht) hB hA]
  exact hDistanceComparison _ _ _ hs (joinVal_input_valid hs' ht) hB

open FiltrationMatrixInput in
theorem prime_scaled_column_join_eq [DecidableEq κ] (hprime : IsPrimeScaleShiftInvariant I E q ℓ) (hs : s.IsAdmissibleInput (PrimeLocalData I E))
    (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) {i : κ} (hi : (s.scaleColAndShift i ℓ 1).IsAdmissibleInput (PrimeLocalData I E)) :
    q ((s.scaleColAndShift i ℓ 1).joinVal s') = q (s.joinVal s') := by
  classical
  have e : (s.scaleColAndShift i ℓ 1).joinVal s' = (s.joinVal s').scaleColAndShift (.inl i) ℓ 1 := by
    simp only [joinVal, initialIndicatorProfile, scaleColAndShift]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (joinVal_input_valid hs hs') (e ▸ joinVal_input_valid hi hs')

end rel

variable {Δ : IsScaleClass I E →+ ℝ} (hΔ : ∀ a b c, HasUniformTranslateBound (evalScaleClassFunctional q) a b c → Δ a ≤ Δ b + c)

theorem lift_scale_class_functional_additive (Δ : IsScaleClass I E →+ ℝ) : IsDegreeJoinAdditive I E (liftScaleClassFunctional Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [lift_scale_class_functional_apply _ hs, lift_scale_class_functional_apply _ hs', lift_scale_class_functional_apply _ (joinVal_input_valid hs hs'),
    ← map_add, scale_class_add_eq_join]

include hΔ

/-- A fixed difference between functional values under every admissible join is preserved by a compatible additive lift. -/
theorem lift_eq_add_of_join_eq_add (hq : IsDegreeMonotoneUnderMatrixChange I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : FiltrationMatrixInput BinaryIndex ρ κ} (h₁ : s₁.IsAdmissibleInput (PrimeLocalData I E)) (h₂ : s₂.IsAdmissibleInput (PrimeLocalData I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : FiltrationMatrixInput BinaryIndex ρ₁ κ₁),
      t.IsAdmissibleInput (PrimeLocalData I E) → q (s₁.joinVal t) = q (s₂.joinVal t) + c) :
    liftScaleClassFunctional Δ s₁ = liftScaleClassFunctional Δ s₂ + c := by
  rw [lift_scale_class_functional_apply _ h₁, lift_scale_class_functional_apply _ h₂]
  refine le_antisymm (hΔ _ _ _ (scale_class_rel_of_join_le_add hq h₁ h₂ fun t ht ↦ (h t ht).le)) ?_
  have := hΔ _ _ _ (scale_class_rel_of_join_le_add hq h₂ h₁ (c := -c) fun t ht ↦ by linarith [h t ht])
  linarith

/-- A fixed difference under every admissible join is preserved by the lift after joining another admissible input. -/
theorem lift_join_eq_add_of_join_eq_add (hq : IsDegreeMonotoneUnderMatrixChange I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
    (h₁ : s₁.IsAdmissibleInput (PrimeLocalData I E)) (h₂ : s₂.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : FiltrationMatrixInput BinaryIndex ρ₁ κ₁), t.IsAdmissibleInput (PrimeLocalData I E) → q (s₁.joinVal t) = q (s₂.joinVal t) + c) :
    liftScaleClassFunctional Δ (s₁.joinVal s') = liftScaleClassFunctional Δ (s₂.joinVal s') + c := by
  linarith [lift_scale_class_functional_additive Δ _ _ h₁ hs', lift_scale_class_functional_additive Δ _ _ h₂ hs', lift_eq_add_of_join_eq_add hΔ hq h₁ h₂ h]

/-- A compatible additive lift is bounded above by the original functional on admissible inputs. -/
theorem lift_scale_class_le_functional (hq : IsDegreeMonotoneUnderMatrixChange I E q) (hsub : IsDegreeJoinSubadditive I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : liftScaleClassFunctional Δ s ≤ q s := by
  have h := hΔ (inducedValuation hs) 0 (q s) fun u ↦ IsScaleClass.unitStep u fun ht ↦ by
    rw [scale_class_add_eq_join, IsScaleClass.zero_add_scale_class, eval_scale_class_of_admissible hq, eval_scale_class_of_admissible hq, add_comm]
    exact hsub _ _ hs ht
  rw [lift_scale_class_functional_apply _ hs]
  simpa using h

/-- A compatible additive lift inherits the original prime defect bounds under the subadditivity hypothesis. -/
theorem prime_defect_bounds_of_additive_lift (hq : HasPrimeDegreeLaws I E q J ℓ) (hsub : IsDegreeJoinSubadditive I E q) : HasPrimeDegreeLaws I E (liftScaleClassFunctional Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ statusFlagWeight hm
    simpa [lift_scale_class_functional_apply _ hs, lift_scale_class_functional_apply _ hs'] using hΔ _ _ _ (rel_le_of_le_of_ge hq.mono hs hs' h₁ h₂ statusFlagWeight hm)
  upperTriangularBound := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [lift_scale_class_functional_apply _ hu, lift_scale_class_functional_apply _ (joinVal_input_valid hs hs')] using
      hΔ _ _ _ (join_le_initial_indicator_profile hq.mono hq.upperTriangularBound hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (lift_eq_add_of_join_eq_add hΔ hq.mono hi hs fun t ht ↦
      (prime_scaled_column_join_eq hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (lift_join_eq_add_of_join_eq_add hΔ hq.mono ?_ hs hs' fun t ht ↦
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i ↦ prime_local_data_renaming (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (lift_join_eq_add_of_join_eq_add hΔ hq.mono ?_ hs hs' fun t ht ↦
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i ↦ prime_local_data_add (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine lift_join_eq_add_of_join_eq_add hΔ hq.mono ?_ hs hs' fun t ht ↦ hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (lift_scale_class_le_functional hΔ hq.mono hsub hs).trans (hq.le s hs)

end Shukta.TensorValuations.AdditiveMinorants
