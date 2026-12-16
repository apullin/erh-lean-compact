module

public import TensorValuation.Defects.AdelicPrimeBounds

/-! Defines admissible filtration scale classes and expresses finite prime bounds as inequalities on additive transport heights. -/

@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.AdditiveMinorants

variable {ρ κ ρ' κ' thirdRowType thirdTargetIndex : Type} {I : Finset BinaryIndex} {E : Finset ℝ}

open FiltrationMatrixInput in
theorem joinVal_input_valid [DecidableEq ρ] [DecidableEq ρ'] {Q} {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
    (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) : (s.joinVal s').IsAdmissibleInput Q := by
  refine ⟨by rintro (i | i) <;> [exact hs.1 i; exact hs'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (_ | _) <;> simp [joinVal, initialIndicatorProfile, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (_ | _) <;> simp [joinVal, initialIndicatorProfile, hi]⟩

theorem diag_input_valid [DecidableEq ρ] {Q : IndexedPartitionFiltration BinaryIndex → Prop} {x : ρ → IndexedPartitionFiltration BinaryIndex} (hx : ∀ j, Q (x j))
    β :
    (FiltrationMatrixInput.diagonalEmbedding x β).IsAdmissibleInput Q := ⟨hx, fun j ↦ ⟨j, fun _ ↦ Matrix.one_apply⟩⟩

structure ChainFromFiltration (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem ChainFromFiltration.joinVal {ρ₁ κ₁ rightTargetRowType rightTargetColType : Type} {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} {t : FiltrationMatrixInput BinaryIndex ρ₁ κ₁}
    {t' : FiltrationMatrixInput BinaryIndex rightTargetRowType rightTargetColType} {e : ρ → ρ'} {g} {e₁ : ρ₁ → rightTargetRowType} {g₁}
    (h : ChainFromFiltration s s' e g)
    (h₁ : ChainFromFiltration t t' e₁ g₁) : ChainFromFiltration (s.joinVal t) (s'.joinVal t') (Sum.map e e₁) (Sum.map g g₁) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, h.v, h₁.v, h.x, h₁.x, h.β, h₁.β]

theorem ChainFromFiltration.reductionChain_refl (s : FiltrationMatrixInput BinaryIndex ρ κ) : ChainFromFiltration s s id id := by
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

open Matrix in
theorem ChainFromFiltration.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : FiltrationFunctional BinaryIndex} (hf : IsDegreeMonotoneUnderMatrixChange I E f) {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s.IsAdmissibleInput
    (PrimeLocalData I E))
    (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : ChainFromFiltration s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl ρ'))
    ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl ρ') e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl κ') g) hs' hs ?_ ?_ ?_ fun i' i hq ↦ ?_
  · rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]
  · rw [one_submatrix_mul, mul_submatrix_one]
    ext j i
    exact h.v j i
  · simp [one_apply] at hq
    subst hq
    exact ⟨(h.x i).symm, (h.β i).le⟩

def ShiftedSystemIso s s' := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), ChainFromFiltration s s' e g

theorem ShiftedSystemIso.reductionChain_refl (s : FiltrationMatrixInput BinaryIndex ρ κ) : ShiftedSystemIso s s := by
  exact ⟨.refl _, .refl _, .reductionChain_refl s⟩

theorem ShiftedSystemIso.symm {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (h : ShiftedSystemIso s s') : ShiftedSystemIso s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem ShiftedSystemIso.trans {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} {s'' : FiltrationMatrixInput BinaryIndex thirdRowType thirdTargetIndex} (h : ShiftedSystemIso s s')
    (h' : ShiftedSystemIso s' s'') :
    ShiftedSystemIso s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i ↦ (h.v j i).trans (h'.v _ _),
    fun i ↦ (h.x i).trans (h'.x _), fun i ↦ (h.β i).trans (h'.β _)⟩

theorem ShiftedSystemIso.joinVal {ρ₁ κ₁ rightTargetRowType rightTargetColType : Type} {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} {t : FiltrationMatrixInput BinaryIndex ρ₁ κ₁}
    {t' : FiltrationMatrixInput BinaryIndex rightTargetRowType rightTargetColType} (h : ShiftedSystemIso s s') (h₁ : ShiftedSystemIso t t') : ShiftedSystemIso (s.joinVal t) (s'.joinVal t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.joinVal h₁⟩

theorem join_inputs_iso_comm (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') : ShiftedSystemIso (s.joinVal s') (s'.joinVal s) := by
  exact ⟨.sumComm _ _, .sumComm _ _, by rintro (_ | _) (_ | _) <;> rfl, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) <;> rfl⟩

theorem join_inputs_iso_assoc (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (s'' : FiltrationMatrixInput BinaryIndex thirdRowType thirdTargetIndex) :
    ShiftedSystemIso ((s.joinVal s').joinVal s'') (s.joinVal (s'.joinVal s'')) := ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl,
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def elimChainWitness_empty : FiltrationMatrixInput BinaryIndex Empty Empty := FiltrationMatrixInput.diagonalEmbedding Empty.elim Empty.elim

theorem empty_filtration_input_admissible {Q : IndexedPartitionFiltration BinaryIndex → Prop} : elimChainWitness_empty.IsAdmissibleInput Q := by
  exact ⟨nofun, nofun⟩

theorem empty_join_iso (s : FiltrationMatrixInput BinaryIndex ρ κ) : ShiftedSystemIso (elimChainWitness_empty.joinVal s) s := by
  exact ⟨.emptySum _ _, .emptySum _ _,
    by rintro (_ | _) (_ | _) <;> first | rfl | exact ‹Empty›.elim,
    by rintro (i | _) <;> [exact i.elim; rfl], by rintro (i | _) <;> [exact i.elim; rfl]⟩

theorem ShiftedSystemIso.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : FiltrationFunctional BinaryIndex} (hf : IsDegreeMonotoneUnderMatrixChange I E f) {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s.IsAdmissibleInput
    (PrimeLocalData I E))
    (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) (h : ShiftedSystemIso s s') : f s = f s' := by
  obtain ⟨e', g', h'⟩ := h.symm
  obtain ⟨e, g, h⟩ := h
  exact (h.le hf hs hs').antisymm (h'.le hf hs' hs)

variable (I E) in
/-- Packages a finite filtration matrix input with its row and column instances and prime-local admissibility proof. -/
structure AdmissibleFiltrationInput : Type 1 where
  {ρ κ : Type}
  [fintypeRow : Fintype ρ]
  [decidableEqRow : DecidableEq ρ]
  [fintypeCol : Fintype κ]
  {s : FiltrationMatrixInput BinaryIndex ρ κ}
  valid : s.IsAdmissibleInput (PrimeLocalData I E)

open AdmissibleFiltrationInput in
attribute [instance] fintypeRow decidableEqRow fintypeCol

open ShiftedSystemIso in
instance : Setoid (AdmissibleFiltrationInput I E) := ⟨fun a b ↦ ShiftedSystemIso a.s b.s, fun a ↦ reductionChain_refl a.s, symm, trans⟩

variable (I E) in
def IsScaleClass := Quotient (inferInstance : Setoid (AdmissibleFiltrationInput I E))

def inducedValuation [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput
    (PrimeLocalData I E)) : IsScaleClass I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem IsScaleClass.unitStep {p : IsScaleClass I E → Prop} (a : IsScaleClass I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)), p (inducedValuation hs)) : p a := Quotient.inductionOn a fun b ↦ h b.valid

instance : Add (IsScaleClass I E) :=
  ⟨Quotient.map₂ (fun a b ↦ ⟨joinVal_input_valid a.valid b.valid⟩) fun _ _ h _ _ h' ↦ ShiftedSystemIso.joinVal h h'⟩

instance : Zero (IsScaleClass I E) := ⟨inducedValuation empty_filtration_input_admissible⟩

theorem scale_class_add_eq_join [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) :
    inducedValuation hs + inducedValuation hs' = inducedValuation (joinVal_input_valid hs hs') := rfl

theorem IsScaleClass.quotient_add_assoc (a b c : IsScaleClass I E) : a + b + c = a + (b + c) := by
  exact Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound (join_inputs_iso_assoc x.s y.s z.s)

theorem IsScaleClass.quotient_add_comm (a b : IsScaleClass I E) : a + b = b + a := by
  exact Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (join_inputs_iso_comm x.s y.s)

theorem IsScaleClass.zero_add_scale_class (a : IsScaleClass I E) : 0 + a = a := by
  exact Quotient.inductionOn a fun x ↦ Quotient.sound (empty_join_iso x.s)

open IsScaleClass in
instance : AddCommMonoid (IsScaleClass I E) where
  add_assoc := quotient_add_assoc
  zero_add := zero_add_scale_class
  add_zero a := (quotient_add_comm a 0).trans (zero_add_scale_class a)
  add_comm := quotient_add_comm
  nsmul := nsmulRec

/-- Evaluates a filtration functional on the chosen representative of a scale class. -/
def evalScaleClassFunctional (f : FiltrationFunctional BinaryIndex) (a : IsScaleClass I E) := f (Quotient.out a).s

theorem eval_scale_class_of_admissible [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : FiltrationFunctional BinaryIndex} (hf : IsDegreeMonotoneUnderMatrixChange I E f)
    {s : FiltrationMatrixInput BinaryIndex ρ κ}
    (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : evalScaleClassFunctional f (inducedValuation hs) = f s := ShiftedSystemIso.eq hf (Quotient.out (inducedValuation hs)).valid hs
    (Quotient.mk_out (s := inferInstance) (⟨hs⟩ : AdmissibleFiltrationInput I E))

/-- Extends a function on scale classes to filtration inputs by choosing an admissible class when one exists. -/
def liftScaleClassFunctional (Δ : IsScaleClass I E → ℝ) : FiltrationFunctional BinaryIndex := fun {ρ κ} s ↦
  Δ (@Classical.epsilon _ ⟨0⟩ fun a ↦ ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.IsAdmissibleInput (PrimeLocalData I E)), a = inducedValuation hs)

theorem lift_scale_class_functional_apply [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : IsScaleClass I E → ℝ) {s : FiltrationMatrixInput BinaryIndex ρ κ}
    (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : liftScaleClassFunctional Δ s = Δ (inducedValuation hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (⟨inducedValuation hs, _, _, _, hs, rfl⟩ : ∃ a : IsScaleClass I E,
    ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ) (hs : s.IsAdmissibleInput (PrimeLocalData I E)), a = inducedValuation hs)
  exact congrArg Δ (h.trans (Quotient.sound (ShiftedSystemIso.reductionChain_refl s)))

end Shukta.TensorValuations.AdditiveMinorants
open Finset
namespace Shukta.TensorValuations.AdditiveMinorants

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {J : FiltrationFunctional BinaryIndex} {W : ℝ}

def BoundedLevel [Fintype ρ] [Fintype κ] (J : FiltrationFunctional BinaryIndex) (W : ℝ) (s : FiltrationMatrixInput BinaryIndex ρ κ) (r : ℝ) :=
  ∀ sh w, IsSubgradientAt J s sh → IsTransportWeight s.v sh w → r + weightedLogEntropy s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

open Matrix Fintype in
/-- A transport weight on a join restricts to transport weights on its diagonal blocks, and the corresponding entropies add. -/
private theorem transport_weight_join_blocks (h : IsTransportWeight (s.joinVal s').v sh w) :
    IsTransportWeight s.v (fun i ↦ sh (.inl i)) w.toBlocks₁₁ ∧
      IsTransportWeight s'.v (fun i ↦ sh (.inr i)) w.toBlocks₂₂ ∧
      weightedLogEntropy (s.joinVal s').v w = weightedLogEntropy s.v w.toBlocks₁₁ + weightedLogEntropy s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ ↦ h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ ↦ h.supp _ _ rfl
  refine ⟨⟨fun _ _ ↦ h.nonneg _ _, fun j i ↦ h.supp (.inl j) (.inl i), fun j ↦ ?_, fun i ↦ ?_⟩,
    ⟨fun _ _ ↦ h.nonneg _ _, fun j i ↦ h.supp (.inr j) (.inr i), fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simpa [sum_sum_type, h₁, toBlocks₁₁] using h.row (.inl j)
  · simpa [sum_sum_type, h₂, toBlocks₁₁] using h.col (.inl i)
  · simpa [sum_sum_type, h₂, toBlocks₂₂] using h.row (.inr j)
  · simpa [sum_sum_type, h₁, toBlocks₂₂] using h.col (.inr i)
  · simp [weightedLogEntropy, sum_sum_type, h₁, h₂, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, toBlocks₁₁,
      toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (hAdditivityLaw : IsDegreeJoinAdditive I E J) (hs : s.IsAdmissibleInput (PrimeLocalData I E))
  (hs' : s'.IsAdmissibleInput (PrimeLocalData I E))
include hAdditivityLaw hs hs'

theorem subgradient_inl_of_join (h : IsSubgradientAt J (s.joinVal s') sh) : IsSubgradientAt J s fun i ↦ sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [hAdditivityLaw s s' hs hs', show (s.joinVal s').withShifts (Sum.elim β s'.β) = (s.withShifts β).joinVal s' from rfl,
    hAdditivityLaw (s.withShifts β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile] at this
  beta_reduce
  linarith

theorem subgradient_inr_of_join (h : IsSubgradientAt J (s.joinVal s') sh) : IsSubgradientAt J s' fun i ↦ sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [hAdditivityLaw s s' hs hs', show (s.joinVal s').withShifts (Sum.elim s.β β) = s.joinVal (s'.withShifts β) from rfl,
    hAdditivityLaw s (s'.withShifts β) hs hs'] at this
  simp [Fintype.sum_sum_type, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile] at this
  beta_reduce
  linarith

theorem BoundedLevel.joinVal {r r' : ℝ} (h : BoundedLevel J W s r) (h' : BoundedLevel J W s' r') :
    BoundedLevel J W (s.joinVal s') (r + r') := by
  intro sh w hSubgradBound hw
  obtain ⟨h₁, h₂, hc⟩ := transport_weight_join_blocks hw
  have := h _ _ (subgradient_inl_of_join hAdditivityLaw hs hs' hSubgradBound) h₁
  have := h' _ _ (subgradient_inr_of_join hAdditivityLaw hs hs' hSubgradBound) h₂
  rw [hc, hAdditivityLaw s s' hs hs', mul_add]
  linarith

end sum

theorem weighted_log_entropy_identity [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w}
    (h : IsTransportWeight (1 : Matrix ρ ρ ℤ) sh w) : weightedLogEntropy (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff := fun j i hji ↦ h.supp j i (Matrix.one_apply_ne hji)
  have hdiag := fun j ↦
    (sum_eq_single j (fun i _ hi ↦ hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

/-- A diagonal input satisfies the transport height inequality at the scaled sum of its diagonal shifts. -/
theorem transport_height_diagonal [Fintype ρ] [DecidableEq ρ] (hdiag : HasDiagonalDegreeLaw I E J) {x : ρ → IndexedPartitionFiltration BinaryIndex}
    (hx : ∀ j, PrimeLocalData I E (x j)) (β : ρ → ℝ) : BoundedLevel J W (FiltrationMatrixInput.diagonalEmbedding x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : weightedLogEntropy (FiltrationMatrixInput.diagonalEmbedding x β).v w = 0 := weighted_log_entropy_identity hw
  simp [h0, hdiag x β hx]

open Real in
/-- The finite prime bounds are equivalent to bounding each admissible transport height by the weighted sum of prime functionals. -/
theorem prime_bounds_iff_transport_height_le {P : Finset ℕ} {Δ : ℕ → FiltrationFunctional BinaryIndex} : HasPrimeGapEntropyBound I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ),
      s.IsAdmissibleInput (PrimeLocalData I E) →
      ∀ r, BoundedLevel J (∑ ℓ ∈ P, log ℓ) s r → r ≤ ∑ ℓ ∈ P, log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : FiltrationMatrixInput BinaryIndex ρ κ), ∑ ℓ ∈ P, log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, log ℓ) * J s - ∑ ℓ ∈ P, log ℓ * Δ ℓ s := fun _ ↦ by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨sh, w, hSubgradBound, hw, hc⟩ := h s hs ε hε
    have := hr sh w hSubgradBound hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hSideCondition
    push_neg at hSideCondition
    have := h s hs (∑ ℓ ∈ P, log ℓ * Δ ℓ s + ε) fun sh w hSubgradBound hw ↦ by
      have := hSideCondition sh w hSubgradBound hw
      rw [key] at this
      linarith
    linarith

/-- Collects scale classes and heights satisfying the transport entropy inequality on an admissible representative. -/
def transportHeightSubmonoid (hAdditivityLaw : IsDegreeJoinAdditive I E J) (hdiag : HasDiagonalDegreeLaw I E J) (W : ℝ) :
    AddSubmonoid (IsScaleClass I E × ℝ) where
  carrier := {x | ∃ a : AdmissibleFiltrationInput I E, x.1 = inducedValuation a.valid ∧ BoundedLevel J W a.s x.2}
  zero_mem' := ⟨⟨empty_filtration_input_admissible⟩, rfl, by
    simpa [elimChainWitness_empty] using transport_height_diagonal (W := W) hdiag (x := Empty.elim) (fun j ↦ j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨joinVal_input_valid a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, scale_class_add_eq_join],
      h.joinVal hAdditivityLaw a.valid b.valid h'⟩

end Shukta.TensorValuations.AdditiveMinorants
end
end
