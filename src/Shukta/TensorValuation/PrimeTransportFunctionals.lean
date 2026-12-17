module

public import Shukta.TensorValuation.PrimeDefectEntropy
public import Shukta.TensorValuation.GaussianMatrixLaws
public import Shukta.Valuation.BinaryRoutingAmplification
public import Shukta.TensorValuation.GridValuationObstructions
import Shukta.TensorValuation.GaussianSpanGeometry

/-! Constructs prime breakpoint limits and additive transport heights, transfers degree and defect estimates to weighted tensors through ultralimits, and proves the four-cycle tensor approximation obstruction. -/

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
open FiltrationTransportLimits Fintype FiltrationMatrixInput
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem zero_transport_subgradient_empty_rows {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {J : FiltrationFunctional BinaryIndex} {φ : ℕ × ℕ → FixedIndexTensorValuation (BreakpointCoordinate E)}
    (h : ∀ β, Tendsto (fun p ↦ normalizedFiltrationVal (φ p) (s.withShifts β) I p.2 p.1) filtrationLimitUltrafilter (𝓝 (J (s.withShifts β)))) :
    ∃ sh w, IsTransportWeight s.v sh w ∧ IsSubgradientAt J s sh :=
  have h β : J (s.withShifts β) = 0 := tendsto_nhds_unique (h β) (by simp [normalized_val_eq_zero_of_empty_rows])
  have h0 : J s = 0 := h s.β
  ⟨0, 0, by constructor <;> simp, fun β ↦ by simp [h0, h β]⟩

theorem FiltrationLimitFamily.limit_degree_block_shift (Φ : FiltrationLimitFamily F I E) : HasBlockShiftDegreeLaw I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s0 s' c hs hs'
  have key (s : FiltrationMatrixInput BinaryIndex ρ κ) c (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
      Φ.q (s.joinVal s') + card ρ * c ≤ Φ.q ((s.withShifts fun i ↦ s.β i + c).joinVal s') := by
    have hs := hs.joinVal hs'
    have hJ β := Φ.tendsto_normalized_val_to_limit (admissible_input_with_shifts hs β)
    rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
    obtain ⟨sh, w, hw, hg⟩ := zero_transport_subgradient_empty_rows hJ
    on_goal 2 =>
      obtain ⟨n, h⟩ := (eventually_height_two_and_window_card.mono fun p hp ↦
        exists_near_maximal_large_layer (Φ.Φ p) hs hp.2 (two_pos.trans_le hp.1) 0).choice
      obtain ⟨τ, h⟩ := h.choice
      obtain ⟨π, h⟩ := (h.mono fun p h ↦ (exists_coupling_of_nonzero_layer h.1.ne).imp fun _ ↦ And.intro h.1).choice
      obtain ⟨w, hw, hg, -⟩ := exists_transport_subgradient F hs _ Φ.le _ hJ (filtration_ultrafilter_le_filter h)
    all_goals
      clear hρ
      have h3 j := hw.row (.inl j)
      simp [hw.supp (.inl _) (.inr _) rfl] at h3
      simpa [← hw.col, hw.supp (.inr _) (.inl _) rfl, joinVal, initialIndicatorProfile, ← mul_sum, sum_comm (γ := κ), h3,
        withShifts, mul_comm] using hg (Sum.elim (fun i ↦ s.β i + c) s'.β)
  have := key (s0.withShifts fun i ↦ s0.β i + c) (-c) hs
  have := key _ c hs
  simp [withShifts] at *
  linarith

theorem FiltrationLimitFamily.bump_filtration_le_scaled_partition (Φ : FiltrationLimitFamily F I E) (Z : GaussianFiltrationModel F) : IsDegreeBoundedBy I E Φ.q (integralDegreeFunctional Z.F) :=
  fun s hs ↦ le_of_tendsto_of_tendsto (Φ.tendsto_normalized_val_to_limit hs) ((Z.link s I E hs).mono_left filtration_ultrafilter_le_filter)
    (filtration_ultrafilter_le_filter <| eventually_height_two_and_window_card.mono fun p hp ↦
      normalized_val_mono_on_integral hs hp.2 _ (Φ.le p))

variable (C : MinimalFlatValuationData) {ℓ : ℕ} (hℓ : ℓ.Prime)

/-- This is the prime defect functional at the breakpoint positions, using the ordinary flat functional at zero spread. -/
def primeBreakpointFunctional E (p : ℕ × ℕ) :=
  if h : 0 < Flat.halfSupportIntegral (breakpointPositions E p.2 p.1) then C.primeDefectFunctional hℓ _ h
  else fixedIndexValuation C.F.toTensorValuation (breakpointPositions E p.2 p.1)

theorem prime_breakpoint_scale_eq_spread p : (primeBreakpointFunctional C hℓ E p).G = Flat.halfSupportIntegral (breakpointPositions E p.2 p.1) := by
  unfold primeBreakpointFunctional
  split
  exacts [rfl, C.F.flat_growth_eq_perimeter _]

theorem prime_breakpoint_exponent_eq_flat p S :
    (primeBreakpointFunctional C hℓ E p).g S = C.F.g fun v : S ↦ breakpointPositions E p.2 p.1 v := by
  unfold primeBreakpointFunctional
  split <;> rfl

theorem prime_breakpoint_val_le_flat_val p {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (primeBreakpointFunctional C hℓ E p).val T ≤ C.F.val (placeTensor T (breakpointPositions E p.2 p.1)) := by
  unfold primeBreakpointFunctional
  split_ifs with h
  exacts [stabilized_padic_value_le_integral_val hℓ (C.F.flat_growth_eq_perimeter _).le h (prime_gap_nonneg_on_test_tensors C hℓ _ le_rfl h) hT h0, le_rfl]

private theorem breakpoint_spread_pos_of_height_pos j {L} (hL : 0 < L) : 0 < Flat.halfSupportIntegral (breakpointPositions E j L) := by
  rw [family_perimeter_eq_semiperimeter]
  exact hL.trans_le (by simpa [breakpointPositions, EuclideanSpace.dist_eq, Real.sqrt_sq hL.le] using
    dist_le_semiperimeter_of_mem (Set.finite_range (breakpointPositions E j L)).isBounded ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩)

theorem prime_breakpoint_val_smul_prime (p : ℕ × ℕ) (hp : 0 < p.1) {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (primeBreakpointFunctional C hℓ E p).val ((ℓ : ℚ) • T) = (primeBreakpointFunctional C hℓ E p).val T - 1 := by
  have h := breakpoint_spread_pos_of_height_pos (E := E) p.2 (Nat.cast_pos.2 hp)
  rw [primeBreakpointFunctional, dif_pos h]
  exact stabilized_padic_value_smul_prime hℓ (C.F.flat_growth_eq_perimeter _).le h (prime_gap_nonneg_on_test_tensors C hℓ _ le_rfl h) h0

/-- The normalized prime functional values on an admissible input are eventually bounded in absolute value. -/
theorem eventually_bdd_prime_normalized_val (Z : GaussianFiltrationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : FiltrationMatrixInput BinaryIndex ρ κ) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    ∃ K, ∀ᶠ p in filtrationLimitFilter, |normalizedFiltrationVal (primeBreakpointFunctional C hℓ E p) s I p.2 p.1| ≤ K := by
  cases isEmpty_or_nonempty ρ
  · exact ⟨0, by simp [normalized_val_eq_zero_of_empty_rows]⟩
  obtain ⟨K, hK⟩ := exists_layer_coupling_prime_gap_bound C hs (1 - integralDegreeFunctional Z.F s)
  refine ⟨max |integralDegreeFunctional Z.F s - 1 - (card ρ * ∑ r, ∑ i, (abs (Real.log |↑(s.v r i)|) + 1) + 1) / Real.log ℓ|
    |integralDegreeFunctional Z.F s + 1|, ?_⟩
  filter_upwards [eventually_height_two_and_window_card,
    tendsto_limit_height_atTop.eventually_ge_atTop (card ρ * (K + Real.log ℓ)),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))] with p hp hK1 ⟨hd, hu⟩
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 (by linarith)
  specialize h3 {ℓ} (fun _ ↦ primeBreakpointFunctional C hℓ E p) (by simpa) fun _ h T ↦ by
    rw [mem_singleton.1 h, primeBreakpointFunctional, dif_pos]
    exacts [rfl, breakpoint_spread_pos_of_height_pos _ (by linarith)]
  simp only [sum_singleton] at h3
  have := normalized_val_mono_on_integral (ψ := fixedIndexValuation _ _) hs hp.2 p.1 (prime_breakpoint_val_le_flat_val (E := E) C hℓ p)
  have h4 := (le_div_iff₀' (Real.log_pos (Nat.one_lt_cast.2 hℓ.one_lt))).2 (h3.trans (add_le_add (mul_le_mul_of_nonneg_left
    (h2.normalized_counts_is_distribution h1.pos h1.ne).quadratic_load_bound (by positivity)) (div_le_one_of_le₀ hK1 (by linarith))))
  grind

/-- This packages the prime breakpoint functionals and their uniform bounds as a filtration limit family. -/
def primeFiltrationLimitFamily (Z : GaussianFiltrationModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) : FiltrationLimitFamily C.F I E where
  Φ := primeBreakpointFunctional C hℓ E
  scale_eq_breakpoint_spread p _ := prime_breakpoint_scale_eq_spread C hℓ p
  local_size_eq := prime_breakpoint_exponent_eq_flat C hℓ
  le := prime_breakpoint_val_le_flat_val C hℓ
  bdd := eventually_bdd_prime_normalized_val C hℓ Z

open Classical in
/-- This is the filtration limit functional obtained from the prime defect family at a prime index. -/
def primeFiltrationLimit (Z : GaussianFiltrationModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) (ℓ : ℕ) : FiltrationFunctional BinaryIndex :=
  if h : ℓ.Prime then (primeFiltrationLimitFamily C h Z I E).q else fun _ ↦ 0

theorem prime_filtration_limit_eq_of_prime (Z : GaussianFiltrationModel C.F) :
    @primeFiltrationLimit C Z I E ℓ = @FiltrationLimitFamily.q _ _ _ (primeFiltrationLimitFamily C hℓ Z I E) := by
  delta primeFiltrationLimit
  simp [hℓ]

/-- The limiting prime functionals satisfy the adelic entropy bound relative to the Gaussian model's integral degree. -/
theorem prime_limit_has_gap_entropy_bound (Z : GaussianFiltrationModel C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    HasPrimeGapEntropyBound I E (integralDegreeFunctional Z.F) P (primeFiltrationLimit C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  let ψ := fun ℓ ↦ if h : Nat.Prime ℓ then primeBreakpointFunctional C h E else primeBreakpointFunctional C Nat.prime_two E
  have hJ β := (Z.link _ I E (admissible_input_with_shifts hs β)).mono_left filtration_ultrafilter_le_filter
  have hlim := tendsto_finsetSum P fun ℓ h ↦ ((hJ s.β).sub
    (show Tendsto (fun p ↦ normalizedFiltrationVal (ψ ℓ p) s I p.2 p.1) _ (𝓝 (primeFiltrationLimit C Z I E ℓ s)) by
      simpa [ψ, hP ℓ h, primeFiltrationLimit, primeFiltrationLimitFamily] using
        (primeFiltrationLimitFamily C (hP ℓ h) Z I E).tendsto_normalized_val_to_limit hs)).const_mul (Real.log ℓ)
  cases isEmpty_or_nonempty ρ
  · obtain ⟨sh, w, h1, h2⟩ := zero_transport_subgradient_empty_rows hJ
    exact ⟨sh, w, h2, h1, le_of_tendsto' hlim fun _ ↦ by
      simp [normalized_val_eq_zero_of_empty_rows, weightedLogEntropy, hε.le]⟩
  obtain ⟨K, hK⟩ := exists_layer_coupling_prime_gap_bound C hs (1 - integralDegreeFunctional Z.F s)
  obtain ⟨n, hn⟩ := ((eventually_height_two_and_window_card.and ((Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)))).mono
    fun p hp ↦ hK p.2 p.1 hp.1.2 hp.1.1 (by linarith)).choice
  obtain ⟨τ, hτ⟩ := hn.choice
  obtain ⟨π, hπ⟩ := hτ.choice
  obtain ⟨w, hw, hg, hc⟩ := exists_transport_subgradient C.F hs _ (fun _ _ _ _ _ _ ↦ le_rfl) _ hJ
    ((hπ.filter_mono filtration_ultrafilter_le_filter).mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have := le_of_tendsto_of_tendsto hlim (hc.add (tendsto_const_div_limit_height _)) (filtration_ultrafilter_le_filter
    ((hπ.and (tendsto_limit_height_atTop.eventually_ge_atTop 2)).mono fun p h ↦ h.1.2.2 P (fun ℓ ↦ ψ ℓ p) hP fun ℓ hℓ T ↦ by
      simp [ψ, hP ℓ hℓ, primeBreakpointFunctional, breakpoint_spread_pos_of_height_pos _ (two_pos.trans_le h.2)]
      rfl))
  exact ⟨_, w, hg, hw, this.trans (by linarith)⟩

end Shukta.TensorValuations
end
end
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.AdditiveMinorants

variable {ρ κ ρ' κ' thirdRowType thirdTargetIndex : Type} {I : Finset BinaryIndex} {E : Finset ℝ}

structure ChainFromFiltration (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem ChainFromFiltration.joinVal {α β : Type} {s s' t t'} {e : ρ → ρ'} {g : κ → κ'}
    {a : thirdRowType → α} {b : thirdTargetIndex → β}
    (h : ChainFromFiltration s s' e g) (h' : ChainFromFiltration t t' a b) :
    ChainFromFiltration (s.joinVal t) (s'.joinVal t') (Sum.map e a) (Sum.map g b) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, h.v, h'.v, h.x, h'.x, h.β, h'.β]

def ShiftedSystemIso s s' := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), ChainFromFiltration s s' e g

theorem ShiftedSystemIso.reductionChain_refl (s : FiltrationMatrixInput BinaryIndex ρ κ) : ShiftedSystemIso s s :=
  ⟨.refl _, .refl _, by constructor <;> aesop⟩

theorem ShiftedSystemIso.symm {s t} (h : @ShiftedSystemIso ρ κ ρ' κ' s t) : ShiftedSystemIso t s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem ShiftedSystemIso.trans {s t u} (h : @ShiftedSystemIso ρ κ ρ' κ' s t)
    (h' : @ShiftedSystemIso ρ' κ' thirdRowType thirdTargetIndex t u) : ShiftedSystemIso s u := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', by constructor <;> simp [h.v, h'.v, h.x, h'.x, h.β, h'.β]⟩

theorem ShiftedSystemIso.joinVal {α β : Type} {s s' t t'} (h : @ShiftedSystemIso ρ κ ρ' κ' s s')
    (ht : @ShiftedSystemIso α β thirdRowType thirdTargetIndex t t') : ShiftedSystemIso (s.joinVal t) (s'.joinVal t') :=
  let ⟨e, g, h⟩ := h
  let ⟨a, b, k⟩ := ht
  ⟨e.sumCongr a, g.sumCongr b, h.joinVal k⟩

theorem join_inputs_iso_assoc (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ')
    (t : FiltrationMatrixInput BinaryIndex thirdRowType thirdTargetIndex) (u : Matrix ρ κ' ℤ) :
    ShiftedSystemIso ((s.initialIndicatorProfile u s').joinVal t) (s.initialIndicatorProfile (Matrix.fromCols u 0) (s'.joinVal t)) :=
  ⟨.sumAssoc .., .sumAssoc .., by constructor <;> aesop⟩

def elimChainWitness_empty : FiltrationMatrixInput BinaryIndex Empty Empty := FiltrationMatrixInput.diagonalEmbedding Empty.elim Empty.elim

theorem empty_filtration_input_admissible {Q : IndexedPartitionFiltration BinaryIndex → Prop} : elimChainWitness_empty.IsAdmissibleInput Q := ⟨nofun, nofun⟩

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

open Matrix in
theorem ChainFromFiltration.le {f} (hf : IsDegreeMonotoneUnderMatrixChange I E f)
    (a b : AdmissibleFiltrationInput I E) {e : a.ρ ≃ b.ρ} {g}
    (h : ChainFromFiltration a.s b.s e g) : f a.s ≤ f b.s := by
  classical
  refine hf _ _ (submatrix 1 e (Equiv.refl _)) (submatrix 1 (Equiv.refl _) e)
    (submatrix 1 (Equiv.refl _) g) b.valid a.valid ?_ ?_ ?_ fun j i hq ↦ ?_
  · rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]
  · simp
  · rw [one_submatrix_mul, mul_submatrix_one]
    exact Matrix.ext h.v
  · simp [one_apply] at hq
    subst j
    exact ⟨(h.x i).symm, (h.β i).le⟩

theorem ShiftedSystemIso.eq {f} (hf : IsDegreeMonotoneUnderMatrixChange I E f)
    (a b : AdmissibleFiltrationInput I E) (h : ShiftedSystemIso a.s b.s) : f a.s = f b.s :=
  let ⟨_, _, k⟩ := h.symm
  let ⟨_, _, l⟩ := h
  (ChainFromFiltration.le hf a b l).antisymm (ChainFromFiltration.le hf b a k)

open ShiftedSystemIso in
instance instSetoidAdmissibleFiltrationInput : Setoid (AdmissibleFiltrationInput I E) := ⟨fun a b ↦ ShiftedSystemIso a.s b.s, fun a ↦ reductionChain_refl a.s, symm, trans⟩

variable (I E) in
def IsScaleClass := Quotient (inferInstance : Setoid (AdmissibleFiltrationInput I E))

def inducedValuation [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput
    (PrimeLocalData I E)) : IsScaleClass I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem IsScaleClass.unitStep {p : IsScaleClass I E → Prop} (a : IsScaleClass I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)), p (inducedValuation hs)) : p a := Quotient.inductionOn a fun b ↦ h b.valid

open FiltrationValuationLaws (joinVal_input_valid) in
instance instAddIsScaleClass : Add (IsScaleClass I E) :=
  ⟨Quotient.map₂ (fun a b ↦ ⟨joinVal_input_valid a.valid b.valid⟩) fun _ _ h _ _ h' ↦ ShiftedSystemIso.joinVal h h'⟩

instance instZeroIsScaleClass : Zero (IsScaleClass I E) := ⟨inducedValuation empty_filtration_input_admissible⟩

theorem scale_class_add_eq_join [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) :
    inducedValuation hs + inducedValuation hs' = inducedValuation (hs.joinVal hs') := rfl

theorem IsScaleClass.quotient_add_assoc (a b c : IsScaleClass I E) : a + b + c = a + (b + c) := Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound (by
    change ShiftedSystemIso _ _
    simpa only [FiltrationMatrixInput.joinVal, Matrix.fromCols_zero] using join_inputs_iso_assoc x.s y.s z.s 0)

theorem IsScaleClass.quotient_add_comm (a b : IsScaleClass I E) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound
    ⟨.sumComm .., .sumComm .., by constructor <;> rintro (_ | _) <;> first | rfl | rintro (_ | _) <;> rfl⟩

theorem IsScaleClass.zero_add_scale_class (a : IsScaleClass I E) : 0 + a = a :=
  Quotient.inductionOn a fun x ↦ Quotient.sound
    (show ShiftedSystemIso (elimChainWitness_empty.joinVal x.s) x.s from ⟨.emptySum .., .emptySum .., by constructor <;> aesop⟩)

open IsScaleClass in
instance instAddCommMonoidIsScaleClass : AddCommMonoid (IsScaleClass I E) where
  add_assoc := quotient_add_assoc
  zero_add := zero_add_scale_class
  add_zero a := (quotient_add_comm a 0).trans (zero_add_scale_class a)
  add_comm := quotient_add_comm
  nsmul := nsmulRec

/-- Evaluation descends because isomorphic inputs have equal degree. -/
def evalScaleClassFunctional {f} (hf : IsDegreeMonotoneUnderMatrixChange I E f) : IsScaleClass I E → ℝ :=
  Quotient.lift (fun a ↦ f a.s) (ShiftedSystemIso.eq hf)

/-- Extends a function on scale classes to filtration inputs by choosing an admissible class when one exists. -/
def liftScaleClassFunctional (Δ : IsScaleClass I E → ℝ) : FiltrationFunctional BinaryIndex := by
  classical
  exact fun {ρ κ} s ↦ if h : ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ),
      s.IsAdmissibleInput (PrimeLocalData I E) then
    Δ (@inducedValuation _ _ _ _ h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose s h.choose_spec.choose_spec.choose_spec)
  else 0

theorem lift_scale_class_functional_apply [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : IsScaleClass I E → ℝ) {s : FiltrationMatrixInput BinaryIndex ρ κ}
    (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : liftScaleClassFunctional Δ s = Δ (inducedValuation hs) := by
  unfold liftScaleClassFunctional
  rw [dite_eq_left ⟨inferInstance, inferInstance, inferInstance, hs⟩]
  exact congrArg Δ (Quotient.sound (ShiftedSystemIso.reductionChain_refl s))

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

variable [DecidableEq ρ] [DecidableEq ρ'] (hAdditivityLaw : IsDegreeJoinAdditive I E J) (hs : s.IsAdmissibleInput (PrimeLocalData I E))
  (hs' : s'.IsAdmissibleInput (PrimeLocalData I E))
include hAdditivityLaw hs hs'

open Matrix Fintype in
theorem BoundedLevel.joinVal {r r' : ℝ} (h : BoundedLevel J W s r) (h' : BoundedLevel J W s' r') :
    BoundedLevel J W (s.joinVal s') (r + r') := by
  intro sh w hg hw
  have add := hAdditivityLaw s s' hs hs'
  have sub β γ := (hg (Sum.elim β γ)).trans_eq (hAdditivityLaw (s.withShifts β) (s'.withShifts γ) hs hs')
  rw [add] at sub
  simp [FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile] at sub
  have h1 j i := hw.supp (.inl j) (.inr i) rfl
  have h2 j i := hw.supp (.inr j) (.inl i) rfl
  have a := h (sh ∘ Sum.inl) w.toBlocks₁₁ (fun β ↦ by
    have := sub β s'.β
    simp at this
    linarith!)
    ⟨fun _ _ ↦ hw.nonneg _ _, fun j i ↦ hw.supp (.inl j) (.inl i),
      fun j ↦ by simpa [h1, toBlocks₁₁] using hw.row (.inl j),
      fun i ↦ by simpa [h2, toBlocks₁₁] using hw.col (.inl i)⟩
  have b := h' (sh ∘ Sum.inr) w.toBlocks₂₂ (fun γ ↦ by
    have := sub s.β γ
    simp at this
    linarith!)
    ⟨fun _ _ ↦ hw.nonneg _ _, fun j i ↦ hw.supp (.inr j) (.inr i),
      fun j ↦ by simpa [h2, toBlocks₂₂] using hw.row (.inr j),
      fun i ↦ by simpa [h1, toBlocks₂₂] using hw.col (.inr i)⟩
  rw [add, mul_add]
  simpa [weightedLogEntropy, h1, h2, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile,
    toBlocks₁₁, toBlocks₂₂, add_assoc, add_left_comm, add_comm] using add_le_add a b

end sum

open Matrix FiltrationMatrixInput in
/-- A diagonal input satisfies the transport height inequality at the scaled sum of its diagonal shifts. -/
theorem transport_height_diagonal [Fintype ρ] [DecidableEq ρ] (hdiag : HasDiagonalDegreeLaw I E J) {x : ρ → IndexedPartitionFiltration BinaryIndex}
    (hx : ∀ j, PrimeLocalData I E (x j)) (β : ρ → ℝ) : BoundedLevel J W (diagonalEmbedding x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  rw [hdiag x β hx]
  suffices w = 1 by simp [this, weightedLogEntropy, diagonalEmbedding, one_apply, apply_ite]
  ext j i
  have off (i) (e : j ≠ i) := hw.supp j i (one_apply_ne e)
  by_cases e : j = i
  · subst i
    simpa [sum_eq_single_of_mem j (mem_univ j) (fun i _ hi ↦ off i hi.symm)] using hw.row j
  simp_all

open Real in
/-- The finite prime bounds are equivalent to bounding each admissible transport height by the weighted sum of prime functionals. -/
theorem prime_bounds_iff_transport_height_le {P : Finset ℕ} {Δ : ℕ → FiltrationFunctional BinaryIndex} : HasPrimeGapEntropyBound I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ),
      s.IsAdmissibleInput (PrimeLocalData I E) →
      ∀ r, BoundedLevel J (∑ ℓ : P, log (ℓ : ℕ)) s r → r ≤ ∑ ℓ : P, log (ℓ : ℕ) * Δ ℓ s := by
  simp only [HasPrimeGapEntropyBound, ← sum_coe_sort P, mul_sub, sum_sub_distrib, ← sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨sh, w, hSubgradBound, hw, hc⟩ := h s hs ε hε
    have := hr sh w hSubgradBound hw
    grind
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hSideCondition
    have := h s hs (∑ ℓ : P, log (ℓ : ℕ) * Δ ℓ s + ε) fun sh w hg hw ↦ by grind
    linarith

/-- Collects scale classes and heights satisfying the transport entropy inequality on an admissible representative. -/
def transportHeightSubmonoid (hAdditivityLaw : IsDegreeJoinAdditive I E J) (hdiag : HasDiagonalDegreeLaw I E J) (W : ℝ) :
    AddSubmonoid (IsScaleClass I E × ℝ) where
  carrier := {x | ∃ a : AdmissibleFiltrationInput I E, x.1 = inducedValuation a.valid ∧ BoundedLevel J W a.s x.2}
  zero_mem' := ⟨⟨empty_filtration_input_admissible⟩, rfl, by
    simpa [elimChainWitness_empty] using transport_height_diagonal (W := W) hdiag (x := Empty.elim) (fun j ↦ j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨a.valid.joinVal b.valid⟩, by rw [Prod.fst_add, ha, hb]; rfl,
      h.joinVal hAdditivityLaw a.valid b.valid h'⟩

end Shukta.TensorValuations.AdditiveMinorants
end
namespace Shukta.TensorValuations.AdditiveMinorants
open FiltrationMatrixInput Matrix

variable {ρ κ : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {q J : FiltrationFunctional BinaryIndex} {ℓ : ℕ}

variable {Δ : IsScaleClass I E →+ ℝ} {hm : IsDegreeMonotoneUnderMatrixChange I E q}
  (hΔ : ∀ a b c, HasUniformTranslateBound (evalScaleClassFunctional hm) a b c → Δ a ≤ Δ b + c)

include hΔ

attribute [local simp ←] lift_scale_class_functional_apply in
attribute [local simp] scale_class_add_eq_join sub_eq_iff_eq_add' in
/-- A compatible additive lift inherits the original prime defect bounds under the subadditivity hypothesis. -/
theorem prime_defect_bounds_of_additive_lift (hq : HasPrimeDegreeLaws I E q J ℓ) (hsub : IsDegreeJoinSubadditive I E q) : HasPrimeDegreeLaws I E (liftScaleClassFunctional Δ) J ℓ := by
  let A := AdmissibleFiltrationInput I E
  have lift_le (a b : A) {c : ℝ} (h : ∀ t : A, q (a.s.joinVal t.s) ≤ q (b.s.joinVal t.s) + c) :=
    hΔ (inducedValuation a.valid) (inducedValuation b.valid) c fun u ↦ u.unitStep fun ht ↦ h ⟨ht⟩
  have lift_eq (a b : A) {c : ℝ} (h : ∀ t : A, q (a.s.joinVal t.s) = q (b.s.joinVal t.s) + c)
      (u : IsScaleClass I E) : Δ (inducedValuation a.valid + u) = Δ (inducedValuation b.valid + u) + c := by
    simp only [map_add]
    linarith [lift_le a b fun t ↦ (h t).le, lift_le b a (c := -c) fun t ↦ by linarith [h t]]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun s hs ↦ le_trans ?_ (hq.le s hs)⟩
  · refine fun s s' p p' m hs hs' h1 h2 hv hm ↦ ?_
    classical
    simpa using
      lift_le ⟨hs'⟩ ⟨hs⟩ (c := 0) fun t ↦ by
        rw [add_zero]
        refine hq.mono _ _ (fromBlocks p 0 0 1) (fromBlocks p' 0 0 1) (fromBlocks m 0 0 1)
          (hs.joinVal t.valid) (hs'.joinVal t.valid) ?_ ?_ ?_ ?_
        iterate 3 simp [fromBlocks_multiply, h1, h2, joinVal, initialIndicatorProfile, hv]
        rintro (i | i) (j | j) h <;> simp [one_apply] at h
        · exact hm i j h
        · aesop
  · refine fun s u s' hs hs' hu ↦ ?_
    simpa using
      lift_le ⟨hs.joinVal hs'⟩ ⟨hu⟩ (c := 0) fun t ↦ by
        rw [add_zero]
        have hu' := hu.joinVal t.valid
        have H := join_inputs_iso_assoc s s' t.s u
        have ht' := hs'.joinVal t.valid
        have hv : (s.initialIndicatorProfile (fromCols u 0) (s'.joinVal t.s)).IsAdmissibleInput (PrimeLocalData I E) := by
          obtain ⟨e, g, h⟩ := H
          exact ⟨fun i ↦ by simpa [h.x] using hu'.1 (g.symm i),
            fun j ↦ (hu'.2 (e.symm j)).imp' g fun i hi k ↦ by simpa [h.v] using hi (e.symm k)⟩
        rw [ShiftedSystemIso.eq hq.mono ⟨(hs.joinVal hs').joinVal t.valid⟩ ⟨hs.joinVal ht'⟩ (by simpa only [FiltrationMatrixInput.joinVal, Matrix.fromCols_zero] using join_inputs_iso_assoc s s' t.s 0),
          ShiftedSystemIso.eq hq.mono ⟨hu'⟩ ⟨hv⟩ H]
        exact hq.upperTriangularBound _ _ _ hs ht' hv
  · refine fun s i hs hi ↦ ?_
    simpa using
      lift_eq ⟨hi⟩ ⟨hs⟩ (c := 0) (by
        intro t
        classical
        have e : (s.scaleColAndShift i ℓ 1).joinVal t.s = (s.joinVal t.s).scaleColAndShift (.inl i) ℓ 1 := by
          unfold joinVal initialIndicatorProfile scaleColAndShift
          congr 1
          all_goals aesop
        rw [add_zero, e]
        exact hq.prime _ _ (hs.joinVal t.valid) (e ▸ hi.joinVal t.valid)) 0
  · refine fun s t g hs ht hg ↦ ?_
    simpa using
      lift_eq { s := s.mapFiltrations (IndexedPartitionFiltration.move g), valid := ⟨fun i ↦ prime_local_data_renaming (hs.1 i) hg, hs.2⟩ } ⟨hs⟩
        (c := 0) (fun u ↦ by simpa using hq.move s u.s g hs u.valid hg) (inducedValuation ht)
  · refine fun s t a b x hs ht ha hx hb hd hi hj ↦ ?_
    simpa using
      lift_eq { s := s.mapFiltrations (·.add x), valid := ⟨fun i ↦ prime_local_data_add (hs.1 i) hx, hs.2⟩ } ⟨hs⟩
        (c := 0) (fun u ↦ by simpa using hq.context s u.s a b x hs u.valid ha hx hb hd hi hj) (inducedValuation ht)
  · refine fun s t c hs ht ↦ ?_
    simpa using
      lift_eq { s := s.withShifts fun i ↦ s.β i + c, valid := hs } ⟨hs⟩
        (fun u ↦ hq.raise s u.s c hs u.valid) (inducedValuation ht)
  · simpa using
      hΔ (inducedValuation hs) 0 (q s) fun u ↦ u.unitStep fun ht ↦ by
        rw [zero_add, add_comm _ (q s)]
        exact hsub _ _ hs ht

end Shukta.TensorValuations.AdditiveMinorants
namespace Shukta.ValuationConstructions

open FourPointObstruction

/-- Proves the flat-existence statement HasTensorApproximationObstruction by contradiction from the incompressibility theorem. -/
theorem four_cycle_tensor_lower_bound : HasTensorApproximationObstruction := by
  by_contra
  solve_by_elim [false_of_incompressibility_hyps, obstruction_of_no_tensor_obstruction, final_bound_of_grid_reduction]
end Shukta.ValuationConstructions
end
section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations

open AdditiveMinorants in
theorem exists_additive_majorant (I : Finset BinaryIndex) (E : Finset ℝ) (J : FiltrationFunctional BinaryIndex) (hAdditivityLaw : IsDegreeJoinAdditive I E J)
    (hdiag : HasDiagonalDegreeLaw I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → FiltrationFunctional BinaryIndex)
    (hq : ∀ ℓ ∈ P, HasPrimeDegreeLaws I E (q ℓ) J ℓ ∧ IsDegreeJoinSubadditive I E (q ℓ) ∧ IsDegreeSelfJoinHomogeneous I E (q ℓ))
    (hLineNormSqIneq : HasPrimeGapEntropyBound I E J P q) :
    ∃ Δ : ℕ → FiltrationFunctional BinaryIndex, (∀ ℓ ∈ P, HasPrimeDegreeLaws I E (Δ ℓ) J ℓ ∧ IsDegreeJoinAdditive I E (Δ ℓ) ∧ HasDiagonalDegreeLaw I E (Δ ℓ)) ∧
      HasPrimeGapEntropyBound I E J P Δ := by
  classical
  have hw (ℓ : P) := Real.log_pos (Nat.one_lt_cast.2 (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := exists_additive_bounds_of_cofinality
    (B := transportHeightSubmonoid hAdditivityLaw hdiag (∑ ℓ : P, Real.log (ℓ : ℕ))) hw
    (fun ℓ ↦ evalScaleClassFunctional (hq ℓ ℓ.2).1.mono)
    (fun ℓ a b ↦ a.unitStep fun hs ↦ b.unitStep fun ht ↦ (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a ↦ a.unitStep fun hs ↦ (hq ℓ ℓ.2).2.2 _ hs)
    (fun a ↦ a.unitStep fun {ρ κ} _ _ _ {s} hs ↦ by
      choose g hg using hs.2
      have hx j := hs.1 (g j)
      have hd := FiltrationMatrixInput.diag_input_valid hx (s.β ∘ g)
      refine ⟨AdditiveMinorants.inducedValuation hd, _, ⟨⟨hd⟩, rfl, transport_height_diagonal hdiag hx _⟩,
        fun ℓ ↦ ((hq ℓ ℓ.2).1.le _ hd).trans_eq (hdiag _ _ hx), fun ℓ u ↦ u.unitStep fun ht ↦ ?_⟩
      rw [add_zero]
      exact ChainFromFiltration.le (e := .sumCongr (.refl _) (.refl _)) (hq ℓ ℓ.2).1.mono ⟨hd.joinVal ht⟩ ⟨hs.joinVal ht⟩
        (ChainFromFiltration.joinVal (e := id) (g := g)
          ⟨fun j i ↦ Matrix.one_apply.trans (hg i j).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩ (by constructor <;> aesop)))
    (fun _ ⟨a, ha, h⟩ ↦ ha.symm ▸ prime_bounds_iff_transport_height_le.1 hLineNormSqIneq _ a.valid _ h)
  let Δ : ℕ → FiltrationFunctional BinaryIndex := fun ℓ ↦ if h : ℓ ∈ P then liftScaleClassFunctional (D ⟨ℓ, h⟩) else fun _ ↦ 0
  have hS : HasPrimeGapEntropyBound I E J P Δ := prime_bounds_iff_transport_height_le.2 fun s hs r hr ↦
    (hB (AdditiveMinorants.inducedValuation hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq (sum_congr rfl fun ℓ _ => by
      simp [Δ, ℓ.2, lift_scale_class_functional_apply _ hs])
  have hp (ℓ : ℕ) (h : ℓ ∈ P) : HasPrimeDegreeLaws I E (Δ ℓ) J ℓ := by
    simp only [Δ, dif_pos h]
    exact prime_defect_bounds_of_additive_lift (hD ⟨ℓ, h⟩) (hq ℓ h).1 (hq ℓ h).2.1
  refine ⟨Δ, fun ℓ h ↦ ⟨hp ℓ h, fun s s' hs ht ↦ ?_, fun x β hx ↦ ?_⟩, hS⟩
  · simpa only [Δ, dif_pos h, scale_class_add_eq_join, ← lift_scale_class_functional_apply (D ⟨ℓ, h⟩)] using
      (D ⟨ℓ, h⟩).map_add (AdditiveMinorants.inducedValuation hs) (AdditiveMinorants.inducedValuation ht)
  have hd := FiltrationMatrixInput.diag_input_valid hx β
  exact eq_of_weighted_sum_le_of_forall_le hw (t := fun ℓ : P ↦ Δ ℓ _)
    (fun ℓ ↦ ((hp ℓ ℓ.2).le _ hd).trans_eq (hdiag x β hx))
    (prime_bounds_iff_transport_height_le.1 hS _ hd _ (transport_height_diagonal hdiag hx β)) ⟨ℓ, h⟩

namespace DegreeUltralimits
open AdditiveMinorants

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset BinaryIndex} {E : ι → Finset ℝ}

variable (U I E) in
/-- The coordinate and positive level sets eventually contain every finite choice, and every level is positive. -/
structure IsExhaustiveDiscretization : Prop where
  names : ∀ I₀, ∀ᶠ a in U, I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in U, E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace IsExhaustiveDiscretization
variable (ex : IsExhaustiveDiscretization U I E)
include ex

theorem discretized_realization_degree_bound {x : IndexedPartitionFiltration BinaryIndex} (hx : x.ShiftedLatticeFiltration) : ∀ᶠ a in U, PrimeLocalData (I a) (E a) x := by
  obtain ⟨i, hI⟩ := hx.1
  obtain ⟨e, hE⟩ := exists_breakpoints_of_finite_support hx.1
  filter_upwards [ex.names i, ex.levels e hE.1] with a hi he
  exact ⟨hx, HasSpliceSupportBounds.isSupportedFiltration_mono hI hi, hE.mono he (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration) :
    ∀ᶠ a in U, s.IsAdmissibleInput (PrimeLocalData (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i ↦ ex.discretized_realization_degree_bound (hs.1 i)] with a ha using ⟨ha, hs.2⟩


end IsExhaustiveDiscretization

def EquivariantRankArrow (I : Finset BinaryIndex) (E : Finset ℝ) (f J : FiltrationFunctional BinaryIndex) (ℓ : ℕ) : Prop :=
  HasPrimeDegreeLaws I E f J ℓ ∧ IsDegreeJoinAdditive I E f ∧ HasDiagonalDegreeLaw I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : FiltrationFunctional BinaryIndex} {ℓ : ℕ}

namespace EquivariantRankArrow
variable {I : Finset BinaryIndex} {E : Finset ℝ} {f : FiltrationFunctional BinaryIndex} (h : EquivariantRankArrow I E f J ℓ) {s : FiltrationMatrixInput BinaryIndex ρ κ}
  (hs : s.IsAdmissibleInput (PrimeLocalData I E))
include h hs

end EquivariantRankArrow

/-- Takes the real ultralimit of a family of filtration functionals at each matrix input. -/
def ultralimitFiltrationFunctional (U : Ultrafilter ι) (f : ι → FiltrationFunctional BinaryIndex) : FiltrationFunctional BinaryIndex := fun s ↦ realUltralimit U fun a ↦ f a s

variable {f : ι → FiltrationFunctional BinaryIndex} (h : ∀ᶠ a in U, EquivariantRankArrow (I a) (E a) (f a) J ℓ)
  (ex : IsExhaustiveDiscretization U I E)
include h ex

theorem tendsto_ultralimit_filtration_value {s : FiltrationMatrixInput BinaryIndex ρ κ}
    (hs : s.IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration) :
    Tendsto (fun a ↦ f a s) U (𝓝 (ultralimitFiltrationFunctional U f s)) := by
  choose c hc using hs.2
  refine tendsto_real_ultralimit_of_bounded U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, ex.valid hs] with a ha hsa
  refine abs_le_max_abs_abs ?_ (ha.1.le s hsa)
  have hx j := hsa.1 (c j)
  rw [← ha.2.2 _ _ hx]
  exact ChainFromFiltration.le ha.1.mono ⟨FiltrationMatrixInput.diag_input_valid hx _⟩ ⟨hsa⟩
    (e := .refl _) (g := c) ⟨fun j i ↦ Matrix.one_apply.trans (hc i j).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- An exhaustive discretization transfers the finite equivariant rank arrow estimates to the ultralimit functional. -/
theorem uniform_degree_estimates_of_ultralimit : UniformDegreeEstimates IndexedPartitionFiltration.ShiftedLatticeFiltration (ultralimitFiltrationFunctional U f) where
  add s s' hs hs' := by
    refine real_ultralimit_eq_of_tendsto (((tendsto_ultralimit_filtration_value h ex hs).add (tendsto_ultralimit_filtration_value h ex hs')).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h1 h2 using (ha.2.1 s s' h1 h2).symm
  diag x β hx := by
    refine real_ultralimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j ↦ ex.discretized_realization_degree_bound (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' statusFlagWeight hq := by
    refine le_of_tendsto_of_tendsto (tendsto_ultralimit_filtration_value h ex hs') (tendsto_ultralimit_filtration_value h ex hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h1 h2
    exact ha.1.mono s s' p p' q h1 h2 hp hp' statusFlagWeight hq
  upperTriangularBound s u s' hs hs' hb := by
    refine le_of_tendsto_of_tendsto (tendsto_ultralimit_filtration_value h ex (hs.joinVal hs')) (tendsto_ultralimit_filtration_value h ex hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h1 h2 h3
    exact ha.1.upperTriangularBound s u s' h1 h2 h3
  move s g hs hg := by
    refine real_ultralimit_congr_eventuallyEq ?_
    obtain ⟨i, hi⟩ := hg
    filter_upwards [h, ex.valid hs, ex.names i] with a ha hv he
    have hr := HasSpliceSupportBounds.renaming_mono_finset hi he
    have e := ha.2.1 (s.mapFiltrations (IndexedPartitionFiltration.move g)) s ⟨fun i ↦ prime_local_data_renaming (hv.1 i) hr, hv.2⟩ hv
    exact add_right_cancel (b := f a s) (by simpa only [e, ha.2.1 s s hv hv] using ha.1.move s s g hv hv hr)
  context s I1 I2 x' hs hI hx' hSuppExtra hd := by
    refine real_ultralimit_congr_eventuallyEq ?_
    filter_upwards [h, ex.valid hs, ex.discretized_realization_degree_bound hx', ex.names I1, ex.names I2] with a ha hv hl e1 e2
    have e := ha.2.1 (s.mapFiltrations (·.add x')) s ⟨fun i ↦ prime_local_data_add (hv.1 i) hl, hv.2⟩ hv
    exact add_right_cancel (b := f a s) (by simpa only [e, ha.2.1 s s hv hv] using ha.1.context s s I1 I2 x' hv hv hI hl hSuppExtra hd e1 e2)
  raise s c hs := by
    refine real_ultralimit_eq_of_tendsto (((tendsto_ultralimit_filtration_value h ex hs).add_const _).congr' ?_)
    filter_upwards [h, ex.valid hs] with a ha hv
    linarith [ha.1.raise s s c hv hv, ha.2.1 (s.withShifts fun i ↦ s.β i + c) s hv hv, ha.2.1 s s hv hv]

end DegreeUltralimits

theorem GaussianFiltrationModel.integralDegree_joinVal_eq_add {F : Flat} (Z : GaussianFiltrationModel F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    IsDegreeJoinAdditive I E (integralDegreeFunctional Z.F) :=
  fun s t ↦ Shukta.integralDegree_joinVal_eq_add Z.mass _ Z.F s t

theorem GaussianFiltrationModel.integral_degree_diagonal {F : Flat} (Z : GaussianFiltrationModel F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    HasDiagonalDegreeLaw I E (integralDegreeFunctional Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [integralDegreeFunctional_eq_degree]
  refine (matrixFiltrationDegree_one_eq_sum Z.mass (fun j ↦ Z.F (x j)) β).trans ?_
  simp [DegreeUltralimits.gaussian_image_centered Z.normal (hx _).1 (hx _).2.1]

open DegreeUltralimits Ultrafilter in
/-- Compatible prime defect bounds on all finite discretizations yield a global family of prime defect functionals. -/
theorem exists_prime_defect_bounds_of_finite (J : FiltrationFunctional BinaryIndex)
    (h : ∀ (I : Finset BinaryIndex) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → FiltrationFunctional BinaryIndex,
      (∀ ℓ ∈ P, HasPrimeDegreeLaws I E (Δ ℓ) J ℓ ∧ IsDegreeJoinAdditive I E (Δ ℓ) ∧ HasDiagonalDegreeLaw I E (Δ ℓ)) ∧ HasPrimeGapEntropyBound I E J P Δ) :
    ∃ Δ, HasPrimeDefectBounds IndexedPartitionFiltration.ShiftedLatticeFiltration J Δ := by
  let A := Finset BinaryIndex × Finset ℝ × Finset ℕ
  let U := of (atTop : Filter A)
  have hU (a : A) : ∀ᶠ b in U.toFilter, a ≤ b := of_le atTop (eventually_ge_atTop a)
  let E (a : A) := a.2.1.filter (0 < ·)
  let P (a : A) := a.2.2.filter Nat.Prime
  choose Δ hΔ using fun a ↦ h a.1 (E a) (P a) fun _ hℓ ↦ (mem_filter.1 hℓ).2
  have ex : IsExhaustiveDiscretization U Prod.fst E :=
    ⟨fun i ↦ (hU (i, ∅, ∅)).mono fun a ha ↦ ha.1,
      fun e0 hE ↦ (hU (∅, e0, ∅)).mono fun a ha e he ↦ mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he ↦ (mem_filter.1 he).2⟩
  have cov (ℓ : ℕ) (hl : ℓ.Prime) := (hU (∅, ∅, {ℓ})).mono fun a ha ↦
    show ℓ ∈ P a from mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hl⟩
  have hst ℓ hl := (cov ℓ hl).mono fun a ha ↦ (hΔ a).1 ℓ ha
  refine ⟨fun ℓ ↦ ultralimitFiltrationFunctional U fun a ↦ Δ a ℓ,
    fun ℓ hl ↦ uniform_degree_estimates_of_ultralimit (hst ℓ hl) ex,
    fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, ?_⟩
  · refine fun s i hs hs' ↦ ?_
    refine real_ultralimit_congr_eventuallyEq ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h1 h2 using ha.1.prime s i h1 h2
  · refine fun s hs ↦ ?_
    refine le_of_tendsto (tendsto_ultralimit_filtration_value (hst ℓ hℓ) ex hs) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha hv using ha.1.le s hv
  · refine fun s hs p hp ε hε ↦ ?_
    have T := tendsto_finsetSum p fun ℓ hℓ ↦
      ((tendsto_ultralimit_filtration_value (hst ℓ (hp ℓ hℓ)) ex hs).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, hv⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset p).2 fun ℓ hℓ ↦ cov ℓ (hp ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, hSubgradBound, hw, hle⟩ := (hΔ a).2 s hv (ε / 2) (half_pos hε)
    refine ⟨sh, w, hSubgradBound, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ ↦
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 (((hΔ a).1 ℓ hℓ).1.le s hv))
    linarith

open scoped NNReal ENNReal
open Flat (halfSupportIntegral)

/-- Packages a rational tensor with finite coordinate alphabets, planar places, real coordinate weights, and a constant offset. -/
structure WeightedTensor : Type 1 where
  V : Type
  X : V → Type
  [vertexFintype : Fintype V]
  [vertexDecidableEq : DecidableEq V]
  [fiberFintype : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → EuclideanPlane
  wt : ∀ v, X v → ℝ
  weightOffset : ℝ

open WeightedTensor in
attribute [instance] vertexFintype vertexDecidableEq fiberFintype

/-- Reflects a planar place by negating its second coordinate. -/
def reflectVertical (p : EuclideanPlane) : EuclideanPlane := !₂[p 0, -p 1]

namespace WeightedTensor
def channelRepresentative (F : Flat) (a : WeightedTensor) : ℝ := (fixedIndexValuation F.toTensorValuation a.y).weightedTensorValue a.T a.wt + a.weightOffset
open Classical in
def ex (F : Flat) (G : ℝ) (a : WeightedTensor) : ℝ := if a.T = 0 then 0 else Real.exp (a.channelRepresentative F / G)
def integratedStepPenalty (a : WeightedTensor) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.weightOffset

def up (a : WeightedTensor) (c : ℝ) : WeightedTensor := { a with weightOffset := a.weightOffset + c }
/-- Replaces the tensor coefficients while retaining the coordinate types, places, and weights. -/
def replaceTensor (a : WeightedTensor) (T : (∀ v, a.X v) → ℚ) : WeightedTensor := { a with T := T }
/-- Replaces the places, coordinate weights, and constant offset of a weighted tensor. -/
def replacePlacesAndWeights (a : WeightedTensor) (y : a.V → EuclideanPlane) (wt : ∀ v, a.X v → ℝ) (weightOffset : ℝ) : WeightedTensor :=
  { a with y := y, wt := wt, weightOffset := weightOffset }
def scaleFiltration (a : WeightedTensor) (t : ℝ) : WeightedTensor := a.replacePlacesAndWeights (fun v ↦ t • a.y v) (fun v x ↦ t * a.wt v x) (t * a.weightOffset)
def shift (a : WeightedTensor) (c : EuclideanPlane) : WeightedTensor := a.replacePlacesAndWeights (fun v ↦ a.y v + c) a.wt a.weightOffset
def transpose_of_mirror (a : WeightedTensor) : WeightedTensor := a.replacePlacesAndWeights (fun v ↦ reflectVertical (a.y v)) a.wt a.weightOffset

def mul (a b : WeightedTensor) : WeightedTensor where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  fiberFintype := Sum.rec a.fiberFintype b.fiberFintype
  T z := a.T (fun v ↦ z (.inl v)) * b.T fun v ↦ z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  weightOffset := a.weightOffset + b.weightOffset

open Classical in
def toActionUnit {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → EuclideanPlane) : WeightedTensor where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  weightOffset := 0

open Classical in
def copyLabelWithEquality (a : WeightedTensor) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) : WeightedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ ↦ M
  fiberFintype := Sum.rec a.fiberFintype fun _ ↦ inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v ↦ z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ ↦ 0
  weightOffset := a.weightOffset

open Classical in
def applySpecializationData {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ)
    (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
/-- Attaches the tensor selected by a label at one coordinate, with inactive branches padded by empty entries. -/
def attachConditionalTensor (a : WeightedTensor) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedTensor) : WeightedTensor where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p ↦ Option ((Y p.1).X p.2)
  fiberFintype := Sum.rec a.fiberFintype fun _ ↦ inferInstance
  T z := a.T (fun v ↦ z (.inl v)) *
    applySpecializationData (X := fun m ↦ (Y m).X) (c (z (.inl v₀))) (Y _).T fun p ↦ z (.inr p)
  y := Sum.elim a.y fun p ↦ (Y p.1).y p.2
  wt := Sum.rec (fun v x ↦ a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).weightOffset else 0)
    fun p o ↦ o.elim 0 ((Y p.1).wt p.2)
  weightOffset := a.weightOffset

open Classical in
/-- Adds a weight function at a single chosen coordinate of a weighted tensor. -/
def addCoordinateWeight (a : WeightedTensor) (v₀ : a.V) (g : a.X v₀ → ℝ) : WeightedTensor :=
  a.replacePlacesAndWeights a.y (fun v x ↦ a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.weightOffset
end WeightedTensor

/-- Packages finitely many kernel factors that depend only on input and output coordinates at their assigned places. -/
structure PlacewiseTensorKernel (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane)
    (y' : V' → EuclideanPlane) : Type 1 where
  Z : Type
  [finZModEquiv : Fintype Z]
  place : Z → EuclideanPlane
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) →
    A z x₁ x₁' = A z x₂ x₂'

attribute [instance] PlacewiseTensorKernel.finZModEquiv

def WeightedTensor.IsGridStep (a b : WeightedTensor) : Prop :=
  ∃ S : PlacewiseTensorKernel ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.integratedStepPenalty x ≤ b.integratedStepPenalty x'

def WeightedTensor.IsTensorReducible : WeightedTensor → WeightedTensor → Prop := Relation.ReflTransGen WeightedTensor.IsGridStep

def WeightedTensor.divisorDegree (a b : WeightedTensor) : Prop :=
  ∃ (S : PlacewiseTensorKernel (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i =
      if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.integratedStepPenalty x ≤ b.integratedStepPenalty x'

structure HeckeAnalyticTransfer (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [fintypePlaceIndex : Fintype L]
  [decidableEqPlaceIndex : DecidableEq L]
  [fiberFintype : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  weightOffset : ℝ

open HeckeAnalyticTransfer in
attribute [instance] fintypePlaceIndex decidableEqPlaceIndex fiberFintype

namespace HeckeAnalyticTransfer
variable {A B : Type}
/-- Returns the supremum of the norms of the coordinate places. -/
def placeRadius (e : HeckeAnalyticTransfer A) : ℝ := ⨆ l, ‖e.d l‖
def integratedStepPenalty (e : HeckeAnalyticTransfer A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.weightOffset
def up (e : HeckeAnalyticTransfer A) (c : ℝ) : HeckeAnalyticTransfer A := { e with weightOffset := e.weightOffset + c }
def scaleFiltration (e : HeckeAnalyticTransfer A) (t : ℝ) : HeckeAnalyticTransfer A :=
  { e with d := fun l ↦ t • e.d l, wt := fun l x ↦ t * e.wt l x, weightOffset := t * e.weightOffset }
def transpose_of_mirror (e : HeckeAnalyticTransfer A) : HeckeAnalyticTransfer A := { e with d := fun l ↦ reflectVertical (e.d l) }
def pullbackTensorValuation (e : HeckeAnalyticTransfer A) (f : B → A) : HeckeAnalyticTransfer B := { e with T := fun b ↦ e.T (f b) }

open Classical in
def sumCopyFamily (A : Type) [Fintype A] : HeckeAnalyticTransfer A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  weightOffset := 0

def mul (e : HeckeAnalyticTransfer A) (e' : HeckeAnalyticTransfer B) : HeckeAnalyticTransfer (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  fiberFintype := Sum.rec e.fiberFintype e'.fiberFintype
  T ω z := e.T ω.1 (fun l ↦ z (.inl l)) * e'.T ω.2 fun l ↦ z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  weightOffset := e.weightOffset + e'.weightOffset

open Classical in
def indexedSubspaceProduct {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, HeckeAnalyticTransfer (A p)) : HeckeAnalyticTransfer (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l ↦ z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  weightOffset := ∑ p, (e p).weightOffset

open Classical in
def unitPaddedProduct {ι : Type} [Fintype ι] (a : ι → HeckeAnalyticTransfer A) : HeckeAnalyticTransfer (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p ↦ Option ((a p.1).X p.2)
  fiberFintype := Option.rec inferInstance fun _ ↦ inferInstance
  T ω z := if z none = ω.1 then
    WeightedTensor.applySpecializationData (X := fun i ↦ (a i).X) ω.1 ((a ω.1).T ω.2) fun p ↦ z (some p) else 0
  d := fun o ↦ o.elim 0 fun p ↦ (a p.1).d p.2
  wt := Option.rec (fun i ↦ (a i).weightOffset) fun p o ↦ o.elim 0 ((a p.1).wt p.2)
  weightOffset := 0

def IsGridStep (e e' : HeckeAnalyticTransfer A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : PlacewiseTensorKernel ℚ e.X e'.X e.d e'.d,
    (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.integratedStepPenalty x ≤ e'.integratedStepPenalty x'

def IsTensorReducible : HeckeAnalyticTransfer A → HeckeAnalyticTransfer A → Prop := Relation.ReflTransGen IsGridStep
def Eqv (e e' : HeckeAnalyticTransfer A) : Prop := e.IsTensorReducible e' ∧ e'.IsTensorReducible e
/-- A transfer is equivalent under mutual reduction to the standard copy family. -/
def IsCopyFamilyEquivalent [Fintype A] (e : HeckeAnalyticTransfer A) : Prop := e.Eqv (sumCopyFamily A)
end HeckeAnalyticTransfer

/-- Contracts two transfer families against a rational kernel after vertically translating the first family. -/
def contractTransfers {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) :
    WeightedTensor where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  fiberFintype := Sum.rec t.fiberFintype u.fiberFintype
  T z := ∑ β, ∑ α, k β α * t.T β (fun l ↦ z (.inl l)) * u.T α fun l ↦ z (.inr l)
  y := Sum.elim (fun l ↦ t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  weightOffset := t.weightOffset + u.weightOffset

open Classical in
def commonRefinement {A : Type} [Fintype A] (s : ℝ) (t u : HeckeAnalyticTransfer A) : WeightedTensor :=
  (contractTransfers s t u fun β α ↦ if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical HeckeAnalyticTransfer in
def projectiveLineRepresentative {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → HeckeAnalyticTransfer A)
    (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) : WeightedTensor :=
  (contractTransfers s (unitPaddedProduct b) (unitPaddedProduct a) fun β α ↦ if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def HeckeAnalyticTransfer.valuationFiltrationPairingSum (F : Flat) {A : Type} [Fintype A] (τ : HeckeAnalyticTransfer A) : ℝ := (commonRefinement 0 τ (HeckeAnalyticTransfer.sumCopyFamily A)).channelRepresentative F

/-- Every tagged matrix contraction converges to its value in the proposed limit rank function. -/
def IsMatrixTransferLimit (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, HeckeAnalyticTransfer (A σ)) (t : R → ∀ σ, HeckeAnalyticTransfer (A σ)) (r : TaggedMatrixValue C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ ↦ (projectiveLineRepresentative s (fun k ↦ (t (b k).c σ).up (-(s * (b k).h)))
      (fun i ↦ (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

/-- Every fixed member of the transfer family has place radius tending to zero along the filter. -/
def HasVanishingPlaceRadius {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, HeckeAnalyticTransfer (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ ↦ (u c σ).placeRadius) 𝒰 (𝓝 0)


open Classical in
/-- Returns the levels common to all finite level presentations, or the empty set when none exists. -/
def essentialLevels (x : IndexedPartitionFiltration BinaryIndex) : Finset ℝ :=
  if h : ∃ E, HasFiltrationBreakpoints x E then h.choose.filter fun e ↦ ∀ E, HasFiltrationBreakpoints x E → e ∈ E else ∅

open Classical in
/-- Builds a finite transfer that records the configuration and its partition classes at the specified levels. -/
def filtrationTransferAtLevels (I : Finset BinaryIndex) (j : ℕ) (x : IndexedPartitionFiltration BinaryIndex) (E : Finset ℝ) : HeckeAnalyticTransfer (BalancedWindowWord I j) where
  L := Option E
  X := Option.rec (BalancedWindowWord I j) fun _ ↦ IsFrameOrthogonal I j
  fiberFintype := Option.rec inferInstance fun _ ↦ inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.indexedStep (x e) then 1 else 0
  d o := o.elim 0 fun e ↦ !₂[e * windowLogWidth j, 0]
  wt _ _ := 0
  weightOffset := -integratedWordEntropy x I j

/-- Builds the finite transfer associated with a filtration using its essential levels. -/
def filtrationTransfer (I : Finset BinaryIndex) (j : ℕ) (x : IndexedPartitionFiltration BinaryIndex) : HeckeAnalyticTransfer (BalancedWindowWord I j) := filtrationTransferAtLevels I j x (essentialLevels x)

/-- Uses the natural-number hyperfilter for limits of finite approximations. -/
abbrev natHyperfilter : Ultrafilter ℕ := hyperfilter ℕ

/-- The tagged matrix contractions of finite filtration transfers converge on each finite coordinate support. -/
def IsFiltrationTransferLimit (F : Flat) (r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) : Prop :=
  ∀ (I : Finset BinaryIndex) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex))
    (a : ι → Tag (IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ), (∀ k, IsSupportedValidFiltration I (b k).c) → (∀ i, IsSupportedValidFiltration I (a i).c) →
    Tendsto (fun j ↦ (projectiveLineRepresentative 1 (fun k ↦ (filtrationTransfer I j (b k).c).up (-(b k).h))
      (fun i ↦ (filtrationTransfer I j (a i).c).up (a i).h) m).ex F 1) natHyperfilter (𝓝 (r.N b a m))

open Classical in
/-- Copies a finite product alphabet into its coordinate factors at scaled horizontal places with a logarithmic weight offset. -/
def productAlphabetTransfer {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : HeckeAnalyticTransfer (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i ↦ Fin (n i)
  fiberFintype := Option.rec inferInstance fun _ ↦ inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i ↦ !₂[ξ i * windowLogWidth j, 0]
  wt _ _ := 0
  weightOffset := -(windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
/-- Forms a transfer with a distinguished slot and conditional factors for the other slots. -/
def leaveOneOutTransfer {A : Type} [Fintype A] (c : HeckeAnalyticTransfer A) (n : ℕ) (δ h : ℝ) : HeckeAnalyticTransfer A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b ↦ Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p ↦ c.X p.2
  fiberFintype := Sum.rec (fun b ↦ Bool.rec inferInstance inferInstance b) fun _ ↦ inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l ↦ z (.inr (p, l)) else 0
  d := Sum.elim (fun b ↦ if b then !₂[0, h] else 0) fun p ↦ c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ ↦ 0) fun p ↦ c.wt p.2
  weightOffset := n * c.weightOffset

/-- Scales and amplifies a filtration transfer using a Gaussian replication count, then subtracts its pairing with the copy family. -/
def centeredAmplifiedTransfer (F : Flat) (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) (b ε : ℝ) (Ξ j : ℕ) : HeckeAnalyticTransfer (BalancedWindowWord I j) :=
  let τ := leaveOneOutTransfer ((filtrationTransfer I j x).scaleFiltration (Ξ * (1 + ε)))
    ⌊Real.exp (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.valuationFiltrationPairingSum F)

open HeckeAnalyticTransfer in
/-- Packages the Gaussian limits of the single-transfer and shifted two-column tests of a filtration. -/
structure HasGaussianTransferLimits (F : Flat) (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : Prop where
  one : ∀ y ≥ (0 : ℝ),
    Tendsto (fun j ↦ (commonRefinement 1 (sumCopyFamily _) (filtrationTransfer I j (scaleFiltrationRay x y))).ex F 1) natHyperfilter
      (𝓝 (Real.exp (y ^ 2 * filtrationWindowNorm I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β,
    Tendsto (fun j ↦ (projectiveLineRepresentative 1 (fun _ : Unit ↦ sumCopyFamily _)
      (fun o : Bool ↦ if o then (filtrationTransfer I j (scaleFiltrationRay x y)).up β else sumCopyFamily _)
      fun _ _ ↦ 1).ex F 1) natHyperfilter
    (𝓝 (gaussianExpMaxMoment (y * filtrationWindowNorm I x) β 0))

def reductionChain {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m ↦ 𝒱.map (Prod.mk m)

theorem eventually_product_ultrafilter_iff {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S}
    {p : D × S → Prop} :
    (∀ᶠ z in (reductionChain 𝒟 𝒱 : Filter (D × S)), p z) ↔
      ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end Shukta.TensorValuations
namespace Shukta.TensorValuations.WeightedTensorReduction
open WeightedTensor
variable {a b : WeightedTensor}

section placewiseFactorization
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → EuclideanPlane} {y' : V' → EuclideanPlane}
  (S : PlacewiseTensorKernel K X X' y y')

open Classical in
def framePairingData [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z ↦ S.A z α β else 0

open Classical in
def stepRankOscillation (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v :=
  if some (S.p' v) = o then x' v else x₀ v

theorem frame_pairing_data_on_spliced_input [Zero K] [One K] (x₀ : ∀ v, X' v)
    (ζ : Option S.Z → ∀ v, X v) (η : Option S.Z → ∀ v, X' v) (o : Option S.Z)
    (h : ∀ v, some (S.p' v) ≠ o → η o v = x₀ v) :
    framePairingData S x₀ o (ζ o) (η o) =
      o.elim 1 fun z ↦ S.A z (fun v ↦ ζ (some (S.p v)) v) (fun v ↦ η (some (S.p' v)) v) := by
  rw [framePairingData, if_pos h]
  cases o
  · rfl
  · exact S.loc _ _ _ _ _ (fun _ hv ↦ by rw [hv]) (fun _ hv ↦ by rw [hv])

/-- The sum over padded block assignments collapses to the sum over the single assembled assignment. -/
theorem sum_prod_frame_pairing_eq [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z]
    [∀ v, Fintype (X' v)] (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, framePairingData S x₀ o (ζ o) (η o)) *
        t (fun v ↦ η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v ↦ ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (stepRankOscillation S x₀) (fun _ _ hx ↦ funext fun v ↦ ?_) _ _
    (fun η hη ↦ ?_) fun x' ↦ ?_).symm
  · simpa [stepRankOscillation] using congrFun (congrFun hx (some (S.p' v))) v
  · by_contra h
    have h' o : framePairingData S x₀ o (ζ o) (η o) ≠ 0 :=
      fun e ↦ left_ne_zero_of_mul h (prod_eq_zero (mem_univ o) e)
    refine hη ⟨(fun v ↦ η (some (S.p' v)) v), funext fun o ↦ funext fun v ↦ ?_⟩
    unfold stepRankOscillation
    split
    · grind
    · exact (((@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 (h' o)).1 _ ‹_›).symm
  · have e o := frame_pairing_data_on_spliced_input S x₀ ζ (stepRankOscillation S x₀ x') o fun _ h ↦ if_neg h
    simp only [e, stepRankOscillation, if_true, Fintype.prod_option, Option.elim, one_mul]
end placewiseFactorization

theorem divisorDegree.target_ne_zero (h : a.divisorDegree b) (h0 : a.T ≠ 0) : b.T ≠ 0 := fun hb ↦ by
  obtain ⟨S, e, hc, -⟩ := h
  exact h0 (funext fun x ↦ by simpa [hb] using (hc x e le_rfl).symm)

theorem divisorDegree.channel_representative_le (F : Flat) (h : a.divisorDegree b) (h0 : a.T ≠ 0) : a.channelRepresentative F ≤ b.channelRepresentative F := by
  classical
  have hb := divisorDegree.target_ne_zero h h0
  obtain ⟨S, e, hc, hw⟩ := h
  have fib : ∀ {W : Type} [Fintype W] {Z : W → Type} (q : W → S.Z) (w : ∀ v, Z v → ℝ)
      (ζ : Option S.Z → ∀ v, Z v),
      ∑ o, ∑ v with some (q v) = o, w v (ζ o v) = ∑ v, w v (ζ (some (q v)) v) := fun q w ζ ↦ by
    rw [← sum_fiberwise univ fun v => some (q v)]
    exact sum_congr rfl fun o _ ↦ sum_congr rfl fun v statusFlagWeight ↦ by rw [(mem_filter.1 statusFlagWeight).2]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → EuclideanPlane := fun o ↦ o.elim 0 S.place
  have hExpLogEquality := weighted_val_push F.toTensorValuation (some ∘ S.p) h0 y a.wt
  have hSecondWitness := weighted_val_push F.toTensorValuation (some ∘ S.p') hb y b.wt
  simp only [Function.comp_def, y, Option.elim, ← S.hp, ← S.hp'] at hExpLogEquality hSecondWitness
  unfold channelRepresentative
  rw [← hExpLogEquality, ← hSecondWitness]
  have key := (weighted_val_le_of_rational_reduction F.toTensorValuation y
    (ws := fun o α ↦ ∑ v with (some ∘ S.p) v = o, a.wt v (α v))
    (wt := fun o α ↦ ∑ v with (some ∘ S.p') v = o, b.wt v (α v) + if o = none then b.weightOffset - a.weightOffset else 0)
    (fun o α β ↦ framePairingData S x₀ o α β) e ?_ (Shukta.push_tensor_ne_zero h0 (some ∘ S.p)) fun ζ η hη hA ↦ ?_).trans
    (FixedIndexTensorValuation.weighted_val_le_add_of_weight_bound _ (Shukta.push_tensor_ne_zero hb (some ∘ S.p'))
      (comparisonWeight := fun o α ↦ ∑ v with (some ∘ S.p') v = o, b.wt v (α v)) (c := b.weightOffset - a.weightOffset)
      fun _ _ ↦ by simp [sum_add_distrib])
  · simp only [Function.comp_def, y, Option.elim] at key
    linarith
  · intro ζ i hi
    simpa [push] using (congrArg (Polynomial.coeff · i)
      (sum_prod_frame_pairing_eq S _ ζ fun x' ↦ Polynomial.C (b.T x'))).trans (hc _ i hi)
  · have := hw _ _ hη fun z ↦
      (frame_pairing_data_on_spliced_input S x₀ ζ η (some z) ((@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 (hA _)).1) ▸ hA (some z)
    simp only [Function.comp_apply, fib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    simp only [integratedStepPenalty, Function.comp_apply] at this
    linarith

open Polynomial in
theorem IsGridStep.degreeObjective (h : a.IsGridStep b) : a.divisorDegree b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' ↦ C (S.A z x x'),
    fun z _ _ _ _ h h' ↦ congrArg _ (S.loc z _ _ _ _ h h')⟩, 0,
    fun x i hi ↦ ?_, fun x x' hb hA ↦ hw x x' hb fun z ↦ C_ne_zero.1 (hA z)⟩
  obtain rfl := Nat.le_zero.1 hi
  simp [← map_prod, ← map_mul, ← map_sum, hT x]

/-- A placewise relation assigning a unique supported target to each supported source gives a weight-compatible tensor reduction. -/
theorem IsGridStep.of_functional_placewise_relation (S : PlacewiseTensorKernel Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.integratedStepPenalty x ≤ b.integratedStepPenalty x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) →
      x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.IsGridStep b := by
  classical
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' ↦ if S.A z x x' then 1 else 0,
    fun z x₁ x₂ x₁' x₂' h h' ↦ by simp only [S.loc z x₁ x₂ x₁' x₂' h h']⟩,
    fun x ↦ ?_, fun x x' hb hA ↦ (hT x x' hb fun z ↦ by simpa using hA z).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases hx : a.T x = 0
  · rw [hx, sum_eq_zero fun x' _ ↦ ite_eq_right_iff.2 fun hr ↦ ?_]
    by_contra hb
    grind
  · obtain ⟨x', hb, hr⟩ := hex x hx
    rw [sum_eq_single x' (fun x₂ _ h2 ↦ ite_eq_right_iff.2 fun hr₂ ↦ ?_) (by simp), if_pos hr, (hT x x' hb hr).1]
    by_contra hb₂
    exact h2 (huniq x x₂ x' hb₂ hb hr₂ hr)

/-- Coordinate pullback with local multipliers gives a reduction when it reproduces coefficients and respects weights on the support. -/
theorem IsGridStep.of_coordinate_pullback (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v ↦ r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.integratedStepPenalty z ≤ b.integratedStepPenalty fun v ↦ r v (z (h v))) : a.IsGridStep b := by
  classical
  refine ⟨⟨a.V, a.y, id, h, fun _ ↦ rfl, hy,
    fun u x x' ↦ f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' e e' ↦ ?_⟩, fun x ↦ ?_, fun x x' hb hA ↦ ?_⟩
  · grind
  · have hi (x' : ∀ v, b.X v) : (∀ u v, h v = u → x' v = r v (x (h v))) ↔
        x' = fun v ↦ r v (x (h v)) :=
      ⟨fun H ↦ funext fun v ↦ H _ v rfl, fun H u v _ ↦ H ▸ rfl⟩
    simp only [prod_mul_distrib, Fintype.prod_boole, hi]
    simp_all
  · obtain rfl : x' = fun v ↦ r v (x (h v)) := funext fun v ↦
      (ite_ne_right_iff.1 (right_ne_zero_of_mul (hA (h v)))).1 v rfl
    exact hw x (hT x ▸ mul_ne_zero (prod_ne_zero_iff.2 fun u _ ↦ left_ne_zero_of_mul (hA u)) hb)

theorem total_weight_mul (a b : WeightedTensor) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).integratedStepPenalty z = a.integratedStepPenalty (fun v ↦ z (.inl v)) + b.integratedStepPenalty fun v ↦ z (.inr v) := by
  change (∑ v : a.V ⊕ b.V, _) + _ = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm ..

open Flat (halfSupportIntegral)
variable (F : Flat)

theorem channel_representative_of_empty (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.channelRepresentative F = a.weightOffset := by
  rw [channelRepresentative, show a.wt = 0 from funext hV.elim, FixedIndexTensorValuation.weighted_val_zero_weight_eq _ ha]
  simp [fixedIndexValuation, F.val_eq_zero_of_constant_placement _ _ fun u ↦ hV.elim u]

theorem mul_tensor_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem channel_representative_mul (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).channelRepresentative F = a.channelRepresentative F + b.channelRepresentative F := by
  classical
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x', -⟩ := Function.ne_iff.1 hb
  let X := (∀ i, a.X i) × (∀ i, b.X i)
  let y := (a.mul b).y
  let φ := fixedIndexValuation F.toTensorValuation y
  let wa (v : a.V ⊕ b.V) (z : ∀ i, a.X i) := ∑ i : a.V with Sum.inl i = v, a.wt i (z i)
  let wb (v : a.V ⊕ b.V) (z : ∀ i, b.X i) := ∑ i : b.V with Sum.inr i = v, b.wt i (z i)
  let W v (z : X) := wa v z.1 + wb v z.2
  let f : ∀ v, (a.mul b).X v → X :=
    fun | .inl i, z => (Function.update x i z, x') | .inr j, z => (x, Function.update x' j z)
  let g : ∀ v, X → (a.mul b).X v := fun | .inl i, z => z.1 i | .inr j, z => z.2 j
  have fg v z : g v (f v z) = z := by cases v <;> exact Function.update_self ..
  have w v z : W v z = (a.mul b).wt v (g v z) := by cases v <;> simp [W, wa, wb, g, mul, filter_eq']
  have ha' := Shukta.push_tensor_ne_zero ha (Sum.inl (β := b.V))
  have hb' := Shukta.push_tensor_ne_zero hb (Sum.inr (α := a.V))
  let T := tensorProductLocalFactorization (push Sum.inl a.T) (push Sum.inr b.T)
  have hT (z : a.V ⊕ b.V → X) : T z = (a.mul b).T (fun v ↦ g v (z v)) := rfl
  have e := le_antisymm
    (φ.weighted_val_le_of_coordinate_map f (fun z ↦ ((hT _).trans (congrArg (a.mul b).T (funext fun v ↦ fg v (z v)))).symm)
      (mul_tensor_ne_zero ha hb) (wt := W) fun v z ↦ ((w v (f v z)).trans (congrArg ((a.mul b).wt v) (fg v z))).ge)
    (φ.weighted_val_le_of_coordinate_map g hT (Shukta.tensor_mul_ne_zero ha' hb') (ws := W) fun v z ↦ (w v z).le)
  have h := (e.trans (weighted_val_tensor_product F.toTensorValuation y ha' hb' wa wb)).trans
    (congrArg₂ (· + ·) (weighted_val_push F.toTensorValuation Sum.inl ha y a.wt)
      (weighted_val_push F.toTensorValuation Sum.inr hb y b.wt))
  unfold channelRepresentative
  rw [h]
  exact add_add_add_comm ..

open Classical in
@[reducible] def indexedSubspaceProduct {M : Type} [Fintype M] (Y : M → WeightedTensor) : WeightedTensor where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l ↦ z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  weightOffset := ∑ m, (Y m).weightOffset

theorem total_weight_indexed_product {M : Type} [Fintype M] (Y : M → WeightedTensor) (z : ∀ p, (indexedSubspaceProduct Y).X p) :
    (indexedSubspaceProduct Y).integratedStepPenalty z = ∑ m, (Y m).integratedStepPenalty fun l ↦ z ⟨m, l⟩ := by
  simp [integratedStepPenalty, Fintype.sum_sigma, sum_add_distrib]

theorem indexed_product_tensor_ne_zero {M : Type} [Fintype M] {Y : M → WeightedTensor} (h : ∀ m, (Y m).T ≠ 0) :
    (indexedSubspaceProduct Y).T ≠ 0 := by
  choose x hx using fun m ↦ Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p ↦ x p.1 p.2, prod_ne_zero_iff.2 fun m _ ↦ hx m⟩

theorem indexed_product_reduces_to_reindex {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → WeightedTensor) :
    (indexedSubspaceProduct Y).IsGridStep (indexedSubspaceProduct fun m ↦ Y (e m)) := by
  refine IsGridStep.of_coordinate_pullback (fun p ↦ ⟨e p.1, p.2⟩) (fun _ ↦ rfl) (fun _ _ ↦ 1) (fun _ x ↦ x)
    (fun z ↦ by simpa using (e.prod_comp fun m ↦ (Y m).T fun l ↦ z ⟨m, l⟩).symm) fun z _ ↦ ?_
  rw [total_weight_indexed_product, total_weight_indexed_product]
  exact (e.sum_comp _).ge

theorem channel_option_product_eq_head_mul {M : Type} [Fintype M] (Y : Option M → WeightedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (indexedSubspaceProduct Y).channelRepresentative F = ((Y none).mul (indexedSubspaceProduct fun m ↦ Y (some m))).channelRepresentative F := by
  let t := indexedSubspaceProduct fun m ↦ Y (some m)
  let a := indexedSubspaceProduct Y
  let b := (Y none).mul t
  let f : b.V → a.V := Sum.elim (fun l ↦ ⟨none, l⟩) fun p ↦ ⟨some p.1, p.2⟩
  let g : a.V → b.V := fun | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩
  let cf : ∀ v, a.X (f v) → b.X v := fun | .inl _, x => x | .inr _, x => x
  let cg : ∀ v, b.X (g v) → a.X v := fun | ⟨none, _⟩, x => x | ⟨some _, _⟩, x => x
  change a.channelRepresentative F = b.channelRepresentative F
  refine le_antisymm (divisorDegree.channel_representative_le F (IsGridStep.degreeObjective ?_) (indexed_product_tensor_ne_zero h))
    (divisorDegree.channel_representative_le F (IsGridStep.degreeObjective ?_) (mul_tensor_ne_zero (h none) (indexed_product_tensor_ne_zero fun m ↦ h (some m))))
  · refine IsGridStep.of_coordinate_pullback f (fun v ↦ by cases v <;> rfl) (fun _ _ ↦ 1) cf
      (fun z ↦ by simp only [prod_const_one, one_mul]; exact Fintype.prod_option _) fun z _ ↦ ?_
    dsimp only [a, b, f, cf, t] at *
    rw [total_weight_mul, total_weight_indexed_product, Fintype.sum_option]
    exact add_le_add le_rfl (total_weight_indexed_product (fun m ↦ Y (some m)) fun p ↦ z ⟨some p.1, p.2⟩).ge
  · refine IsGridStep.of_coordinate_pullback g (fun p ↦ by rcases p with ⟨_ | m, l⟩ <;> rfl) (fun _ _ ↦ 1) cg
      (fun z ↦ by
        simp only [prod_const_one, one_mul]
        exact (Fintype.prod_option fun o ↦ (Y o).T fun l ↦ cg ⟨o, l⟩ (z (g ⟨o, l⟩))).symm)
      fun z _ ↦ ?_
    dsimp only [a, b, g, cg, t] at *
    rw [total_weight_mul, total_weight_indexed_product Y, Fintype.sum_option]
    exact add_le_add le_rfl (total_weight_indexed_product _ _).le

open Fintype IsGridStep in
/-- The channel representative of a finite product of nonzero tensors is the sum of the representatives. -/
theorem channel_representative_indexed_product {M : Type} [Fintype M] (Y : M → WeightedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (indexedSubspaceProduct Y).channelRepresentative F = ∑ m, (Y m).channelRepresentative F := by
  revert Y
  refine induction_empty_option
    (P := fun M _ ↦ ∀ Y : M → WeightedTensor, (∀ m, (Y m).T ≠ 0) → (indexedSubspaceProduct Y).channelRepresentative F = ∑ m, (Y m).channelRepresentative F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := ofEquiv β e.symm
    have h1 := divisorDegree.channel_representative_le F (IsGridStep.degreeObjective (indexed_product_reduces_to_reindex e Y)) (indexed_product_tensor_ne_zero h)
    have h2 := divisorDegree.channel_representative_le F (IsGridStep.degreeObjective (indexed_product_reduces_to_reindex e.symm fun m ↦ Y (e m))) (indexed_product_tensor_ne_zero fun _ ↦ h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ ↦ h _]
    exact sum_equiv e _ _ fun _ ↦ rfl
  · intro Y h
    rw [channel_representative_of_empty (a := indexedSubspaceProduct Y) F ⟨fun p ↦ p.1.elim⟩ (indexed_product_tensor_ne_zero h)]
    simp
  · intro α _ ih Y h
    rw [channel_option_product_eq_head_mul F Y h, channel_representative_mul F (h none) (indexed_product_tensor_ne_zero fun _ ↦ h _), ih _ fun _ ↦ h _,
      sum_option]

@[reducible] def pow (a : WeightedTensor) (n : ℕ) : WeightedTensor where
  V := a.V
  X v := Fin n → a.X v
  T := approx_tensor_pow n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  weightOffset := n * a.weightOffset

theorem channel_representative_pow (ha : a.T ≠ 0) (n : ℕ) : (pow a n).channelRepresentative F = n * a.channelRepresentative F := by simp [channelRepresentative, FixedIndexTensorValuation.weighted_tensor_pow_val_eq_mul _ ha, mul_add]

theorem total_weight_tensor_pow (a : WeightedTensor) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).integratedStepPenalty z = ∑ i, a.integratedStepPenalty fun v ↦ z v i := by simp [integratedStepPenalty, pow, sum_add_distrib, sum_comm (γ := Fin n), nsmul_eq_mul]

open Classical in
@[reducible] def indexedStep (a : WeightedTensor) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    WeightedTensor :=
  { pow a n with T := fun z ↦ if comparisonMap c (z u) = k then approx_tensor_pow n a.T z else 0 }

/-- Uniform linear bounds on the channel representatives of nonzero fixed-type slices bound the original representative. -/
theorem channel_le_of_all_type_slices (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (indexedStep a u c n k).T ≠ 0 → (indexedStep a u c n k).channelRepresentative F ≤ n * s) : a.channelRepresentative F ≤ s := by
  rw [channelRepresentative, ← le_sub_iff_add_le]
  let φ := fixedIndexValuation F.toTensorValuation a.y
  refine φ.weighted_tensor_value_le ha fun n τ hp ↦ ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  let k := comparisonMap c (z u)
  let b := indexedStep a u c n k
  have hτ := profile_eq_of_graded_layer_ne_zero hz
  have he (x : ∀ v, Fin n → a.X v) (hx : ∀ v, comparisonMap id (x v) = τ v) :
      selectedGradedLayers (fun _ x ↦ x) a.T n τ x = b.T x := by
    rw [graded_layer_apply_of_profile_eq (fun _ x ↦ x) a.T hx]
    exact (ite_eq_left (label_counts_eq_of_symbol_counts_eq c ((hx u).trans (hτ u).symm))).symm
  have hn : b.T ≠ 0 := Function.ne_iff.2 ⟨z, he z hτ ▸ hz⟩
  have hk := φ.val_add_weight_le_of_slice_subst (T := b.T) (n := 1) (wt := b.wt) (w := profileWeight a.wt τ)
    (fun _ x _ ↦ x) (fun v x ↦ comparisonMap id x = τ v)
    (fun x hx ↦ by rw [approx_tensor_pow, Fin.prod_univ_one]; exact he x hx)
    (fun _ ↦ graded_layer_apply_of_profile_ne _ _)
    (fun x hx ↦ by
      simp only [Fin.sum_univ_one]
      exact (profile_weight_eq_sum_coord_weights a.wt hx).le) hp
  have H : φ.weightedTensorValue b.T b.wt + n * a.weightOffset ≤ n * s := h n k hn
  simp only [Nat.cast_one, one_mul] at hk
  linarith!

section applySpecializationData
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem specialization_apply_eq_reindexed_action {x : ∀ l, X i l} (h0 : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (h : ∀ l, z ⟨i, l⟩ = some (x l)) : applySpecializationData i T z = T x := by
  rw [applySpecializationData, ite_eq_left h0, sum_eq_single x (fun y _ hy ↦ ite_eq_right fun hy' ↦ hy <|
    funext fun l ↦ Option.some_injective _ ((hy' l).symm.trans (h l))) (by simp), ite_eq_left h]

theorem active_branch_ne_none_iff (h : applySpecializationData i T z ≠ 0) (p : Σ i, L i) : z p ≠ none ↔ i = p.1 := by
  classical
  unfold applySpecializationData at h
  obtain ⟨h0, hs⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz ↦ of_not_not fun hj ↦ hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  simp_all
end applySpecializationData

section compress
variable {A : Type} {n k : ℕ}

/-- An optional sequence is empty off a finite fiber and lists the compact sequence on that fiber in order. -/
def IsOptionFiberPacking (P : Finset (Fin n)) (h : #P = k) (η : Fin n → Option A) (ξ : Fin k → A) : Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)

variable {P : Finset (Fin n)} {h : #P = k} {η η' : Fin n → Option A} {ξ scaleFactorAlt : Fin k → A}

theorem IsOptionFiberPacking.packing_ne_none_iff_mem (hc : IsOptionFiberPacking P h η ξ) (i : Fin n) : η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi ↦ of_not_not (mt (hc.1 i) hi), fun hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (range_orderEmbOfFin P h).ge hi
  simp [hc.2 j]

theorem IsOptionFiberPacking.descent_eq_of_subspace_eq
    (hc : IsOptionFiberPacking P h η ξ) (hc' : IsOptionFiberPacking P h η' scaleFactorAlt) : η = η' ↔ ξ = scaleFactorAlt := by
  constructor
  · rintro rfl
    exact funext fun j ↦ Option.some.inj ((hc.2 j).symm.trans (hc'.2 j))
  · rintro rfl
    funext i
    by_cases hi : i ∈ P
    · obtain ⟨j, rfl⟩ := (range_orderEmbOfFin P h).ge hi
      rw [hc.2, hc'.2]
    · rw [hc.1 i hi, hc'.1 i hi]

theorem exists_option_fiber_packing (h : #P = k) (ξ : Fin k → A) : ∃ η, IsOptionFiberPacking P h η ξ := by
  refine ⟨Function.extend (P.orderEmbOfFin h) (some ∘ ξ) fun _ ↦ none, fun i hi ↦ ?_,
    fun j ↦ (P.orderEmbOfFin h).injective.extend_apply _ _ j⟩
  exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi (hj ▸ orderEmbOfFin_mem P h j)

theorem exists_packing_of_option_support (h : #P = k) (hη : ∀ i, η i ≠ none ↔ i ∈ P) : ∃ ξ, IsOptionFiberPacking P h η ξ := by
  choose ξ hξ using fun j ↦ Option.ne_none_iff_exists'.mp ((hη _).2 (orderEmbOfFin_mem P h j))
  exact ⟨ξ, fun i hi ↦ of_not_not (mt (hη i).1 hi), hξ⟩

@[to_additive] theorem prod_orderEmb {R : Type} [CommMonoid R] (h : #P = k) (g : Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ P h, prod_map]
  rfl

theorem IsOptionFiberPacking.sum_eq_sum_enumeration (hc : IsOptionFiberPacking P h η ξ) (w : A → ℝ) : ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P), sum_orderEmb h]
  · simp [hc.2]
  · exact fun i _ hi ↦ by simp [hc.1 i hi]
end compress

variable {M : Type} [Fintype M] {n : ℕ} (Y : M → WeightedTensor)

open Classical in
def evaluationFiber (ω : Fin n → M) (m : M) : Finset (Fin n) := {i | ω i = m}

variable {ω : Fin n → M} {k : M → ℕ} (h : ∀ m, #(evaluationFiber ω m) = k m)
  {η : ∀ p : Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)}
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, IsOptionFiberPacking (evaluationFiber ω p.1) (h p.1) (η p) (ξ p))
include hc

/-- Evaluates the branch tensor and its weight on the same packed fibers. -/
theorem prod_active_branch_eq_fiber_prod :
    let b := indexedSubspaceProduct fun m ↦ pow (Y m) (k m)
    (∏ i, applySpecializationData (X := fun m ↦ (Y m).X) (ω i) (Y (ω i)).T (fun p ↦ η p i)) = b.T ξ ∧
    (∑ i, ((Y (ω i)).weightOffset + ∑ p : Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2))) = b.integratedStepPenalty ξ := by
  dsimp only
  constructor
  · classical
    rw [← prod_fiberwise univ ω]
    refine prod_congr rfl fun m _ ↦ ?_
    change ∏ i ∈ evaluationFiber ω m, _ = _
    rw [prod_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], prod_orderEmb (h m)]
    refine prod_congr rfl fun j _ ↦
      specialization_apply_eq_reindexed_action (fun m' l hm ↦ (hc ⟨m', l⟩).1 _ ?_) fun l ↦ (hc ⟨m, l⟩).2 j
    intro hi
    exact hm ((mem_filter.1 hi).2.symm.trans (mem_filter.1 (orderEmbOfFin_mem _ (h m) j)).2)
  · rw [sum_add_distrib, add_comm]
    refine congrArg₂ (· + ·) (sum_comm.trans (sum_congr rfl fun p _ ↦ (hc p).sum_eq_sum_enumeration _)) ?_
    refine (sum_labels_eq_weighted_count id ω fun m ↦ (Y m).weightOffset).trans (sum_congr rfl fun m _ ↦ ?_)
    rw [mul_comm, show comparisonMap id ω m = k m from h m]

end Shukta.TensorValuations.WeightedTensorReduction
namespace Shukta.TensorValuations.WeightedTensorReduction
open WeightedTensor WeightedTensorSlices
open Flat (halfSupportIntegral)

open Function MulAction in
/-- Under transitive equivariance, adding a label copy increases the weighted valuation by at least the specified support increment. -/
theorem copy_valuation_ge_of_transitive {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v ↦ ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane)
    (q : V) : (fixedIndexValuation F.toTensorValuation y).weightedTensorValue T wt + ((halfSupportIntegral fun v : (insert q S : Finset V) ↦ y v) -
      halfSupportIntegral fun v : S ↦ y v) * Real.log (Fintype.card I) ≤
      (fixedIndexValuation F.toTensorValuation y).weightedTensorValue (attachCommonTag {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  let φ := fixedIndexValuation F.toTensorValuation y
  refine φ.weighted_val_le_of_all_layers_le h0 wt fun n τ hτ ↦ ?_
  let b v := ∑ l, wt v l * (τ v l : ℝ)
  let R := restrictToDigitInterval T wt n b
  have hR : SpectralResolution (selectedGradedLayers (fun _ a ↦ a) T n τ) R :=
    resolution_of_restricted_subst (fun v a ↦ HasSymbolCounts a (τ v)) (fun _ a ↦ a)
      (fun x hx ↦ by simp [R, graded_layer_apply_eq_count_ite, restrictToDigitInterval, hx, b, fun v ↦ (hx v).sum_eq_sum_enumeration (wt v)])
      fun _ hx ↦ (symbol_counts_and_factors_of_layer_ne hx).1
  have hn := hR.target_ne_zero hτ
  have : IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' ↦ ⟨_, funext fun i ↦ (exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  let c' (v : V) (a : Fin n → X v) := c v ∘ a
  have h2 := val_le_copy_label_of_coord_support F (fun v ↦ MonoidHom.mk' (fun g : Fin n → Γ ↦
    Equiv.piCongrRight fun i ↦ ρ v (g i)) fun g g' ↦ by ext; simp [Equiv.Perm.mul_apply])
    R hn (fun g x ↦ by simp [R, restrictToDigitInterval, approx_tensor_pow, hw, hT]) S (by
      intro v hv x a
      have hs w : ∑ i, wt w (update x v a w i) = ∑ i, wt w (x w i) := by
        by_cases h : w = v
        · simp_all
        · rw [update_of_ne h]
      have he i : (fun w ↦ update x v a w i) = update (fun w ↦ x w i) v (a i) :=
        funext (apply_update (fun _ z ↦ z i) x v a)
      simp only [R, restrictToDigitInterval, hs, approx_tensor_pow, he, hS v hv])
    hu c' (fun g x ↦ funext fun i ↦ by simp [c', hc, Pi.smul_apply']) y q
  have hsup z (hz : attachCommonTag {u} q c' R z ≠ 0) :=
    (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1
  have h3 := φ.val_add_weight_le_of_pow_subst
    ((tensor_reduces_to_common_tag (c := c) (singleton_nonempty u) (by simp) q).target_ne_zero h0) (fun v a ↦ wt v a.1)
    ((tensor_reduces_to_common_tag (c := c') (singleton_nonempty u) (by simp) q).target_ne_zero hn)
    (fun v (z : (Fin n → X v) × (Fin n → I)) ↦ ∑ i, wt v (z.1 i) = b v)
    (fun _ z i ↦ (z.1 i, z.2 i))
    (fun z hz ↦ by rw [tensor_pow_common_tag_apply]; simp [c', R, Function.comp_def, attachCommonTag, restrictToDigitInterval, hz])
    hsup (w := ∑ v, b v) fun z hz ↦ (sum_congr rfl fun v _ ↦ (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.toTensorValuation.transportData hR y
  simp only [φ, fixed_index_valuation_val, profileWeight, R, c', b] at h1 h2 h3 ⊢
  linarith

variable (F : Flat) (a : WeightedTensor) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → EuclideanPlane)

open Classical in
/-- Restricts the enlarged tensor to assignments whose labels agree with the source label at every selected new coordinate. -/
def partialCopyTensor (D : Finset Q) (z : ∀ v, (a.copyLabelWithEquality v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v ↦ z (.inl v) else 0

theorem total_weight_copy_label (z : ∀ v, (a.copyLabelWithEquality v₀ c q).X v) :
    (a.copyLabelWithEquality v₀ c q).integratedStepPenalty z = a.integratedStepPenalty fun v ↦ z (.inl v) := by
  unfold integratedStepPenalty
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [WeightedTensor.copyLabelWithEquality])

theorem partial_copy_tensor_univ : partialCopyTensor a v₀ c q univ = (a.copyLabelWithEquality v₀ c q).T := by
  funext z; simp only [partialCopyTensor, WeightedTensor.copyLabelWithEquality]; congr 1; simp

open Classical in
theorem partial_copy_tensor_insert (D : Finset Q) (p : Q) (z : ∀ v, (a.copyLabelWithEquality v₀ c q).X v) :
    partialCopyTensor a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then partialCopyTensor a v₀ c q D z else 0 := by
  simp [partialCopyTensor, ite_and]

theorem copy_support_insert (S : Finset a.V) (D : Finset Q) (p : Q) :
    S.disjSum (insert p D) = insert (.inr p) (S.disjSum D) := by
  aesop

theorem copy_support_empty_place_measure (S : Finset a.V) :
    (halfSupportIntegral fun v : S.disjSum (∅ : Finset Q) ↦ Sum.elim a.y q v) = halfSupportIntegral fun v : S ↦ a.y v :=
  family_perimeter_eq_of_range_eq _ _ (by ext; simp)

theorem reduces_to_partial_label_copy (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.IsGridStep ((a.copyLabelWithEquality v₀ c q).replaceTensor (partialCopyTensor a v₀ c q D)) := by
  classical
  refine IsGridStep.of_functional_placewise_relation ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ ↦ rfl, fun _ ↦ rfl,
    fun z x x' ↦ Sum.elim (fun v ↦ x' (.inl v) = x v)
      (fun p ↦ ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · grind
  · intro x x' h0 hA
    obtain rfl : (fun v ↦ x' (.inl v)) = x := funext fun v ↦ hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 h0).1).symm, (total_weight_copy_label a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · aesop
    · by_cases hp : p ∈ D
      · rw [(ite_ne_right_iff.1 h1).1 p hp, (ite_ne_right_iff.1 h2).1 p hp]
        aesop
      · aesop
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [replaceTensor]
      rwa [partialCopyTensor, if_pos fun p hp ↦ by simp [hp]; rfl]
    · grind

theorem partial_copy_tensor_ne_zero (h0 : a.T ≠ 0) (D : Finset Q) : partialCopyTensor a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [partialCopyTensor]
  aesop

theorem reduces_to_full_label_copy : a.IsGridStep (a.copyLabelWithEquality v₀ c q) := by
  have := reduces_to_partial_label_copy a v₀ c q univ fun p hp ↦ (hp (mem_univ p)).elim
  rwa [partial_copy_tensor_univ] at this

/-- Evaluates the channel representative when label agreement is enforced at a selected subset of the new coordinates. -/
def partialCopyChannel (D : Finset Q) : ℝ :=
  let b := a.copyLabelWithEquality v₀ c q
  (fixedIndexValuation F.toTensorValuation b.y).weightedTensorValue (partialCopyTensor a v₀ c q D) b.wt + a.weightOffset

theorem partial_copy_channel_empty (h0 : a.T ≠ 0) : partialCopyChannel F a v₀ c q ∅ = a.channelRepresentative F := by
  change ((a.copyLabelWithEquality v₀ c q).replaceTensor (partialCopyTensor a v₀ c q ∅)).channelRepresentative F = _
  obtain ⟨x, _⟩ := Function.ne_iff.1 h0
  exact le_antisymm (divisorDegree.channel_representative_le F (IsGridStep.degreeObjective (IsGridStep.of_coordinate_pullback Sum.inl (fun _ ↦ rfl) (fun _ _ ↦ 1) (fun _ x ↦ x)
      (fun _ ↦ by simp [replaceTensor, partialCopyTensor]) fun z _ ↦ (total_weight_copy_label a v₀ c q z).le)) (partial_copy_tensor_ne_zero a v₀ c q h0 ∅))
    (divisorDegree.channel_representative_le F (IsGridStep.degreeObjective (reduces_to_partial_label_copy a v₀ c q ∅ fun _ _ ↦ c (x v₀))) h0)

theorem partial_copy_channel_univ : partialCopyChannel F a v₀ c q univ = (a.copyLabelWithEquality v₀ c q).channelRepresentative F := by
  rw [partialCopyChannel, partial_copy_tensor_univ]
  rfl

variable (c : ∀ v, a.X v → M)

def copyOnSubsetTensor : ∀ v, (a.copyLabelWithEquality v₀ (c v₀) q).X v → M := Sum.rec c fun _ m ↦ m

/-- Copying an agreed label increases the channel representative by at most the place measure increment times the logarithm of the alphabet size. -/
theorem channel_copy_le_of_label_agreement (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.copyLabelWithEquality v₀ (c v₀) q).channelRepresentative F ≤ a.channelRepresentative F +
      (halfSupportIntegral (Sum.elim (fun v : S ↦ a.y v) q) - halfSupportIntegral fun v : S ↦ a.y v) *
      Real.log (Fintype.card M) := by
  rw [← partial_copy_channel_univ, family_perimeter_eq_of_range_eq (Sum.elim (fun v : S ↦ a.y v) q)
    (fun v : S.disjSum (univ : Finset Q) ↦ Sum.elim a.y q v) (by ext; simp)]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => simp [partial_copy_channel_empty F a v₀ _ q h0, copy_support_empty_place_measure]
  | @insert p D _ ih =>
    classical
    let b := a.copyLabelWithEquality v₀ (c v₀) q
    let T := partialCopyTensor a v₀ (c v₀) q
    let R : Finset b.V := S.disjSum D
    let C := copyOnSubsetTensor a v₀ q c
    have hn := partial_copy_tensor_ne_zero a v₀ (c v₀) q h0
    have hU z (hz : T D z ≠ 0) : ∀ u ∈ R, C u (z u) = c v₀ (z (.inl v₀)) := by
      obtain ⟨h, h0⟩ := ite_ne_right_iff.1 hz
      rintro (v | p') hu
      · exact hc _ h0 v (inl_mem_disjSum.1 hu) v₀ h₀
      · exact h _ (inr_mem_disjSum.1 hu)
    have hf z : T (insert p D) z = attachCommonTag R (.inr p) C (T D) fun v ↦ (z v, C v (z v)) := by
      simp only [T, partial_copy_tensor_insert, attachCommonTag]
      split_ifs with hA hB hB
      · rfl
      · by_contra hz; exact hB fun u hu ↦ (hU z hz u hu).trans hA.symm
      · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
      · rfl
    have h1 := (fixedIndexValuation F.toTensorValuation b.y).weighted_val_le_of_coordinate_map
      (fun v x ↦ (x, C v x)) hf (hn _) (ws := b.wt) (wt := fun v x ↦ b.wt v x.1) fun _ _ ↦ le_rfl
    have h2 := weighted_common_tag_val_le F.toTensorValuation (S := R) (c := C) (hn D) b.y b.wt
      ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩ (fun x hx u hu v hv ↦ (hU x hx u hu).trans (hU x hx v hv).symm) (.inr p)
    dsimp only [R] at h2
    simp only [CompactConvexSpecialization.flat_growth_eq_image_semiperimeter, ← family_perimeter_eq_semiperimeter] at h2
    erw [← copy_support_insert] at h2
    simp only [partialCopyChannel, b, T, C] at *
    linarith!

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v ↦ ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

/-- A transitive equivariant label gives a lower bound on the channel increment from copying it to new places. -/
theorem channel_add_le_copy_of_transitive : a.channelRepresentative F + (halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) ≤
    (a.copyLabelWithEquality v₀ (c v₀) q).channelRepresentative F := by
  rw [family_perimeter_eq_of_range_eq (Sum.elim a.y q)
      (fun v : (univ : Finset a.V).disjSum (univ : Finset Q) ↦ Sum.elim a.y q v) (by ext; simp),
    family_perimeter_eq_of_range_eq a.y (fun v : (univ : Finset a.V) ↦ a.y v) (by ext; simp), ← partial_copy_channel_univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => simp [partial_copy_channel_empty F a v₀ _ q h0, copy_support_empty_place_measure]
  | @insert p D hp ih =>
    classical
    let b := a.copyLabelWithEquality v₀ (c v₀) q
    let T := partialCopyTensor a v₀ (c v₀) q
    let R : Finset b.V := (univ : Finset a.V).disjSum D
    let C := copyOnSubsetTensor a v₀ q c
    have hn := partial_copy_tensor_ne_zero a v₀ (c v₀) q h0 D
    have hR : ∀ x x' : ∀ v, b.X v, (∀ v, x (.inl v) = x' (.inl v)) →
        (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
        T D x = T D x' := by
      intro x x' h1 h2
      simp +contextual [T, partialCopyTensor, h1, h2]
    let ρ' : ∀ v, Γ →* Equiv.Perm (b.X v) := Sum.rec ρ fun _ ↦ MulAction.toPermHom Γ M
    let f : ∀ v, b.X v × M → b.X v := fun
      | .inl _ => Prod.fst
      | .inr p' => fun x ↦ if p' = p then x.2 else x.1
    have h1 := copy_valuation_ge_of_transitive F ρ' (hn) (fun g x ↦ by
        unfold partialCopyTensor
        congr 1
        · refine propext (forall₂_congr fun p' _ ↦ ?_)
          show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
          exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
        · aesop) (wt := b.wt)
      (by rintro (v | _) g x; exacts [hw v g x, rfl]) R
      (by
        rintro (v | p') hv x m
        · exact (hv (inl_mem_disjSum.2 (mem_univ v))).elim
        · exact hR _ _ (fun v ↦ Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' ↦
            Function.update_of_ne (fun h ↦ hv (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
      (by rintro (v | _) hv m; exacts [(hv (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
      (inl_mem_disjSum.2 (mem_univ v₀)) C hc b.y (.inr p)
    have hT' := (tensor_reduces_to_common_tag (c := C) (singleton_nonempty (Sum.inl v₀))
      (fun _ _ _ hu _ hv ↦ by rw [mem_singleton.1 hu, mem_singleton.1 hv]) (.inr p)).target_ne_zero hn
    have hf : ∀ z, attachCommonTag {.inl v₀} (.inr p) C (T D) z =
        T (insert p D) fun v ↦ f v (z v) := by
      intro z
      dsimp only [T, b] at hR ⊢
      rw [partial_copy_tensor_insert, hR (fun v ↦ f v (z v)) (fun v ↦ (z v).1) (fun _ ↦ rfl)
        fun p' hp' ↦ if_neg fun h : p' = p ↦ hp (h ▸ hp')]
      simp only [attachCommonTag, C, copyOnSubsetTensor, f, ↓reduceIte]
      exact if_congr ⟨fun h ↦ (h _ (mem_singleton_self _)).symm,
        fun h u hu ↦ by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
    have h2 := (fixedIndexValuation F.toTensorValuation b.y).weighted_val_le_of_coordinate_map f hf hT'
      (ws := fun v x ↦ b.wt v x.1) (wt := b.wt)
      (by rintro (_ | _) _ <;> rfl)
    dsimp only [R] at h1
    erw [← copy_support_insert] at h1
    simp only [partialCopyChannel, b, T, C] at *
    linarith!
end

end Shukta.TensorValuations.WeightedTensorReduction
namespace Shukta.TensorValuations.WeightedTensorReduction
open WeightedTensor
open Flat (halfSupportIntegral)
variable (F : Flat) (a : WeightedTensor) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem type_slice_ne_zero_imp {a : WeightedTensor} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (indexedStep a v₀ c n k).T z ≠ 0) : comparisonMap c (z v₀) = k ∧ approx_tensor_pow n a.T z ≠ 0 := by
  simpa [indexedStep, ite_ne_right_iff] using hz

theorem channel_slice_le_pow (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (indexedStep a v₀ c n k).T ≠ 0) :
    (indexedStep a v₀ c n k).channelRepresentative F ≤ n * a.channelRepresentative F := by
  classical
  refine (divisorDegree.channel_representative_le F (IsGridStep.degreeObjective ?_) h).trans (channel_representative_pow F ha n).le
  refine IsGridStep.of_coordinate_pullback (b := pow a n) id (fun _ ↦ rfl)
    (fun v x ↦ if ∀ e : v = v₀, comparisonMap c (e ▸ x) = k then 1 else 0) (fun _ x ↦ x) (fun z ↦ ?_) fun _ _ ↦ le_rfl
  rw [Fintype.prod_boole]
  have e : (∀ v, ∀ e : v = v₀, comparisonMap c (e ▸ z v) = k) ↔ comparisonMap c (z v₀) = k :=
    by grind
  simp_all

theorem total_weight_add_coordinate (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.addCoordinateWeight v₀ g).integratedStepPenalty x = a.integratedStepPenalty x + g (x v₀) := by
  change (∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0)) + a.weightOffset = _
  simp [integratedStepPenalty, sum_add_distrib, sum_dite_eq', add_right_comm]

variable [Fintype M]

open IsGridStep in
/-- Adding a label-dependent weight shifts a fixed-type channel representative by the sum of the multiplicities times those weights. -/
theorem reweighted_type_slice_channel (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (indexedStep a v₀ c n k).T ≠ 0) :
    (indexedStep (a.addCoordinateWeight v₀ fun x ↦ g (c x)) v₀ c n k).channelRepresentative F = (indexedStep a v₀ c n k).channelRepresentative F + ∑ m, k m * g m := by
  let b := indexedStep a v₀ c n k
  let d := indexedStep (a.addCoordinateWeight v₀ fun x ↦ g (c x)) v₀ c n k
  let C := ∑ m, k m * g m
  have e (z : ∀ v, Fin n → a.X v) (hz : b.T z ≠ 0) :
      d.integratedStepPenalty z = b.integratedStepPenalty z + C := by
    refine (total_weight_tensor_pow (a.addCoordinateWeight v₀ fun x ↦ g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ ↦ total_weight_add_coordinate a v₀ (fun x ↦ g (c x)) fun v ↦ z v i).trans ?_
    rw [show b.integratedStepPenalty z = _ from total_weight_tensor_pow a n z]
    simp [sum_add_distrib, C, sum_labels_eq_weighted_count c, (type_slice_ne_zero_imp hz).1, mul_comm]
  have hw (z) (hz : b.T z ≠ 0) : ∑ v, d.wt v (z v) = (∑ v, b.wt v (z v)) + C := by
    have := e z hz
    change _ + b.weightOffset = _ + b.weightOffset + C at this
    linarith
  let φ := fixedIndexValuation F.toTensorValuation a.y
  have h₁ := φ.weighted_val_le_add_of_weight_bound h fun z hz ↦ (hw z hz).le
  have h₂ := φ.weighted_val_le_add_of_weight_bound h (c := -C) fun z hz ↦
    show (∑ v, b.wt v (z v)) ≤ (∑ v, d.wt v (z v)) + -C by rw [hw z hz]; linarith
  change φ.weightedTensorValue b.T d.wt + b.weightOffset = φ.weightedTensorValue b.T b.wt + b.weightOffset + C
  linarith

variable (Y : M → WeightedTensor)

theorem total_weight_conditional_tensor (z : ∀ v, (a.attachConditionalTensor v₀ c Y).X v) : (a.attachConditionalTensor v₀ c Y).integratedStepPenalty z =
    a.integratedStepPenalty (fun v ↦ z (.inl v)) +
      ((Y (c (z (.inl v₀)))).weightOffset + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have h := total_weight_add_coordinate a v₀ (fun x ↦ (Y (c x)).weightOffset) fun v ↦ z (.inl v)
  unfold integratedStepPenalty at h ⊢
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  rw [Fintype.sum_sum_type]
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) h).trans (add_assoc ..))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.attachConditionalTensor v₀ c Y).X v}

theorem pattern (hz : (indexedStep (a.attachConditionalTensor v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(evaluationFiber (fun i ↦ c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ evaluationFiber (fun i ↦ c (z (.inl v₀) i)) p.1 := by
  obtain ⟨e, hz⟩ := type_slice_ne_zero_imp hz
  refine ⟨congrFun e, fun p i ↦ (active_branch_ne_none_iff
    (right_ne_zero_of_mul (prod_ne_zero_iff.1 hz i (mem_univ _))) p).trans ?_⟩
  simp [evaluationFiber, eq_comm]

private theorem option_fiber_packing_congr {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : IsOptionFiberPacking P h η ξ) : IsOptionFiberPacking P' h' η ξ := by
  subst e; exact hc

private theorem fiber_eq_box_of_maximizer (hz : (indexedStep (a.attachConditionalTensor v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
    {p : Σ m, (Y m).V} {ξ} (hc : ∃ P h, IsOptionFiberPacking P h (z (.inr p)) ξ) :
    IsOptionFiberPacking (evaluationFiber (fun i ↦ c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
  obtain ⟨P, hP, hc⟩ := hc
  refine option_fiber_packing_congr ?_ hc
  ext i
  exact (hc.packing_ne_none_iff_mem i).symm.trans ((pattern hz).2 p i)

variable (h : ∀ m, #(evaluationFiber (fun i ↦ c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, IsOptionFiberPacking (evaluationFiber (fun i ↦ c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem conditional_slice_tensor_factorization :
    let u := indexedStep a v₀ c n k
    let v := indexedStep (a.attachConditionalTensor v₀ c Y) (.inl v₀) c n k
    let w := indexedSubspaceProduct fun m ↦ pow (Y m) (k m)
    v.T z = u.T (fun i ↦ z (.inl i)) * w.T ξ ∧
    v.integratedStepPenalty z = u.integratedStepPenalty (fun i ↦ z (.inl i)) + w.integratedStepPenalty ξ := by
  dsimp only
  have e := prod_active_branch_eq_fiber_prod Y h hc
  constructor
  · have hk : comparisonMap c (z (.inl v₀)) = k := funext h
    simp only [approx_tensor_pow, ite_eq_left hk, WeightedTensor.attachConditionalTensor, prod_mul_distrib]
    congr 1
    exact e.1
  · exact (total_weight_tensor_pow (a.attachConditionalTensor v₀ c Y) n z).trans <|
      (sum_congr rfl fun i _ ↦ total_weight_conditional_tensor a v₀ c Y _).trans <|
      sum_add_distrib.trans (congrArg₂ (· + ·) (total_weight_tensor_pow a n _).symm e.2)

omit hc
variable (a v₀ c Y n k)

/-- The original type slice times the product of branch powers reduces to the type slice of the conditional tensor. -/
theorem slice_product_reduces_to_conditional :
    ((indexedStep a v₀ c n k).mul (indexedSubspaceProduct fun m ↦ pow (Y m) (k m))).IsGridStep (indexedStep (a.attachConditionalTensor v₀ c Y) (.inl v₀) c n
        k) := by
  refine IsGridStep.of_functional_placewise_relation ⟨_, (a.attachConditionalTensor v₀ c Y).y, id, id, fun _ ↦ rfl, fun _ ↦ rfl,
    fun s x x' ↦ match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, IsOptionFiberPacking P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have h := conditional_slice_tensor_factorization _ fun p ↦ fiber_eq_box_of_maximizer hx' (hA (.inr p))
    rw [h.1, h.2, funext (fun v ↦ (hA (.inl v)).symm), total_weight_mul]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e v : x₁ (.inl v) = x₂ (.inl v) := (hA₁ (.inl v)).symm.trans (hA₂ (.inl v))
    funext v
    rcases v with v | p
    · exact e v
    · exact ((option_fiber_packing_congr (by rw [e v₀]) (fiber_eq_box_of_maximizer h₁ (hA₁ (.inr p)))).descent_eq_of_subspace_eq
        (fiber_eq_box_of_maximizer h₂ (hA₂ (.inr p)))).2 rfl
  · intro x hx
    have hk :=
      congrFun (type_slice_ne_zero_imp (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V ↦ exists_option_fiber_packing (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.attachConditionalTensor v₀ c Y).X v := fun
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun | .inl v => rfl | .inr p => ⟨_, _, hη p⟩⟩
    rw [(conditional_slice_tensor_factorization (z := x') hk hη).1]; exact hx

open Classical in
/-- Copies the chosen source label to every coordinate place of every branch tensor. -/
def copyLabelsToBranchPlaces : WeightedTensor := a.copyLabelWithEquality v₀ c fun p : Σ m, (Y m).V ↦ (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem fiber_label_slice_copies_source {x : ∀ v, Fin n → (copyLabelsToBranchPlaces a v₀ c Y).X v}
    (hx : (indexedStep (copyLabelsToBranchPlaces a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) :
    (∀ p : Σ m, (Y m).V, x (.inr p) = fun i ↦ c (x (.inl v₀) i)) ∧ comparisonMap c (x (.inl v₀)) = k := by
  classical
  obtain ⟨e, ht⟩ := type_slice_ne_zero_imp hx
  exact ⟨fun p ↦ funext fun i ↦ (ite_ne_right_iff.1 (prod_ne_zero_iff.1 ht i (mem_univ i))).1 p, e⟩

variable {a v₀ c Y n k} in
theorem fiber_label_slice_tensor_eq {x : ∀ v, Fin n → (copyLabelsToBranchPlaces a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i ↦ c (x (.inl v₀) i)) :
    (indexedStep (copyLabelsToBranchPlaces a v₀ c Y) (.inl v₀) c n k).T x = (indexedStep a v₀ c n k).T fun v ↦ x (.inl v) := by
  dsimp only [indexedStep]
  congr 1
  exact prod_congr rfl fun i _ ↦ ite_eq_left fun p ↦ congrFun (hx p) i

/-- The conditional type slice reduces to the product of the copied-label slice and the branch powers. -/
theorem conditional_slice_reduces_to_copy : (indexedStep (a.attachConditionalTensor v₀ c Y) (.inl v₀) c n k).IsGridStep
    ((indexedStep (copyLabelsToBranchPlaces a v₀ c Y) (.inl v₀) c n k).mul (indexedSubspaceProduct fun m ↦ pow (Y m) (k m))) := by
  let B := indexedStep (copyLabelsToBranchPlaces a v₀ c Y) (.inl v₀) c n k
  let d := B.mul (indexedSubspaceProduct fun m ↦ pow (Y m) (k m))
  change WeightedTensor.IsGridStep _ d
  refine IsGridStep.of_functional_placewise_relation ⟨_, (a.attachConditionalTensor v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ ↦ rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' ↦ match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, IsOptionFiberPacking (evaluationFiber (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      all_goals grind⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e v : x (.inl v) = x' (.inl (.inl v)) := hA (.inl v)
    obtain ⟨hs, he⟩ := fiber_label_slice_copies_source (left_ne_zero_of_mul hx')
    have hk : comparisonMap c (x (.inl v₀)) = k := (e v₀).symm ▸ he
    have H := conditional_slice_tensor_factorization (a := a) (v₀ := v₀) (Y := Y) (z := x)
      (congrFun hk) (ξ := fun p ↦ x' (.inr p)) fun p ↦ by
      obtain ⟨_, hc⟩ := hA (.inr p)
      exact option_fiber_packing_congr (by rw [hs p, ← e]; rfl) hc
    refine ⟨?_, ?_⟩
    · rw [H.1, funext e, ← fiber_label_slice_tensor_eq (x := fun v ↦ x' (.inl v)) hs]
      rfl
    · classical
      rw [H.2, funext e, total_weight_mul]
      let z (v : (copyLabelsToBranchPlaces a v₀ c Y).V) : Fin n → (copyLabelsToBranchPlaces a v₀ c Y).X v := x' (.inl v)
      exact add_le_add ((total_weight_tensor_pow a n (fun v ↦ z (.inl v))).trans
        ((sum_congr rfl fun i _ ↦ (total_weight_copy_label a v₀ c _ (fun v ↦ z v i)).symm).trans
          (total_weight_tensor_pow (copyLabelsToBranchPlaces a v₀ c Y) n z).symm)).le le_rfl
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e v : x₁ (.inl (.inl v)) = x₂ (.inl (.inl v)) := (hA₁ (.inl v)).symm.trans (hA₂ (.inl v))
    have s₁ := (fiber_label_slice_copies_source (left_ne_zero_of_mul h₁)).1
    have s₂ := (fiber_label_slice_copies_source (left_ne_zero_of_mul h₂)).1
    funext v
    rcases v with (v | p) | p
    · exact e v
    · aesop
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      exact ((option_fiber_packing_congr (by rw [s₁ p, s₂ p, e]) hc₁).descent_eq_of_subspace_eq hc₂).1 rfl
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V ↦ exists_packing_of_option_support (hk p.1) (hpat p)
    let z : ∀ v, B.X v := fun | .inl v => x (.inl v) | .inr _ => fun i ↦ c (x (.inl v₀) i)
    refine ⟨Sum.rec z ξ, ?_, fun | .inl v => rfl | .inr p => ⟨hk p.1, hξ p⟩⟩
    change B.T z * _ ≠ 0
    rw [fiber_label_slice_tensor_eq (fun _ ↦ rfl), ← (conditional_slice_tensor_factorization hk hξ).1]
    exact hx

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem branch_power_product_tensor_ne_zero :
    (indexedSubspaceProduct fun m ↦ pow (Y m) (k m)).T ≠ 0 ∧
    (indexedSubspaceProduct fun m ↦ pow (Y m) (k m)).channelRepresentative F = ∑ m, k m * (Y m).channelRepresentative F :=
  have hn m := Shukta.tensor_power_ne_zero (hY m) (k m)
  ⟨indexed_product_tensor_ne_zero hn, (channel_representative_indexed_product F _ hn).trans
    (sum_congr rfl fun m _ ↦ channel_representative_pow F (hY m) _)⟩

include ha

theorem attached_conditional_tensor_ne_zero : (a.attachConditionalTensor v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m ↦ Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (specialization_apply_eq_reindexed_action (x := y _) (fun j l hj ↦ ite_eq_right hj)
    fun l ↦ ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

/-- The channel of the source reweighted by branch representatives is bounded above by the conditional tensor channel. -/
theorem reweighted_channel_le_conditional : (a.addCoordinateWeight v₀ fun x ↦ (Y (c x)).channelRepresentative F).channelRepresentative F ≤ (a.attachConditionalTensor v₀ c Y).channelRepresentative F := by
  refine channel_le_of_all_type_slices F (a := a.addCoordinateWeight v₀ fun x ↦ (Y (c x)).channelRepresentative F) ha v₀ c fun n k h ↦ ?_
  replace h : (indexedStep a v₀ c n k).T ≠ 0 := h
  obtain ⟨hb, e⟩ := branch_power_product_tensor_ne_zero F k hY
  have hm := WeightedTensorReduction.mul_tensor_ne_zero h hb
  have hs := IsGridStep.degreeObjective (slice_product_reduces_to_conditional a v₀ c Y n k)
  refine (reweighted_type_slice_channel F a v₀ c (fun m ↦ (Y m).channelRepresentative F) h).trans_le ?_
  rw [← e, ← channel_representative_mul F h hb]
  exact (divisorDegree.channel_representative_le F hs hm).trans
    (channel_slice_le_pow F (a.attachConditionalTensor v₀ c Y) (.inl v₀) c (attached_conditional_tensor_ne_zero v₀ c ha hY) (divisorDegree.target_ne_zero hs hm))

/-- The conditional tensor channel is bounded above by the copied-label channel with the branch representatives added as weights. -/
theorem conditional_channel_le_reweighted_copy :
    (a.attachConditionalTensor v₀ c Y).channelRepresentative F ≤ ((copyLabelsToBranchPlaces a v₀ c Y).addCoordinateWeight (.inl v₀) fun x ↦ (Y (c x)).channelRepresentative F).channelRepresentative F := by
  refine channel_le_of_all_type_slices F (attached_conditional_tensor_ne_zero v₀ c ha hY) (.inl v₀) c fun n k h ↦ ?_
  have hs := IsGridStep.degreeObjective (conditional_slice_reduces_to_copy a v₀ c Y n k)
  obtain ⟨hb, e⟩ := branch_power_product_tensor_ne_zero F k hY
  have hl : (indexedStep (copyLabelsToBranchPlaces a v₀ c Y) (.inl v₀) c n k).T ≠ 0 :=
    fun h0 ↦ divisorDegree.target_ne_zero hs h (funext fun z ↦ mul_eq_zero_of_left (congrFun h0 _) _)
  refine (divisorDegree.channel_representative_le F hs h).trans ?_
  rw [channel_representative_mul F hl hb, e, ← reweighted_type_slice_channel F (copyLabelsToBranchPlaces a v₀ c Y) (.inl v₀) c _ hl]
  have ht : (copyLabelsToBranchPlaces a v₀ c Y).T ≠ 0 := by classical exact divisorDegree.target_ne_zero (IsGridStep.degreeObjective (reduces_to_full_label_copy a v₀ c _)) ha
  exact channel_slice_le_pow F ((copyLabelsToBranchPlaces a v₀ c Y).addCoordinateWeight (.inl v₀) fun x ↦ (Y (c x)).channelRepresentative F) (.inl v₀) c ht hl

omit ha hY in
theorem copy_reweight_reduces_to_reweight_copy {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlane) (g : a.X v₀ → ℝ) :
    ((a.copyLabelWithEquality v₀ c q).addCoordinateWeight (.inl v₀) g).IsGridStep ((a.addCoordinateWeight v₀ g).copyLabelWithEquality v₀ c q) := by
  refine IsGridStep.of_coordinate_pullback id (fun _ ↦ rfl) (fun _ _ ↦ 1) (fun _ x ↦ x)
    (fun _ ↦ by simp only [prod_const_one, one_mul]; rfl) fun z _ ↦ le_of_eq ?_
  exact (total_weight_add_coordinate _ _ _ _).trans <| (congrArg (· + _) (total_weight_copy_label a v₀ c q z)).trans
    ((total_weight_copy_label (a.addCoordinateWeight v₀ g) v₀ c q z).trans (total_weight_add_coordinate a v₀ g _)).symm

end Shukta.TensorValuations.WeightedTensorReduction
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.WeightedTensorReduction
open WeightedTensor WeightedTensorSlices
open Flat (halfSupportIntegral)

open Real in
/-- An exponential sum bound at a larger positive scale also holds at the smaller positive scale. -/
theorem sum_exp_div_le_of_larger_scale {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G)
    (h : G ≤ g) (hs : ∑ i, exp (γ i / g) ≤ exp (Γ / g)) :
    ∑ i, exp (γ i / G) ≤ exp (Γ / G) := by
  have hh t : (∑ i, exp ((γ i - Γ) / t)) ≤ 1 ↔ (∑ i, exp (γ i / t)) ≤ exp (Γ / t) := by
    simp only [sub_div, exp_sub, ← sum_div, div_le_one (exp_pos _)]
  have H := (hh g).2 hs
  refine (hh G).1 ((sum_le_sum (g := fun i ↦ exp ((γ i - Γ) / g)) fun i _ ↦ exp_le_exp.2 ?_).trans H)
  have hi := (single_le_sum (f := fun j ↦ exp ((γ j - Γ) / g)) (fun _ _ ↦ exp_nonneg _) (mem_univ i)).trans H
  rw [← exp_zero, exp_le_exp, ← zero_div g, div_le_div_iff_of_pos_right (hG.trans_le h)] at hi
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_left (inv_anti₀ hG h) hi

end Shukta.TensorValuations.WeightedTensorReduction
namespace Shukta.TensorValuations
open Flat (halfSupportIntegral)

/-- Two flat valuations are related by reflecting all tensor places in the second coordinate. -/
def AreMirrorFlatValuations (F F' : Flat) : Prop :=
  ∀ x : HasInjectiveSlotPlacement EuclideanPlane, F'.val x = F.val { x with y := fun v ↦ reflectVertical (x.y v) }

/-- Every supported tensor assignment has the same label at all coordinates in the chosen set. -/
def WeightedTensor.HasAgreeingLabels (a : WeightedTensor) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace WeightedTensor
variable (F : Flat) {G : ℝ} {a b c : WeightedTensor}
open WeightedTensorReduction

theorem exp_channel_nonneg (G : ℝ) (a : WeightedTensor) : 0 ≤ a.ex F G := by
  unfold ex; positivity

theorem exp_channel_eq_of_tensor_ne_zero (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.channelRepresentative F / G) := by
  simp [ex, h]
theorem exp_channel_zero_of_tensor_zero (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem exp_channel_le_of_channel_le (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.channelRepresentative F ≤ b.channelRepresentative F) :
    a.ex F G ≤ b.ex F G := by
  unfold ex
  split_ifs with ha hb hb
  any_goals positivity
  · exact absurd hb (h ha).1
  gcongr; exact (h ha).2

theorem exp_channel_pos_of_tensor_ne_zero (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  simp [ex, h, Real.exp_pos]
theorem exp_channel_eq_rpow (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : WeightedTensor) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  unfold ex; split_ifs
  · rw [Real.zero_rpow (div_pos hG hG').ne']
  rw [← Real.exp_mul]; congr 1; field_simp

theorem channel_representative_up (a : WeightedTensor) (c : ℝ) : (a.up c).channelRepresentative F = a.channelRepresentative F + c :=
  (add_assoc _ _ _).symm
theorem exp_channel_up (a : WeightedTensor) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  classical
  unfold ex
  change (if a.T = 0 then 0 else _) = _
  by_cases h : a.T = 0 <;> simp [h, channel_representative_up, add_div, Real.exp_add, mul_comm]

theorem IsTensorReducible.trans (h : a.IsTensorReducible b) (h' : b.IsTensorReducible c) : a.IsTensorReducible c := Relation.ReflTransGen.trans h h'
theorem IsGridStep.integerMatrixSubspaceImage (h : a.IsGridStep b) : a.IsTensorReducible b := Relation.ReflTransGen.single h

theorem IsTensorReducible.of_coordinate_pullback (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v ↦ r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.integratedStepPenalty z ≤ b.integratedStepPenalty fun v ↦ r v (z (h v))) : a.IsTensorReducible b :=
  (IsGridStep.of_coordinate_pullback h hy f r hT hw).integerMatrixSubspaceImage

private theorem IsTensorReducible.both (h : a.IsTensorReducible b) (h0 : a.T ≠ 0) :
    b.T ≠ 0 ∧ ∀ F : Flat, a.channelRepresentative F ≤ b.channelRepresentative F := by
  induction h with
  | refl => exact ⟨h0, fun _ ↦ le_rfl⟩
  | tail _ hs ih =>
    have hs := IsGridStep.degreeObjective hs
    exact ⟨divisorDegree.target_ne_zero hs ih.1, fun F ↦ (ih.2 F).trans (divisorDegree.channel_representative_le F hs ih.1)⟩

theorem IsTensorReducible.channel_representative_le (h : a.IsTensorReducible b) (h0 : a.T ≠ 0) : a.channelRepresentative F ≤ b.channelRepresentative F := (h.both h0).2 F
theorem IsTensorReducible.exp_valuation_le (h : a.IsTensorReducible b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exp_channel_le_of_channel_le F hG fun h0 ↦ ⟨(h.both h0).1, (h.both h0).2 F⟩
theorem divisorDegree.exp_valuation_le (h : a.divisorDegree b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exp_channel_le_of_channel_le F hG fun h0 ↦
    ⟨divisorDegree.target_ne_zero h h0, divisorDegree.channel_representative_le F h h0⟩

theorem channel_representative_mul (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).channelRepresentative F = a.channelRepresentative F + b.channelRepresentative F :=
  WeightedTensorReduction.channel_representative_mul F ha hb
theorem exp_channel_mul (a b : WeightedTensor) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [exp_channel_zero_of_tensor_zero F G ha, zero_mul, exp_channel_zero_of_tensor_zero]
    exact funext fun z ↦ mul_eq_zero_of_left (congrFun ha _) _
  by_cases hb : b.T = 0
  · rw [exp_channel_zero_of_tensor_zero F G hb, mul_zero, exp_channel_zero_of_tensor_zero]
    exact funext fun z ↦ mul_eq_zero_of_right _ (congrFun hb _)
  rw [exp_channel_eq_of_tensor_ne_zero F G ha, exp_channel_eq_of_tensor_ne_zero F G hb,
    exp_channel_eq_of_tensor_ne_zero F G (WeightedTensorReduction.mul_tensor_ne_zero ha hb), channel_representative_mul F ha hb, add_div, Real.exp_add]

theorem channel_action_unit_eq_log_card {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlane) : (toActionUnit M y).channelRepresentative F = halfSupportIntegral y * Real.log (Fintype.card M) := by
  classical
  have hT : (toActionUnit M y).T = equalityTensor univ := by
    funext (z : V → M); simp only [toActionUnit, equalityTensor]
    congr 1; exact propext ⟨fun h u _ v _ ↦ h u v, fun h u v ↦ h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (toActionUnit M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ ↦ Classical.arbitrary M,
    (by simp [hT, equalityTensor] : (toActionUnit M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [channelRepresentative, show (toActionUnit M y).wt = 0 from rfl, FixedIndexTensorValuation.weighted_val_zero_weight_eq _ h0, hT]
  exact (add_zero _).trans ((F.toActionUnit (A := M) y).trans (by rw [CompactConvexSpecialization.flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter]))

open Real in
/-- Above the place measure scale, the exponential value of a sum of tensors is subadditive. -/
theorem exp_tensor_sum_le_sum_exp {ι : Type} [Fintype ι] (a : WeightedTensor) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : halfSupportIntegral a.y ≤ G) : (a.replaceTensor (∑ i, T i)).ex F G ≤ ∑ i, (a.replaceTensor (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (exp_channel_zero_of_tensor_zero (a := a.replaceTensor _) F G hs).trans_le (sum_nonneg fun i _ ↦ exp_channel_nonneg F G _)
  have e : ∀ U, U ≠ 0 → (a.replaceTensor U).ex F G =
      exp ((fixedIndexValuation F.toTensorValuation a.y).weightedTensorValue U a.wt / G) * exp (a.weightOffset / G) := fun U hU ↦ by
    rw [exp_channel_eq_of_tensor_ne_zero F G hU, ← exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (FixedIndexTensorValuation.exp_weighted_sum_val_le_sum_exp _ T a.wt (by simpa [fixedIndexValuation, CompactConvexSpecialization.flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter] using h)
    hG hs) (by positivity)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum fun m hm ↦ (e _ (mem_filter.1 hm).2).ge).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ exp_channel_nonneg F G _)

open Classical in
/-- For an agreed label, the sum of the exponential slice values is bounded by the original value at the allowed scales. -/
theorem sum_exp_slices_le_of_agreement {M : Type} [Fintype M] (a : WeightedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.HasAgreeingLabels S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ halfSupportIntegral fun v : S ↦ a.y v) :
    ∑ m, (a.replaceTensor fun x ↦ if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  let T (m : M) (x : ∀ v, a.X v) := if c v₀ (x v₀) = m then a.T x else 0
  let U (m : M) := a.replaceTensor (T m)
  change ∑ m, (U m).ex F G ≤ _
  by_cases ha : a.T = 0
  · rw [exp_channel_zero_of_tensor_zero F G ha]
    exact (sum_eq_zero fun m _ ↦ exp_channel_zero_of_tensor_zero F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [exp_channel_eq_of_tensor_ne_zero F G ha, ← Fintype.sum_subtype_add_sum_subtype (fun m ↦ T m = 0),
    Fintype.sum_eq_zero _ (fun m ↦ exp_channel_zero_of_tensor_zero F G m.2), zero_add]
  refine (sum_congr rfl fun i _ ↦ exp_channel_eq_of_tensor_ne_zero F G i.2).trans_le ?_
  let I := {m : M // T m ≠ 0}
  change ∑ i : I, Real.exp ((U i).channelRepresentative F / G) ≤ _
  have hT (i : I) : T i ≠ 0 := i.2
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · simp [Real.exp_nonneg]
  have hg : 0 < F.g fun v : S ↦ a.y v := by simpa only [CompactConvexSpecialization.flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter] using hG.trans_le h
  have key := WeightedTensorSlices.tagged_sum_val_ge_log_sum_exp (S := S) (m₀ := i₀) F.toTensorValuation a.y hT hg
    (fun v z ↦ a.wt v z.1)
  have hp := (fixedIndexValuation F.toTensorValuation a.y).weighted_val_le_of_restricted_subst (T := a.T) (WeightedTensorSlices.tagged_tensor_sum_ne_zero (m₀ := i₀) ⟨v₀, h₀⟩
      (T := fun i : I ↦ T i) (hT i₀))
    (fun v z ↦ if v ∈ S then c v z.1 = z.2.val else z.2 = i₀) (fun _ ↦ Prod.fst) ?_ ?_ a.wt
  · have hs := (Real.log_le_iff_le_exp (sum_pos (fun i _ ↦ Real.exp_pos _) ⟨i₀, mem_univ _⟩)).1
      ((le_div_iff₀ hg).2 (by linarith [key.trans hp]))
    simp only [U, channelRepresentative, replaceTensor, add_div, Real.exp_add, ← sum_mul]
    gcongr
    exact sum_exp_div_le_of_larger_scale hG (by simpa only [CompactConvexSpecialization.flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter] using h) hs
  · intro z hz
    rw [WeightedTensorSlices.tagged_tensor_sum_apply_of_mem h₀]
    by_cases hx : a.T (fun v ↦ (z v).1) = 0
    · simp [T, hx]
    have statusFlagWeight (u) (hu : u ∈ S) : c u (z u).1 = (z u).2.val := by simpa [hu] using hz u
    rw [ite_eq_left ⟨fun u hu ↦ Subtype.val_injective ((statusFlagWeight u hu).symm.trans ((hc _ hx u hu v₀ h₀).trans (statusFlagWeight v₀ h₀))),
      fun u hu ↦ by simpa [hu] using hz u⟩]
    simp [T, statusFlagWeight v₀ h₀]
  · intro z hz v
    rw [WeightedTensorSlices.tagged_tensor_sum_apply_of_mem h₀] at hz
    simp only [T] at hz
    split_ifs at hz with hFiberConstraint hComponentIdentity <;> try exact absurd rfl hz
    split_ifs with hVertexInAgreementSupport
    · rw [hFiberConstraint.1 v hVertexInAgreementSupport, ← hComponentIdentity]; exact hc _ hz v hVertexInAgreementSupport v₀ h₀
    · exact hFiberConstraint.2 v hVertexInAgreementSupport

/-- An agreed label bounds the exponential value of the copied tensor by the original value times the support expansion factor. -/
theorem exp_label_copy_le_mul {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.HasAgreeingLabels S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (a.copyLabelWithEquality v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim (fun v : S ↦ a.y v) q) -
      halfSupportIntegral fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  rw [mul_comm, ← exp_channel_up]
  refine exp_channel_le_of_channel_le F hG fun h0 ↦ ?_
  have ha : a.T ≠ 0 := fun ha ↦ h0 (by
    funext z; unfold copyLabelWithEquality; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, (channel_copy_le_of_label_agreement F a v₀ q c ha S hc h₀).trans_eq (channel_representative_up F a _).symm⟩

theorem reduction_chain_to_label_copy {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) : a.IsTensorReducible (a.copyLabelWithEquality v₀ c q) :=
  (reduces_to_full_label_copy a v₀ c q).integerMatrixSubspaceImage

/-- Equivariance under a transitive label action gives the exponential lower bound for copying the label. -/
theorem mul_exp_le_label_copy_of_transitive {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v ↦ ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) / G) ≤
      (a.copyLabelWithEquality v₀ c q).ex F G := by
  rw [mul_comm, ← exp_channel_up]
  refine exp_channel_le_of_channel_le F hG fun ha ↦ ⟨((reduction_chain_to_label_copy a v₀ c q).both ha).1, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := channel_add_le_copy_of_transitive F a v₀ q (Function.update (fun _ _ ↦ c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simpa only [Function.update_self, channel_representative_up] using key

theorem exp_reweighted_le_conditional {M : Type} [Fintype M] (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedTensor)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.addCoordinateWeight v₀ fun x ↦ (Y (c x)).channelRepresentative F).ex F G ≤ (a.attachConditionalTensor v₀ c Y).ex F G :=
  exp_channel_le_of_channel_le F hG fun ha ↦
    ⟨attached_conditional_tensor_ne_zero v₀ c ha hY, reweighted_channel_le_conditional F v₀ c ha hY⟩

open Classical in
/-- An agreed source label bounds the exponential cost of conditional attachment by a geometric factor times the reweighted source value. -/
theorem exp_conditional_le_reweighted_mul {M : Type} [Fintype M] (a : WeightedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.HasAgreeingLabels S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → WeightedTensor) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.attachConditionalTensor v₀ (c v₀) Y).ex F G ≤ (a.addCoordinateWeight v₀ fun x ↦ (Y (c v₀ x)).channelRepresentative F).ex F G *
      Real.exp ((halfSupportIntegral (Sum.elim (fun v : S ↦ a.y v) fun p : Σ m, (Y m).V ↦ (Y p.1).y p.2) -
        halfSupportIntegral fun v : S ↦ a.y v) * Real.log (Fintype.card M) / G) := by
  refine (exp_channel_le_of_channel_le F hG fun h0 ↦ ?_).trans (exp_label_copy_le_mul F (a.addCoordinateWeight v₀ _) S c hc h₀ _ hG)
  have ha : a.T ≠ 0 := fun ha ↦ h0 (funext fun z ↦ mul_eq_zero_of_left (congrFun ha _) _)
  let q (p : Σ m, (Y m).V) := (Y p.1).y p.2
  have h1 := ((reduction_chain_to_label_copy a v₀ (c v₀) q).both ha).1
  have hs := (copy_reweight_reduces_to_reweight_copy v₀ (c v₀) q
    (fun x ↦ (Y (c v₀ x)).channelRepresentative F)).integerMatrixSubspaceImage.both h1
  exact ⟨hs.1, (conditional_channel_le_reweighted_copy F v₀ (c v₀) ha hY).trans (hs.2 F)⟩

open Real Set in
/-- The exponential channel value of interpolated places and weights is bounded by the weighted geometric mean of the endpoint values. -/
theorem exp_channel_log_convex (a : WeightedTensor) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.replacePlacesAndWeights ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.replacePlacesAndWeights y w c).ex F G ^ (1 - θ) * (a.replacePlacesAndWeights y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · simp only [show ∀ y w c, (a.replacePlacesAndWeights y w c).ex F G = 0 from fun _ _ _ ↦ exp_channel_zero_of_tensor_zero F G ha]
    positivity
  have statusFlagWeight := (convexOn_weighted_flat_val F ha).2 (mem_univ (y, w)) (mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at statusFlagWeight
  have E : ∀ y w c, (a.replacePlacesAndWeights y w c).ex F G = exp (((fixedIndexValuation F.toTensorValuation y).weightedTensorValue a.T w + c) / G) :=
    fun _ _ _ => exp_channel_eq_of_tensor_ne_zero F G ha
  simp only [E, ← exp_mul, ← exp_add, exp_le_exp, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem channel_representative_scale (hF : F.IsPlacementHomogeneous) (a : WeightedTensor) {t : ℝ} (ht : 0 ≤ t) : (a.scaleFiltration t).channelRepresentative F = t * a.channelRepresentative F := by
  rw [channelRepresentative, channelRepresentative, mul_add, ← weighted_flat_val_scale F hF a.y a.wt ht]; rfl
theorem exp_channel_scale (hF : F.IsPlacementHomogeneous) (a : WeightedTensor) {t : ℝ} (ht : 0 < t) :
    (a.scaleFiltration t).ex F (t * G) = a.ex F G := by
  unfold ex; congr 1
  rw [channel_representative_scale F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem channel_representative_shift (a : WeightedTensor) (h : a.T ≠ 0) (c : EuclideanPlane) : (a.shift c).channelRepresentative F = a.channelRepresentative F :=
  congrArg (· + a.weightOffset) (weighted_flat_val_translate F a.y a.wt c)

end WeightedTensor

/-- Every homogeneous flat valuation has a homogeneous mirror valuation. -/
theorem exists_homogeneous_mirror_flat (F : Flat) (h : F.IsPlacementHomogeneous) : ∃ F' : Flat, F'.IsPlacementHomogeneous ∧ AreMirrorFlatValuations F F' :=
  exists_reflected_normalized_flat F h
theorem HeckeAnalyticTransfer.reflect_vertical_involutive (p : EuclideanPlane) : reflectVertical (reflectVertical p) = p := by
  ext i; fin_cases i <;> simp [reflectVertical]
theorem AreMirrorFlatValuations.symm {F F' : Flat} (h : AreMirrorFlatValuations F F') : AreMirrorFlatValuations F' F := by
  intro x
  rw [h]; cases x; simp [HeckeAnalyticTransfer.reflect_vertical_involutive]

open Classical in
def fiberField (p : Prop) : ℚ := if p then 1 else 0

theorem fiber_field_eq_zero_of_false {p : Prop} (h : ¬p) : fiberField p = 0 := by simp [fiberField, h]
theorem fiber_field_ne_zero_iff {p : Prop} : fiberField p ≠ 0 ↔ p := by simp [fiberField, ite_ne_right_iff]
theorem ite_eq_fiber_field_mul {p : Prop} {_ : Decidable p} (c : ℚ) :
    (if p then c else 0) = fiberField p * c := by
  by_cases h : p <;> simp [fiberField, h]
theorem fiber_field_and (p q : Prop) : fiberField (p ∧ q) = fiberField p * fiberField q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [fiberField, hp, hq]
theorem fiber_field_forall {J : Type} [Fintype J] (p : J → Prop) : fiberField (∀ j, p j) = ∏ j, fiberField (p j) := by
  classical
  simp only [fiberField, Fintype.prod_boole]
  split_ifs <;> simp_all
theorem sum_indicator_eq_left_mul_of_fintype_arg {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, fiberField (j = a) * f j = f a := by
  classical
  simp [fiberField, ite_mul]
theorem sum_indicator_eq_right_mul_of_fintype_arg {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, fiberField (a = j) * f j = f a := by
  simpa only [eq_comm] using sum_indicator_eq_left_mul_of_fintype_arg a f

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → EuclideanPlane} {y' : V' → EuclideanPlane}

def IsLocalAtSite (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (z : EuclideanPlane) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) →
    K x₁ x₁' = K x₂ x₂'

/-- The multiplicative submonoid generated by kernels depending only on coordinates at a single place. -/
def localKernelSubmonoid (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, IsLocalAtSite y y' z K}

theorem IsLocalAtSite.stepBoxUnion_mem_sublattice {z : EuclideanPlane} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : IsLocalAtSite y y' z K) :
    K ∈ localKernelSubmonoid X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem local_kernel_mul_mem {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y')
    (h' : K' ∈ localKernelSubmonoid X X' y y') : (fun x x' ↦ K x x' * K' x x') ∈ localKernelSubmonoid X X' y y' :=
  Submonoid.mul_mem _ h h'

theorem local_kernel_prod_mem {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ localKernelSubmonoid X X' y y') : (fun x x' ↦ ∏ j ∈ s, K j x x') ∈ localKernelSubmonoid X X' y y' := by
  simpa only [prod_fn] using Submonoid.prod_mem _ h

theorem constant_mem_local_kernels (c : ℚ) : (fun _ _ ↦ c) ∈ localKernelSubmonoid X X' y y' :=
  IsLocalAtSite.stepBoxUnion_mem_sublattice (z := 0) fun _ _ _ _ _ _ ↦ rfl

/-- The indicator of a finite conjunction of place-local predicates belongs to the local kernel submonoid. -/
theorem forall_indicator_mem_local_kernels {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, IsLocalAtSite y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' ↦ fiberField (P x x')) ∈ localKernelSubmonoid X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, fiber_field_forall]
  exact local_kernel_prod_mem _ fun j _ ↦
    IsLocalAtSite.stepBoxUnion_mem_sublattice fun _ _ _ _ h₁ h₂ ↦ congrArg fiberField (h j _ _ _ _ h₁ h₂)

/-- Pulling back both arguments by place-compatible coordinate maps preserves membership in the local kernel submonoid. -/
theorem local_kernel_mem_of_place_pullback {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y')
    {w : W → EuclideanPlane} {w' : W' → EuclideanPlane}
    (σ : EuclideanPlane → EuclideanPlane) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' ↦ K (φ x) (φ' x')) ∈ localKernelSubmonoid Y Y' w w' :=
  Submonoid.closure_induction (fun _ ⟨z, hz⟩ ↦ IsLocalAtSite.stepBoxUnion_mem_sublattice (z := σ z) fun x₁ x₂ x₁' x₂' h₁ h₂ ↦ hz _ _ _ _
      (fun v e ↦ hφ v x₁ x₂ fun u hu ↦ h₁ u (by rw [hu, e]))
      (fun v e ↦ hφ' v x₁' x₂' fun u hu ↦ h₂ u (by rw [hu, e])))
    (constant_mem_local_kernels 1) (fun _ _ _ _ ↦ local_kernel_mul_mem) h

theorem local_kernel_swap_mem {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y') :
    (fun x' x ↦ K x x') ∈ localKernelSubmonoid X' X y' y :=
  Submonoid.closure_induction (fun _ ⟨z, hz⟩ ↦ IsLocalAtSite.stepBoxUnion_mem_sublattice (z := z) fun _ _ _ _ h₁ h₂ ↦ hz _ _ _ _ h₂ h₁)
    (constant_mem_local_kernels 1) (fun _ _ _ _ ↦ local_kernel_mul_mem) h

/-- A local kernel factors over any nonempty finite set containing every source and target place. -/
theorem exists_local_kernel_finset_prod {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y')
    (Z : Finset EuclideanPlane) {z₀ : EuclideanPlane} (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : EuclideanPlane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, IsLocalAtSite y y' z (A z)) ∧
      ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  unfold localKernelSubmonoid at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    obtain ⟨z₁, hz₁, hK⟩ : ∃ z₁ ∈ Z, IsLocalAtSite y y' z₁ K :=
      if hPlaceMem : z ∈ Z then ⟨z, hPlaceMem, hz⟩
      else ⟨z₀, h₀, fun _ _ _ _ _ _ ↦ hz _ _ _ _ (fun v e ↦ absurd (e ▸ hy v) hPlaceMem) fun v e ↦ absurd (e ▸ hy' v) hPlaceMem⟩
    refine ⟨fun z x x' ↦ if z = z₁ then K x x' else 1, ?_, by simp [prod_ite_eq', hz₁]⟩
    intro z
    by_cases e : z = z₁ <;> simp [e, IsLocalAtSite] at hK ⊢ <;> exact hK
  | one => exact ⟨fun _ _ _ ↦ 1, fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  | mul K K' _ _ ih ih' =>
    obtain ⟨A, hA, hK⟩ := ih
    obtain ⟨A', hA', hK'⟩ := ih'
    exact ⟨fun z x x' ↦ A z x x' * A' z x x', fun z _ _ _ _ h₁ h₂ ↦
      congrArg₂ (· * ·) (hA z _ _ _ _ h₁ h₂) (hA' z _ _ _ _ h₁ h₂), by simp [hK, hK', prod_mul_distrib]⟩

/-- Placewise kernel expansions with a support condition are equivalent to expansions by a single kernel in the generated submonoid. -/
theorem placewise_expansion_iff_local_kernel [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type}
    (T : A → (∀ v, X v) → ℚ) (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : PlacewiseTensorKernel ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ localKernelSubmonoid X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  classical
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, local_kernel_prod_mem _ fun z _ ↦ IsLocalAtSite.stepBoxUnion_mem_sublattice (z := S.place z) fun x₁ x₂ x₁' x₂' h₁ h₂ ↦
      S.loc z _ _ _ _ (fun v e ↦ h₁ v ((S.hp v).trans (congrArg S.place e)))
        (fun v e ↦ h₂ v ((S.hp' v).trans (congrArg S.place e))), hT,
      fun ω x x' h0 hK ↦ hw ω x x' h0 fun z ↦ prod_ne_zero_iff.1 hK z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    set Z := insert 0 (univ.image y ∪ univ.image y')
    obtain ⟨A, hA, hS⟩ := exists_local_kernel_finset_prod hK Z (mem_insert_self _ _) (by simp [Z]) (by simp [Z])
    exact ⟨⟨{z // z ∈ Z}, Subtype.val, fun v ↦ ⟨y v, by simp [Z]⟩, fun v ↦ ⟨y' v, by simp [Z]⟩, fun _ ↦ rfl, fun _ ↦ rfl, fun z ↦ A z,
      fun z _ _ _ _ h₁ h₂ ↦ hA z _ _ _ _ (fun v e ↦ h₁ v (Subtype.ext e)) fun v e ↦ h₂ v (Subtype.ext e)⟩,
      fun ω x ↦ by rw [hT]; exact sum_congr rfl fun x' _ ↦ by rw [hS, ← prod_coe_sort], fun ω x x' h0 hA' ↦ hw ω x x' h0 (by rw [hS]; exact prod_ne_zero_iff.2 fun z hz ↦ hA' ⟨z, hz⟩)⟩

end kernels

/-- A local kernel that recovers the source coefficients and respects supported weights gives a tensor reduction. -/
theorem WeightedTensor.reduces_of_local_kernel {a b : WeightedTensor} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ}
    (hK : K ∈ localKernelSubmonoid a.X b.X a.y b.y) (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.integratedStepPenalty x ≤ b.integratedStepPenalty x') : a.IsGridStep b := by
  obtain ⟨S, hS, hw'⟩ := (placewise_expansion_iff_local_kernel (A := Unit) (fun _ ↦ a.T) (fun _ ↦ b.T) _).2 ⟨K, hK, fun _ ↦ hT, fun _ ↦ hw⟩
  exact ⟨S, hS (), hw' ()⟩

theorem WeightedTensor.IsTensorReducible.target_ne_zero {a b : WeightedTensor} (h : a.IsTensorReducible b) (h0 : a.T ≠ 0) : b.T ≠ 0 := (h.both h0).1

theorem WeightedTensor.exp_channel_eq_of_mutual_reduction (F : Flat) (G : ℝ) {a b : WeightedTensor} (h : a.IsTensorReducible b) (h' : b.IsTensorReducible a) :
    a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · simp [ex, h0, by_contra fun hb ↦ h'.target_ne_zero hb h0]
  · simp [ex, h0, h.target_ne_zero h0, le_antisymm (h.channel_representative_le F h0) (h'.channel_representative_le F (h.target_ne_zero h0))]

open Relation Function in
/-- For a finite index type, coordinatewise finite reductions give a finite sequence of simultaneous reductions when each relation is reflexive. -/
theorem refl_trans_gen_pi_of_finite {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop}
    (hr : ∀ p a, r p a a) {a b : ∀ p, α p} (h : ∀ p, ReflTransGen (r p) (a p) (b p)) :
    ReflTransGen (fun a b : ∀ p, α p ↦ ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, ReflTransGen (fun a b : ∀ p, α p ↦ ∀ p, r p (a p) (b p))
      a (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using ReflTransGen.refl
  | @insert p s hp ih =>
    rw [piecewise_insert]
    refine ih.trans ?_
    nth_rw 1 [← update_eq_self p (s.piecewise b a)]
    rw [piecewise_eq_of_notMem s b a hp]
    apply (h p).lift (update (s.piecewise b a) p)
    intro x y hxy q
    by_cases hq : q = p
    · subst q; simpa using hxy
    · simpa [update_of_ne hq] using hr q _

end Shukta.TensorValuations
namespace Shukta.TensorValuations.HeckeAnalyticTransfer
variable {A B : Type}

def Loc (e e' : HeckeAnalyticTransfer A) : Prop :=
  ∃ K ∈ localKernelSubmonoid e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.integratedStepPenalty x ≤ e'.integratedStepPenalty x'

/-- Every nonzero place of the first transfer occurs as a place of the second. -/
def NonzeroPlacesIncluded (e : HeckeAnalyticTransfer A) (e' : HeckeAnalyticTransfer B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem mem_step_iff_projections_below_zero {e e' : HeckeAnalyticTransfer A} : e.IsGridStep e' ↔ e.NonzeroPlacesIncluded e' ∧ e.Loc e' :=
  and_congr Iff.rfl (placewise_expansion_iff_local_kernel e.T e'.T fun x x' ↦ e.integratedStepPenalty x ≤ e'.integratedStepPenalty x')

theorem Loc.integerMatrixSubspaceImage {e e' : HeckeAnalyticTransfer A} (h : e.Loc e') (h' : e.NonzeroPlacesIncluded e') : e.IsTensorReducible e' :=
  .single (mem_step_iff_projections_below_zero.2 ⟨h', h⟩)

/-- A local pullback with a local coefficient multiplier and a weight inequality gives a local transfer reduction. -/
theorem Loc.of_local_weighted_pullback {e e' : HeckeAnalyticTransfer A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l')
    (f : (∀ l, e.X l) → ℚ) (hf : (fun x _ ↦ f x) ∈ localKernelSubmonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.integratedStepPenalty x ≤ e'.integratedStepPenalty (ψ x)) : e.Loc e' := by
  refine ⟨_, local_kernel_mul_mem hf (forall_indicator_mem_local_kernels e'.d (fun l x x' ↦ x' l = ψ x l)
      (fun l _ _ _ _ h h' ↦ by dsimp only; rw [h' l rfl, hψ l _ _ h]) fun _ _ ↦ funext_iff), fun ω x ↦ ?_, fun ω x x' _ hK ↦ ?_⟩
  · rw [hT]
    simp only [mul_assoc, mul_left_comm (f x), sum_indicator_eq_left_mul_of_fintype_arg]
  · obtain rfl := fiber_field_ne_zero_iff.1 (right_ne_zero_of_mul hK)
    exact hw ω x (hT ω x ▸ mul_ne_zero (left_ne_zero_of_mul hK) ‹_›)

/-- A finite target expansion yields a local reduction when the kernel reproduces source coefficients and controls weights term by term. -/
theorem Loc.of_finite_target_expansion {e e' : HeckeAnalyticTransfer A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ)
    (hT' : ∀ ω x', e'.T ω x' = ∑ p, fiberField (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ localKernelSubmonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.integratedStepPenalty x ≤ e'.integratedStepPenalty (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x ↦ ?_, fun ω x x' h0 hK0 ↦ ?_⟩
  · simp_rw [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), sum_indicator_eq_left_mul_of_fintype_arg]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h0)
    obtain rfl := fiber_field_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) hK0

theorem Loc.reductionChain_refl (e : HeckeAnalyticTransfer A) : e.Loc e :=
  Loc.of_local_weighted_pullback id (fun l' _ _ h ↦ h l' rfl) (fun _ ↦ 1) (constant_mem_local_kernels 1)
    (fun _ _ ↦ (one_mul _).symm) fun _ _ _ ↦ le_rfl

theorem NonzeroPlacesIncluded.reductionChain_refl (e : HeckeAnalyticTransfer A) : e.NonzeroPlacesIncluded e := fun l ↦ .inr ⟨l, rfl⟩


def windowLogLinearForm (e : HeckeAnalyticTransfer A) [Fintype A] (q : B → A → ℚ) : HeckeAnalyticTransfer B :=
  { e with T := fun β x ↦ ∑ α, q β α * e.T α x }

theorem Loc.windowLogLinearForm [Fintype A] {e e' : HeckeAnalyticTransfer A} (h : e.Loc e') (q : B → A → ℚ) :
    (e.windowLogLinearForm q).Loc (e'.windowLogLinearForm q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β (x : ∀ l, e.X l) ↦ ?_, fun β x x' h0 hK0 ↦ ?_⟩
  · show ∑ α, q β α * e.T α x = ∑ x', K x x' * ∑ α, q β α * e'.T α x'
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hw α x x' (right_ne_zero_of_mul hα) hK0

theorem Loc.pullbackTensorValuation {e e' : HeckeAnalyticTransfer A} (h : e.Loc e') (f : B → A) : (e.pullbackTensorValuation f).Loc (e'.pullbackTensorValuation f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun b ↦ hT (f b), fun b ↦ hw (f b)⟩

theorem Loc.up {e e' : HeckeAnalyticTransfer A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') :
    (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h0 hK0 ↦ (add_assoc _ _ _).symm.trans_le ((add_le_add (hw ω x x' h0 hK0) hc).trans_eq (add_assoc _ _ _))⟩


theorem total_weight_scale (e : HeckeAnalyticTransfer A) (t : ℝ) (x : ∀ l, e.X l) : (e.scaleFiltration t).integratedStepPenalty x = t * e.integratedStepPenalty x := by
  change ∑ l, t * e.wt l (x l) + t * e.weightOffset = _
  rw [integratedStepPenalty, mul_add, mul_sum]


theorem total_weight_mul (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (x) :
    (e.mul f).integratedStepPenalty x = e.integratedStepPenalty (fun l ↦ x (.inl l)) + f.integratedStepPenalty fun l ↦ x (.inr l) := by
  change ∑ l : e.L ⊕ f.L, _ + (e.weightOffset + f.weightOffset) = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem sum_function_on_sum_type {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)}
    {_ : Fintype (∀ l, X (.inl l))} {_ : Fintype (∀ l, X (.inr l))}
    (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l ↦ x (.inl l)) * g (fun l ↦ x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ ↦ rfl

theorem Loc.mul {e e' : HeckeAnalyticTransfer A} {f f' : HeckeAnalyticTransfer B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨_, local_kernel_mul_mem (local_kernel_mem_of_place_pullback hK id (W := (e.mul f).L) (W' := (e'.mul f').L)
      (fun x l ↦ x (.inl l)) (fun x l ↦ x (.inl l)) (fun _ _ _ h ↦ h _ rfl)
      fun _ _ _ h ↦ h _ rfl) (local_kernel_mem_of_place_pullback hK' id
      (W := (e.mul f).L) (W' := (e'.mul f').L)
      (fun x l ↦ x (.inr l)) (fun x l ↦ x (.inr l))
      (fun _ _ _ h ↦ h _ rfl) fun _ _ _ h ↦ h _ rfl),
    fun ω x ↦ ?_, fun ω x x' h0 hK0 ↦ ?_⟩
  · refine (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ?_
    refine (sum_function_on_sum_type (X := (e'.mul f').X) _ _).symm.trans (sum_congr rfl fun _ _ ↦ ?_)
    change _ = _ * (_ * _); ring
  · rw [total_weight_mul, total_weight_mul]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul hK0))
      (hw' _ _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul hK0))

theorem total_weight_indexed_product {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, HeckeAnalyticTransfer (A p)) (x) :
    (indexedSubspaceProduct e).integratedStepPenalty x = ∑ p, (e p).integratedStepPenalty fun l ↦ x ⟨p, l⟩ := by
  change ∑ l : (p : P) × (e p).L, _ + ∑ p, (e p).weightOffset = _
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  rfl


theorem reflect_vertical_zero : reflectVertical 0 = 0 := by
  ext i; fin_cases i <;> simp [reflectVertical]

theorem mirror_transfer_involutive (e : HeckeAnalyticTransfer A) : e.transpose_of_mirror.transpose_of_mirror = e := by
  simp [transpose_of_mirror, reflect_vertical_involutive]

theorem IsTensorReducible.lift {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') (Φ : HeckeAnalyticTransfer A → HeckeAnalyticTransfer B)
    (hΦ : ∀ e e', e.NonzeroPlacesIncluded e' → e.Loc e' → (Φ e).NonzeroPlacesIncluded (Φ e') ∧ (Φ e).Loc (Φ e')) :
    (Φ e).IsTensorReducible (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ hs ↦
    mem_step_iff_projections_below_zero.2 ((mem_step_iff_projections_below_zero.1 hs).elim (hΦ _ _))) _ _ h

variable {ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def pairCopyEmbed (a : ι → HeckeAnalyticTransfer A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (unitPaddedProduct a).X o :=
  Option.rec i fun p ↦
    Function.update (fun j (l : (a j).L) ↦ (none : Option ((a j).X l))) i (fun l ↦ some (y l))
      p.1 p.2

section emb
variable {a : ι → HeckeAnalyticTransfer A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem pair_copy_embed_same_branch (l) : pairCopyEmbed a i y (some ⟨i, l⟩) = some (y l) := by
  simp [pairCopyEmbed]; rfl

open Classical in
theorem pair_copy_embed_other_branch (h : j ≠ i) (l) : pairCopyEmbed a i y (some ⟨j, l⟩) = none := by
  simp [pairCopyEmbed, Function.update_of_ne h]; rfl

theorem eq_pair_copy_embed_iff {z : ∀ o, (unitPaddedProduct a).X o} : z = pairCopyEmbed a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h ↦ pair_copy_embed_other_branch y h l, pair_copy_embed_same_branch y⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, pair_copy_embed_same_branch]
  · rw [h1 j l h, pair_copy_embed_other_branch y h]

theorem pair_copy_embed_injective : Function.Injective (pairCopyEmbed a i) :=
  fun y y' h ↦ funext fun l ↦ Option.some_injective _ (by rw [← pair_copy_embed_same_branch y, h, pair_copy_embed_same_branch])

theorem total_weight_pair_copy_embed : (unitPaddedProduct a).integratedStepPenalty (pairCopyEmbed a i y) = (a i).integratedStepPenalty y := by
  show ∑ o : Option (Σ j, (a j).L), (unitPaddedProduct a).wt o (pairCopyEmbed a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h ↦ by simp [pair_copy_embed_other_branch y h, unitPaddedProduct]) (by simp), add_zero, add_comm]
  simp [pair_copy_embed_same_branch, integratedStepPenalty, unitPaddedProduct]
  rfl
end emb

theorem padded_tensor_eq_sum_embeddings (a : ι → HeckeAnalyticTransfer A) (ω : ι × A) (z) :
    (unitPaddedProduct a).T ω z = ∑ y, fiberField (z = pairCopyEmbed a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [eq_pair_copy_embed_iff, fiber_field_and, mul_assoc]
  simp only [unitPaddedProduct, WeightedTensor.applySpecializationData, ite_eq_fiber_field_mul, mul_sum]

theorem padded_tensor_pair_copy_embed (a : ι → HeckeAnalyticTransfer A) (i : ι) (ω : A) (y) :
    (unitPaddedProduct a).T (i, ω) (pairCopyEmbed a i y) = (a i).T ω y := by
  simp only [padded_tensor_eq_sum_embeddings, pair_copy_embed_injective.eq_iff, sum_indicator_eq_right_mul_of_fintype_arg]

theorem exists_finite_presentation_of_nonzero {a : ι → HeckeAnalyticTransfer A} {ω : ι × A} {z} (h : (unitPaddedProduct a).T ω z ≠ 0) :
    ∃ y, z = pairCopyEmbed a ω.1 y := by
  rw [padded_tensor_eq_sum_embeddings] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, fiber_field_ne_zero_iff.1 (left_ne_zero_of_mul hy)⟩

theorem padded_tensor_zero_of_tag_ne {a : ι → HeckeAnalyticTransfer A} {ω : ι × A} {z : ∀ o, (unitPaddedProduct a).X o} (h : z none ≠ ω.1) :
    (unitPaddedProduct a).T ω z = 0 :=
  if_neg h

theorem sum_padded_tensor_eq_sum_at_tag [Fintype A] (a : ι → HeckeAnalyticTransfer A) (f : ι × A → ℚ) (z : ∀ o, (unitPaddedProduct a).X o) :
    ∑ α, f α * (unitPaddedProduct a).T α z = ∑ ω, f (z none, ω) * (unitPaddedProduct a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_eq_single (show ι from z none) fun b hb ↦ sum_eq_zero fun ω _ ↦ by
    rw [padded_tensor_zero_of_tag_ne (ω := (b, ω)) hb.symm, mul_zero]

theorem pair_copy_embed_mem_lattice (a : ι → HeckeAnalyticTransfer A) (i : ι) :
    (fun z y ↦ fiberField (z = pairCopyEmbed a i y)) ∈ localKernelSubmonoid (unitPaddedProduct a).X (a i).X (unitPaddedProduct a).d (a i).d := by
  refine forall_indicator_mem_local_kernels (unitPaddedProduct a).d (fun o z y ↦ z o = pairCopyEmbed a i y o) (fun o x₁ x₂ y₁ y₂ h h' ↦ ?_)
    fun _ _ ↦ funext_iff
  dsimp only
  rw [h o rfl]
  rcases o with _ | ⟨j, l⟩
  · rfl
  rcases eq_or_ne j i with rfl | hj
  · simp only [pair_copy_embed_same_branch, h' l rfl]
  · simp only [pair_copy_embed_other_branch _ hj]

theorem padded_pullback_reduces_to_branch (a : ι → HeckeAnalyticTransfer A) (i : ι) : ((unitPaddedProduct a).pullbackTensorValuation (Prod.mk i)).Loc (a i) :=
  ⟨_, pair_copy_embed_mem_lattice a i, fun ω z ↦ padded_tensor_eq_sum_embeddings a (i, ω) z, fun ω z y _ h ↦ by
    obtain rfl := fiber_field_ne_zero_iff.1 h; exact (total_weight_pair_copy_embed y).le⟩

theorem branch_reduces_to_padded_pullback (a : ι → HeckeAnalyticTransfer A) (i : ι) : (a i).Loc ((unitPaddedProduct a).pullbackTensorValuation (Prod.mk i)) := by
  refine Loc.of_finite_target_expansion (P := fun _ ↦ ∀ l, (a i).X l) (fun _ ↦ pairCopyEmbed a i) (a i).T
    (fun ω ↦ padded_tensor_eq_sum_embeddings a (i, ω)) (local_kernel_swap_mem (pair_copy_embed_mem_lattice a i)) (fun ω x ↦ ?_) fun ω x y _ h ↦ ?_
  · simp only [pair_copy_embed_injective.eq_iff, sum_indicator_eq_left_mul_of_fintype_arg]
  · obtain rfl := pair_copy_embed_injective (fiber_field_ne_zero_iff.1 h); exact (total_weight_pair_copy_embed _).ge

/-- Local predicates identifying the branch embeddings give a local reduction to the padded product under a weight bound. -/
theorem Loc.of_padded_branch_presentations {a : ι → HeckeAnalyticTransfer A} {e : HeckeAnalyticTransfer (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fiberField (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.integratedStepPenalty (n i y) ≤ (a i).integratedStepPenalty y)
    {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ l, e.X l) → (∀ o, (unitPaddedProduct a).X o) → Prop)
    (hR : ∀ j, IsLocalAtSite e.d (unitPaddedProduct a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (pairCopyEmbed a i y)) ↔ x = n i y) :
    e.Loc (unitPaddedProduct a) := by
  refine Loc.of_finite_target_expansion (P := fun ω ↦ ∀ l, (a ω.1).X l) (fun ω ↦ pairCopyEmbed a ω.1) (fun ω ↦ (a ω.1).T ω.2)
    (padded_tensor_eq_sum_embeddings a) (forall_indicator_mem_local_kernels z R hR fun _ _ ↦ Iff.rfl) (fun ω x ↦ ?_) fun ω x y _ hK ↦ ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (fiber_field_ne_zero_iff.1 hK); exact (hw _ y).trans (total_weight_pair_copy_embed y).ge

theorem padded_pullback_reduces_to_reindex (a : ι → HeckeAnalyticTransfer A) (g : P → ι) :
    ((unitPaddedProduct a).pullbackTensorValuation (Prod.map g id)).Loc (unitPaddedProduct fun p ↦ a (g p)) := by
  refine Loc.of_padded_branch_presentations (fun p ↦ pairCopyEmbed a (g p)) (fun ω ↦ padded_tensor_eq_sum_embeddings a _) (fun p y ↦ (total_weight_pair_copy_embed y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) ↦
      j.elim 0 (Sum.elim (fun q ↦ (a (g q.1)).d q.2) fun q ↦ (a q.1).d q.2))
    (fun j x z ↦ match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x ↦ ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p ↦ exists_congr fun l' ↦
        and_congr_right fun h ↦ by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (eq_pair_copy_embed_iff (z := x) y).symm
  refine ⟨fun H ↦ ⟨H none, fun i l hi ↦ ?_, fun l ↦ ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (pair_copy_embed_other_branch (a := fun p ↦ a (g p)) y hq l') hn
  · have h := H (some (.inl ⟨p, l⟩))
    simp [pair_copy_embed_same_branch] at h
    exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact .inr (by rw [pair_copy_embed_same_branch]; exact h2 l)
    · exact .inl (pair_copy_embed_other_branch (a := fun p ↦ a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact .inr ⟨p, l, rfl, by rw [pair_copy_embed_same_branch]; exact Option.some_ne_none _⟩
    · exact .inl (h1 i l hi)

/-- A padded state carries the specified branch tag at the origin and has entries for that branch at the specified place. -/
private def IsPaddedBranchPresentAt (a : ι → HeckeAnalyticTransfer A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (unitPaddedProduct a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def IsSupportedPartitionChain (a : ι → HeckeAnalyticTransfer A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (unitPaddedProduct a).X o)
    (y : ∀ l, Option ((a i).X l)) : Prop := ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = y l

open Classical in
/-- Extends one local branch kernel by matching active entries and enforcing empty entries in inactive branches. -/
private def paddedBranchKernelFactor (a a' : ι → HeckeAnalyticTransfer A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : EuclideanPlane)
    (x : ∀ o, (unitPaddedProduct a).X o) (x' : ∀ o, (unitPaddedProduct a').X o) : ℚ :=
  if IsPaddedBranchPresentAt a' i z x' then if h : ∃ p : (∀ l, (a i).X l) × (∀ l, (a' i).X l), IsSupportedPartitionChain a i z x (fun l ↦ some (p.1 l)) ∧ IsSupportedPartitionChain a' i z x' (fun l ↦ some (p.2 l)) then B h.choose.1 h.choose.2 else 0 else
    fiberField (IsSupportedPartitionChain a i z x (fun _ ↦ none))

section factor
variable {a a' : ι → HeckeAnalyticTransfer A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : EuclideanPlane}

private theorem padded_branch_predicates_place_local {x₁ x₂ : ∀ o, (unitPaddedProduct a).X o} (h : ∀ o, (unitPaddedProduct a).d o = z → x₁ o = x₂ o) :
    IsPaddedBranchPresentAt a i z x₁ = IsPaddedBranchPresentAt a i z x₂ ∧ IsSupportedPartitionChain a i z x₁ = IsSupportedPartitionChain a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l ↦ h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz ↦ h none hz.symm
  refine ⟨?_, funext fun y ↦ ?_⟩ <;> simp +contextual only [IsPaddedBranchPresentAt, IsSupportedPartitionChain, e, e0]

private theorem padded_branch_kernel_factor_local : IsLocalAtSite (unitPaddedProduct a).d (unitPaddedProduct a').d z (paddedBranchKernelFactor a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁⟩ := padded_branch_predicates_place_local (i := i) h
  obtain ⟨s, e₂⟩ := padded_branch_predicates_place_local (i := i) h'
  unfold paddedBranchKernelFactor
  rw [e₁, s, e₂]

private theorem padded_factor_on_other_branch {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    paddedBranchKernelFactor a a' i B z x (pairCopyEmbed a' j y') = fiberField (IsSupportedPartitionChain a i z x (fun _ ↦ none)) := if_neg fun ⟨h0, h1⟩ ↦ hz.elim (fun hz ↦ hj (h0 hz).symm) fun ⟨l, hl⟩ ↦ h1 l hl (pair_copy_embed_other_branch y' hj l)

private theorem padded_present (y' : ∀ l, (a' i).X l) : IsPaddedBranchPresentAt a' i z (pairCopyEmbed a' i y') :=
  ⟨fun _ ↦ rfl, fun l _ ↦ (pair_copy_embed_same_branch y' l).trans_ne (Option.some_ne_none _)⟩

private theorem padded_factor_on_matching_embeddings (hB : IsLocalAtSite (a i).d (a' i).d z B) (y) (y') :
    paddedBranchKernelFactor a a' i B z (pairCopyEmbed a i y) (pairCopyEmbed a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × (∀ l, (a' i).X l), IsSupportedPartitionChain a i z (pairCopyEmbed a i y) (fun l ↦ some (p.1 l)) ∧ IsSupportedPartitionChain a' i z (pairCopyEmbed a' i y') (fun l ↦ some (p.2 l)) :=
    ⟨(y, y'), fun l _ => pair_copy_embed_same_branch y l, fun l _ ↦ pair_copy_embed_same_branch y' l⟩
  rw [paddedBranchKernelFactor, if_pos (padded_present y'), dif_pos h]
  exact hB _ _ _ _
    (fun l hl ↦ Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (pair_copy_embed_same_branch y l)))
    fun l hl ↦ Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (pair_copy_embed_same_branch y' l))

private theorem padded_factor_ne_zero_imp_present {x} {y'} (h : paddedBranchKernelFactor a a' i B z x (pairCopyEmbed a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [paddedBranchKernelFactor, if_pos (padded_present y')] at h
  split_ifs at h with hp
  exacts [⟨_, hp.choose_spec.1 l hl⟩, absurd rfl h]
end factor

theorem padded_product_local_reduction {a a' : ι → HeckeAnalyticTransfer A} (hs : ∀ i, (a i).IsGridStep (a' i)) :
    (unitPaddedProduct a).IsGridStep (unitPaddedProduct a') := by
  classical
  choose ho K hK hT hw using fun i ↦ mem_step_iff_projections_below_zero.1 (hs i)
  refine mem_step_iff_projections_below_zero.2 ⟨?_, ?_⟩
  · rintro (_ | ⟨i, l⟩)
    exacts [.inl rfl, (ho i l).imp id fun ⟨l', h'⟩ ↦ ⟨some ⟨i, l'⟩, h'⟩]
  let Z i := insert 0 (univ.image (a' i).d)
  have integerNodeProjectiveConv : ∀ i l, (a i).d l ∈ Z i := fun i l ↦ by simpa [Z] using ho i l
  choose B hB hExpansionFormula using fun i => exists_local_kernel_finset_prod (hK i) (Z i) (mem_insert_self 0 _) (integerNodeProjectiveConv i)
    fun l ↦ by simp [Z]
  let L (x : ∀ o, (unitPaddedProduct a).X o) (x' : ∀ o, (unitPaddedProduct a').X o) :=
    fiberField (x none = x' none) * ∏ i, ∏ z ∈ Z i, paddedBranchKernelFactor a a' i (B i z) z x x'
  have hE : ∀ i y y', L (pairCopyEmbed a i y) (pairCopyEmbed a' i y') = K i y y' := fun i y y' => by
    have h0 : pairCopyEmbed a i y none = pairCopyEmbed a' i y' none := rfl
    dsimp only [L]
    rw [hExpansionFormula, fiberField, ite_eq_left h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => padded_factor_on_matching_embeddings (hB i z) y y'
    · rw [padded_factor_on_other_branch hj (by simpa [Z] using hz), fiberField]
      exact ite_eq_left fun l _ ↦ pair_copy_embed_other_branch y hj l
  have hL : ∀ i x y', L x (pairCopyEmbed a' i y') ≠ 0 → ∃ y, x = pairCopyEmbed a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, fiber_field_ne_zero_iff] at hx
    choose y hy using fun l => padded_factor_ne_zero_imp_present (hx.2 i (mem_univ i) _ (integerNodeProjectiveConv i l)) rfl
    refine ⟨y, (eq_pair_copy_embed_iff y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (integerNodeProjectiveConv j l)
    rw [padded_factor_on_other_branch hj (ho j l)] at this
    exact fiber_field_ne_zero_iff.1 this l rfl
  refine Loc.of_finite_target_expansion (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => pairCopyEmbed a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (padded_tensor_eq_sum_embeddings a') (K := L)
    (local_kernel_mul_mem (IsLocalAtSite.stepBoxUnion_mem_sublattice (z := 0) fun _ _ _ _ h h' => by simp only [h none rfl, h' none rfl]) (local_kernel_prod_mem _ fun i _ => local_kernel_prod_mem _ fun z _ =>
      (padded_branch_kernel_factor_local (B := B i z)).stepBoxUnion_mem_sublattice)) ?_ ?_
  · rintro ⟨i, ω⟩ x
    rcases em (∃ y, x = pairCopyEmbed a i y) with ⟨y, rfl⟩ | hx
    · simp only [padded_tensor_pair_copy_embed, hT, hE]
    · rw [show (unitPaddedProduct a).T (i, ω) x = 0 from by_contra fun h0 => hx (exists_finite_presentation_of_nonzero h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    rw [total_weight_pair_copy_embed, total_weight_pair_copy_embed]
    exact hw i ω y y' hc ((hE i y y').symm ▸ hx)

theorem padded_product_reduction_chain {a a' : ι → HeckeAnalyticTransfer A} (h : ∀ i, (a i).IsTensorReducible (a' i)) : (unitPaddedProduct a).IsTensorReducible (unitPaddedProduct a') :=
  (refl_trans_gen_pi_of_finite (fun _ e ↦ mem_step_iff_projections_below_zero.2 ⟨.reductionChain_refl e, .reductionChain_refl e⟩) h).lift unitPaddedProduct fun _ _ ↦ padded_product_local_reduction

end Shukta.TensorValuations.HeckeAnalyticTransfer
namespace Shukta.TensorValuations
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem WeightedTensor.total_weight_up (a : WeightedTensor) (c : ℝ) (x) : (a.up c).integratedStepPenalty x = a.integratedStepPenalty x + c :=
  (add_assoc _ _ _).symm

theorem WeightedTensor.IsTensorReducible.up {a b : WeightedTensor} (h : a.IsTensorReducible b) (c : ℝ) : (a.up c).IsTensorReducible (b.up c) :=
  Relation.ReflTransGen.lift (fun a : WeightedTensor ↦ a.up c)
    (fun _ _ ⟨S, hT, hw⟩ ↦ ⟨S, hT, fun x x' h0 hz ↦ by
      rw [total_weight_up, total_weight_up]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem WeightedTensor.exp_channel_eq_of_total_weight_eq (G : ℝ) (a : WeightedTensor) (wt : ∀ v, a.X v → ℝ) (weightOffset : ℝ)
    (h : ∀ x, (a.replacePlacesAndWeights a.y wt weightOffset).integratedStepPenalty x = a.integratedStepPenalty x) : (a.replacePlacesAndWeights a.y wt weightOffset).ex F G = a.ex F G :=
  exp_channel_eq_of_mutual_reduction F G
    (.of_coordinate_pullback id (fun _ ↦ rfl) (fun _ _ ↦ 1) (fun _ x ↦ x) (fun _ ↦ by simp [replacePlacesAndWeights])
      fun x _ ↦ (h x).le)
    (.of_coordinate_pullback id (fun _ ↦ rfl) (fun _ _ ↦ 1) (fun _ x ↦ x) (fun _ ↦ by simp [replacePlacesAndWeights])
      fun x _ ↦ (h x).ge)

theorem WeightedTensor.exp_channel_shift (G : ℝ) (a : WeightedTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [channel_representative_shift F a h]

theorem WeightedTensor.exp_channel_of_mirror_flat {F F' : Flat} (h : AreMirrorFlatValuations F F') (G : ℝ) (a : WeightedTensor) :
    a.ex F' G = a.transpose_of_mirror.ex F G := by
  simp only [ex, channelRepresentative, transpose_of_mirror, replacePlacesAndWeights, FixedIndexTensorValuation.weightedTensorValue, fixedIndexValuation, h _]
  rfl

theorem WeightedTensor.exp_channel_eq_zero_of_zero_tensor (G : ℝ) {a : WeightedTensor} (h : a.T = 0) : a.ex F G = 0 :=
  exp_channel_zero_of_tensor_zero F G h

def HeckeAnalyticTransfer.shift (e : HeckeAnalyticTransfer A) (p : EuclideanPlane) : HeckeAnalyticTransfer A := { e with d := fun l ↦ e.d l + p }

theorem total_weight_contract_transfers (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) (z) :
    (contractTransfers s t u k).integratedStepPenalty z = t.integratedStepPenalty (fun l ↦ z (.inl l)) + u.integratedStepPenalty fun l ↦ z (.inr l) :=
  HeckeAnalyticTransfer.total_weight_mul t u z

theorem contract_of_local_reductions {s : ℝ} {t t' : HeckeAnalyticTransfer B} {u u' : HeckeAnalyticTransfer A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (contractTransfers s t u k).IsGridStep (contractTransfers s t' u' k) := by
  let e (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) :=
    ((t.shift !₂[0, s]).mul u).windowLogLinearForm fun _ : Unit ↦ Function.uncurry k
  have hE (t u) (x) : (contractTransfers s t u k).T x = (e t u).T () x := by
    simp only [e, contractTransfers, HeckeAnalyticTransfer.windowLogLinearForm, HeckeAnalyticTransfer.mul,
      HeckeAnalyticTransfer.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair, mul_assoc]
  obtain ⟨K, hK, hT, hw⟩ := h
  have h : (t.shift !₂[0, s]).Loc (t'.shift !₂[0, s]) :=
    ⟨K, local_kernel_mem_of_place_pullback hK (· + !₂[0, s]) id id (fun v _ _ h ↦ h v rfl) (fun v _ _ h ↦ h v rfl), hT, hw⟩
  obtain ⟨K, hK, hT, hw⟩ : (e t u).Loc (e t' u') := (h.mul h').windowLogLinearForm _
  exact WeightedTensor.reduces_of_local_kernel hK (fun x ↦ by simp only [hE]; exact hT () x)
    fun x x' h0 ↦ hw () x x' (by simpa only [hE] using h0)

theorem contract_reduction_chain {s : ℝ} {t t' : HeckeAnalyticTransfer B} {u u' : HeckeAnalyticTransfer A} (h : t.IsTensorReducible t') (h' : u.IsTensorReducible u')
    (k : B → A → ℚ) : (contractTransfers s t u k).IsTensorReducible (contractTransfers s t' u' k) :=
  (Relation.ReflTransGen.lift (contractTransfers s · u k)
    (fun _ _ hs ↦ contract_of_local_reductions (HeckeAnalyticTransfer.mem_step_iff_projections_below_zero.1 hs).2 (.reductionChain_refl u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (contractTransfers s t' · k)
    (fun _ _ hs ↦ contract_of_local_reductions (.reductionChain_refl t') (HeckeAnalyticTransfer.mem_step_iff_projections_below_zero.1 hs).2 k) _ _ h')

/-- Reindexing both transfers leaves the contraction unchanged when the kernel sums agree on every test function. -/
theorem contract_pullback_eq_of_kernel_sum (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    contractTransfers s (t.pullbackTensorValuation φ) (u.pullbackTensorValuation ψ) k' = contractTransfers s t u k := by
  show (contractTransfers s t u k).replaceTensor _ = (contractTransfers s t u k).replaceTensor (contractTransfers s t u k).T
  congr 1; funext z
  simpa only [contractTransfers, HeckeAnalyticTransfer.pullbackTensorValuation, mul_assoc] using
    h fun β α ↦ t.T β (fun l ↦ z (.inl l)) * u.T α fun l ↦ z (.inr l)

theorem contract_eq_diagonal_of_combination (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) :
    contractTransfers s t u k = contractTransfers s t (u.windowLogLinearForm k) fun β β' ↦ fiberField (β = β') := by
  show (contractTransfers s t u k).replaceTensor (contractTransfers s t u k).T = (contractTransfers s t u k).replaceTensor _
  congr 1; funext z
  simp only [contractTransfers, HeckeAnalyticTransfer.windowLogLinearForm, mul_assoc, sum_indicator_eq_right_mul_of_fintype_arg]
  simp only [mul_sum, mul_left_comm]

theorem contract_reduces_of_target_combination {s : ℝ} (t : HeckeAnalyticTransfer B) {u : HeckeAnalyticTransfer A} {u' : HeckeAnalyticTransfer A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.windowLogLinearForm k).Loc (u'.windowLogLinearForm k')) : (contractTransfers s t u k).IsGridStep (contractTransfers s t u' k') := by
  rw [contract_eq_diagonal_of_combination s t u k, contract_eq_diagonal_of_combination s t u' k']; exact contract_of_local_reductions (.reductionChain_refl t) h _

theorem contract_up_up (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) (c c' : ℝ) :
    contractTransfers s (t.up c) (u.up c') k = (contractTransfers s t u k).up (c + c') := by
  simp only [contractTransfers, HeckeAnalyticTransfer.up, WeightedTensor.up]; congr 1; ring

theorem contract_smul_kernel_reduces (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (c : ℚ) (k : B → A → ℚ) :
    (contractTransfers s t u fun β α ↦ c * k β α).IsTensorReducible (contractTransfers s t u k) :=
  WeightedTensor.IsGridStep.integerMatrixSubspaceImage <| contract_reduces_of_target_combination t <| HeckeAnalyticTransfer.Loc.of_local_weighted_pullback id (fun l _ _ hx ↦ hx l rfl) (fun _ ↦ c)
    (constant_mem_local_kernels c) (fun _ _ ↦ by simp only [HeckeAnalyticTransfer.windowLogLinearForm, mul_sum, mul_assoc, id])
    fun _ _ _ ↦ le_rfl

private theorem shifted_contract_reduces_to_swap (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((contractTransfers s t u k).shift p).IsTensorReducible ((contractTransfers (-s) u t fun α β ↦ k β α).shift q) := by
  refine WeightedTensor.IsTensorReducible.of_coordinate_pullback Sum.swap (fun v ↦ ?_) (fun _ _ ↦ 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z ↦ ?_) fun z _ ↦ ?_
  · rcases v with l | l
    · simp [WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights, contractTransfers, h', add_assoc]
    · simp [WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights, contractTransfers, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights, contractTransfers, Sum.swap_inl, Sum.swap_inr]
    rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  · refine le_of_eq (Eq.trans ?_ (total_weight_contract_transfers (-s) u t (fun α β ↦ k β α) _).symm)
    exact (total_weight_contract_transfers s t u k z).trans (add_comm _ _)

open WeightedTensor in
theorem exp_contract_swap_neg (G s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) :
    (contractTransfers s t u k).ex F G = (contractTransfers (-s) u t fun α β ↦ k β α).ex F G := by
  have h₁ := shifted_contract_reduces_to_swap s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := shifted_contract_reduces_to_swap (-s) u t (fun α β ↦ k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← exp_channel_shift F G _ 0,
    ← exp_channel_shift F G (contractTransfers (-s) u t fun α β ↦ k β α) !₂[0, s]]
  exact exp_channel_eq_of_mutual_reduction F G h₁ h₂

theorem reflect_contract_eq_neg (s : ℝ) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) :
    (contractTransfers s t u k).transpose_of_mirror = contractTransfers (-s) t.transpose_of_mirror u.transpose_of_mirror k := by
  simp only [WeightedTensor.transpose_of_mirror, WeightedTensor.replacePlacesAndWeights, contractTransfers, HeckeAnalyticTransfer.transpose_of_mirror]; congr 1; funext v
  rcases v with l | l <;> simp [reflectVertical]
  ext i; fin_cases i <;> simp [add_comm]

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

/-- A uniform distance bound on copied places gives an exponential upper bound on label-copy cost. -/
theorem WeightedTensor.exp_label_copy_le_of_dist (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.copyLabelWithEquality v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · rw [exp_channel_zero_of_tensor_zero F G (a := a.copyLabelWithEquality v₀ c q) (funext fun z ↦ (hM.false (c (z (.inl v₀)))).elim)]
    exact mul_nonneg (a.exp_channel_nonneg F G) (by positivity)
  classical
  have h := a.exp_label_copy_le_mul F {v₀} (Function.update (fun _ _ ↦ m) v₀ c)
    (fun _ _ u hu v hv ↦ by rw [mem_singleton.1 hu, mem_singleton.1 hv])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.exp_channel_nonneg F G))
  have h1 := family_perimeter_le_of_pointwise_dist (Sum.elim (fun v : ({v₀} : Finset a.V) ↦ a.y v) q) (fun _ ↦ a.y v₀)
    hR (by
      rintro (⟨v, statusFlagWeight⟩ | p)
      · simp [mem_singleton.1 statusFlagWeight, hR]
      · simpa [dist_comm] using hq p)
  rw [family_perimeter_const] at h1
  have := family_perimeter_nonneg fun v : ({v₀} : Finset a.V) ↦ a.y v
  gcongr
  linarith

def HeckeAnalyticTransfer.indexedStep (e : HeckeAnalyticTransfer A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) : HeckeAnalyticTransfer C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ ↦ M
  fiberFintype := Sum.rec e.fiberFintype fun _ ↦ inferInstance
  T γ z := fiberField (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l ↦ z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ ↦ 0
  weightOffset := e.weightOffset

omit [Fintype A] [Fintype C] in
theorem HeckeAnalyticTransfer.total_weight_indexed_tag (e : HeckeAnalyticTransfer A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) (z) :
    (e.indexedStep π c q).integratedStepPenalty z = e.integratedStepPenalty fun l ↦ z (.inl l) := by
  simp only [integratedStepPenalty]
  erw [Fintype.sum_sum_type]
  simp [indexedStep]

theorem WeightedTensor.total_weight_copy_label (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.copyLabelWithEquality v₀ c q).integratedStepPenalty z = a.integratedStepPenalty fun v ↦ z (.inl v) :=
  WeightedTensorReduction.total_weight_copy_label a v₀ c q z

omit [Fintype A] in
/-- Keeping an origin tag gives an upper bound for tagging a contraction at finitely many places of bounded norm. -/
theorem exp_tagged_contract_le_origin_tag (s : ℝ) (t : HeckeAnalyticTransfer B) (e : HeckeAnalyticTransfer A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (contractTransfers s t (e.indexedStep π c q) k).ex F G ≤
      (contractTransfers s t (e.indexedStep π c fun _ : Unit ↦ 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  (WeightedTensor.IsTensorReducible.exp_valuation_le F (b := (contractTransfers s t (e.indexedStep π c fun _ : Unit ↦ 0) k).copyLabelWithEquality (.inr (.inr ())) (fun x : M ↦ x) q) (by
    classical
    refine .of_coordinate_pullback (Sum.elim (Sum.elim Sum.inl
        (Sum.elim (Sum.inr ∘ Sum.inl) fun _ ↦ .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
      ?_ (fun _ _ ↦ 1) ?_ (fun z ↦ ?_) (fun z _ ↦ ?_)
    · rintro ((l | l | ⟨⟩) | p) <;> simp [contractTransfers, HeckeAnalyticTransfer.indexedStep, WeightedTensor.copyLabelWithEquality, h₀]
    · rintro ((l | l | ⟨⟩) | p) x <;> exact x
    ·
      rw [prod_const_one, one_mul]
      refine Eq.trans ?_ (ite_eq_fiber_field_mul (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
      simp only [contractTransfers, HeckeAnalyticTransfer.indexedStep, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
      exact sum_congr rfl fun β _ ↦ sum_congr rfl fun α _ ↦ by have : Nonempty Q := ⟨q₀⟩; simp only [fiberField]; split_ifs <;> simp_all
    · erw [WeightedTensor.total_weight_copy_label, total_weight_contract_transfers, total_weight_contract_transfers, HeckeAnalyticTransfer.total_weight_indexed_tag, HeckeAnalyticTransfer.total_weight_indexed_tag]
      exact le_rfl) hG).trans
    (WeightedTensor.exp_label_copy_le_of_dist F _ _ _ q hR (fun p ↦ by simpa [contractTransfers, HeckeAnalyticTransfer.indexedStep] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem HeckeAnalyticTransfer.reindexed_padding_reduces_to_tagged (a : ι → HeckeAnalyticTransfer A) (f : P → ι) :
    (unitPaddedProduct fun p ↦ a (f p)).Loc ((unitPaddedProduct a).indexedStep (Prod.map f id) Prod.fst (unitPaddedProduct a).d) := by
  let e := unitPaddedProduct a
  let φ (x' : ∀ l, (e.indexedStep (Prod.map f id) Prod.fst e.d).X l) :
      ∀ o, (unitPaddedProduct fun p ↦ a (f p)).X o
    | none => x' (.inr none)
    | some ⟨p, l⟩ => if x' (.inr (some ⟨f p, l⟩)) = p then x' (.inl (some ⟨f p, l⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (pairCopyEmbed a (f p) y) fun _ ↦ p) = pairCopyEmbed _ p y :=
    (eq_pair_copy_embed_iff (a := fun p ↦ a (f p)) (i := p) y).2 ⟨rfl, fun _ _ hj ↦ ite_eq_right hj.symm,
      fun l ↦ (ite_eq_left rfl).trans (pair_copy_embed_same_branch y l)⟩
  refine Loc.of_finite_target_expansion (P := fun ω : P × A ↦ ∀ l, (a (f ω.1)).X l)
    (fun ω y ↦ Sum.rec (pairCopyEmbed a (f ω.1) y) fun _ ↦ ω.1) (fun ω y ↦ (a (f ω.1)).T ω.2 y)
    (fun ω x' ↦ ?_) (K := fun x x' ↦ fiberField (x = φ x')) ?_ (fun ω x ↦ ?_) fun ω x y _ hK ↦ ?_
  · change fiberField _ * (unitPaddedProduct a).T (f ω.1, ω.2) _ = _
    erw [padded_tensor_eq_sum_embeddings, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, ← fiber_field_and]
    congr 2
    exact propext ⟨fun h ↦ funext (Sum.rec (congrFun h.2) h.1),
      by rintro rfl; exact ⟨fun _ ↦ rfl, rfl⟩⟩
  · refine forall_indicator_mem_local_kernels (unitPaddedProduct fun p ↦ a (f p)).d (fun j x x' ↦ x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' ↦ ?_) fun _ _ ↦ funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [padded_tensor_eq_sum_embeddings]
    exact sum_congr rfl fun y _ ↦ by rw [hφ]
  · rw [fiber_field_ne_zero_iff, hφ] at hK
    subst hK
    erw [total_weight_pair_copy_embed, total_weight_indexed_tag]
    exact (total_weight_pair_copy_embed (a := a) y).ge

omit [Fintype B] in
theorem HeckeAnalyticTransfer.indexed_tag_combination_local (a : ι → HeckeAnalyticTransfer A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((unitPaddedProduct a).indexedStep (Prod.map f id) Prod.fst fun _ : Unit ↦ 0).windowLogLinearForm
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((unitPaddedProduct a).windowLogLinearForm k) := by
  classical
  refine Loc.of_local_weighted_pullback (fun x l ↦ x (.inl l)) (fun l x₁ x₂ h ↦ h (.inl l) rfl)
    (fun x ↦ c (x (.inr ())) * fiberField (x (.inl none) = f (x (.inr ()))))
    (IsLocalAtSite.stepBoxUnion_mem_sublattice (z := 0) fun x₁ x₂ _ _ h _ ↦ by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x ↦ ?_) fun β x _ ↦ (total_weight_indexed_tag (unitPaddedProduct a) (Prod.map f id) Prod.fst (fun _ : Unit ↦ 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (fiberField (∀ u : Unit, x (.inr u) = α.1) *
      (unitPaddedProduct a).T (Prod.map f id α) fun l ↦ x (.inl l)) =
    c (x (.inr ())) * fiberField (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (unitPaddedProduct a).T ω fun l ↦ x (.inl l)
  erw [sum_padded_tensor_eq_sum_at_tag, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp ↦ sum_eq_zero fun α _ ↦ by rw [fiber_field_eq_zero_of_false fun h ↦ hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ())) <;> simp [h, fiberField, mul_sum, mul_assoc, Prod.map]
  · exact fun h' ↦ absurd rfl h'
  · exact sum_eq_zero fun α _ ↦ by rw [padded_tensor_zero_of_tag_ne (ω := (f (x (.inr ())), α)) (z := fun l ↦ x (.inl l)) h]; ring

/-- Mixing padded branches under the stated reductions increases the exponential contraction by at most the radius and cardinality factor. -/
theorem exp_contract_le_of_branch_mixing (s : ℝ) (t : HeckeAnalyticTransfer B) (a : ι → HeckeAnalyticTransfer A) (a' : ι' → HeckeAnalyticTransfer A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').IsTensorReducible (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (contractTransfers s t (HeckeAnalyticTransfer.unitPaddedProduct a') fun β α ↦ ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (contractTransfers s t (HeckeAnalyticTransfer.unitPaddedProduct a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have hc := contract_pullback_eq_of_kernel_sum s t (HeckeAnalyticTransfer.unitPaddedProduct a') id (Prod.map (fun p : P ↦ p.1.2) id)
    (k' := fun β α ↦ q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P ↦ p.1.1) id α))
    (k := fun β α ↦ ∑ i, k β (i, α.2) * q i α.1) fun g ↦ sum_congr rfl fun β _ ↦ by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine ((sum_subtype (univ.filter fun x : ι × ι' ↦ q x.1 x.2 ≠ 0) (by simp) fun x ↦ ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a)).symm.trans
        (sum_filter_of_ne fun x _ hx h0 ↦ hx (by simp [h0]))).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ ↦ ?_
      rw [sum_comm]
      simp only [mul_assoc, mul_comm]
  have log_node_abs_le_sq : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · gcongr; exact Fintype.card_subtype_le _
  rw [← hc]
  calc _ ≤ _ := (contract_reduces_of_target_combination _ ((HeckeAnalyticTransfer.padded_pullback_reduces_to_reindex a' fun p : P ↦ p.1.2).windowLogLinearForm _)).integerMatrixSubspaceImage.exp_valuation_le F hG
    _ ≤ _ := (contract_reduction_chain .refl (HeckeAnalyticTransfer.padded_product_reduction_chain fun p : P ↦ h _ _ p.2) _).exp_valuation_le F hG
    _ ≤ _ := by
      refine ((contract_reduces_of_target_combination t ((HeckeAnalyticTransfer.reindexed_padding_reduces_to_tagged a fun p : P ↦ p.1.1).windowLogLinearForm _)).integerMatrixSubspaceImage.exp_valuation_le F hG).trans ?_
      refine (exp_tagged_contract_le_origin_tag F s t _ _ _ _ (q₀ := none) rfl _ hR (by rintro (_ | ⟨i, l⟩); simpa [HeckeAnalyticTransfer.unitPaddedProduct] using hR; exact ha i l) hG).trans ?_
      gcongr
      exacts [WeightedTensor.exp_channel_nonneg F G _, (contract_reduces_of_target_combination t (HeckeAnalyticTransfer.indexed_tag_combination_local a (fun p : P ↦ p.1.1) (fun p ↦ q p.1.1 p.1.2) k)).integerMatrixSubspaceImage.exp_valuation_le F hG]

end Shukta.TensorValuations
end
end
end
end
