module

public import Shukta.ShuktaDegree.MatrixDefectPresentations
public import Shukta.TensorValuation.GraphIntegralRestrictions
public import Shukta.TensorRestriction.BinaryTensorSpectra
public import Shukta.TensorValuation.ConstrainedSpectralPoints

/-! Constructs logarithmic spectral valuations, characterizes asymptotic approximate restriction by realizing valuations, and derives dyadic four-cycle and permutation bounds from four-point inequalities and translation expansion. -/

section
section
@[expose] public section

open Finset Filter Topology

namespace Shukta.PlaneLineIndex

open Real

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : TensorRestrictionTheory.FiniteAlphabetTensor ℚ P → ℝ}

/-- Evaluates a spectral functional on the tensor pushed forward along its vertex placement. -/
def placedSpectrumValue (φ : TensorRestrictionTheory.FiniteAlphabetTensor ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (TensorRestrictionTheory.ofFiniteTensor (push y T))

variable (h : TensorRestrictionTheory.CoordinateSubspace φ) (y : V → P)
include h

theorem placed_pos {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 0 < placedSpectrumValue φ y T :=
  (Function.ne_iff.1 hT).elim fun t ht ↦ one_pos.trans_le (h.one_le_of_nonzero_evaluation _ (fun _ ↦ t) ht)

theorem placed_spectrum_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : SpectralResolution S T) :
    placedSpectrumValue φ y S ≤ placedSpectrumValue φ y T :=
  h.transportData (H.push y)

theorem placed_spectrum_tensor_mul (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    placedSpectrumValue φ y (tensorProductLocalFactorization S T) = placedSpectrumValue φ y S * placedSpectrumValue φ y T := by
  unfold placedSpectrumValue
  rw [← h.mul']
  exact le_antisymm (h.subtractProfiles (fun _ z ↦ (fun v ↦ (z v).1, fun v ↦ (z v).2)) fun _ ↦ rfl)
    (h.subtractProfiles (fun _ w v ↦ (w.1 v, w.2 v)) fun _ ↦ rfl)

theorem placed_spectrum_tensor_pow (T : (∀ v, X v) → ℚ) (n : ℕ) : placedSpectrumValue φ y (approx_tensor_pow n T) = placedSpectrumValue φ y T ^ n := by
  unfold placedSpectrumValue
  rw [← h.pow]
  exact le_antisymm (h.subtractProfiles (fun _ z i v ↦ z v i) fun _ ↦ rfl)
    (h.subtractProfiles (fun _ w v i ↦ w i v) fun _ ↦ rfl)

theorem placed_spectrum_sum_le {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    placedSpectrumValue φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, placedSpectrumValue φ y (W i) := by
  rw [placedSpectrumValue, show push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) from funext fun z ↦ by simp [push]]
  exact h.joinVal s _

/-- The spectral value of a sum is bounded by the larger summand value times the Boolean equality tensor value. -/
theorem placed_spectrum_add_le_max_mul [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    placedSpectrumValue φ y (S + T) ≤
      max (placedSpectrumValue φ y S) (placedSpectrumValue φ y T) *
        placedSpectrumValue φ y (equalityTensor (A := Bool) (univ : Finset V)) := by
  set m := max (placedSpectrumValue φ y S) (placedSpectrumValue φ y T)
  set u := placedSpectrumValue φ y (equalityTensor (A := Bool) (univ : Finset V))
  have := placed_pos h y hS
  have : 0 < u := placed_pos h y (equality_tensor_ne_zero _)
  have : 0 ≤ placedSpectrumValue φ y T := h.entropyProfile_nonneg _
  refine TensorRestrictionTheory.le_of_pow_le_polynomial_mul_pow (C := 1) 1 (by positivity) fun n ↦ ?_
  obtain ⟨W, hW, hres⟩ := exists_tensor_binomial_decomposition S T n
  rw [← placed_spectrum_tensor_pow h y, hW]
  refine (placed_spectrum_sum_le h y _ _).trans $ (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk ↦ (placed_spectrum_mono h y (hres k)).trans ?_).trans (by simp)
  simp [placed_spectrum_tensor_mul h, placed_spectrum_tensor_pow h, mul_pow]
  rw [mul_comm (m ^ n), ← pow_mul_pow_sub m (mem_range_succ_iff.1 hk)]
  gcongr
  exacts [(placed_spectrum_mono h y (equality_restriction_of_card_le univ
      (by simp [Nat.choose_le_two_pow])).transportData).trans
      ((placed_spectrum_mono h y (equality_tensor_pow_equiv univ n).2.transportData).trans (placed_spectrum_tensor_pow h y _ n).le),
    le_max_left .., le_max_right ..]

theorem log_spectrum_eq_zero_of_const_placement (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    log (placedSpectrumValue φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim (fun hV ↦ ⟨default, hV.elim⟩) fun ⟨v⟩ ↦ ⟨y v, (hy · v)⟩
  rcases eq_or_ne T 0 with rfl | hT
  exact (congrArg log (h.zero _)).trans log_zero
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  have : push y T = fun z ↦ T (z p) := funext fun z ↦ by simp_all [push]
  rw [placedSpectrumValue, this, le_antisymm (h.single_site_tensor_valuation_le_one p T)
    (h.one_le_of_nonzero_evaluation _ (fun _ ↦ t) ht), log_one]

/-- Constructs a tensor valuation by taking the logarithm of a spectral point evaluated on placed tensors. -/
noncomputable def valuationOfSpectrum : TensorValuation P where
  val x := log (placedSpectrumValue φ x.y x.T)
  zero y := (congrArg log (h.zero _)).trans log_zero
  mono S T y H hS := log_le_log (placed_pos h y hS) (placed_spectrum_mono h y H)
  mul S T y hS hT := by rw [placed_spectrum_tensor_mul h, log_mul (placed_pos h y hS).ne' (placed_pos h y hT).ne']
  push f T y _ := congrArg log (le_antisymm (h.subtractProfiles (fun _ z v ↦ z (f v) v) fun _ ↦ rfl)
    (h.subtractProfiles (fun _ w _ ↦ w) fun _ ↦ rfl))
  add {V X} _ _ _ S T y hS hT hST := by
    cases isEmpty_or_nonempty V
    · simp [log_spectrum_eq_zero_of_const_placement h y _ isEmptyElim]
    rw [← strictMonoOn_log.monotoneOn.map_max (placed_pos h y hS) (placed_pos h y hT),
      ← log_mul (lt_max_of_lt_left (placed_pos h y hS)).ne' (placed_pos h y (equality_tensor_ne_zero _)).ne']
    exact log_le_log (placed_pos h y hST) (placed_spectrum_add_le_max_mul h y hS)
  val_eq_zero_of_constant_placement T y hy := log_spectrum_eq_zero_of_const_placement h y T hy

end Shukta.PlaneLineIndex

namespace Shukta

namespace TensorValuation
variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]
variable {P Q : Type} (F : TensorValuation P)

@[ext] theorem ext {F G : TensorValuation P} (h : F.val = G.val) : F = G := by
  cases F
  simp_all

private theorem binary_complement_index_sum (y : V → P) : F.val (placeTensor (PlaneLineIndex.trivialObject V) y) = 0 := by
  let t := PlaneLineIndex.trivialObject V
  have e := @PlaneLineIndex.one_ne_zero' V
  linarith! [mul F _ _ y e e,
    mono F _ t y (.sub' default fun _ ↦ mul_one 1) (tensor_mul_ne_zero e e),
    mono F _ (tensorProductLocalFactorization t t) y (.sub' default fun _ ↦ (mul_one 1).symm) e]

private theorem val_eq_zero_of_empty_vertices [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (placeTensor T y) = 0 := val_eq_zero_of_constant_placement F T y isEmptyElim

theorem entropyProfile_nonneg (x : HasInjectiveSlotPlacement P) : 0 ≤ F.val x := by
  obtain ⟨V, X, T, y⟩ := x
  rcases eq_or_ne T 0 with rfl | h
  rw [zero F]
  cases isEmpty_or_nonempty V
  rw [val_eq_zero_of_empty_vertices]
  exact binary_complement_index_sum F y ▸ mono F _ _ y (by simpa using! SpectralResolution.pure_tensor_of_ne_zero (X := fun _ ↦ Unit) 1 h)
    PlaneLineIndex.one_ne_zero'

theorem triple_valuation_exponent_nonneg (y : V → P) : 0 ≤ F.g y := div_nonneg (entropyProfile_nonneg F _) (by positivity)

theorem transportData {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : SpectralResolution S T) (y : V → P) :
    F.val (placeTensor S y) ≤ F.val (placeTensor T y) := by grind [mono, zero, entropyProfile_nonneg]

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IntegrallyEquivalent S T) (y : V → P) :
    F.val (placeTensor S y) = F.val (placeTensor T y) := le_antisymm (transportData F h.1.transportData y) (transportData F h.2.transportData y)

protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (placeTensor (c • T) y) = F.val (placeTensor T y) := by
  cases isEmpty_or_nonempty V
  simp [val_eq_zero_of_empty_vertices]
  exact le_antisymm (transportData F (.smul c T) y)
    (by simpa [hc] using transportData F (.smul c⁻¹ (c • T)) y)

theorem val_tensor_mul_le_add (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (placeTensor (tensorProductLocalFactorization S T) y) ≤ F.val (placeTensor S y) + F.val (placeTensor T y) := by
  by_cases h : S = 0 ∨ T = 0
  suffices tensorProductLocalFactorization S T = 0 by grind [zero, entropyProfile_nonneg]
  ext
  cases h <;> simp_all [tensorProductLocalFactorization]
  grind [mul]

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X
    i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (placeTensor (tensorFamilyProd T) y) = ∑ i, F.val (placeTensor (T i) y) := by
  unfold Shukta.tensorFamilyProd
  induction' (univ : Finset ι) using Finset.induction_on with j s hj ih
  exact le_antisymm ((transportData F (.sub' (fun _ _ ↦ ()) fun _ ↦ by rfl) y).trans (binary_complement_index_sum F y).le)
    (entropyProfile_nonneg F _)
  · rw [sum_insert hj, ← ih, ← mul F _ _ y (h j)]
    swap
    choose w hw using fun i ↦ Function.ne_iff.1 (h i)
    exact Function.ne_iff.2 ⟨fun v i ↦ w i v, prod_ne_zero_iff.2 fun i _ ↦ hw i⟩
    refine F.congr ⟨.sub' (fun _ x ↦ (x j, x)) fun x ↦ ?_, .sub' (fun _ x ↦ Function.update x.2 j x.1) fun x ↦ ?_⟩ y
      <;> simp [tensorProductLocalFactorization, hj]
    exact .inl (prod_congr rfl fun i hi ↦ by grind)

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (placeTensor (approx_tensor_pow n T) y) = n * F.val
    (placeTensor T y) := by
  by_cases h : ∀ i : Fin n, T ≠ 0
  simp [tensor_pow_eq_family_prod, F.tensorFamilyProd _ h]
  push Not at h
  obtain ⟨i, rfl⟩ := h
  unfold approx_tensor_pow
  simp [prod_eq_zero (mem_univ i), F.zero, ← Pi.zero_def]

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (placeTensor (Shukta.push h T) y) = F.val (placeTensor T (y ∘ h)) := by
  rcases eq_or_ne T 0 with rfl | e
  exact (zero F y).trans (zero F _).symm
  exact push F h T y e

/-- A coordinate substitution with local scalar weights cannot increase the valuation after the corresponding placement change. -/
theorem val_le_of_weighted_reindex [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V →
    V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (placeTensor S y) ≤ F.val (placeTensor T (y ∘ h)) := by
  by_cases e : S = 0
  simp [e, zero, entropyProfile_nonneg]
  obtain ⟨t, -⟩ := Function.ne_iff.1 e
  rw [← push' F]
  exact transportData F (.subtractProfiles a
    (fun w x v ↦ r v (if e : h v = w then e ▸ x else t _)) fun z ↦ by simp [hS, Shukta.push]) y

/-- The valuation of a product of nonzero tensors on disjoint vertex sets is the sum of their valuations. -/
theorem val_product_disjoint_vertices [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' →
    Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (placeTensor (fun z => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v)))
        y) =
      F.val (placeTensor S (y ∘ .inl)) + F.val (placeTensor T (y ∘ .inr)) := open Function in by
  obtain ⟨s, -⟩ := ne_iff.1 hS
  obtain ⟨t, -⟩ := ne_iff.1 hT
  simp [← push' F]
  rw [← mul F _ _ _ (push_tensor_ne_zero hS _) (push_tensor_ne_zero hT _)]
  refine F.congr ⟨.sub' (Sum.rec (fun v x ↦ (update s v (l v x), t))
      (fun v x ↦ (s, update t v (r v x)))) ?_,
    .sub' (Sum.rec (fun v x ↦ (l v).symm (x.1 v)) (fun v x ↦ (r v).symm (x.2 v)))
      ?_⟩ y <;> intro z <;> simp [tensorProductLocalFactorization, Shukta.push]

protected theorem toActionUnit {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (placeTensor (equalityTensor (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := open Real Fintype in by
  cases isEmpty_or_nonempty A
  simp
  cases isEmpty_or_nonempty V
  apply val_eq_zero_of_empty_vertices
  convert zero F (X := fun _ ↦ A) y using 3
  exact Subsingleton.elim _ _
  have e B [Fintype B] [DecidableEq B] k :=
    (F.congr (equality_tensor_pow_equiv (A := B) univ k) y).symm.trans (F.pow ..)
  have m B C [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C]
      [Nonempty C] (h : card B ≤ card C) :=
    And.intro (transportData F (equality_restriction_of_card_le univ h).transportData y)
      (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.2 h)) (triple_valuation_exponent_nonneg F y))
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (PlaneLineIndex.nonpos_of_forall_nnreal_mul_le
    (c := g F y * log 2) fun n ↦ ?_))
  let N := card A ^ n
  have a := m (Fin (Nat.log 2 N) → Bool) (Fin n → A)
    (by simpa using Nat.pow_log_le_self 2 (show N ≠ 0 by positivity))
  have b := m (Fin n → A) (Fin (Nat.log 2 N + 1) → Bool)
    (by simpa using (Nat.lt_pow_succ_log_self one_lt_two N).le)
  have w : g F y * log 2 = _ := div_mul_cancel₀ _ (by positivity)
  simp [e, ← w] at a b
  rw [← Nat.abs_cast n, ← abs_mul, abs_le]
  constructor <;> linarith

theorem val_equality_tensor_finset {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (placeTensor (equalityTensor (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rw [← F.toActionUnit]
  refine le_antisymm (val_le_of_weighted_reindex F Subtype.val _ _ 1 (fun _ ↦ id)
    (by simp [equalityTensor]) y) ?_
  rcases isEmpty_or_nonempty A with h | a
  rw [F.toActionUnit, Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  exact entropyProfile_nonneg F _
  erw [← push' F Subtype.val _ y]
  exact transportData F (.sub' (fun v x ↦ if h : v ∈ S then x ⟨v, h⟩ else a.some)
    fun _ ↦ by simp +contextual [equalityTensor, Shukta.push]) y

theorem g_le_of_range_subset [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range
    y') :
    F.g y ≤ F.g y' := by
  cases isEmpty_or_nonempty V
  simpa [g, val_eq_zero_of_empty_vertices] using triple_valuation_exponent_nonneg F y'
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  unfold g
  gcongr
  simpa [push' F] using transportData F (PlaneLineIndex.push_equality_tensor_restriction f) y'

theorem g_eq_of_range_eq [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range
    y') :
    F.g y = F.g y' := le_antisymm (g_le_of_range_subset F h.le) (g_le_of_range_subset F h.ge)

theorem equality_tensor_pair {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (placeTensor (equalityTensor (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [val_equality_tensor_finset F, d, g_eq_of_range_eq F (y' := ![y u, y v])]
  aesop

protected theorem graphTensor {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (placeTensor
        (graphTensor en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  simp [PlaneLineIndex.graph_tensor_eq_prod_edge_tensors,
    F.tensorFamilyProd _ fun _ ↦ equality_tensor_ne_zero _, equality_tensor_pair F]

theorem tensor_distance_nonneg (p q : P) : 0 ≤ F.d p q := triple_valuation_exponent_nonneg F _

theorem tensor_distance_self (p : P) : F.d p p = 0 := by simp [d, g, val_eq_zero_of_constant_placement F]

theorem tensor_distance_comm (p q : P) : F.d p q = F.d q p := g_eq_of_range_eq F (by aesop)

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠
    0 → x v ∈ A) :
    F.val (placeTensor T (Function.update y v q)) ≤ F.val (placeTensor T y) + Real.log A.card * F.d (y v) q := by
  let f (w : Option V) := w.elim q y
  erw [← Function.comp_update f some v none, ← push' F]
  grw [transportData F (IsIntegralRestriction.push_update_restricts_with_edge T some v none A hA).transportData _,
    val_tensor_mul_le_add F]
  simp [push' F, equality_tensor_pair F, f, Function.comp_def, mul_comm]

/-- Moving all vertices increases the valuation by at most the sum of their distances weighted by logarithmic support sizes. -/
theorem val_le_add_sum_log_card_mul_dist (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀
    v, x v ∈ A v) :
    F.val (placeTensor T y') ≤ F.val (placeTensor T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  conv_lhs => rw [← piecewise_univ y' y]
  induction' (univ : Finset V) using Finset.induction_on with a s ha ih
  simp
  grw [piecewise_insert, move F T _ a _ _ fun x hx ↦ hA x hx a]
  simp [ha]
  linarith

theorem valuation_dist_triangle (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have e : Function.update ![p, q] 1 r = ![p, r] := by simp [funext_iff]
  exact le_of_mul_le_mul_right (by
    simpa [e, F.toActionUnit, d, mul_add, mul_comm] using
      move F (equalityTensor (A := Bool) univ) ![p, q] 1 r univ fun _ _ ↦ mem_univ _) (Real.log_pos one_lt_two)

theorem pair_dist_le_g (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y := g_le_of_range_subset F (by simp [Set.insert_subset_iff])

theorem g_le_sum_dist (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  rw [mul_comm, mul_sum]
  simpa [val_eq_zero_of_constant_placement] using
    val_le_add_sum_log_card_mul_dist F (equalityTensor (A := Bool) univ) (fun _ ↦ p) y
      (fun _ ↦ univ) fun _ _ _ ↦ mem_univ _

/-- A sum of at most exponentially many uniformly bounded tensors has valuation bounded by the common bound plus a linear correction. -/
private theorem val_sum_le_of_card_le_two_pow {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (placeTensor (T i) y) ≤ b) :
    F.val (placeTensor (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  have h0 := mul_nonneg (triple_valuation_exponent_nonneg F y) (Real.log_nonneg one_le_two)
  induction' m with m ih generalizing s
  rcases s.eq_empty_or_nonempty with rfl | e
  simpa [zero F] using hb
  obtain ⟨i, rfl⟩ := card_eq_one.1 (hs.antisymm e.card_pos)
  simpa using h i (by simp)
  obtain ⟨t, ht, e⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
  rw [← sum_sdiff ht]
  have l := add F (X := X)
  simp [F.toActionUnit] at l
  grind [zero, entropyProfile_nonneg, add_mul]

/-- The exponential of a suitably normalized valuation satisfies the triangle inequality for nonzero tensor summands. -/
theorem exp_val_add_le_add_exp_val (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS :
    S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (placeTensor (S + T) y) / G) ≤
      Real.exp (F.val (placeTensor S y) / G) + Real.exp (F.val (placeTensor T y) / G) := open Real in by
  cases isEmpty_or_nonempty V
  norm_num [val_eq_zero_of_empty_vertices]
  generalize ha : val F (placeTensor S y) / G = a, hb : val F (placeTensor T y) / G = b
  rw [div_eq_iff h0.ne'] at ha hb
  refine TensorRestrictionTheory.le_of_pow_le_polynomial_mul_pow (C := 2) 1 (by positivity) fun n ↦ ?_
  obtain ⟨W, hW, h⟩ := PlaneLineIndex.exists_tensor_binomial_decomposition S T n
  have key (k) (hk : k ∈ range (n + 1)) :
      val F (placeTensor (W k) y) ≤ G * (n * log (exp a + exp b)) := by
    grw [transportData F (h k) y, val_tensor_mul_le_add F, val_tensor_mul_le_add F]
    simp [F.toActionUnit, F.pow, ha, hb]
    have := Nat.choose_pos (mem_range_succ_iff.1 hk)
    have l := log_le_log (by positivity) (single_le_sum
      (f := fun k ↦ exp a ^ k * exp b ^ (n - k) * n.choose k) (fun _ _ ↦ by positivity) hk)
    simp (disch := positivity) [← add_pow, log_mul, log_pow] at l
    linarith [mul_le_mul_of_nonneg_left l h0.le,
      mul_le_mul_of_nonneg_right hG (log_natCast_nonneg (n.choose k))]
  let m := (Nat.log 2 n.succ).succ
  have s := val_sum_le_of_card_le_two_pow F W y
    ((entropyProfile_nonneg F _).trans (key 0 (by simp))) m (range (n + 1))
    (by simpa using (Nat.lt_pow_succ_log_self one_lt_two n.succ).le) key
  rw [← hW, F.pow] at s
  have hm : (2 : ℝ) ^ m ≤ 2 * (n + 1) := by
    rw [pow_succ']
    gcongr
    exact_mod_cast Nat.pow_log_le_self 2 n.succ_ne_zero
  have d := log_le_log (by positivity) hm
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) [log_pow, log_mul, ← mul_div_assoc, div_le_iff₀ h0] at d ⊢
  linarith [mul_le_mul hG d (by positivity) h0.le]

/-- The exponential of a normalized valuation is subadditive over nonempty finite tensor sums. -/
theorem exp_val_sum_le_sum_exp_val {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V →
    P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (placeTensor (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (placeTensor (T i) y) / G) := by
  induction hs using Nonempty.cons_induction
  simp
  grind only [= sum_cons, Real.exp_pos, exp_val_add_le_add_exp_val]

theorem comparison_bound_of_compatibility {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (placeTensor (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (placeTensor (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := open Real in by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h0
  have := Nonempty.intro i
  have hs := (entropyProfile_nonneg F _).trans (h i hi)
  have t (j) : val F (placeTensor (T j) y) ≤ s := by grind [zero]
  rcases (triple_valuation_exponent_nonneg F y).eq_or_lt with e | e
  simpa [← e] using val_sum_le_of_card_le_two_pow F T y hs _ univ
    Nat.lt_two_pow_self.le (by grind)
  rw [← div_le_div_iff_of_pos_right e, add_div, mul_div_cancel_left₀ _ e.ne',
    ← exp_le_exp, exp_add, exp_log (by positivity), mul_comm, ← nsmul_eq_mul, ← card_univ]
  exact (exp_val_sum_le_sum_exp_val F univ univ_nonempty T y le_rfl e).trans
    (sum_le_card_nsmul univ _ _ fun j _ ↦ by bound)

theorem elim_defect_add_score_le_entropy {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (placeTensor (T i) y) ≤
        s) :
    F.val (placeTensor (coordinateProduct T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hR⟩ := exists_direct_sum_decomposition T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  rw [h0, zero F]
  have := triple_valuation_exponent_nonneg F y
  positivity
  exact comparison_bound_of_compatibility F S y (fun i _ ↦ (transportData F (hR i).transportData y).trans (h i)) h0

theorem val_le_val_direct_sum {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (placeTensor (T i) y) ≤ F.val (placeTensor (coordinateProduct T)
        y) := by
  cases isEmpty_or_nonempty V
  simp [val_eq_zero_of_empty_vertices]
  exact transportData F (IsIntegralRestriction.component_restricts_direct_sum T i).transportData y

/-- A uniform displacement bound controls the valuation increase by its product with the logarithmic support bound. -/
theorem val_le_of_placement_dist_le {x : HasInjectiveSlotPlacement P} {N r : ℝ} (hN : x.HasLogSupportBound N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  grw [val_le_add_sum_log_card_mul_dist F x.T x.y y' A hA]
  rw [mul_comm r]
  grw [← hN, sum_mul]
  gcongr
  simp_all

/-- A tensor placed within a ball has valuation at most the radius times its logarithmic support bound. -/
theorem val_le_radius_mul_log_support {x : HasInjectiveSlotPlacement P} {N r : ℝ} (hN : x.HasLogSupportBound N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y
    v) ≤ r) :
    F.val x ≤ r * N := by
  simpa [val_eq_zero_of_constant_placement] using
    val_le_of_placement_dist_le F (x := { x with y := fun _ ↦ p }) hN x.y hr h

def pullbackTensorValuation (f : Q → P) : TensorValuation Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  val_eq_zero_of_constant_placement T y h := F.val_eq_zero_of_constant_placement T _ fun u v => congrArg f (h u v)

@[simp] theorem comap_val_placed (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.pullbackTensorValuation f).val (placeTensor T y) = F.val (placeTensor T (f ∘ y)) := rfl

@[simp] theorem comap_g_eq (f : Q → P) (y : V → Q) : (F.pullbackTensorValuation f).g y = F.g (f ∘ y) := rfl

@[simp] theorem comap_d_eq (f : Q → P) (p q : Q) : (F.pullbackTensorValuation f).d p q = F.d (f p) (f q) := congrArg F.g (by ext i
                                                                                                                             fin_cases i <;> rfl)

theorem dist_bound_of_difference_entropy.pullbackTensorValuation {O : ThresholdClass} {F : TensorValuation P} (h : F.dist_bound_of_difference_entropy O) (f : Q → P) : (F.pullbackTensorValuation f).dist_bound_of_difference_entropy O := fun S T y ↦ h S T (f ∘ y)

def scaleFiltration (c : ℝ) (hc : 0 ≤ c) : TensorValuation P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  val_eq_zero_of_constant_placement T y h := by rw [F.val_eq_zero_of_constant_placement T y h, mul_zero]

@[simp] theorem rescale_val_eq (c : ℝ) (hc : 0 ≤ c) (x : HasInjectiveSlotPlacement P) : (F.scaleFiltration c hc).val x = c * F.val
    x := rfl


@[simp] theorem rescale_d_eq (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.scaleFiltration c hc).d p q = c * F.d p q := mul_div_assoc ..

theorem dist_bound_of_difference_entropy.scaleFiltration {O : ThresholdClass} {F : TensorValuation P} (h : F.dist_bound_of_difference_entropy O) (c : ℝ) (hc : 0 ≤ c) : (F.scaleFiltration c hc).dist_bound_of_difference_entropy
    O :=
  fun S T y a b d e i ↦ mul_le_mul_of_nonneg_left (h S T y a b d e i) hc

/-- A pointwise limit of tensor valuations is a valuation and retains every eventually satisfied approximation monotonicity property. -/
theorem exists_valuation_of_pointwise_limit {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → TensorValuation P) (f : HasInjectiveSlotPlacement P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : TensorValuation P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).dist_bound_of_difference_entropy O) → F.dist_bound_of_difference_entropy O := by
  refine' ⟨.mk f .., rfl, fun O H ↦ by
    unfold dist_bound_of_difference_entropy
    intros
    exact le_of_tendsto_of_tendsto (h _) (h _) (H.mono fun _ hi ↦ by aesop)⟩
  all_goals
    intros
    first
    | apply tendsto_nhds_unique_of_forall (h _)
    | apply le_of_tendsto_of_tendsto' (h _)
    swap
    intro i
    let g := G i
    solve_by_elim [zero g, mono g, mul g, push g, add g, val_eq_zero_of_constant_placement g]
    solve_by_elim only [h, tendsto_const_nhds, Tendsto.add, Tendsto.max]

/-- Eventual pairwise distance bounds yield an ultralimit tensor valuation preserving eventual approximation monotonicity. -/
theorem exists_ultralimit_of_bounded_dist {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → TensorValuation P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : TensorValuation P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).dist_bound_of_difference_entropy O) → F.dist_bound_of_difference_entropy O := by
  choose b hb using h
  have lim (x : HasInjectiveSlotPlacement P) : ∃ a, Tendsto (fun i ↦ val (G i) x) 𝒰 (𝓝 a) := by
    rcases isEmpty_or_nonempty x.V with e | h
    exact ⟨0, tendsto_const_nhds.congr fun i ↦ (val_eq_zero_of_empty_vertices ..).symm⟩
    let p := x.y h.some
    obtain ⟨R, hR⟩ := (Set.finite_range (b p ∘ x.y)).bddAbove
    exact (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i ↦ val (G i) x) $
      (eventually_all.2 fun w ↦ hb p (x.y w)).mono fun i hi ↦
      ⟨entropyProfile_nonneg (G i) _, val_le_radius_mul_log_support (G i)
        x.has_log_support_bound_ambient p (le_max_left 0 R) fun w ↦
        (hi w).trans (le_max_of_le_right (hR ⟨w, rfl⟩))⟩).imp fun _ ↦ And.right
  choose f hf using lim
  obtain ⟨F, rfl, H⟩ := exists_valuation_of_pointwise_limit G f hf
  solve_by_elim

theorem tendsto_d_of_tendsto_val {ι : Type*} {l : Filter ι} {G : ι → TensorValuation P} {F : TensorValuation P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const (Real.log 2)

open Classical in
/-- Evaluates a nonzero tensor by the exponential of its normalized valuation and sends the zero tensor to zero. -/
noncomputable def expValuation (y : V → P) (G : ℝ) (T : TensorRestrictionTheory.FiniteAlphabetTensor ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (placeTensor T.f y) / G)

/-- Exponentiating the normalized valuation gives a spectral point when the positive normalization dominates the placement weight. -/
theorem is_spectral_point_exp_val [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : TensorRestrictionTheory.CoordinateSubspace (F.expValuation
    y G) := by
  unfold expValuation
  refine' ⟨.mk .., _, _⟩
  intro S T h
  split
  positivity
  next e =>
    rw [ite_eq_right (SpectralResolution.target_ne_zero h e)]
    gcongr
    exact transportData F h y
  intro X _ S T
  split_ifs <;> first
  | positivity
  | apply exp_val_add_le_add_exp_val F <;> assumption
  | simp_all
  intros
  exact ite_eq_left rfl
  erw [ite_eq_right PlaneLineIndex.one_ne_zero', binary_complement_index_sum, zero_div, Real.exp_zero]
  · intro S T
    rw [show (S * T).f = tensorProductLocalFactorization S.f T.f from rfl]
    split_ifs <;> simp_all [mul F, add_div, Real.exp_add, tensor_mul_ne_zero]
    all_goals simp_all [tensorProductLocalFactorization, funext_iff]

/-- The distance of the exponentiated valuation equals the original placement distance divided by the normalization. -/
theorem exp_val_dist_eq_div [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    TensorRestrictionTheory.d (F.expValuation y G) u v = F.d (y u) (y v) / G := open TensorRestrictionTheory in by
  have e : localParameter ℚ Bool u v v = equalityTensor (A := Bool) {u, v} := by
    funext z
    simp [PlaneLineIndex.equality_tensor_pair_apply, localParameter,
      prop_indicator_apply]
  simp [TensorRestrictionTheory.d, TensorRestrictionTheory.g, e, expValuation, equality_tensor_ne_zero, equality_tensor_pair F]
  field_simp

/-- Every spectral point on a finite inhabited vertex set induces a tensor valuation by logarithmic evaluation. -/
theorem exists_valuation_log_spectrum [Fintype P] [DecidableEq P] [Inhabited P] {φ : TensorRestrictionTheory.FiniteAlphabetTensor ℚ P → ℝ} (h :
    TensorRestrictionTheory.CoordinateSubspace φ) :
    ∃ F : TensorValuation P, ∀ x : HasInjectiveSlotPlacement P, F.val x = Real.log (φ (TensorRestrictionTheory.ofFiniteTensor (Shukta.push x.y x.T))) := ⟨PlaneLineIndex.valuationOfSpectrum h, fun _ ↦ rfl⟩

end TensorValuation

namespace RoutedStatusCoordinate
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

namespace GridTensorExpansion

/-- Forms the grid cell with specified axial and transverse coordinates. -/
def cellAtAxis (i : Fin 2) (a n : Fin g) : GridCell g := fun t => if t = i then a else n

theorem cell_edge_at_axis (i : Fin 2) (a n : Fin g) (b) :
    cellEdge (cellAtAxis i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by grind
  simp [cellEdge, cellAtAxis, this]

theorem exists_cell_leg_of_edge (v : GridEdge g) : ∃ s l, cellEdge s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    exact n.elim0
    exact ⟨cellAtAxis i (Fin.last g) n, (i, true), by simp [cell_edge_at_axis]⟩
  | cast a => exact ⟨cellAtAxis i a n, (i, false), by simp [cell_edge_at_axis]⟩

/-- Equality across opposite cell legs is equivalent to constancy along every grid line. -/
theorem opposite_equal_iff_constant_lines (e : GridEdge g → Q) :
    (∀ s i, e (cellEdge s (i, true)) = e (cellEdge s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n ↦ ?_, fun h s i ↦ (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih => exact .trans (by simpa [cell_edge_at_axis] using h (cellAtAxis i b n) i) ih


/-- Contracting the opposite-leg equality tensor at every cell gives the boundary equality tensor. -/
theorem contract_grid_opposite_eq_boundary : routedStatusFiberSum (fun _ : GridCell g => combineSideInputs Q) = boundaryEqualityTensor g Q := by
  funext x
  have key : ∀ e : GridEdge g → Q, ((∀ p, e (boundaryToEdge p) = x p) ∧
      ∀ s i, e (cellEdge s (i, true)) = e (cellEdge s (i, false))) ↔
      e = (fun v ↦ x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [opposite_equal_iff_constant_lines]
    constructor
    rintro ⟨hp, ha⟩
    exact ⟨funext fun ⟨i, a, n⟩ ↦ (ha i a n).trans (hp (i, false, n)), fun i j ↦ (hp (i, true, j)).symm.trans ((ha i _ j).trans (hp (i, false, j)))⟩
    aesop
  simp only [routedStatusFiberSum, combineSideInputs, Fintype.prod_boole, ← ite_and]
  rw [sum_congr rfl fun e _ ↦ if_congr (key e) rfl rfl]
  simp [ite_and, boundaryEqualityTensor]

theorem contract_grid_zero_of_cell_zero {B : GridCell g → (CellLeg → Q) → ℚ} {s} (h : B s = 0) : routedStatusFiberSum B = 0 := by
  funext x
  exact sum_eq_zero fun e _ ↦ ite_eq_right_iff.2 fun _ ↦ prod_eq_zero (mem_univ s) (by simp [h])

theorem contract_grid_ite_zero (c : GridCell g → Prop) [DecidablePred c] (B : GridCell g → (CellLeg → Q) → ℚ) :
    routedStatusFiberSum (fun s => if c s then B s else 0) = if ∀ s, c s then routedStatusFiberSum B else 0 := by
  split_ifs with h
  simp [h]
  obtain ⟨s, hs⟩ := not_forall.1 h
  exact contract_grid_zero_of_cell_zero (s := s) (if_neg hs)

/-- The boundary pushforward of a grid contraction is an integral restriction of the product of the placed cell tensors. -/
theorem push_grid_restricts_prod_cells (B : GridCell g → (CellLeg → Q) → ℚ) :
    IsIntegralRestriction (push boundaryToEdge (routedStatusFiberSum B)) (tensorFamilyProd fun s => push (cellEdge s) (B s)) := by
  refine ⟨fun v a b ↦ ∑ q : Q, if b = (fun _ _ ↦ q) ∧ ∀ p, boundaryToEdge p = v → a p = q then 1 else 0,
    fun x ↦ ?_⟩
  push_cast [ite_and]
  rw [apply_sum_local_matrices]
  simp only [Finset.sum_apply, apply_local_matrices_weighted_subst, push, tensorFamilyProd]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  grind

theorem boundary_equality_pow_apply (n x) :
    approx_tensor_pow n (boundaryEqualityTensor g Q) x = boundaryEqualityTensor g _ x := by
  simp [approx_tensor_pow, boundaryEqualityTensor, Fintype.prod_boole]
  grind

end GridTensorExpansion

open GridTensorExpansion

theorem contract_grid_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : GridCell g → ι → (CellLeg → Q) → ℚ) :
    routedStatusFiberSum (fun s => ∑ i, B s i) = ∑ i : GridCell g → ι, routedStatusFiberSum fun s => B s (i s) := by
  funext x
  simp only [routedStatusFiberSum, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ by simp
theorem abs_contract_grid_le_prod_l1 (B : GridCell g → (CellLeg → Q) → ℚ) (x) : |(routedStatusFiberSum B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  rw [Fintype.prod_sum, routedStatusFiberSum, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_injOn (fun e s l ↦ e (cellEdge s l)) (fun e _ e' _ h ↦ funext fun v ↦ ?_) (subset_univ _) (fun e _ ↦ ?_) fun _ _ _ ↦ by positivity)
  obtain ⟨s, l, rfl⟩ := exists_cell_leg_of_edge v
  exact congrFun (congrFun h s) l
  split_ifs <;> simp [abs_prod] <;> positivity
theorem val_contract_grid_le_sum {P : Type} (F : TensorValuation P) (B : GridCell g → (CellLeg → Q) → ℚ) (Φ : GridEdge g → P) :
    F.val (placeTensor (routedStatusFiberSum B) (Φ ∘ boundaryToEdge)) ≤ ∑ s, F.val (placeTensor (B s) (Φ ∘ cellEdge s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  rw [← F.push']
  refine (F.transportData (push_grid_restricts_prod_cells B).transportData Φ).trans_eq ?_
  simp [F.tensorFamilyProd _ fun s ↦ push_tensor_ne_zero (hB s) _, F.push']
  obtain ⟨s, hs⟩ := not_forall_not.1 hB
  rw [contract_grid_zero_of_cell_zero hs, F.zero]
  exact sum_nonneg fun _ _ ↦ F.entropyProfile_nonneg _

theorem exists_boundary_power_refinement [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : HeckeAnalyticTransfer (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : HeckeAnalyticTransfer a → Fin n → Q,
      approx_tensor_pow n (boundaryEqualityTensor a Q) x = approx_tensor_pow j (boundaryEqualityTensor (a * h) (Fin k → Q)) fun e => r e (x (coarsenBoundary e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k) (by simpa [mul_comm, mul_left_comm] using hn)
  refine ⟨fun e u j' k' ↦ Function.extend ι u (fun _ ↦ Classical.arbitrary Q) (e.2.2.modNat, j', k'), fun x ↦ ?_⟩
  simp [boundary_equality_pow_apply]
  refine if_congr ⟨fun hx d L ↦ by simp [coarsenBoundary, hx], fun hx d l ↦ funext fun i ↦ ?_⟩ rfl rfl
  simpa [coarsenBoundary, ι.injective.extend_apply] using congrFun (congrFun (hx d (Fin.mkDivMod l (ι i).1)) (ι i).2.1) (ι i).2.2

namespace GridTensorExpansion

section DivisibilityBounds
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem sum_fixed_twos_eq_prod (S) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have h : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
      ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := fun p ↦ by
    by_cases hp : p ∈ S <;> simp [hp, Fin.sum_univ_three]
  simp_rw [h, Fintype.prod_sum, prod_ite_zero]
  grind

/-- The sum over words with sufficiently many even factors is an integer multiple of the corresponding power of two. -/
theorem sum_many_twos_mem_zmultiples (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n)
    (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈
      AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose n hn using hs
  choose m hm using h2
  rw [← sum_fiberwise univ fun w ↦ ({p | w p = 2} : Finset P)]
  refine sum_mem fun S _ ↦ ?_
  simp +contextual [sum_filter]
  by_cases h : A ≤ #S
  simp [if_pos h]
  rw [sum_fixed_twos_eq_prod]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then m p else n p - 2 * m p, ?_⟩
  push_cast [zsmul_eq_mul]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h, show (2 : ℚ) ^ #S = ∏ p, if p ∈ S then 2 else 1 by simp, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ ↦ by grind
  bound

end DivisibilityBounds

theorem filtration_comparison_bound (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, |(t : ℝ) / 2 ^ A| ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have h2 : (0 : ℝ) < 2 ^ A := by positivity
  have h1 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  have h5 := Int.fract_lt_one θ
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, abs_le.2 ⟨by linarith [(by positivity : (0 : ℝ) ≤ ⌊Int.fract θ * 2 ^ A⌋ / 2 ^ A)], (div_le_one h2).2 (h1.trans (mul_le_of_le_one_left h2.le h5.le))⟩, ?_⟩
  rw [Int.self_sub_floor, abs_sub_le_iff]
  constructor
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
  linarith
  have := (div_le_iff₀ h2).2 h1
  have : 0 ≤ 1 / (2 : ℝ) ^ A := by positivity
  linarith

abbrev IsGeneratedSubspace (g k j : ℕ) := Fin j → GridCell g → Fin k → Fin 3

abbrev HasApproximatePairingLowerBound (g k j : ℕ) := Fin j × GridCell g × Fin k

variable {j : ℕ}

def flat : IsGeneratedSubspace g k j ≃ (HasApproximatePairingLowerBound g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def projectiveGridSize (ω : IsGeneratedSubspace g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem color_count_eq_sum_cell_counts (ω : IsGeneratedSubspace g k j) (c) : projectiveGridSize ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [projectiveGridSize, card_filter, Fintype.sum_prod_type]
  rfl

/-- Records the multiplicity of each color at every cell for a fixed assignment layer. -/
def coloringProfile (ω : IsGeneratedSubspace g k j) (i : Fin j) : CellColorProfile g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem profile_mem_iff_counts_lt (ω : IsGeneratedSubspace g k j) (A A') :
    coloringProfile ω ∈ pairCompatibility g k j A A' ↔ projectiveGridSize ω 2 < A ∧ projectiveGridSize ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s ↦ by
    rw [← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _]
    simp
  simp [pairCompatibility, coloringProfile, color_count_eq_sum_cell_counts, h]

variable (L : Fin 3 → (CellLeg → Q) → ℚ)

def evalTensorPresentation (ω : IsGeneratedSubspace g k j) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, routedStatusFiberSum (fun s => mapGeneratedSubspace L (ω i s)) fun e => x e i

/-- The boundary equality tensor power expands into the sum of all contracted three-color assignments. -/
theorem boundary_pow_eq_sum_colorings (h : L 0 + L 1 + L 2 = combineSideInputs Q) (x) :
    approx_tensor_pow j (boundaryEqualityTensor g (Fin k → Q)) x = ∑ ω : IsGeneratedSubspace g k j, evalTensorPresentation L ω x := by
  rw [← contract_grid_opposite_eq_boundary, opposite_equality_eq_sum_words L h, contract_grid_sum]
  simp [approx_tensor_pow, evalTensorPresentation]
  rw [Fintype.prod_sum]

/-- A profile tensor is the sum of contracted words having the prescribed cellwise multiplicities. -/
theorem profile_tensor_eq_sum_words (τ : CellColorProfile g k) : initialIndicatorProfile L τ = ∑ w : GridCell g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then routedStatusFiberSum fun s => mapGeneratedSubspace L (w s) else 0 := by
  have h : ∀ s, unpackInputCoordinates L k (fun c ↦ (τ s c : ℕ)) = ∑ w : Fin k → Fin 3,
      if ∀ c, #{l | w l = c} = (τ s c : ℕ) then mapGeneratedSubspace L w else 0 := fun s ↦ by
    funext z
    simp [unpackInputCoordinates, mapGeneratedSubspace, ite_apply]
  simp [initialIndicatorProfile, h, contract_grid_sum, contract_grid_ite_zero]

/-- The tensor product of profile tensors expands over colorings matching the given sequence of profiles. -/
theorem prod_profiles_eq_sum_colorings (τ : Fin j → CellColorProfile g k) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    tensorFamilyProd (X := fun _ _ => Fin k → Q) (fun i => initialIndicatorProfile L (τ i)) x =
      ∑ ω : IsGeneratedSubspace g k j, if coloringProfile ω = τ then evalTensorPresentation L ω x else 0 := by
  simp [tensorFamilyProd, profile_tensor_eq_sum_words, Finset.sum_apply, ite_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [prod_ite_zero]
  simp [funext_iff, Fin.ext_iff, coloringProfile, evalTensorPresentation]

/-- Summing over admissible profiles equals summing contraction terms over colorings satisfying both multiplicity bounds. -/
theorem sum_profiles_eq_sum_good_colorings (A A') (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    ∑ τ ∈ pairCompatibility g k j A A', tensorFamilyProd (X := fun _ _ => Fin k → Q) (fun i => initialIndicatorProfile L (τ i)) x =
      ∑ ω : IsGeneratedSubspace g k j, if projectiveGridSize ω 2 < A ∧ projectiveGridSize ω 1 < A' then evalTensorPresentation L ω x else 0 := by
  simp [prod_profiles_eq_sum_colorings]
  rw [sum_comm]
  simp [profile_mem_iff_counts_lt]

/-- A contraction term can be expressed explicitly as a sum over compatible internal labels. -/
theorem term_eq_contraction_sum (ω : IsGeneratedSubspace g k j) (x) :
    evalTensorPresentation L ω x = ∑ E : Fin j → GridEdge g → Fin k → Q, if ∀ i p, E i (boundaryToEdge p) = x p i then
      ∏ p : HasApproximatePairingLowerBound g k j, L (flat ω p) (fun l => E p.1 (cellEdge p.2.1 l) p.2.2) else 0 := by
  simp only [evalTensorPresentation, routedStatusFiberSum, mapGeneratedSubspace]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun E _ => by rw [prod_ite_zero]
                                    simp [Fintype.prod_prod_type, flat]

variable {L} {e b : ℝ}

/-- The contribution of colorings with at least the threshold number of color-two positions is divisible by the corresponding power of two. -/
theorem coloring_tail_eq_two_pow_mul_int (h : IsSplitCodimOne L e b) (A x) :
    ∑ ω : IsGeneratedSubspace g k j, (if A ≤ projectiveGridSize ω 2 then evalTensorPresentation L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  simp only [← sum_filter, term_eq_contraction_sum]
  rw [sum_comm]
  refine sum_mem fun E _ ↦ ?_
  have hm := sum_many_twos_mem_zmultiples (fun (p : HasApproximatePairingLowerBound g k j) c ↦ L c fun l ↦ E p.1 (cellEdge p.2.1 l) p.2.2)
    (fun p ↦ by
      have := congrFun h.sum fun l ↦ E p.1 (cellEdge p.2.1 l) p.2.2
      simp [combineSideInputs] at this
      bound)
    (fun p ↦ h.even _) A
  rwa [← flat.sum_comp, ← sum_filter] at hm

/-- A coloring term with many occurrences of the small component has the corresponding multiplicative absolute bound. -/
theorem abs_coloring_term_le_of_one_count (h : IsSplitCodimOne L e b) {A'} {ω : IsGeneratedSubspace g k j} (hω : A' ≤ projectiveGridSize ω 1)
    (x) : |(evalTensorPresentation L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := {p | flat ω p = 1}) hω
  rcases h with ⟨-, -, h1, h2, h3, h4, h5⟩
  refine le_trans (b := ∏ p : HasApproximatePairingLowerBound g k j, ∑ z, |(L (flat ω p) z : ℝ)|) ?_
    ((prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun p _ ↦ (?_ : _ ≤ if p ∈ S then e else b)).trans_eq ?_)
  simp only [evalTensorPresentation, Rat.cast_prod, abs_prod]
  refine (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_contract_grid_le_prod_l1 _ _).trans_eq ?_
  simp only [sum_abs_word_eq_prod_l1, Fintype.prod_prod_type]
  rfl
  split_ifs with hp
  rw [(mem_filter.1 (hS hp)).2]
  exact h1
  rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (flat ω p) with hc | hc | hc <;>
    rw [hc] <;> linarith
  rw [prod_ite, prod_const, prod_const]
  simp [filter_not, card_univ_diff]
  grind

/-- The contribution from colorings with many occurrences of color one satisfies an exponential absolute bound. -/
theorem abs_sum_large_one_count_le (h : IsSplitCodimOne L e b) (A A' x) :
    |((∑ ω : IsGeneratedSubspace g k j, if projectiveGridSize ω 2 < A ∧ A' ≤ projectiveGridSize ω 1 then evalTensorPresentation L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have hc : Fintype.card (IsGeneratedSubspace g k j) = 3 ^ (j * k * g ^ 2) := by
    simp
    ring
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) fun ω _ ↦ ?_).trans ?_)
  · split_ifs with hω
    exacts [abs_coloring_term_le_of_one_count h hω.2 x, by simpa using (mul_nonneg (pow_nonneg ((sum_nonneg fun _ _ ↦ abs_nonneg _).trans h.small) _) (pow_nonneg (zero_le_one.trans h.one_le) _))]
  · simp [hc, mul_assoc]

end GridTensorExpansion

variable (L : Fin 3 → (CellLeg → Q) → ℚ)

theorem profile_eq_sum_initial_zeros (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    unpackInputCoordinates L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * cellGradeComplement L k τ M z :=
  GridTensorExpansion.profile_eq_sum_initial_zeros L τ hμ z
theorem profile_remainder_congr_off (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CellLeg → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : cellGradeComplement L k τ M z = cellGradeComplement L k τ M z' :=
  GridTensorExpansion.profile_remainder_congr_off L τ M h

theorem step_comparison_of_split_truncation {e b : ℝ} (h : IsSplitCodimOne L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (HeckeAnalyticTransfer g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * approx_tensor_pow j (boundaryEqualityTensor g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ pairCompatibility g k j A A',
          (tensorFamilyProd (X := fun _ _ => Fin k → Q) (fun i => initialIndicatorProfile L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, ht, hθ⟩ := filtration_comparison_bound θ A
  choose n hn using fun x ↦ AddSubgroup.mem_zmultiples_iff.1 (coloring_tail_eq_two_pow_mul_int h A x)
  obtain ⟨ι, hι⟩ : ∃ ι : _ → ℤ, ∀ x, (approx_tensor_pow j (boundaryEqualityTensor g (Fin k → Q)) x : ℝ) = ι x ∧
      |(ι x : ℝ)| ≤ 1 :=
    ⟨fun x ↦ if ∀ d l, x (d, true, l) = x (d, false, l) then 1 else 0,
      fun x => by simp [boundary_equality_pow_apply, boundaryEqualityTensor]
                  split_ifs <;> simp⟩
  refine ⟨t / 2 ^ A, fun x ↦ m * ι x + t * n x, fun x ↦ ?_⟩
  have hP := (boundary_pow_eq_sum_colorings L h.sum x).trans (sum_congr rfl fun ω _ ↦
    (by grind : evalTensorPresentation L ω x =
      (if A ≤ projectiveGridSize ω 2 then evalTensorPresentation L ω x else 0) + (if projectiveGridSize ω 2 < A ∧ projectiveGridSize ω 1 < A' then evalTensorPresentation L ω x
        else 0) + if projectiveGridSize ω 2 < A ∧ A' ≤ projectiveGridSize ω 1 then evalTensorPresentation L ω x else 0))
  rw [sum_add_distrib, sum_add_distrib, ← hn, zsmul_eq_mul] at hP
  have hP' := congrArg (Rat.cast : ℚ → ℝ) hP
  have h1 := mul_le_mul hθ (hι x).2 (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul ht (abs_sum_large_one_count_le h A A' x) (abs_nonneg _) zero_le_one
  rw [← Rat.cast_sum, sum_profiles_eq_sum_good_colorings]
  rw [← abs_mul] at h1 h2
  push_cast at hP' h2 ⊢
  convert (abs_add_le _ _).trans (add_le_add h1 h2) using 2
  have hc : (t : ℝ) / 2 ^ A * 2 ^ A = t := by simp
  all_goals first | ring1 |
    grind

end RoutedStatusCoordinate

namespace RoutedStatusCoordinate
open FourPointObstruction.FourCycleContraction

/-- Enumerates the four cell legs in cyclic order. -/
def cycleLeg : Fin 4 → CellLeg := ![(0, false), (1, false), (0, true), (1, true)]

/-- Returns the cell leg at a specified endpoint of a four-cycle edge. -/
def cellCycleEndpoint (i : Fin 4) (b : Bool) : CellLeg := cycleLeg (ValuationConstructions.cycleIncidence i b)

/-- A finite planar embedding admits coarse grid assignments with controlled weighted edge lengths and bounded boundary displacement. -/
theorem exists_grid_embedding_low_weighted_cost (κ : ℕ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane)
    (hm : HeckeAnalyticTransfer κ → Λ), Function.Injective pos ∧
    (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : GridCell (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) →
      ∃ π : GridEdge (κ * h) → Λ,
      ∑ s, ∑ i, load s i *
          dist (pos (π (cellEdge s (cellCycleEndpoint i false)))) (pos (π (cellEdge s (cellCycleEndpoint i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (boundaryToEdge e))) (pos (hm (coarsenBoundary e))) ≤ 3 := by
  open ShiftedGrid in
  refine ⟨gridStepJoin κ, inferInstance, inferInstance, (toPlaceEmbedding ·), fun e ↦ ⟨baseTower e, boundary_point_mem_square e⟩,
    rotated_embedding_injective.comp Subtype.val_injective, dist_ray_origin_eq_speed_mul,
    fun p q ↦ by linarith [rotated_dist_le_four_mul p.2 q.2], fun h hh load hl ↦ ?_⟩
  obtain ⟨s, hs, hsum⟩ := exists_reindexing_extension hh (W := _ × _)
    (fun w ↦ rescaledDigitWeight (cellEdge w.1 (cellCycleEndpoint w.2 false))) (fun w ↦ rescaledDigitWeight (cellEdge w.1 (cellCycleEndpoint w.2 true)))
    (fun ⟨s, i⟩ ↦ by fin_cases i <;> simp [cellCycleEndpoint, cycleLeg, ValuationConstructions.cycleIncidence, cellEdge, rescaledDigitWeight, IsGridStep] <;> omega) (Function.uncurry load) fun _ ↦ hl _ _
  exact ⟨fun e ↦ ⟨box h s (rescaledDigitWeight e), box_edge_mem_square hs e⟩, by simpa [Fintype.sum_prod_type] using hsum,
    fun e ↦ by linarith [dist_box_boundary_le_one hs e]⟩

variable {u : ℕ}

/-- Contracts the four sign tables around a cell using the cyclic ordering of its boundary legs. -/
def cellCycleSum (t : FourCycleTensorPresentation u) (z : CellLeg → Fin (2 ^ u)) : ℤ :=
  contractTensorWithCovector t.table fun v => z (cycleLeg v)

/-- The integer cell cycle sum is an integral restriction of the four-cycle graph tensor with the specified edge widths. -/
theorem cell_cycle_sum_restricts_graph (t : FourCycleTensorPresentation u) : IsIntegralRestriction (fun z => (cellCycleSum t z : ℚ))
    (graphTensor cellCycleEndpoint fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine IsIntegralRestriction.of_local_edge_factors cycleLeg
    ![fun x y ↦ t.table 0 x (y 0) (y 2), fun x y ↦ t.table 1 x (y 0) (y 3),
      fun x y ↦ t.table 2 x (y 1) (y 3), fun x y ↦ t.table 3 x (y 1) (y 2)] (fun f x y y' h ↦ ?_) fun z ↦ ?_
  fin_cases f <;> simp_all [AgreeOnIncidentEdges, Fin.forall_fin_succ, cellCycleEndpoint, cycleLeg, ValuationConstructions.cycleIncidence]
  simp only [cellCycleSum, contractTensorWithCovector, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul, ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

theorem opposite_equality_eq_crossing (z) :
    combineSideInputs _ z = fourCycleDiagonalIndicator u fun v => z (cycleLeg v) := by
  unfold combineSideInputs fourCycleDiagonalIndicator
  push_cast
  exact if_congr (by simp [cycleLeg, eq_comm]) rfl rfl

theorem sum_abs_cell_le_card_mul {T : (CellLeg → Fin (2 ^ u)) → ℚ} {b} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ ↦ h z).trans_eq (by simp [pow_mul'])

/-- A sufficiently accurate cycle approximation gives a three-component cell decomposition with controlled error and an even final component. -/
theorem exists_cell_split_of_cycle_approx {J C₀ : ℕ} (hu : 2 ≤ u) (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ u)
    (h : HasFourCycleTensorApproximation u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (CellLeg → Fin (2 ^ u)) → ℚ) (t : Fin J → FourCycleTensorPresentation u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (cellCycleSum (t j) z : ℚ)) ∧
        IsSplitCodimOne L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, integerNodeProjectiveConv⟩ := h
  have h4 : (4 : ℝ) ≤ 2 ^ u := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu]
  have one n : (1 : ℝ) / 2 ^ n ≤ 1 := by bound
  have h43 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 ^ (3 * u))
  set D := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z ↦ (cellCycleSum (t j) z : ℚ)
  set Z' := fun z : CellLeg → Fin (2 ^ u) ↦ 2 * (Z fun v ↦ z (cycleLeg v) : ℚ)
  have key z : |((D z : ℚ) : ℝ)| ≤ 2 ^ u * 2 ^ (3 * u) ∧
      |(((combineSideInputs (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 2 ^ u * 2 ^ (3 * u) := by
    set x := fun v ↦ z (cycleLeg v)
    have hs : |∑ j, (t j).evalTensorPresentation x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans $ sum_le_sum
            fun j _ ↦ by
              have h := abs_cycle_contract_le (t j).table x
              rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp] at h
              rw [term_eq_contraction_sum, abs_div, abs_pow, abs_two, pow_mul']
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ one_le_two)).trans (by exact_mod_cast h)
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp_all
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).evalTensorPresentation x := by
      simp [D, x, cellCycleSum, term_eq_contraction_sum, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := by bound
    have hc : (0 : ℝ) ≤ fourCycleDiagonalIndicator u x ∧ (fourCycleDiagonalIndicator u x : ℝ) ≤ 1 := by
      unfold fourCycleDiagonalIndicator
      aesop
    obtain ⟨a₁, a₂⟩ := abs_le.1 (integerNodeProjectiveConv x)
    simp only [Pi.sub_apply, Z', opposite_equality_eq_crossing]
    push_cast [hD]
    grind
  refine ⟨![D, combineSideInputs _ - D - Z', Z'], t, rfl, ⟨?_, fun z ↦ ⟨Z _, rfl⟩,
    (sum_abs_cell_le_card_mul fun z ↦ (key z).2.1).trans ?_, one _, one_le_pow₀ one_le_two,
    (sum_abs_cell_le_card_mul fun z ↦ (key z).1).trans (le_of_eq (by ring)),
    (sum_abs_cell_le_card_mul fun z ↦ (key z).2.2).trans (le_of_eq (by ring))⟩⟩
  simp
  ring
  rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
  field_simp
  nlinarith

end RoutedStatusCoordinate

namespace RoutedStatusCoordinate

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The equality tensor admits an integral four-cycle graph representation with explicit edge alphabet sizes. -/
theorem equality_tensor_cycle_representation :
    HasLocalTensorFactorization cellCycleEndpoint (equalityTensor (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine .trans (.sub' (fun _ a (_ : Fin 3) ↦ a) fun x ↦ ?_) (graph_tensor_merge_parallel_edges Fin.castSucc fun e ↦ by simp [show ∀ e, #{e' | Fin.castSucc e' = e} = ![1, 1, 1, 0] e by decide])
  simp [equalityTensor, graphTensor, Fin.forall_fin_succ, cellCycleEndpoint, ValuationConstructions.cycleIncidence, cycleLeg]
  grind

/-- Every integral cell tensor has a four-cycle representation with edge exponents one, one, two and zero. -/
theorem cycle_representation_of_integral [Nonempty Y] {T : (CellLeg → Y) → ℚ} (hT : Integral T) :
    HasLocalTensorFactorization cellCycleEndpoint T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine IsIntegralRestriction.trans (IsIntegralRestriction.of_local_edge_factors (en := fun e ↦ cellCycleEndpoint (![0, 1, 2, 2] e)) (A := fun _ ↦ Y)
    cycleLeg (fun f x y ↦ ![t fun l ↦ cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h ↦ ?_) fun x ↦ ?_)
    (graph_tensor_merge_parallel_edges _ fun e ↦ by simp [show ∀ e, #{e' | ![0, 1, 2, 2] e' = e} = ![1, 1, 2, 0] e by decide])
  fin_cases f <;> simp_all [AgreeOnIncidentEdges, Fin.forall_fin_succ, cellCycleEndpoint, cycleLeg, ValuationConstructions.cycleIncidence]
  rw [ht, Fintype.sum_eq_single ![x (cycleLeg 1), x (cycleLeg 2), x (cycleLeg 2), x (cycleLeg 3)]]
  simp [Fin.prod_univ_four]
  congr 1
  funext ⟨i, b⟩
  fin_cases i <;> cases b <;> rfl
  intro y hy
  contrapose! hy
  simp [Fin.prod_univ_four] at hy
  funext i
  fin_cases i <;> simp_all

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (CellLeg → Q) → ℚ)
  (R : Fin J → (CellLeg → Q) → ℚ)

def selectedGradedLayers (c : Fin 3) (o : Option (Fin J)) : (CellLeg → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

/-- Expands a fixed color profile using specified choices of summands for its zero-colored positions. -/
def refinedProfileTensor (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : CellLeg → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, selectedGradedLayers L R (ω i) (ν i) fun l => z l i
    else 0

/-- Sums the remaining component products over color words compatible with the prescribed profile and selected zero positions. -/
def profileResidual (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : CellLeg → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem profile_eq_sum_refinements (h : L 0 = ∑ j, R j) (τ) :
    unpackInputCoordinates L k τ = ∑ ν, refinedProfileTensor L R τ ν := by
  funext z
  have hp (c w) : ∑ o, selectedGradedLayers L R c o w = L c w := by
    fin_cases c <;> simp [selectedGradedLayers, Fintype.sum_option, h]
  simp only [unpackInputCoordinates, refinedProfileTensor, Finset.sum_apply, ← hp, Fintype.prod_sum]
  rw [sum_comm]
  simp

theorem refined_profile_smul (q : ℚ) (τ) (ν : Fin k → Option (Fin J)) :
    refinedProfileTensor (q • L) (q • R) τ ν = q ^ k • refinedProfileTensor L R τ ν := by
  funext z
  simp only [refinedProfileTensor, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, ← Fin.prod_const,
    ← prod_mul_distrib]
  congr! with ω _ _ i
  cases ν i <;> by_cases hc : ω i = 0 <;> simp [selectedGradedLayers, hc]

/-- The combined absolute sum of all refined profiles is bounded by a power of the total component mass. -/
theorem sum_abs_refined_profiles_le (τ) :
    ∑ ν : Fin k → Option (Fin J), ∑ z, |(refinedProfileTensor L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(selectedGradedLayers L R c o z : ℝ)|) ^ k := by
  calc _ ≤ ∑ ν : Fin k → Option (Fin J), ∑ z : CellLeg → Fin k → Q, ∑ ω : Fin k → Fin 3,
        ∏ i, |(selectedGradedLayers L R (ω i) (ν i) (fun l ↦ z l i) : ℝ)| := by
        gcongr with ν _ z _
        rw [refinedProfileTensor, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ ↦ ?_)
        split_ifs <;> simp [abs_prod, prod_nonneg]
    _ = _ := by
        rw [← Fin.prod_const]
        simp only [Fintype.prod_sum]
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun ω _ ↦ Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ ↦ rfl

/-- A refined profile factors into the product of its selected summands and a residual tensor on the unselected coordinates. -/
theorem refined_profile_eq_prod_mul_residual (τ) (ν : Fin k → Option (Fin J)) (z) :
    refinedProfileTensor L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * profileResidual L τ ν fun l i => z l i := by
  simp [profileResidual, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases hC : ∀ c, #{i | ω i = c} = τ c
  by_cases hD : ∀ i, ω i = 0 ↔ ν i ≠ none
  rw [if_pos hC, if_pos ⟨hC, hD⟩, ← prod_subtype {i | ν i = none} (by simp)
    fun i ↦ L (ω i) fun l ↦ z l i, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  cases h : ν i <;> simp_all [selectedGradedLayers, hD i]
  obtain ⟨i, hi⟩ := not_forall.1 hD
  rw [if_pos hC, if_neg fun h ↦ hi (h.2 i)]
  exact prod_eq_zero (mem_univ i) (by cases h : ν i <;> by_cases h0 : ω i = 0 <;> simp_all [selectedGradedLayers])
  aesop

variable {u : ℕ} {p : Fin J → ℕ}

/-- Grouping refined profiles by their selected bit sum gives a cycle representation with explicit edge sizes. -/
theorem grouped_profile_cycle_representation (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, HasLocalTensorFactorization cellCycleEndpoint (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ P) :
    HasLocalTensorFactorization cellCycleEndpoint (∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = P then refinedProfileTensor L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
        2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by simp_all)
  refine HasLocalTensorFactorization.mono ((IsIntegralRestriction.joinVal fun ν ↦ ?_).trans (equality_tensor_cycle_representation.tensorProductLocalFactorization (.reductionChain_refl _))) fun e ↦ Nat.mul_le_mul (by simp) le_rfl
  split_ifs with hP
  by_cases hτ : #{i | ν i ≠ none} = τ 0
  have hk : P + ∑ i, (ν i).elim 0 (u - p ·) = u * τ 0 := by
    rw [← hP, ← hτ, ← sum_add_distrib, card_filter, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    cases ν i <;> simp [hp]
  have := card_filter_add_card_filter_not (s := univ) (ν · = none)
  have h2 : #{i | ¬ν i = none} = τ 0 := hτ
  simp at this
  have ha : ∑ i, (ν i).elim 0 p = min P (u * τ 0) := by omega
  have hb : ∑ i, (ν i).elim 0 (u - p ·) = u * τ 0 - P := by omega
  have hn : #{i | ν i = none} = k - τ 0 := by omega
  have h1 : HasLocalTensorFactorization cellCycleEndpoint (tensorFamilyProd fun i : Fin k ↦ (ν i).elim 1 R) fun e ↦
      ∏ i, 2 ^ ![(ν i).elim 0 p, (ν i).elim 0 p, (ν i).elim 0 (u - p ·),
        (ν i).elim 0 (u - p ·)] e := by
    refine HasLocalTensorFactorization.tensorFamilyProd fun i ↦ ?_
    cases ν i
    exacts [HasLocalTensorFactorization.trivialObject.mono fun _ ↦ Nat.one_le_two_pow, hR _]
  refine HasLocalTensorFactorization.mono ((IsIntegralRestriction.sub' (fun _ x ↦ (x, fun i ↦ x i)) (refined_profile_eq_prod_mul_residual τ ν)).trans (h1.tensorProductLocalFactorization (cycle_representation_of_integral (T := profileResidual L τ ν) (by
    choose f hf using hL
    exact fun z => ⟨_, by simp [profileResidual, hf]; norm_cast⟩)))) fun e ↦ le_of_eq ?_
  rw [prod_pow_eq_pow_sum, Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul,
    ← pow_add]
  fin_cases e <;> simp [ha, hb, mul_assoc]
  rw [show refinedProfileTensor L R τ ν = 0 from funext fun z ↦ by
    rw [refined_profile_eq_prod_mul_residual, Pi.zero_apply, profileResidual]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun ω _ ↦ if_neg ?_)
    rintro ⟨hC, hD⟩
    exact hτ (by rw [← hC 0]; simp_all)]
  exact HasLocalTensorFactorization.inducedConstruction
  exact HasLocalTensorFactorization.inducedConstruction

open Real in
/-- The total logarithmic edge size is bounded in terms of the alphabet width, profile multiplicity and number of summands. -/
theorem sum_log_edge_sizes_le {m} (shift_scale_tendsto_atTop : 0 < J) (hm : m ≤ k) (P) :
    ∑ e : Fin 4, log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
      2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * log 2 + 3 * k * log J := by
  have hJ1 : log (J + 1) ≤ log 2 + log J := by
    rw [← log_mul two_ne_zero (by positivity)]
    exact log_le_log (by positivity) (by norm_cast; omega)
  have hab : (min P (u * m) : ℝ) + ((u * m - P : ℕ) : ℝ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  norm_num [Fin.sum_univ_four, log_mul, Nat.cast_sub hm, (by positivity : ((J : ℝ) + 1) ^ k ≠ 0)]
  nlinarith [log_nonneg one_le_two]

/-- A tensor splits into a prescribed number of rational four-cycle restrictions with complementary edge bit widths. -/
def HasCycleDecomposition (u J : ℕ) (D : (CellLeg → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (CellLeg → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    SpectralResolution (R j) (graphTensor cellCycleEndpoint fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

/-- The stated comparison hypotheses yield a tensor reduction with a subexponential bound on the number of components. -/
theorem exists_subexp_reduction (h : ¬ HasTensorApproximationObstruction) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (CellLeg → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      HasCycleDecomposition u J (L 0) ∧ IsSplitCodimOne L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H ↦ h (HasHalfScaleTensorObstruction.tensor_obstruction_of_half_scale ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, shift_scale_tendsto_atTop, hR⟩ := hu
  obtain ⟨L, t, hZeroTermFiniteOrScalePos, hS⟩ := exists_cell_split_of_cycle_approx hu2 (shift_scale_tendsto_atTop.trans $ by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)) hR
  rcases Nat.eq_zero_or_pos J with rfl | hIdealNeBot
  exact ⟨L, 1, one_pos,
    by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
    ⟨fun _ ↦ 0, by simp_all, fun _ ↦ ⟨0, u.zero_le, HasLocalTensorFactorization.inducedConstruction.transportData⟩⟩, hS⟩
  exact ⟨L, J, hIdealNeBot, shift_scale_tendsto_atTop, ⟨_, hZeroTermFiniteOrScalePos, fun j ↦ ⟨(t j).p, (t j).hp,
    (SpectralResolution.smul _ _).trans (cell_cycle_sum_restricts_graph (t j)).transportData⟩⟩, hS⟩

private theorem smul_restriction_of_dvd {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (CellLeg → Q) → ℚ) :
    IsIntegralRestriction ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using IsIntegralRestriction.int_smul_restriction (c : ℤ) ((a : ℚ) • T)

/-- Fixed-profile tensors decompose into bounded graph restrictions with controlled absolute mass and total logarithmic edge size. -/
theorem exists_bounded_profile_decomposition {u J : ℕ} (shift_scale_tendsto_atTop : 0 < J) (L : Fin 3 → (CellLeg → Fin (2 ^ u)) → ℚ)
    (hL : HasCycleDecomposition u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (CellLeg → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        unpackInputCoordinates L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          HasBoundedDenomRestriction (H ^ k) (R P) (graphTensor cellCycleEndpoint fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu hCycleRestrictions using hp
  choose H a ha0 hClearingFactorBound hClearedCycleRestrictions using fun j ↦ (hCycleRestrictions j).exists_bounded_denom_restriction
  choose b hWitnessSecondCondition hb using fun c ↦ exists_pos_nat_smul_integral (L c)
  obtain ⟨q, hqa, hqb, hScalarSignOrAnnihilation⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j ↦ (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c ↦ (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ ↦ ha0 j) (prod_pos fun c _ ↦ hWitnessSecondCondition c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(selectedGradedLayers L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by simpa) hB0, fun k τ hτ ↦
    ⟨fun P ↦ ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then refinedProfileTensor L R₀ τ ν else 0,
    _, ?_, fun P ↦ ⟨fun i ↦ by positivity,
      ⟨q ^ k, pow_pos hScalarSignOrAnnihilation k, by push_cast
                                                      bound, ?_⟩, ?_, sum_log_edge_sizes_le shift_scale_tendsto_atTop hτ P⟩⟩⟩
  rw [profile_eq_sum_refinements hR₀ τ, sum_comm]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
    fun i _ ↦ by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP ↦
    if_neg fun h ↦ hP (Fin.ext h.symm)]
  simp
  push_cast
  simpa only [refined_profile_smul, smul_sum, smul_ite, smul_zero] using grouped_profile_cycle_representation (k := k)
    (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
    (fun c ↦ (smul_restriction_of_dvd (hqb c) (L c)).preserves_integrality (hb c)) hpu
    (fun j ↦ (smul_restriction_of_dvd (hqa j) (R₀ j)).trans (hClearedCycleRestrictions j)) τ P
  refine (sum_le_sum fun z _ ↦ ?_).trans (sum_comm.trans_le ((sum_abs_refined_profiles_le τ).trans
    (pow_le_pow_left₀ hB0 (by linarith) k)))
  simp 
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ ↦ by aesop)

/-- Bounded-denominator cell restrictions combine into a grid restriction with denominator bound raised to the number of cells. -/
theorem grid_contraction_bounded_restriction {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : GridCell g → (CellLeg → Q) → ℚ) (sz : GridCell g → Fin 4 → ℕ) (hDescriptionRelation : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, HasBoundedDenomRestriction H (R s) (graphTensor cellCycleEndpoint fun i => Fin (sz s i))) (π : GridEdge g → Λ)
    (hm : HeckeAnalyticTransfer g → Λ) :
    HasBoundedDenomRestriction (H ^ g ^ 2) (push hm (routedStatusFiberSum R))
      (graphTensor (E := GridCell g × Fin 4 ⊕ HeckeAnalyticTransfer g)
        (Sum.elim (fun w b => π (cellEdge w.1 (cellCycleEndpoint w.2 b))) fun e b => cond b (hm e) (π (boundaryToEdge e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hScalarSignOrAnnihilation hDenomLeHeight hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ ↦ hScalarSignOrAnnihilation s, ?_, ?_⟩ <;> push_cast
  exact (prod_le_prod₀ (fun s _ ↦ by positivity) fun s _ ↦ hDenomLeHeight s).trans_eq (by simp)
  have hz := grid_contraction_graph_restriction cellCycleEndpoint (fun s ↦ (q s : ℚ) • R s) sz hDescriptionRelation hq π hm
  simp [contract_grid_smul] at hz
  aesop

end RoutedStatusCoordinate

namespace TensorValuationExtension

open Real

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

/-- The first tensor restricts from the product of the second tensor and an equality tensor of the given cardinality. -/
def HasDiagonalRestriction (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  SpectralResolution S (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) T)

theorem HasDiagonalRestriction.of_equality_factor_card {A : Type} [Fintype A] [DecidableEq A] {J} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : SpectralResolution S (tensorProductLocalFactorization (equalityTensor (A := A) univ) T)) :
    HasDiagonalRestriction J S T :=
  h.trans (.sub' (fun _ z ↦ (Fintype.equivFinOfCardEq hA z.1, z.2)) fun _ ↦ by simp [tensorProductLocalFactorization, equalityTensor])

protected theorem HasDiagonalRestriction.tensorProductLocalFactorization {J J'} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : HasDiagonalRestriction J S T) (h' : HasDiagonalRestriction J' S' T') :
    HasDiagonalRestriction (J * J') (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  refine .of_equality_factor_card (A := Fin J × Fin J') (by simp) $ (SpectralResolution.tensorProductLocalFactorization h h').trans $
    .trans ?_ ((equality_tensor_prod_equiv univ).1.transportData.tensorProductLocalFactorization (.reductionChain_refl _))
  exact .sub' (fun v z ↦ ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ ↦ by grind [tensorProductLocalFactorization]

protected theorem HasDiagonalRestriction.approx_tensor_pow {J} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : HasDiagonalRestriction J S T)
    (n : ℕ) : HasDiagonalRestriction (J ^ n) (approx_tensor_pow n S) (approx_tensor_pow n T) :=
  .of_equality_factor_card (by simp) $ (SpectralResolution.approx_tensor_pow h n).trans $
    (tensor_pow_product_equiv _ _ n).1.transportData.trans ((equality_tensor_pow_equiv univ n).1.transportData.tensorProductLocalFactorization (.reductionChain_refl _))

theorem HasDiagonalRestriction.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    HasDiagonalRestriction (Fintype.card (∀ v, X v)) S T := by
  classical
  refine .of_equality_factor_card rfl $ (SpectralResolution.toActionUnit S id fun x _ ↦ ⟨x, rfl⟩).trans $
    .trans ?_ ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization (.pure_tensor_of_ne_zero (fun _ (_ : Unit) ↦ 1) hT))
  exact .sub' (fun _ a ↦ (a, ())) fun _ ↦ by simp [tensorProductLocalFactorization]

theorem restricts_push_id (S : (∀ v, X v) → ℚ) : SpectralResolution S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  exact ⟨fun _ _ _ ↦ 0, hx.elim⟩
  exact .sub' (Function.update x₀) fun x ↦ by simp [push]

theorem push_id_restricts (S : (∀ v, X v) → ℚ) : SpectralResolution (push id S) S :=
  .sub' (fun v z ↦ z v) fun _ ↦ rfl

/-- Comparison by all tensor valuations yields eventual tensor-power restrictions with arbitrarily small exponential diagonal overhead. -/
theorem eventually_subexp_diagonal_restriction [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (placeTensor S id) ≤ F.val (placeTensor T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ HasDiagonalRestriction J (approx_tensor_pow n S) (approx_tensor_pow n T) := by
  inhabit V
  set k := ⌈2 / η⌉₊
  obtain ⟨m, J, hm, hJ, R, hR, hS⟩ := TensorRestrictionTheory.dual_isDominated (TensorRestrictionTheory.approx_tensor_pow k (push id S))
    (TensorRestrictionTheory.approx_tensor_pow k (push id T)) (Function.ne_iff.1 (tensor_power_ne_zero (push_tensor_ne_zero h0 id) k)).choose_spec fun φ hφ ↦ by
    rw [hφ.pow, hφ.pow]
    exact pow_le_pow_left₀ (hφ.entropyProfile_nonneg _) (not_lt.1 fun H ↦ not_le.2 (log_lt_log (PlaneLineIndex.placed_pos hφ id h0) H) (h (PlaneLineIndex.valuationOfSpectrum hφ))) k
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop (((Fintype.card (∀ v, X v) + 1) ^ (m * k) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * k) ▸ ((shift_add_closed S _ _).1.transportData.trans $
    (HasDiagonalRestriction.tensorProductLocalFactorization ((tensor_pow_mul_equiv S _ _).1.transportData.trans $
      (HasDiagonalRestriction.approx_tensor_pow (((tensor_pow_mul_equiv S m k).1.transportData.trans (((restricts_push_id S).approx_tensor_pow k).approx_tensor_pow m)).trans $
      (hS ▸ SpectralResolution.joinVal hR).trans ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization
        ((((push_id_restricts T).approx_tensor_pow k).approx_tensor_pow m).trans (tensor_pow_mul_equiv T m k).2.transportData))) _).trans ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization (tensor_pow_mul_equiv T _ _).2.transportData))
      ((HasDiagonalRestriction.card S h0).approx_tensor_pow (n % (m * k)))).trans
    ((SpectralResolution.reductionChain_refl _).tensorProductLocalFactorization (shift_add_closed T _ _).2.transportData))⟩
  rw [Nat.cast_mul, ← add_halves η, add_mul, exp_add]
  refine mul_le_mul ?_ ((Nat.cast_le.2 $ (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.mod_lt n (Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity)))).le)).trans hn) (Nat.cast_nonneg _) (exp_pos _).le
  have hn' : ((n / (m * k) : ℕ) : ℝ) * (m * k) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (m * k)
  calc _ ≤ exp 1 ^ (m * (n / (m * k))) := by
        rw [pow_mul]
        push_cast
        gcongr
        exact (Nat.cast_le.2 hJ).trans (by push_cast
                                           gcongr
                                           linarith [add_one_le_exp 1])
    _ ≤ exp (η / 2 * n) := by
        rw [exp_one_pow]
        gcongr
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))) (by positivity : (0 : ℝ) ≤ m * (n / (m * k) : ℕ))]

end TensorValuationExtension

end Shukta
open TensorRestrictionTheory in
private theorem spectral_one_le_of_ne_zero {V : Type} [Fintype V] [DecidableEq V] [Inhabited V]
    {φ : FiniteAlphabetTensor ℚ V → ℝ} (hφ : CoordinateSubspace φ)
    {U : FiniteAlphabetTensor ℚ V} (hU : U.f ≠ 0) : 1 ≤ φ U := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hU
  cases U
  exact hφ.one_le_of_nonzero_evaluation _ t ht

namespace Shukta.TensorValuationExtension

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def slopeMoment (F : TensorValuation P) (w : Ω → ℝ) (σ : Ω → Z → P) x :=
  ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x

variable (F : TensorValuation P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem weighted_pullback_nonneg (hw : ∀ ω, 0 ≤ w ω) (x : HasInjectiveSlotPlacement (P ⊕ Z)) : 0 ≤ slopeMoment F w σ x :=
  sum_nonneg fun ω _ ↦ mul_nonneg (hw ω) (TensorValuation.entropyProfile_nonneg _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem weighted_pullback_push (x : HasInjectiveSlotPlacement (P ⊕ Z)) : slopeMoment F w σ (placeTensor (push x.y x.T) id) = slopeMoment F w σ x := by
  simp only [slopeMoment, TensorValuation.push']; rfl

theorem weighted_pullback_tensor_mul {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    slopeMoment F w σ (placeTensor (tensorProductLocalFactorization S T) id) = slopeMoment F w σ (placeTensor S id) + slopeMoment F w σ (placeTensor T id) := by
  simp only [slopeMoment, TensorValuation.mul _ S T id hS hT, mul_add, sum_add_distrib]

theorem weighted_pullback_one : slopeMoment F w σ (placeTensor (fun _ : P ⊕ Z → Unit ↦ 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit ↦ (1 : ℚ)) = equalityTensor (A := Unit) univ :=
    funext fun z ↦ by simp [equalityTensor]
  simp [slopeMoment, this, TensorValuation.toActionUnit]

open Real TensorRestrictionTheory LiftedFiltration in
/-- A finite tensor valuation extends to the enlarged point set below the weighted average of its pullbacks. -/
theorem exists_dominated_extension_finite [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  let s := F.g (id : P → P) + 1
  have hs : 0 < s := by dsimp [s]; linarith [F.triple_valuation_exponent_nonneg (id : P → P)]
  let bounds : Set (FiniteAlphabetTensor ℚ (P ⊕ Z) × ℝ) :=
    {b | 0 < b.2 ∧ (b.1.f ≠ 0 → exp (slopeMoment F w σ (placeTensor b.1.f id) / s) ≤ b.2)}
  have hadm : IsAdmissibleWeightFamily (F.expValuation id s) bounds := by
    refine ⟨⟨one_pos, fun _ ↦ ?_⟩, ?_, fun _ hb ↦ hb.1, ?_⟩
    · change exp (slopeMoment F w σ (placeTensor (fun _ : P ⊕ Z → Unit ↦ (1 : ℚ)) id) / s) ≤ 1
      rw [weighted_pullback_one, zero_div, exp_zero]
    · intro a ha b hb
      refine ⟨mul_pos ha.1 hb.1, fun h ↦ ?_⟩
      change tensorProductLocalFactorization a.1.f b.1.f ≠ 0 at h
      have h1 : a.1.f ≠ 0 := fun e ↦ h (funext fun z ↦ by simp [tensorProductLocalFactorization, e])
      have h2 : b.1.f ≠ 0 := fun e ↦ h (funext fun z ↦ by simp [tensorProductLocalFactorization, e])
      change exp (slopeMoment F w σ (placeTensor (tensorProductLocalFactorization _ _) id) / s) ≤ _
      rw [weighted_pullback_tensor_mul F σ h1 h2, add_div, exp_add]
      exact mul_le_mul (ha.2 h1) (hb.2 h2) (exp_pos _).le ha.1.le
    · intro b hb f
      unfold TensorValuation.expValuation
      split_ifs with h0
      · exact hb.1.le
      have hW : b.1.f ≠ 0 := fun e ↦ h0 (funext fun x ↦ by simp [weightedVertexContraction, e])
      refine (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hs.le)).trans (hb.2 hW)
      conv_lhs => rw [← one_mul (F.val _), ← hw1, sum_mul]
      refine sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (hw ω)
      let fω := Sum.elim id (σ ω)
      exact (F.val_le_of_weighted_reindex fω (weightedVertexContraction f b.1.f)
        (extendTensorByUnusedVertices Z (weightedVertexContraction f b.1.f)) (fun _ _ ↦ 1) (fun _ x ↦ x) (fun z ↦ by simp [extendTensorByUnusedVertices, fω]) id).trans
        (F.transportData (embed_contract_restricts f b.1.f) _)
  obtain ⟨φ, hφ, hb, he⟩ := hadm.exists_constrained_spectral_point
    (F.is_spectral_point_exp_val id (le_add_of_nonneg_right zero_le_one) hs)
  obtain ⟨H, hH⟩ := TensorValuation.exists_valuation_log_spectrum hφ
  refine ⟨H.scaleFiltration s hs.le, TensorValuation.ext (funext fun x ↦ ?_), fun x ↦ ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    have e := he (ofFiniteTensor (push x.y x.T))
    refine (congrArg (fun r ↦ s * log r) e).trans ?_
    rw [TensorValuation.expValuation]
    have ep : F.val (placeTensor (push x.y x.T) id) = F.val x := F.push' x.y x.T id
    split_ifs with h
    · change push x.y x.T = 0 at h
      rw [log_zero, mul_zero, ← ep, h, F.zero]
    · rw [log_exp, mul_div_cancel₀ _ hs.ne']
      exact ep
  show s * H.val x ≤ _
  rw [hH]
  by_cases hT : push x.y x.T = 0
  · rw [hT, hφ.zero, log_zero, mul_zero]
    exact weighted_pullback_nonneg F σ hw x
  rw [← le_div_iff₀' hs, log_le_iff_le_exp (zero_lt_one.trans_le (spectral_one_le_of_ne_zero hφ hT))]
  exact hb (ofFiniteTensor (push x.y x.T), exp (slopeMoment F w σ x / s))
    ⟨exp_pos _, fun _ ↦ (congrArg (fun m ↦ exp (m / s)) (weighted_pullback_push F σ x)).le⟩

end finite

/-- A class of tensor valuations is closed under pullback and admits dominated weighted extensions on finite point sets. -/
structure HasFiniteWeightedExtensions (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : TensorValuation Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.pullbackTensorValuation f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : TensorValuation P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧ G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x

theorem HasFiniteWeightedExtensions.selectedGradedLayers [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : HasFiniteWeightedExtensions w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧
      (∀ x : HasInjectiveSlotPlacement P, (∀ v, .inl (x.y v) ∈ s) → (G.pullbackTensorValuation Sum.inl).val x = F.val x) ∧
      ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ slopeMoment F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p ↦ if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o ↦ o.elim (Classical.arbitrary P) (·.1)) fun q ↦ σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p ↦ .inl (.inl (ρ p)))
    fun z ↦ if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.pullbackTensorValuation ι) (fun ω z ↦ .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.pullbackTensorValuation τ, h𝒞.comap τ hG, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (congrArg (fun K : TensorValuation _ ↦ K.val {x with y := fun v ↦ .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y ↦ F.val {x with y := y}) (funext fun v ↦ ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ ↦
    congrArg (w ω * ·) (congrArg (fun y ↦ F.val {x with y := y}) (funext fun v ↦ ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

/-- Finite weighted extensions yield a global dominated extension preserving approximation properties common to the valuation class. -/
theorem HasFiniteWeightedExtensions.exists_extension_of_finite_extensions [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : HasFiniteWeightedExtensions w 𝒞)
    (hmem : 𝒞 F) : ∃ G : TensorValuation (P ⊕ Z), (∀ O, (∀ H : TensorValuation (P ⊕ Z), 𝒞 H → H.dist_bound_of_difference_entropy O) → G.dist_bound_of_difference_entropy O) ∧
      G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  choose finiteExtensions hC hA hB using h𝒞.selectedGradedLayers F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  classical
  have hEventuallyLocal (x : HasInjectiveSlotPlacement (P ⊕ Z)) :
      ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    Ultrafilter.of_le _ ((eventually_ge_atTop (univ.image x.y)).mono fun s hs v ↦
      hs (mem_image_of_mem _ (mem_univ v)))
  obtain ⟨G, hG, hMod⟩ := TensorValuation.exists_ultralimit_of_bounded_dist 𝒰 finiteExtensions fun p q ↦
    ⟨_, (hEventuallyLocal (placeTensor (equalityTensor (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs ↦
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO ↦ hMod O (.of_forall fun i ↦ hO _ (hC i)), TensorValuation.ext (funext fun x ↦ ?_),
    fun x ↦ le_of_tendsto (hG x) ((hEventuallyLocal x).mono fun s hs ↦ hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((hEventuallyLocal {x with y := Sum.inl ∘ x.y}).mono fun s hs ↦
      (hA s x hs).symm))

/-- Every tensor valuation on a nonempty base extends below a prescribed convex combination of pullbacks. -/
theorem exists_dominated_extension_nonempty [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x :=
  let ⟨G, _, h⟩ := HasFiniteWeightedExtensions.exists_extension_of_finite_extensions (𝒞 := fun _ ↦ True) F σ
    ⟨fun _ _ ↦ trivial, fun F σ _ ↦ (exists_dominated_extension_finite F σ hw hw1).imp fun _ h ↦ ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

/-- An empty-base valuation admits a dominated extension preserving every approximation monotonicity property. -/
theorem exists_realizing_extension_empty_base [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : TensorValuation (P ⊕ Z),
    (∀ O, F.dist_bound_of_difference_entropy O → G.dist_bound_of_difference_entropy O) ∧ G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  obtain ⟨ω, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  let f := Sum.elim id (σ ω)
  refine ⟨F.pullbackTensorValuation f, fun _ h ↦ h.pullbackTensorValuation f,
    TensorValuation.ext rfl, fun x ↦ ?_⟩
  have h (i : Ω) : Sum.elim id (σ i) = f := Subsingleton.elim _ _
  simp [slopeMoment, h, ← sum_mul, hw1]

theorem exists_extension_empty_base [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x :=
  (exists_realizing_extension_empty_base F σ hw1).imp fun _ h ↦ h.2

end Shukta.TensorValuationExtension

namespace Shukta.OrderDual

open TensorRestrictionTheory (Cone FiniteAlphabetTensor ofFiniteTensor IsTensorValuation CoordinateSubspace tensor_valuations_form_cone)

/-- A sequence of cone elements satisfying the shift inequality yields a normalized cone element satisfying the corresponding stationary inequality. -/
theorem exists_normalized_cone_witness {M} [Mul M] [One M] {c : M → ℝ} {C}
    (hC : Cone c C) S T {l}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.filtrationUltralimit (Set.range fun W ↦ (l, T * W, 1, S * W))
    (fun r ↦ r.1 * p 0 r.2.1) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos := fun m U ↦ (hC.pointwise_bound _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) ↦ h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have hScale : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.joinVal p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) ↦ step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left hScale (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W ↦ by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : ThresholdClass}

noncomputable def ν (O : ThresholdClass) (B : (∀ v, Y v) → ℚ) (U : FiniteAlphabetTensor ℚ V) : ℝ :=
  (sInf {J : ℕ | IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem nu_le_of_approx {U : FiniteAlphabetTensor ℚ V} {J : ℕ} (h : IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

/-- The minimal diagonal overhead is attained by an approximation with a natural number of labels. -/
theorem exists_approx_attaining_nu (hB : Integral B) (h0 : B ≠ 0) (U : FiniteAlphabetTensor ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B)})
    ⟨_, IsAsymptoticApproxRestriction.of_tensor_restriction ((equality_tensor_integral _).tensorProductLocalFactorization hB) (TensorValuationExtension.HasDiagonalRestriction.card U.f h0)⟩⟩

/-- Collects the unit-weight tensor comparisons induced by asymptotic approximate restriction. -/
def approximationRelations (O : ThresholdClass) V [Fintype V] [DecidableEq V] :
    Set (ℝ × FiniteAlphabetTensor ℚ V × ℝ × FiniteAlphabetTensor ℚ V) :=
  {r | ∃ S T : FiniteAlphabetTensor ℚ V, IsAsymptoticApproxRestriction O S.f T.f ∧ r = (1, S, 1, T)}

/-- Diagonal overhead defines a tensor valuation respecting every asymptotic approximation relation. -/
theorem nu_is_subadditive_monotone (hB : Integral B) (h0 : B ≠ 0) :
    IsTensorValuation (ν O B) ∧
      ∀ r ∈ approximationRelations O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  have hD (j : ℕ) := (equality_tensor_integral (A := Fin j) (univ : Finset V)).tensorProductLocalFactorization hB
  have attain := exists_approx_attaining_nu (O := O) hB h0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro S T h
    obtain ⟨J, e, hT⟩ := attain T
    rw [e]
    exact nu_le_of_approx (.of_restriction_left (hD J) h hT)
  · intro A _ S T
    obtain ⟨J, eS, hS⟩ := attain (ofFiniteTensor S)
    obtain ⟨K, eT, hT⟩ := attain (ofFiniteTensor T)
    rw [eS, eT, ← Nat.cast_add]
    exact nu_le_of_approx (add_approx_restrictions hB h0 hS hT)
  · intro A _
    refine le_antisymm ?_ (by unfold ν; positivity)
    simpa using nu_le_of_approx (U := ofFiniteTensor (0 : (V → A) → ℚ)) (J := 0)
      (.of_tensor_restriction (hD 0) (zero_integral_restriction _).transportData)
  · rintro _ ⟨S, T, h, rfl⟩ U
    obtain ⟨J, e, hT⟩ := attain (T * U)
    rw [one_mul, one_mul, e]
    obtain ⟨q, hq, hU⟩ := exists_pos_nat_smul_integral U.f
    have hInv := SpectralResolution.smul (q : ℚ)⁻¹ ((q : ℚ) • U.f)
    rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hInv
    refine nu_le_of_approx (U := S * U) (.of_restriction_left (hD J)
      (.tensorProductLocalFactorization (.reductionChain_refl _) hInv) ?_)
    exact (h.tensorProductLocalFactorization _ hU).trans (hD J) (.of_restriction_left (hD J)
      (.tensorProductLocalFactorization (.reductionChain_refl _) (.smul _ U.f)) hT)

open Real Fin in
theorem exists_constrained_spectral_point {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬IsAsymptoticApproxRestriction O S T) :
    ∃ φ : FiniteAlphabetTensor ℚ V → ℝ, CoordinateSubspace φ ∧ φ (ofFiniteTensor T) < φ (ofFiniteTensor S) ∧
      ∀ S' T' : FiniteAlphabetTensor ℚ V, IsAsymptoticApproxRestriction O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (IsAsymptoticApproxRestriction.of_subexponential_block_overhead hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (tensor_valuations_form_cone (K := ℚ) (V := V)).restrictToDigitInterval (approximationRelations O V)
  have hν m := nu_is_subadditive_monotone (O := O) (hT.approx_tensor_pow m) (tensor_power_ne_zero h0 m)
  obtain ⟨f, hf, f1, hshift⟩ := exists_normalized_cone_witness hC (ofFiniteTensor S) (ofFiniteTensor T) (exp_pos η).le
    (fun m ↦ exp (-(η * m)) • fun W ↦ ν O (approx_tensor_pow m T) (ofFiniteTensor (approx_tensor_pow m S) * W))
    (fun m ↦ hC.smul _ (hC.tr _ (hν m) _) _ (exp_pos _).le) (fun m ↦ by
      obtain ⟨J, e, happrox⟩ := exists_approx_attaining_nu (O := O) (hT.approx_tensor_pow (m + 1)) (tensor_power_ne_zero h0 (m + 1))
        (ofFiniteTensor (approx_tensor_pow (m + 1) S))
      have hlt := lt_of_not_ge fun hle ↦ hno (m + 1) J m.succ_pos hle happrox
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), e, exp_neg]
      rw [inv_mul_eq_div, one_le_div (exp_pos _)]
      exact hlt.le) fun m W ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      obtain ⟨J, e, hApprox⟩ := exists_approx_attaining_nu (O := O) (hT.approx_tensor_pow m) (tensor_power_ne_zero h0 m) (ofFiniteTensor (approx_tensor_pow m S) * (ofFiniteTensor S * W))
      rw [e]
      have hI := (equality_tensor_integral (A := Fin J) (univ : Finset V)).tensorProductLocalFactorization
        (hT.approx_tensor_pow (m + 1))
      refine nu_le_of_approx (.of_restriction_left hI ?_ (.of_restriction_right hI (hApprox.tensorProductLocalFactorization T hT) ?_))
      · refine SpectralResolution.sub' (fun _ x ↦ ((tail x.1, x.1 0, x.2.2), x.2.1)) fun x ↦ ?_
        have hf (U W : FiniteAlphabetTensor ℚ V) : (U * W).f = tensorProductLocalFactorization U.f W.f := rfl
        simp only [hf, ofFiniteTensor, tensorProductLocalFactorization, approx_tensor_pow, prod_univ_succ, tail]
        ring
      · refine SpectralResolution.sub' (fun _ x ↦ (x.1.1, cons x.2 x.1.2)) fun x ↦ ?_
        dsimp [tensorProductLocalFactorization, approx_tensor_pow]
        rw [prod_univ_succ]
        simp only [cons_zero, cons_succ]
        ring
  obtain ⟨φ, hφ, hR⟩ := IsTensorValuation.finiteCoordinateSubmodule hf.1 f1 (insert (exp η, ofFiniteTensor T, 1, ofFiniteTensor S) (approximationRelations O V)) (by
    rintro r (rfl | hr) U
    · simpa using hshift U
    · exact hf.2 r hr U)
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := spectral_one_le_of_ne_zero hφ (U := ofFiniteTensor T) h0
  refine ⟨φ, hφ, ?_, fun S' T' h ↦ by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [add_one_lt_exp hη.ne']

end Shukta.OrderDual

namespace Shukta

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
variable {O : ThresholdClass} [Nonempty V]

theorem IsAsymptoticApproxRestriction.sum_restricts_direct_sum {ι} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, IsAsymptoticApproxRestriction O (S i) (T i)) : IsAsymptoticApproxRestriction O (∑ i, S i) (coordinateProduct T) :=
  OrderDual.approx_sum_from_direct_sum hT h

theorem TensorValuation.dist_bound_of_difference_entropy.le' {P} {F : TensorValuation P} (hF : F.dist_bound_of_difference_entropy O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : IsAsymptoticApproxRestriction O S T) y :
    F.val (placeTensor S y) ≤ F.val (placeTensor T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.entropyProfile_nonneg _
  obtain ⟨q, hq, hI⟩ := exists_pos_nat_smul_integral S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.flat_locus_smul_directions _) hI (smul_ne_zero hq' hS) y

open OrderDual TensorRestrictionTheory Real

theorem IsAsymptoticApproxRestriction.subexp_of_valuation_bounds {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.dist_bound_of_difference_entropy O → F.val (placeTensor S id) ≤ F.val (placeTensor T id)) : IsAsymptoticApproxRestriction O S T := by
  inhabit V
  by_contra hST
  obtain ⟨φ, hφ, hlt, hmono⟩ :=
    exists_constrained_spectral_point (hT.push id) (push_tensor_ne_zero h0 id) fun h' ↦
      hST ((h'.of_restriction_right hT (TensorValuationExtension.push_id_restricts T)).of_restriction_left hT
        (TensorValuationExtension.restricts_push_id S))
  obtain ⟨F, hF⟩ := TensorValuation.exists_valuation_log_spectrum hφ
  have hpos {U : FiniteAlphabetTensor ℚ V} (hU : U.f ≠ 0) :=
    zero_lt_one.trans_le (spectral_one_le_of_ne_zero hφ hU)
  have hRealizes : F.dist_bound_of_difference_entropy O := by
    intro W A B _ _ _ _ S T y _ _ hS _ hST
    rcases isEmpty_or_nonempty W with _ | _
    · rw [F.val_eq_zero_of_constant_placement S y isEmptyElim,
        F.val_eq_zero_of_constant_placement T y isEmptyElim]
    rw [hF, hF]
    exact log_le_log (hpos (push_tensor_ne_zero hS y)) (hmono _ _ (hST.push y))
  exact (not_le_of_gt (log_lt_log (hpos (push_tensor_ne_zero h0 id)) hlt))
    (by simpa only [hF] using h F hRealizes)

end Shukta

namespace Shukta.FourPointObstruction
open ValuationConstructions

variable {J : ℕ}

private theorem abs_weighted_int_sum_le {ι : Type} [Fintype ι] (s : Finset ι) (h : ι → ℕ) (t : ι → ℤ)
    {hi b : ℕ} {c : ℤ} (hc : ∀ j ∈ s, hi - (h j : ℤ) ≤ c)
    (ht : ∑ j, |t j| ≤ 2 ^ b) :
    |∑ j ∈ s, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j| ≤ (2 : ℝ) ^ c * 2 ^ b := by
  calc
    _ ≤ ∑ j ∈ s, (2 : ℝ) ^ c * |(t j : ℝ)| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j hj ↦ by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (hc j hj)) (abs_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _).trans
        (by exact_mod_cast ht)

private theorem split_dyadic_sum_by_exponent (h : Fin J → ℕ) (t : Fin J → ℤ) lo hi :
    (2 : ℝ) ^ hi * ∑ j, (t j : ℝ) / 2 ^ h j =
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j +
        2 ^ hi * ∑ j with h j = 0, (t j : ℝ) +
        ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j := by
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  split_ifs <;> first | omega | ring1 | (rw [‹h j = 0›]; ring1)

/-- A sufficiently accurate real dyadic approximation with bounded terms gives an integer decomposition in the prescribed exponent window. -/
theorem dyadic_window_of_real_approx {X : Type} {a : X → ℤ} {IsDiscriminantCoprimePrime : (X → ℤ) → Prop} (h0 : IsDiscriminantCoprimePrime 0)
    {J J' lo hi acc z b : ℕ}
    (hhi : 0 < hi) (t : Fin J → X → ℤ) (ht : ∀ j, IsDiscriminantCoprimePrime (t j)) (h : Fin J → ℕ) (Z : X → ℤ)
    (hb : ∀ x, |a x| ≤ 2 ^ b ∧ ∑ j, |t j x| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (shift_scale_tendsto_atTop : J ≤ J')
    (H : ∀ x, |(1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x| ≤
      1 / 2 ^ (hi + acc + 1)) :
    HasDyadicValuationApproximation a IsDiscriminantCoprimePrime J' lo hi acc z := by
  let s := univ.filter fun j ↦ 0 < h j ∧ h j ≤ hi + lo
  let carry x := Z x + ∑ j with h j = 0, t j x
  let E x := 2 ^ lo * (a x - 2 ^ hi * carry x) - ∑ j ∈ s, 2 ^ (hi + lo - h j) * t j x
  let e : s → Fin J' := Fin.castLE shift_scale_tendsto_atTop ∘ Subtype.val
  have he : Function.Injective e := (Fin.castLE_injective _).comp Subtype.val_injective
  let data := Function.extend e (fun j ↦ (t j, (hi : ℤ) - h j)) (fun _ ↦ (0, 0))
  refine ⟨fun j ↦ (data j).1, fun j ↦ (data j).2, E, carry, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have hi' := (mem_filter.1 i.2).2
      simpa [data, he.extend_apply] using And.intro (ht i) (show -(lo : ℤ) ≤ hi - (h i : ℤ) ∧ hi - (h i : ℤ) < hi by omega)
    · simp [data, Function.extend_apply' _ _ _ hj, h0, hhi]
  intro x
  let M := ∑ j ∈ s, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j x
  have hE : (E x : ℝ) / 2 ^ lo = a x - M - 2 ^ hi * (carry x : ℝ) := by
    have hs : ∀ j ∈ s, (2 : ℝ) ^ (hi + lo - h j) * t j x =
        2 ^ ((hi : ℤ) - h j) * t j x * 2 ^ lo := fun j hj ↦ by
      rw [mul_right_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2
      have := (mem_filter.1 hj).2
      omega
    rw [div_eq_iff (by positivity)]
    push_cast [E]
    rw [sum_congr rfl hs, ← sum_mul]
    dsimp only [M]
    ring
  have hp : (0 : ℝ) < 2 ^ hi := by positivity
  have hS := abs_weighted_int_sum_le (univ.filter fun j ↦ hi + lo < h j) h (fun j ↦ t j x)
    (hi := hi) (c := -(↑(acc + 1 + b) : ℤ)) (fun j hj ↦ by have := (mem_filter.1 hj).2; omega) (hb x).2
  rw [zpow_neg, zpow_natCast, ← one_div,
    show (1 : ℝ) / 2 ^ (acc + 1 + b) * 2 ^ b = 1 / 2 ^ (acc + 1) by field_simp; ring] at hS
  have hErr : |(E x : ℝ) / 2 ^ lo| ≤ 1 / 2 ^ acc := by
    rw [hE, show (1 : ℝ) / 2 ^ acc = 2 ^ hi * (1 / 2 ^ (hi + acc + 1)) + 1 / 2 ^ (acc + 1) by
      field_simp; ring]
    calc _ = |2 ^ hi * ((1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x) +
          ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j x| := by
          congr 1
          dsimp [M, carry]
          push_cast
          linear_combination split_dyadic_sum_by_exponent h (fun j ↦ t j x) lo hi -
            (a x : ℝ) * mul_one_div_cancel hp.ne'
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (H x) hp.le) hS)
  refine ⟨?_, ?_, ?_⟩
  · apply Rat.cast_injective (α := ℝ)
    push_cast
    calc
      (a x : ℝ) = M + (E x : ℝ) / 2 ^ lo + 2 ^ hi * (carry x : ℝ) := by linear_combination -hE
      _ = _ := by
        congr 2
        rw [show M = ∑ j : s, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j x from (sum_coe_sort _ _).symm]
        exact Fintype.sum_of_injective e he _ _ (fun j hj ↦ by simp [data, Function.extend_apply' _ _ _ hj])
          (fun i ↦ by simp [data, he.extend_apply])
  · rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact hErr
  have hM := abs_weighted_int_sum_le s h (fun j ↦ t j x)
    (hi := hi) (c := hi) (by omega) (hb x).2
  rw [zpow_natCast] at hM
  have hP : (1 : ℝ) ≤ 2 ^ hi := one_le_pow₀ one_le_two
  have hQ : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have hz' : (2 : ℝ) ^ b * 4 ≤ 2 ^ z := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two hz
  rw [hE] at hErr
  have e := hErr.trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
  suffices hw : |(carry x : ℝ)| ≤ 2 ^ z by exact_mod_cast hw
  obtain ⟨e1, e2⟩ := abs_le.1 e
  obtain ⟨a1, a2⟩ := abs_le.1 (show |(a x : ℝ)| ≤ 2 ^ b by exact_mod_cast (hb x).1)
  obtain ⟨m1, m2⟩ := abs_le.1 hM
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hQ),
    mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hz')]

theorem HasDyadicValuationApproximation.regroup_by_exponent {X} {a : X → ℤ} {IsDiscriminantCoprimePrime nextValidityPredicate : (X → ℤ) → Prop} {J lo hi acc z : ℕ}
    (hsum : ∀ (t : Fin J → X → ℤ) (s : Finset (Fin J)), (∀ j, IsDiscriminantCoprimePrime (t j)) → nextValidityPredicate (∑ j ∈ s, t j))
    (h : HasDyadicValuationApproximation a IsDiscriminantCoprimePrime J lo hi acc z) : HasDyadicValuationApproximation a nextValidityPredicate (lo + hi) lo hi acc z := by
  obtain ⟨t, h, E, Z, ht, H⟩ := h
  have hg : ∀ j, (h j + lo).toNat < lo + hi := fun j ↦ by have := (ht j).2; omega
  let g : Fin J → Fin (lo + hi) := fun j ↦ ⟨_, hg j⟩
  refine ⟨fun e ↦ ∑ j with g j = e, t j, fun e ↦ ((e : ℕ) : ℤ) - lo, E, Z,
    fun e ↦ ⟨hsum t _ fun j ↦ (ht j).1, by beta_reduce; omega, by beta_reduce; omega⟩,
    fun x ↦ ?_⟩
  obtain ⟨H1, H2, hcarry⟩ := H x
  refine ⟨?_, H2, hcarry⟩
  rw [H1]; congr 2
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_apply, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← (mem_filter.1 hj).2]; congr 2
  simp only [g]; have := (ht j).2.1; omega

end Shukta.FourPointObstruction
namespace Shukta.FourPointObstruction.FourCycleContraction

variable {Q X A B : Type}

/-- The indicator tensor enforcing equality across two specified pairs of four vertices. -/
def pairingTensor [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def coordinateCutSide [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => pairingTensor 0 1 2 3
  | false => pairingTensor 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

/-- The valuation of a pairing tensor is the sum of the paired distances times the logarithmic alphabet size. -/
theorem val_pairing_tensor_eq [Nonempty Q] (F : TensorValuation (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (placeTensor (pairingTensor (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : IntegrallyEquivalent (pairingTensor (Q := Q) a b c d)
      (tensorProductLocalFactorization (equalityTensor (A := Q) {a, b}) (equalityTensor (A := Q) {c, d})) :=
    ⟨IsIntegralRestriction.sub' (fun _ x ↦ (x, x)) fun x ↦ by grind [pairingTensor, tensorProductLocalFactorization, equalityTensor],
      IsIntegralRestriction.sub' (fun v z ↦ cond (r v) z.1 z.2) fun z ↦ by grind [pairingTensor, tensorProductLocalFactorization, equalityTensor]⟩
  rw [F.congr hE, F.mul _ _ _ (equality_tensor_ne_zero _) (equality_tensor_ne_zero _), F.equality_tensor_pair, F.equality_tensor_pair,
    add_mul]
  rfl

/-- Absence of a realizing four-point violation implies approximate restriction of the crossing pairing to the alternative pairings. -/
theorem approx_crossing_of_no_violation [Nonempty Q] {O : ThresholdClass} (h : ¬ HasFourPointViolation O) :
    IsAsymptoticApproxRestriction O (pairingTensor (Q := Q) 0 2 1 3) (coordinateProduct (coordinateCutSide (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : coordinateCutSide (Q := Q) true ≠ 0 := fun h ↦ by
    simpa [coordinateCutSide, pairingTensor] using congrFun h fun _ ↦ q
  refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds
    (Integral.coordinateProduct fun i x ↦ by
      cases i <;> simp only [coordinateCutSide, pairingTensor] <;>
        split <;> first | exact ⟨1, rfl⟩ | exact ⟨0, rfl⟩)
    ((IsIntegralRestriction.component_restricts_direct_sum coordinateCutSide true).transportData.target_ne_zero hs)
    fun F hF ↦ ?_
  have hle := not_lt.1 fun hlt ↦ h ⟨F, hF, hlt⟩
  rw [val_pairing_tensor_eq F ![true, false, true, false] (by decide)]
  refine (mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg _)).trans ?_
  rw [max_mul_of_nonneg _ _ (Real.log_natCast_nonneg _),
    ← val_pairing_tensor_eq F ![true, true, false, false] (by decide),
    ← val_pairing_tensor_eq F ![true, false, false, true] (by decide)]
  exact max_le (F.val_le_val_direct_sum coordinateCutSide id true)
    (F.val_le_val_direct_sum coordinateCutSide id false)

end

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  pairingTensor 0 1 2 3 (fun v ↦ (z v).1) * pairingTensor 0 3 1 2 fun v ↦ (z v).2

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem prod_pairing_tensor_eq {K} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, pairingTensor a b c d (fun v ↦ z v k) = pairingTensor (Q := K → Q) a b c d z := by
  simp [pairingTensor, prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
/-- A product of the two possible pairing tensors agrees with a reindexed four-cycle tensor. -/
theorem prod_pairings_eq_ring_reindex (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    tensorFamilyProd (X := fun _ _ ↦ Q) (fun k ↦ coordinateCutSide (ω k)) z =
      ring fun v ↦ Equiv.piEquivPiSubtypeProd (fun k ↦ ω k = true) (fun _ ↦ Q) (z v) := by
  rw [tensorFamilyProd, ← Fintype.prod_subtype_mul_prod_subtype (fun k ↦ ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← prod_pairing_tensor_eq]
  congr 1 <;> refine prod_congr rfl fun k _ ↦ ?_
  · simp only [k.2, coordinateCutSide]
  · simp only [Bool.eq_false_iff.2 k.2, coordinateCutSide]

open Equiv Fin in
/-- Sign transformations of products of pairing tensors admit cycle terms within the combined alphabet bit budget. -/
theorem exists_cycle_term_of_sign_action (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, IsBoundedCycleTerm (L * l) f ∧ ∀ x,
      applySignMatrices (X := fun _ ↦ X) T (tensorFamilyProd (X := fun _ _ ↦ Q) fun k ↦ coordinateCutSide (ω k)) x = f x := by
  let e := piEquivPiSubtypeProd (fun k ↦ ω k = true) (fun _ : Fin l ↦ Q)
  let A := {k // ω k = true} → Q
  let B := {k // ¬ω k = true} → Q
  let C v x (a : A) (b : B) := T v x (e.symm (a, b))
  refine ⟨contractTensorWithCovector C, cycle_term_of_card_bounds C
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_
    (by simp [A, hQ, ← pow_mul]) (by simp [B, hQ, ← pow_mul]), fun x ↦ ?_⟩
  · rw [← mul_add, ← Fintype.card_sum, Fintype.card_congr (sumCompl fun k ↦ ω k = true), Fintype.card_fin]
  let g (p : A × A × B × B) :=
    ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)]
  rw [applySignMatrices, apply_local_matrices_eq_sum_of_inj _ _ x (fun p v ↦ e.symm (g p v))
    (fun p p' h ↦ ?_) fun y _ hy ↦ ?_]
  · simp [A, B, e, C, g, prod_pairings_eq_ring_reindex, ring, pairingTensor, contractTensorWithCovector,
      Fintype.sum_prod_type, prod_univ_four, mul_assoc]
  · have hg : g p = g p' := funext fun v ↦ e.symm.injective (congrFun h v)
    clear h
    simp_all [g, funext_iff, forall_fin_succ, Prod.ext_iff]
  · let y' v := e (y v)
    have hr : ring y' ≠ 0 := (prod_pairings_eq_ring_reindex ω y) ▸ hy
    refine ⟨((y' 0).1, (y' 2).1, (y' 0).2, (y' 1).2), funext fun v ↦ e.injective ?_⟩
    change e (e.symm _) = y' v
    rw [apply_symm_apply]
    simp [ring, pairingTensor] at hr
    fin_cases v <;> simp_all [g, Prod.ext_iff]

/-- A dyadic sign approximation of pairing tensor powers yields a four-cycle approximation with controlled bit budget. -/
theorem cycle_approx_of_dyadic_approx (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : HasDyadicSignApprox θ acc J (approx_tensor_pow l (pairingTensor (Q := Q) 0 2 1 3)) (approx_tensor_pow l (coordinateProduct (coordinateCutSide (Q := Q))))) :
    HasCycleApproximation (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) ↦
    exists_cycle_term_of_sign_action (X := Fin l → Q) hQ p.2 fun v x y ↦ A p.1 v x fun k ↦ ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p ↦ hh p.1, Z, by simp, hf, fun x ↦ ?_⟩
  have hS : ((approx_tensor_pow l (pairingTensor (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (endpointFactorization x : ℝ) := by
    rw [approx_tensor_pow, prod_pairing_tensor_eq]
    simp only [pairingTensor, endpointFactorization]; split_ifs <;> simp_all
  have hD : approx_tensor_pow l (coordinateProduct (coordinateCutSide (Q := Q))) =
      ∑ ω : Fin l → Bool, tensorFamilyProd fun k ↦ tensorDirectSummand coordinateCutSide (ω k) := by
    funext z
    simp only [approx_tensor_pow, tensorFamilyProd, tensor_direct_sum_eq_sum, Finset.sum_apply]
    exact Fintype.prod_sum _
  have hT (j : Fin J) : applySignMatrices (A j) (approx_tensor_pow l (coordinateProduct coordinateCutSide)) x =
      ∑ ω, (f (j, ω) x : ℚ) := by
    rw [applySignMatrices, hD, apply_local_matrices_sum, Finset.sum_apply]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [apply_local_matrices_on_support _ (fun v (y : Fin l → Q) k ↦ (⟨ω k, y k⟩ : Σ _ : Bool, Q))
      (fun v y y' hy ↦ funext fun k ↦ by simpa using congrFun hy k) fun z hz v ↦ ?_]
    · refine Eq.trans ?_ (hfx (j, ω) x)
      simp only [tensorFamilyProd, tensor_summand_apply_mk]
      rfl
    · rw [tensorFamilyProd, prod_ne_zero_iff] at hz
      choose y hy using fun k ↦ mem_mk_range_of_summand_ne_zero (hz k (mem_univ _)) v
      exact ⟨y, funext hy⟩
  simpa [hS, hT, Fintype.sum_prod_type, sum_div] using hA x

end Shukta.FourPointObstruction.FourCycleContraction
end
@[expose] public section

open Finset hiding card_fin
open Filter Topology
open Nat (cast_pow le_ceil cast_sub)
open Shukta.SpectralResolution (sub')
open Fintype (card card_fin card_fun)
open Prod (fst snd)
open Function (ne_iff)
open Sum (inl elim)
open Real (log exp log_pow exp_le_exp log_nonneg exp_add log_pos log_le_log exp_nat_mul exp_log exp_pos log_natCast_nonneg log_mul log_exp log_div add_one_le_exp rpow_def_of_pos tendsto_pow_log_div_mul_add_atTop rpow_natCast pow_div_factorial_le_exp one_le_exp log_prod log_le_sub_one_of_pos log_le_iff_le_exp le_log_iff_exp_le le_exp_log exp_sum exp_neg)

namespace Shukta.FourPointObstruction.FourCycleContraction
open ValuationConstructions

private theorem sum_pi_fin_four_eq {β : Fin 4 → Type} [∀ e, Fintype (β e)]
    (f : β 0 → β 1 → β 2 → β 3 → ℤ) :
    ∑ y : ∀ e, β e, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  iterate 4
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ => ?_
  aesop

/-- A four-cycle sign contraction admits the graph representation with the corresponding pair of edge bit widths. -/
theorem cycle_contract_has_graph_form {X : Type} {p q : ℕ}
    (T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ q) → SignType) :
    HasGraphSignContraction (CellLeg := fun _ => X) cycleIncidence ![p, p, q, q] (contractTensorWithCovector T) := by
  refine ⟨fun v x y => T v x (![y 0, y 0, y 1, y 1] v) (![y 2, y 3, y 3, y 2] v),
    fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · simp [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · simp [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · simp [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · simp [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp [Fin.prod_univ_four]
    exact (sum_pi_fin_four_eq (β := fun e => Fin (2 ^ ![p, p, q, q] e)) fun a b c d =>
      (T 0 (x 0) a c : ℤ) * T 1 (x 1) a d * T 2 (x 2) b d * T 3 (x 3) b c).symm

end Shukta.FourPointObstruction.FourCycleContraction

namespace Shukta
open FourPointObstruction.FourCycleContraction

private theorem exp_neg_le_inv_pow_two {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    exp (-x) ≤ 1 / 2 ^ k := by
  have h2 := log_le_sub_one_of_pos two_pos
  rw [one_div, ← exp_log two_pos, ← exp_nat_mul, ← exp_neg,
    exp_le_exp]
  nlinarith

/-- Without a realizing four-point violation, cycle approximations exist with subexponential term count and arbitrarily small exponential error. -/
theorem cycle_approx_of_no_four_point_violation {O : ThresholdClass} (h : ¬ HasFourPointViolation O) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ exp (η * n) ∧ HasFourCycleTensorApproximation n J θ (exp (-C * n)) := by
  obtain ⟨L, hFirstWitness, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ log 2 ≤ η / 3 * L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (3 * log 2 / η)
    rw [div_le_iff₀ hη] at hL
    exact ⟨L + 1, by omega, by grind⟩
  haveI : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  have hRateThirdPos : 0 < η / 3 := by positivity
  refine ((ThresholdClass.HasLiftThreshold.scaleFiltration (approx_crossing_of_no_violation (Q := Fin (2 ^ L)) h _ hRateThirdPos) (K := 2 * L)
    (by bound)).exceptional_bound_of_comparison (O.eventually_ge_constant_threshold (4 ^ L / (η / 3)))).mono fun C hC n hp θ => ?_
  obtain ⟨⟨hScaledComparison, hl⟩, hn⟩ := hp
  have hLatBound : L ≤ n := by exact_mod_cast (by nlinarith : (L : ℝ) ≤ n)
  have hr := Nat.mod_lt n (by omega : 0 < L)
  have hdm := Nat.div_add_mod n L
  have hLogCardSupportLe := Nat.div_pos hLatBound (by omega)
  generalize n / L = l at hdm hLogCardSupportLe
  generalize n % L = r at hdm hr
  have hBlockBitsLe : L * l ≤ n := by omega
  have hnl : n ≤ 2 * L * l := by nlinarith
  obtain ⟨J, shift_scale_tendsto_atTop, hA⟩ := hl l (by exact_mod_cast hnl) θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) := Fintype.equivOfCardEq (by
    simp 
    rw [← pow_mul, ← pow_add, hdm])
  obtain ⟨J', hJ', hI⟩ := ((cycle_approx_of_dyadic_approx (card_fin _) hA).zeroPadBits e).exists_standard_cycle_approx hBlockBitsLe
  have hBlockBitsRealLe : (L : ℝ) * l ≤ n := by aesop
  have hln : (l : ℝ) ≤ n := by nlinarith [(by exact_mod_cast hFirstWitness : (1 : ℝ) ≤ L)]
  rw [div_le_iff₀ hRateThirdPos, mul_comm] at hn
  refine ⟨J', hJ'.trans ?_, hI.mono (exp_le_exp.2 ?_)⟩
  · have hE : exp (η * n) =
        exp (η / 3 * n) * exp (η / 3 * n) * exp (η / 3 * n) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    rw [hE, card_fin]
    push_cast
    gcongr
    · exact shift_scale_tendsto_atTop.trans (exp_le_exp.2 (by gcongr))
    · rw [← exp_log two_pos, ← exp_nat_mul, exp_le_exp]
      nlinarith
    · calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, pow_mul']
                                           norm_num
        _ ≤ 4 ^ L := by bound
        _ ≤ _ := by linarith [add_one_le_exp (η / 3 * n)]
  · have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnl : (n : ℝ) ≤ 2 * L * l)
      (by linarith : (0 : ℝ) ≤ C)
    linarith

/-- A tensor approximation obstruction yields a four-point violation for unrestricted thresholds. -/
theorem HasTensorApproximationObstruction.implies_four_point_violation (h : HasTensorApproximationObstruction) : HasFourPointViolation ThresholdClass.allThresholds := by
  by_contra hT
  obtain ⟨δ, C, hδ, hf⟩ := h
  obtain ⟨n₀, -, H⟩ := cycle_approx_of_no_four_point_violation hT (η := δ * log 2) (mul_pos hδ (log_pos one_lt_two))
  obtain ⟨N, hN, hN'⟩ :=
    (hf.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, shift_scale_tendsto_atTop, hI⟩ := H (2 * C + 1) (by simp) N
    ((le_ceil _).trans (by simp_all)) (1 / 2 ^ (C * N))
  refine hN J (shift_scale_tendsto_atTop.trans_eq ?_) (hI.mono ?_)
  · rw [rpow_def_of_pos two_pos]
    ring_nf
  · rw [neg_mul]
    exact exp_neg_le_inv_pow_two (by grind)

namespace FourPointObstruction
open ValuationConstructions

/-- The threshold class with growth bounded above by a constant multiple of the cube. -/
abbrev cubicThresholds : ThresholdClass := ThresholdClass.polynomialThresholds 3 (by norm_num)

/-- Absence of a four-point violation for cubic thresholds yields the required uniform cycle decomposition bound. -/
theorem cycle_bound_of_no_cubic_violation (h : ¬ HasFourPointViolation cubicThresholds) : HasFourCycleDyadicApproximation := by
  intro ρ hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := cycle_approx_of_no_four_point_violation h (η := log 2 / (2 * ρ))
    (div_pos (log_pos one_lt_two) (by positivity))
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have hBlockScaleLeN : ρ ≤ n := le_trans (by nlinarith [Nat.one_le_pow 3 (C + C') (by omega)]) hn
  have hq := Nat.div_pos hBlockScaleLeN hρ
  have hnq : n ≤ 2 * ρ * (n / ρ) := by nlinarith [Nat.lt_mul_div_succ n hρ]
  have hMajorantConstantLower : (1 : ℝ) ≤ C := by simp_all
  have hRealCprimeGeOne : (1 : ℝ) ≤ C' := by simp_all
  have hn' : ((8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 : ℕ) ≤ (n : ℝ) := by gcongr
  push_cast at hn'
  have hf : f (C + C' + 1) ≤ n := by
    calc f _ ≤ a * (C + C' + 1) ^ 3 := by grind
      _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by bound
      _ ≤ n := by nlinarith [pow_pos (by linarith : (0 : ℝ) < C + C') 3]
  obtain ⟨J, hJ, hI⟩ := H _ (by linarith) n hf (1 / 2 ^ (C' * n))
  have hn1 : (1 : ℝ) ≤ n := by bound
  replace hJ : J ≤ 2 ^ (n / ρ) := by
    have : exp (log 2 / (2 * ρ) * n) ≤ (2 : ℝ) ^ (n / ρ) := by
      rw [← rpow_natCast, rpow_def_of_pos two_pos, exp_le_exp,
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq : (n : ℝ) ≤ 2 * ρ * ↑(n / ρ))
        (log_pos one_lt_two).le
      nlinarith
    exact_mod_cast hJ.trans this
  obtain ⟨t, Z, hZ⟩ := hI.mono (acc' := 1 / 2 ^ (C' * n + C * n + 1))
    (by rw [neg_mul]
        exact exp_neg_le_inv_pow_two (by grind))
  refine dyadic_window_of_real_approx (b := 3 * n)
    ⟨0, n.zero_le, fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩
    (Nat.mul_pos (by omega) (by omega)) (fun j => contractTensorWithCovector (t j).table)
    (fun j => ⟨_, (t j).hp, cycle_contract_has_graph_form _⟩)
    (fun j => (t j).h) Z (fun x => ⟨?_, ?_⟩) (by nlinarith) (by omega) hJ
    (fun x => by simpa only [term_eq_contraction_sum] using hZ x)
  · unfold fourCycleDiagonalIndicator
    split_ifs <;> simp [one_le_pow₀]
  · calc _ ≤ ∑ _j : Fin J, (2 : ℤ) ^ (2 * n) := by
          refine sum_le_sum fun j _ => (abs_cycle_contract_le _ _).trans_eq ?_
          simp [card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp]
          push_cast
          ring
      _ ≤ 2 ^ n * 2 ^ (2 * n) := by
          rw [sum_const, card_univ, card_fin, nsmul_eq_mul]
          gcongr
          exact_mod_cast hJ.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_self n ρ))
      _ = 2 ^ (3 * n) := by ring

end FourPointObstruction

end Shukta

namespace Shukta.FourPointObstruction.TranslationReduction

open TensorRestrictionTheory ValuationConstructions

variable {k D : ℕ}

/-- A uniform nontrivial character bound gives a lower bound on the number of translated edges crossing each cut. -/
private theorem edge_expansion_of_character_bound (g : Fin D → BinaryCube k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, walshCharacterMatrix ℝ k ξ (g p) ≤ D)
    (S : BinaryCube k → Prop) [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : BinaryCube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨c, hc0, hc⟩ := fourierExpansion fun u => if S u then (1 : ℝ) else 0
  have key (g : BinaryCube k) : ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * walshCharacterMatrix ℝ k ξ g) := by
    obtain ⟨f, hf⟩ : ∃ f : BinaryCube k → ℝ, ∀ u, f u = if S u then 1 else 0 := by aesop
    have key u : (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
        f u + f (u + g) - 2 * (f u * f (u + g)) := by
      grind
    rw [sum_congr rfl fun u _ => key u, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      show ∑ u, f (u + g) = ∑ u, f u from Equiv.sum_comp (Equiv.addRight g) f, ← conv c g]
    simp [hf, sum_boole]
    grind
  have h : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
    have hs0 : c 0 * 2 ^ k = (#{u | S u} : ℝ) := by simpa using hc0
    have hP : (2 : ℝ) ^ k * ∑ ξ, c ξ ^ 2 = #{u | S u} := by
      have h := key 0
      simp [cube_character_comm _ (0 : BinaryCube k), cube_character_zero_left] at h
      linarith
    have hb : 2 * ∑ p, ∑ ξ, c ξ ^ 2 * walshCharacterMatrix ℝ k ξ (g p) ≤ D * ∑ ξ, c ξ ^ 2 + D * c 0 ^ 2 := by
      rw [sum_comm, mul_sum]
      calc _ ≤ ∑ ξ, (D * c ξ ^ 2 + if ξ = 0 then D * c 0 ^ 2 else 0) := sum_le_sum fun ξ _ => ?_
        _ = _ := by rw [sum_add_distrib, ← mul_sum]
                    simp
      by_cases h : ξ = 0
      · subst h
        simp [cube_character_zero_left]
        nlinarith
      · have := mul_le_mul_of_nonneg_left (hg ξ h) (sq_nonneg (c ξ))
        simp [h, if_false, ← mul_sum]
        linarith
    rw [sum_congr rfl fun p _ => key (g p), sum_sub_distrib, sum_const, card_univ,
      card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    linear_combination (2 ^ k : ℝ) ^ 2 * hb + (D * 2 ^ k : ℝ) * hP +
      (D * (#{u | S u} + c 0 * 2 ^ k) : ℝ) * hs0
  have hN : (2 : ℝ) ^ k = #{u | S u} + #{u | ¬ S u} := by
    norm_cast
    rw [card_filter_add_card_filter_not]
    simp
  have hC : (#{p : BinaryCube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} : ℝ) =
      ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp
  rw [hN, add_sub_cancel_left] at h
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [hC]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ k)
  rw [hN]
  linear_combination 2 * h + (D * #{u | S u} : ℝ) * min_le_right (#{u | S u} : ℝ) #{u | ¬ S u} +
    (D * #{u | ¬ S u} : ℝ) * min_le_left (#{u | S u} : ℝ) #{u | ¬ S u}

/-- A nonempty set invariant under every translation of a positive-degree expanding family contains every point. -/
theorem invariant_of_expanding_translations (hD : 0 < D) {g : Fin D → Fin k → BinaryResidueField}
    (hg : ∀ (S : (Fin k → BinaryResidueField) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → BinaryResidueField) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → BinaryResidueField) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → BinaryResidueField) (hu : S u) :
    S v := by
  classical
  by_contra statusFlagWeight
  have h := hg S
  have h0 : #{p : (Fin k → BinaryResidueField) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} = 0 := by simpa
  rw [h0] at h
  exact (Nat.mul_pos hD (lt_min (card_pos.2 ⟨u, by simpa⟩) (card_pos.2 ⟨v, by simpa⟩))).not_ge h


/-- Without four-point violations, domination on every cut implies domination of weighted distance sums for realizing tensor valuations. -/
theorem weighted_dist_le_of_cut_domination {O : ThresholdClass} (h : ¬ HasFourPointViolation O) {V E E' : Type} [Fintype V] [Fintype E]
    [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : TensorValuation V) (hF : F.dist_bound_of_difference_entropy O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.false (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.false (en' e false)⟩
    simp
  have : Inhabited V := ⟨o⟩
  set G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2 with hG
  have key := TensorRestrictionTheory.nonneg_of_cut_nonneg_of_similarity
    { toFun := fun D => ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
      map_add' := fun D D' => by simp [mul_add, sum_add_distrib]
                                 ring
      map_smul' := fun c D => by simp [mul_sub, mul_sum, mul_left_comm c] } (fun S => by
      simpa [sum_filter] using hc S) _ G rfl
    (fun u v => by simp [hG]
                   linarith [F.valuation_dist_triangle u o v, F.tensor_distance_comm o v])
    (fun u v => by simp [hG, F.tensor_distance_comm u v]
                   ring)
    (fun u v w => by
      simp [hG]
      rcases le_max_iff.1 (not_lt.1 fun hc => h ⟨F.pullbackTensorValuation ![u, v, w, o], hF.pullbackTensorValuation _,
        by simp_all⟩ : F.d u w + F.d v o ≤ max (F.d u v + F.d w o) (F.d u o + F.d v w)) with h1 | h1 <;>
        [left; right] <;> linarith)
  have hd : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    simp [hG, TensorValuation.tensor_distance_self]
    ring
  rw [hd] at key
  simp_all


variable {V P Y Y' : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [Fintype Y'] {CellLeg : V → Type} {en : P → Bool → V}

/-- An integer tensor is a sum over edge assignments of products of sign factors depending only on incident edge labels. -/
def HasLocalSignRepresentation (en : P → Bool → V) (Y : Type) [Fintype Y] (t : (∀ v, CellLeg v) → ℤ) : Prop :=
  ∃ A : ∀ v, CellLeg v → (P → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : P → Y, ∏ v, (A v (x v) y : ℤ)

omit [DecidableEq V] in
theorem HasLocalSignRepresentation.change_alphabet_of_card_eq {t : (∀ v, CellLeg v) → ℤ} (h : HasLocalSignRepresentation en Y t)
    (hY : card Y' = card Y) : HasLocalSignRepresentation en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  let e : Y' ≃ Y := Fintype.equivOfCardEq hY
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp =>
    congrArg e (hy p hp), fun x =>
    (ht x).trans (Fintype.sum_equiv ((Equiv.refl P).arrowCongr e) _ _ fun _ => rfl).symm⟩

omit [DecidableEq V] in
/-- On a connected graph, a sum of local sign representations is represented by adjoining the summand index to every edge alphabet. -/
theorem sum_local_sign_of_connected {N : Type} [Fintype N] [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t : N → (∀ v, CellLeg v) → ℤ} (ht : ∀ c, HasLocalSignRepresentation en Y (t c)) : HasLocalSignRepresentation en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  obtain ⟨p₀⟩ := ‹Nonempty P›
  choose q b hq using fun v => hc (fun u => ∃ p b, en p b = u)
    (fun p => ⟨fun _ => ⟨p, true, rfl⟩, fun _ => ⟨p, false, rfl⟩⟩) _ v ⟨p₀, false, rfl⟩
  let B : ∀ v, CellLeg v → (P → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (q v)).2 then A (y (q v)).2 v x (fst ∘ y) else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · simp only [B, hy _ ⟨_, hq v⟩]
    grind
  simp [ht, ← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun a p => (a.2 p, a.1)) (fun a a' h => Prod.ext
    (congrArg snd (congrFun h p₀)) (funext fun p => congrArg fst (congrFun h p))) _ _
    (fun z hz => ?_) fun a => prod_congr rfl fun v _ => by grind
  by_contra h0
  have statusFlagWeight : ∀ v p, (∃ b, en p b = v) → (z p).2 = (z (q v)).2 := fun v => by_contra fun hn =>
    prod_ne_zero_iff.1 h0 v (mem_univ _) (by simp only [B, if_neg hn, SignType.coe_zero])
  exact hz ⟨((z p₀).2, fst ∘ z), funext fun p =>
    Prod.ext rfl (((fun u => hc (fun u => (z (q u)).2 = (z p₀).2)
    (fun p => by rw [← statusFlagWeight _ p ⟨false, rfl⟩, ← statusFlagWeight _ p ⟨true, rfl⟩]) _ u (statusFlagWeight _ p₀ ⟨false, rfl⟩).symm) (en p false)).symm.trans (statusFlagWeight _ p ⟨false, rfl⟩).symm)⟩

/-- The type of edge endpoints incident to a given vertex. -/
abbrev IncidentHalfEdge (en : P → Bool → V) (v : V) : Type := {q : P × Bool // en q.1 q.2 = v}

/-- The tensor requiring the two incident half-edge labels of every edge to agree. -/
def incidenceTensor (en : P → Bool → V) (Y : Type) [DecidableEq Y] (z : ∀ v, IncidentHalfEdge en v → Y) : ℚ :=
  if ∀ p, z (en p false) ⟨(p, false), rfl⟩ = z (en p true) ⟨(p, true), rfl⟩ then 1 else 0

variable [DecidableEq Y]

theorem graph_tensor_restricts_incidence : IsIntegralRestriction (graphTensor en fun _ => Y) (incidenceTensor en Y) :=
  IsIntegralRestriction.sub' (fun _ a q => a q.1.1) fun _ => rfl

/-- A sign transformation of an incidence tensor power gives a local sign representation over the corresponding word alphabet. -/
theorem exists_local_sign_of_incidence_pow {X : V → Type} {n : ℕ}
    (A : ∀ v, X v → (Fin n → IncidentHalfEdge en v → Y) → SignType) (r : ∀ v, CellLeg v → X v) :
    ∃ t : (∀ v, CellLeg v) → ℤ, HasLocalSignRepresentation en (Fin n → Y) t ∧
      ∀ x, applySignMatrices A (approx_tensor_pow n (incidenceTensor en Y)) (fun v => r v (x v)) = t x := by
  classical
  let e : (P → Fin n → Y) → ∀ v, Fin n → IncidentHalfEdge en v → Y := by aesop
  refine ⟨fun x => ∑ y, ∏ v, (A v (r v (x v)) (e y v) : ℤ), ⟨fun v x y => A v (r v x) (e y v),
    fun v x y y' hy => congrArg (A v (r v x)) (funext fun i => funext fun q =>
      congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i), fun _ => rfl⟩, fun x => ?_⟩
  push_cast
  refine (Fintype.sum_of_injective e (fun y y' h => funext fun p => funext fun i =>
    congrFun (congrFun (congrFun h (en p false)) i) ⟨(p, false), rfl⟩) _ _ (fun z hz => ?_)
    fun y => ?_).symm
  · by_contra h0
    have hz' :=
      fun i p => by_contra fun hn =>
        prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) i (mem_univ _) (if_neg fun h => hn (h p))
    exact hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, funext fun v => funext fun i =>
      funext fun ⟨⟨p, b⟩, hq⟩ => by subst hq
                                    cases b
                                    exacts [rfl, hz' i p]⟩
  · simp [approx_tensor_pow, incidenceTensor, e]


def transportByMap (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem permutation_restricts_graph_tensor (π : Equiv.Perm V) :
    IsIntegralRestriction (transportByMap π Y) (graphTensor (fun v b => cond b (π v) v) fun _ => Y) := by
  refine IsIntegralRestriction.subtractProfiles (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [transportByMap, graphTensor, if_pos, Int.cast_ite, Int.cast_one, Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  grind

omit [DecidableEq V] [Fintype Y] in
theorem permutation_tensor_pow_apply (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    approx_tensor_pow n (transportByMap π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = transportByMap π W x := by
  simp [approx_tensor_pow, transportByMap, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by simp_all⟩

omit [DecidableEq V] in
theorem permutation_cut_le_twice_min (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v statusFlagWeight => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · grind
    omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp [not_iff_not] at h2
  omega

end Shukta.FourPointObstruction.TranslationReduction

namespace Shukta

namespace FourPointObstruction
open ValuationConstructions TranslationReduction

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

/-- Approximation with cubic thresholds yields uniform exponent-window decompositions of permutation tensors for sufficiently large powers. -/
private theorem permutation_window_of_cubic_approx
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : IsAsymptoticApproxRestriction cubicThresholds (transportByMap π (Fin (2 ^ β))) (incidenceTensor en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      HasDyadicValuationApproximation (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (HasGraphSignContraction en fun _ => (l + 1) * n)
        ((C + C' + (l * card P + 3)) * n) ((C + (l * card P + 3)) * n)
        (C' * n) (C * n) ((l * card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (log 2) (log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hCardNatPos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hC1 : (1 : ℝ) ≤ C := by simp_all
  have hC'0 : (0 : ℝ) ≤ C' := by positivity
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by linarith
  have hCompatibleFiltrationPair : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by gcongr
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right (le_ceil c) (by positivity : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3)]
  obtain ⟨J, hJ, A, hh, Z, hA⟩ := H _ hK n hCompatibleFiltrationPair (1 / 2 ^ (C' * n))
  rw [mul_comm, exp_nat_mul, exp_log two_pos] at hJ
  have hacc : exp (-(2 * ((C : ℝ) + C')) * n) ≤ 1 / 2 ^ (C' * n + C * n + 1) := by
    rw [neg_mul]
    exact exp_neg_le_inv_pow_two (by push_cast
                                     nlinarith [(by simpa : (1 : ℝ) ≤ n)])
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => exists_local_sign_of_incidence_pow (en := en) (A j) r
  rw [add_right_comm C C', add_mul _ C']
  refine HasDyadicValuationApproximation.regroup_by_exponent (IsDiscriminantCoprimePrime := HasGraphSignContraction en fun _ => l * n) (fun t s ht => ?_)
    (dyadic_window_of_real_approx (b := l * n * card P + n)
      ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩ (Nat.mul_pos hC' hCardNatPos) t
      (fun j => (ht j).change_alphabet_of_card_eq (by simp [pow_mul]))
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) (by exact_mod_cast hJ)
      fun x => ?_)
  · rw [← Fintype.sum_ite_mem]
    exact (sum_local_sign_of_connected hc fun k => by
      split_ifs
      exacts [ht _, ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩]).change_alphabet_of_card_eq
        (by simp [pow_add, add_one_mul])
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * card P) :=
          sum_le_sum fun j _ => by
            obtain ⟨A, -, h⟩ := ht j
            rw [h x]
            refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans (by simp [← pow_mul]))
            rw [abs_prod]
            exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp
      _ ≤ 2 ^ n * 2 ^ (l * n * card P) := by
        rw [sum_const, card_univ, card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)
      _ = _ := by ring
  · have hx := (hA fun v => r v (x v)).trans hacc
    rw [permutation_tensor_pow_apply π e] at hx
    simp [ht', transportByMap] at hx
    split_ifs at hx ⊢ <;> simpa using hx

end

/-- Absence of a four-point violation for cubic thresholds implies the required expander-based permutation decomposition bound. -/
theorem expander_bound_of_no_cubic_violation (h : ¬ HasFourPointViolation cubicThresholds) : HasPermutationTensorApproximation := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := by simp
  obtain ⟨g, hg⟩ := TensorRestrictionTheory.small_bias_family a le_rfl
  replace hg := @edge_expansion_of_character_bound _ _ g (by simp_all)
  have hD : 0 < 4 ^ a := by positivity
  let en : (Fin (a * a) → BinaryResidueField) × Fin (4 ^ a) → Bool → Fin (a * a) → BinaryResidueField :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => permutation_window_of_cubic_approx (en := en) (β := 4 ^ a) (l := 4)
    (fun S hS => invariant_of_expanding_translations hD hg S fun u p => hS (u, p)) π (by
      refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds (fun z => by
        unfold incidenceTensor
        aesop)
        (fun h => by simpa [incidenceTensor] using congrFun h fun _ _ => 0) fun F hF => ?_
      have hc := weighted_dist_le_of_cut_domination h (fun v b => cond b (π v) v) en
        (fun _ => ((4 ^ a : ℕ) : ℝ)) (fun _ => 4) (fun S _ => ?_) F hF
      · have h1 := F.transportData (permutation_restricts_graph_tensor (Y := Fin (2 ^ 4 ^ a)) π).transportData id
        have h2 := F.transportData (graph_tensor_restricts_incidence (en := en) (Y := Fin (2 ^ 4))).transportData id
        rw [F.graphTensor] at h1 h2
        simp only [← sum_mul, ← mul_sum, id, card_fin, cast_pow, Nat.cast_ofNat, log_pow] at h1 h2 hc
        nlinarith [log_nonneg one_le_two]
      · simp 
        norm_cast
        have : 4 ^ a * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))} := hg S
        nlinarith [Nat.mul_le_mul_right (4 ^ a) (permutation_cut_le_twice_min π S)])
  let M := Submodule.span BinaryResidueField (Set.range g)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, Submodule.eq_top_iff'.2 fun v =>
    invariant_of_expanding_translations hD hg (· ∈ M)
      (fun u p => (M.add_mem_iff_left (Submodule.subset_span ⟨p, rfl⟩)).symm) 0 v M.zero_mem, le_rfl, univ.sup n₀,
    4 * card ((Fin (a * a) → BinaryResidueField) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end FourPointObstruction
open TensorDegeneration

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- Every polynomial degeneration yields a linear-size sum of local matrix transforms for each tensor power, preserving constant matrices away from one vertex. -/
theorem IsTensorDegeneration.exists_power_sum_local_actions (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, IsTensorDegeneration A e S T → approx_tensor_pow n S = ∑ j, applyLocalMatrices (B j) (approx_tensor_pow n T) :=
  ⟨degreeObjective A, fun n => ⟨fun j v a b => (if v = o then (rationalLagrangeBasis j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (chartTransformedFamily j), fun j v h a ha x y => by simp_all, fun S T h => funext fun x => by
      rw [Finset.sum_apply, tensor_power_interpolation_formula h n x]
      exact sum_congr rfl fun j _ => (scale_local_matrix_at_vertex o _ _ _ x).symm⟩⟩

theorem TensorValuation.inducedRankedMorphism {P : Type} (F : TensorValuation P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsTensorDegeneration A e S T) (y : V → P) : F.val (placeTensor S y) ≤ F.val (placeTensor T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.val_eq_zero_of_constant_placement S y isEmptyElim).le.trans (F.entropyProfile_nonneg _)
  obtain ⟨D, hD⟩ := IsTensorDegeneration.exists_power_sum_local_actions A e o
  refine le_of_nat_mul_le_add_log D (F.triple_valuation_exponent_nonneg y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, applyLocalMatrices (B j) (approx_tensor_pow n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.entropyProfile_nonneg _) (mul_nonneg (F.triple_valuation_exponent_nonneg y)
      (log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.comparison_bound_of_compatibility (fun j => applyLocalMatrices (B j) (approx_tensor_pow n T)) y (fun j _ => F.transportData ⟨B j, fun _ => rfl⟩ y) h0

/-- Copies the selected common label to another vertex while enforcing equality of the auxiliary labels on the original set. -/
def copyLabelWithEquality {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

/-- A polynomial degeneration implements common-label copying with an equality constraint using an enlarged equality alphabet. -/
theorem exists_copy_label_degeneration [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        IsTensorDegeneration A e (copyLabelWithEquality S q c T)
          (tensorProductLocalFactorization T (equalityTensor (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨localizedPolynomialMatrix (insert q S) (valuationEntryRealization _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v h a b => by grind [localizedPolynomialMatrix],
    fun T hT x i hi => ?_⟩
  rw [sum_action_with_equality_factor (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [copyLabelWithEquality, h0]
  rw [coeff_sum_tag_transfer_eq_indicator hq hs c x (hT _ h0) rfl hi]
  aesop

/-- Retains the tensor entry when the additional vertex records the common selected label and returns zero otherwise. -/
private def copyCommonLabel {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem log_two_mul_pow_add_one_le {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    log (2 * s * m ^ n + 1 : ℕ) ≤ log (2 * s + 1) + n * log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := by bound
  rw [← log_pow, ← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) ?_
  grind

section
variable {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (T : (∀ v, X v) → ℚ)
  (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
  (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
include hS hc hq

/-- The valuation of a copied-label tensor satisfies a bound using the enlarged equality alphabet from polynomial interpolation. -/
private theorem val_copy_label_le_with_overhead (h0 : copyCommonLabel S q c T ≠ 0) :
    F.val (placeTensor (copyCommonLabel S q c T) y) + (F.g fun v : S => y v) * log (card M) ≤
      F.val (placeTensor T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        log (2 * S.card * card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := exists_copy_label_degeneration (card M) S hS q hq fun v x => e (c v x)
  have hr : SpectralResolution (tensorProductLocalFactorization (copyCommonLabel S q c T) (equalityTensor (A := Fin (card M)) S))
      (copyLabelWithEquality S q (fun v x => e (c v x)) T) :=
    sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := by grind
      simp +contextual only [tensorProductLocalFactorization, copyCommonLabel, copyLabelWithEquality, equalityTensor, ite_true, EmbeddingLike.apply_eq_iff_eq]
      grind
  have h1 := F.mul _ _ y h0 (equality_tensor_ne_zero (A := Fin (card M)) S)
  have h2 := F.val_tensor_mul_le_add T (equalityTensor (A := Fin (2 * S.card * card M + 1)) (insert q S)) y
  rw [F.val_equality_tensor_finset, card_fin] at h1 h2
  linarith [F.transportData hr y, F.inducedRankedMorphism (hA T fun x hx u hu v h => congrArg e (hc x hx u hu v h)) y]

/-- Copying a common label to an additional vertex increases valuation by at most the placement weight increment times logarithmic alphabet size. -/
private theorem val_copy_label_add_log_card_le (h0 : copyCommonLabel S q c T ≠ 0) :
    F.val (placeTensor (copyCommonLabel S q c T) y) + (F.g fun v : S => y v) * log (card M) ≤
      F.val (placeTensor T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        log (card M) := by
  refine le_of_nat_mul_le_add_const
    (c := (F.g fun v : (insert q S : Finset V) => y v) * log (2 * S.card + 1)) fun n => ?_
  have hr : SpectralResolution (approx_tensor_pow n (copyCommonLabel S q c T))
      (copyCommonLabel S q (fun v x i => c v (x i)) (approx_tensor_pow n T)) :=
    sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp [approx_tensor_pow, copyCommonLabel, Fintype.prod_ite_zero, funext_iff]
      grind
  have h := val_copy_label_le_with_overhead F (approx_tensor_pow n T) y hS (c := fun v x i => c v (x i))
    (fun x hx u hu v h => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v h)
    hq (hr.target_ne_zero (tensor_power_ne_zero h0 n))
  have h3 := F.transportData hr y
  rw [card_fun, card_fin, cast_pow, log_pow, F.pow] at h
  rw [F.pow] at h3
  linarith [mul_le_mul_of_nonneg_left (log_two_mul_pow_add_one_le (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.triple_valuation_exponent_nonneg fun v : (insert q S : Finset V) => y v)]

end

/-- The valuation cost of copying a common label is bounded by the increase in placement weight times logarithmic alphabet size. -/
theorem TensorValuation.val_copy_label_le_increment {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (placeTensor (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (placeTensor T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (placeTensor (copyCommonLabel S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.g_le_of_range_subset fun _ ⟨v, h⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, h⟩
  by_cases h0 : copyCommonLabel S q c T = 0
  · rw [h0, F.zero]
    linarith [F.entropyProfile_nonneg (placeTensor T y), mul_nonneg (sub_nonneg.2 hg) (log_natCast_nonneg (card M))]
  obtain ⟨z, -⟩ := ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.transportData (SpectralResolution.subtractProfiles (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [copyCommonLabel, hT]
    simp [copyCommonLabel, show (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ _ from ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩]
  · linarith [val_copy_label_add_log_card_le F T y hS hc hq h0]

end Shukta

namespace Shukta.ShiftedLatticeFiltration

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : TensorValuation P) (T : M → (∀ v, X v) → ℚ) (y : V → P)

/-- Evaluates the placement weight on the vertices belonging to a specified finite subset. -/
noncomputable def placementWeightOn (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem placement_weight_on_univ : placementWeightOn F y univ = F.g y :=
  F.g_eq_of_range_eq (by aesop)

/-- Sums tensor entries over a common tag required only at the specified vertices. -/
def partiallyTaggedSum (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem tagged_sum_eq_of_matching {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : partiallyTaggedSum S T z = T m fun v => (z v).1 := (sum_eq_single m (fun b _ hb => if_neg fun h' => hb (let ⟨u, hu⟩ := hS; (h' u hu).symm.trans (h u hu))) (by simp)).trans (if_pos h)

theorem tagged_sum_eq_zero_of_mismatch {S : Finset V} {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (statusFlagWeight : v ∈ S) (h : (z u).2 ≠ (z v).2) : partiallyTaggedSum S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v statusFlagWeight).symm)

/-- Adding one tagged vertex costs at most the placement weight increment multiplied by the logarithmic tag cardinality. -/
theorem val_tagged_sum_insert_le {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (placeTensor (partiallyTaggedSum (insert q S) T) y) ≤
      F.val (placeTensor (partiallyTaggedSum S T) y) +
        (placementWeightOn F y (insert q S) - placementWeightOn F y S) * log (card M) := by
  refine le_trans ?_ (F.val_copy_label_le_increment (partiallyTaggedSum S T) y S hS (fun _ a => a.2)
    (fun x hx u hu v hv => by_contra fun h => hx (tagged_sum_eq_zero_of_mismatch T hu hv h)) q)
  refine F.transportData (sub' (fun _ a => (a, a.2)) fun x => ?_) y
  split_ifs with hq
  · grind [partiallyTaggedSum]
  · obtain ⟨u, hu, h⟩ := not_forall₂.1 hq
    exact tagged_sum_eq_zero_of_mismatch T (mem_insert_of_mem hu) (mem_insert_self q S) h

/-- Extending the tagged vertex set increases the valuation by at most the placement weight increment times logarithmic tag cardinality. -/
theorem val_tagged_sum_union_le {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (placeTensor (partiallyTaggedSum (B ∪ S) T) y) ≤
      F.val (placeTensor (partiallyTaggedSum S T) y) +
        (placementWeightOn F y (B ∪ S) - placementWeightOn F y S) * log (card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    linarith [val_tagged_sum_insert_le F T y (S := B ∪ S) (hS.mono subset_union_right) q]

/-- A product indexed by permutations can be recovered by restriction from a power of the universally tagged sum. -/
theorem permutation_terms_restrict_tagged_pow [Nonempty V] :
    SpectralResolution (tensorProductLocalFactorization (equalityTensor (A := Equiv.Perm M) univ) (tensorFamilyProd (X := fun _ : M => X) T))
      (tensorFamilyProd (X := fun (_ : M) v => X v × M) fun _ => partiallyTaggedSum univ T) := by
  refine sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [tensorProductLocalFactorization, tensorFamilyProd, equalityTensor]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [tagged_sum_eq_of_matching univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by grind]
    grind
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    exact (prod_eq_zero (mem_univ i) (tagged_sum_eq_zero_of_mismatch T (mem_univ u) (mem_univ v) hi)).symm

theorem mul_log_sub_le_log_factorial (N : ℕ) : N * log N - N ≤ log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have h := log_le_log (by positivity) (pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [log_div, log_pow, log_exp] at h
  · linarith
  all_goals positivity

/-- The universal tagged sum satisfies the component lower bound with a logarithmic cardinality correction reduced by one. -/
theorem le_val_tagged_sum_log_card_sub_one [Nonempty V] [Nonempty M] {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y)) :
    s + F.g y * (log (card M) - 1) ≤ F.val (placeTensor (partiallyTaggedSum univ T) y) := by
  have hT := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := ne_iff.1 (hT m)
  have key := F.transportData (permutation_terms_restrict_tagged_pow T) y
  rw [F.mul _ _ y (equality_tensor_ne_zero _) (tensor_family_prod_ne_zero hT), F.toActionUnit, F.tensorFamilyProd _ hT,
    F.tensorFamilyProd _ fun _ => (fun h0 => hx (by
    simpa [h0] using (tagged_sum_eq_of_matching univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)), Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at key
  have : (card M : ℝ) * s ≤ ∑ m, F.val (placeTensor (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (placeTensor (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < card M := by positivity
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (mul_log_sub_le_log_factorial (card M)) (F.triple_valuation_exponent_nonneg y)]

/-- A universally tagged product indexed by words restricts from the corresponding power of the tagged sum. -/
theorem tagged_prod_restricts_pow [Nonempty V] (n : ℕ) :
    SpectralResolution (partiallyTaggedSum univ fun w : Fin n → M => tensorFamilyProd (X := fun _ : Fin n => X) fun i => T (w i))
      (approx_tensor_pow n (partiallyTaggedSum univ T)) := by
  refine sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [tagged_sum_eq_of_matching univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (tagged_sum_eq_of_matching univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := ne_iff.1 hu
    rw [tagged_sum_eq_zero_of_mismatch _ (mem_univ u) (mem_univ v₀) hu]
    exact (prod_eq_zero (mem_univ i) (tagged_sum_eq_zero_of_mismatch T (mem_univ u) (mem_univ v₀) hi)).symm

/-- The universal tagged sum has valuation at least the common component bound plus the placement weight times logarithmic tag cardinality. -/
theorem le_val_tagged_sum_univ [Nonempty V] [Nonempty M] {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y)) :
    s + F.g y * log (card M) ≤ F.val (placeTensor (partiallyTaggedSum univ T) y) := by
  refine TensorDegeneration.le_of_nat_mul_le_add_const (c := F.g y) fun n => ?_
  have h1 := le_val_tagged_sum_log_card_sub_one F (fun w : Fin n → M => tensorFamilyProd (X := fun _ : Fin n => X) fun i => T (w i))
    y (s := n * s) fun w => ⟨tensor_family_prod_ne_zero fun i => (h (w i)).1, by
      rw [F.tensorFamilyProd _ fun i => (h (w i)).1]
      simpa using card_nsmul_le_sum univ (fun i => F.val (placeTensor (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.transportData (tagged_prod_restricts_pow T n) y
  rw [F.pow] at h2
  rw [card_fun, card_fin, cast_pow, log_pow] at h1
  linarith

/-- A common lower bound on component valuations increases by the selected placement weight times logarithmic tag cardinality in the tagged sum. -/
theorem le_val_partially_tagged_sum [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y)) :
    s + placementWeightOn F y S * Real.log (Fintype.card M) ≤ F.val (placeTensor (partiallyTaggedSum S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := val_tagged_sum_union_le F T y hS univ
  rw [union_eq_left.2 (subset_univ S), placement_weight_on_univ] at h1
  linarith [le_val_tagged_sum_univ F T y h]

end Shukta.ShiftedLatticeFiltration

namespace Shukta.ShiftedLatticeFiltration

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {P : Type}
  (F : TensorValuation P)

/-- Restricting a tensor to the lowest allowed total vertex weight cannot increase its valuation. -/
theorem val_min_weight_slice_le (φ : ∀ v, X v → ℕ) (e : ℕ) (T : (∀ v, X v) → ℚ)
    (h : ∀ x, T x ≠ 0 → e ≤ ∑ v, φ v (x v)) (y : V → P) :
    F.val (placeTensor (fun x => if ∑ v, φ v (x v) = e then T x else 0) y) ≤ F.val (placeTensor T y) := by
  classical
  refine F.inducedRankedMorphism (A := fun v a b => if b = a then Polynomial.X ^ φ v a else 0) (e := e)
    (fun x i hi => ?_) y
  rw [sum_eq_single x (fun z _ hz => ?_) (by simp)]
  · simp [↓reduceIte, prod_pow_eq_pow_sum, Polynomial.X_pow_mul, Polynomial.coeff_monomial]
    grind
  · obtain ⟨v, statusFlagWeight⟩ := ne_iff.mp hz
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (if_neg statusFlagWeight)) _

/-- Returns the initial or terminal vertex of a cyclically oriented triangle edge. -/
def triangleEndpoint (e : Fin 3) (b : Bool) : Fin 3 := if b then e + 1 else e

abbrev upperTriangularBound (m : ℕ) : (Fin 3 → Fin 3 → Fin (m + 1)) → ℚ := graphTensor triangleEndpoint fun _ => Fin (m + 1)

/-- Assigns a quadratic weight to the two incident labels at a triangle vertex. -/
def triangleVertexWeight (m : ℕ) (v : Fin 3) (a : Fin 3 → Fin (m + 1)) : ℕ :=
  (m - a v) ^ 2 + 2 * a v * a (v + 2)

theorem triangle_tensor_apply (m : ℕ) (z : Fin 3 → Fin 3 → Fin (m + 1)) :
    upperTriangularBound m z = if z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2 then 1 else 0 := by
  simp [graphTensor, Fin.forall_fin_succ, triangleEndpoint]

/-- On the triangle tensor support, the total vertex weight equals a constant plus the squared deviation of the label sum. -/
theorem triangle_weight_sum_eq_sq {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ((∑ v, triangleVertexWeight m v (z v) : ℕ) : ℤ) =
      2 * m ^ 2 + ((z 0 0 : ℕ) + (z 1 1 : ℕ) + (z 2 2 : ℕ) - m) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := h
  simp [Fin.sum_univ_three, triangleVertexWeight, ← h0, ← h1, ← h2]
  grind

theorem triangle_weight_min_iff {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ∑ v, triangleVertexWeight m v (z v) = 2 * m ^ 2 ↔ (z 0 0 : ℕ) + z 1 1 + z 2 2 = m := by
  rw [← Nat.cast_inj (R := ℤ), triangle_weight_sum_eq_sq h]
  simp <;> omega

/-- Encodes two bounded indices as a triple of nonnegative indices summing to twice their common bound. -/
def triangleTriple (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : Fin 3 → Fin (2 * k + 1) :=
  ![⟨p.1, by omega⟩, ⟨p.2, by omega⟩, ⟨2 * k - p.1 - p.2, by omega⟩]

/-- The equality tensor on pairs of indices restricts from the prescribed minimum-weight slice of the triangle tensor. -/
theorem equality_restricts_triangle_slice (k : ℕ) : SpectralResolution (equalityTensor (A := Fin (k + 1) × Fin (k + 1)) (univ : Finset (Fin 3)))
    fun z => if ∑ v, triangleVertexWeight (2 * k) v (z v) = 2 * (2 * k) ^ 2 then upperTriangularBound (2 * k) z else 0 := by
  refine sub' (fun _ => triangleTriple k) fun p => ?_
  simp only [triangle_tensor_apply, equalityTensor]
  by_cases hc : triangleTriple k (p 0) 0 = triangleTriple k (p 1) 0 ∧ triangleTriple k (p 1) 1 = triangleTriple k (p 2) 1 ∧
      triangleTriple k (p 2) 2 = triangleTriple k (p 0) 2
  · simp only [if_pos hc, triangle_weight_min_iff (z := fun v => triangleTriple k (p v)) hc]
    congr 1
    refine propext ?_
    simp only [triangleTriple, Matrix.cons_val] at hc ⊢
    refine ⟨fun h => ?_, fun hs u _ v _ => ?_⟩
    · grind
    · have e1 : p 1 = p 0 := by grind
      have e2 : p 2 = p 0 := by grind
      fin_cases u <;> fin_cases v <;> simp [e1, e2]
  grind

/-- A finite triangle tensor estimate bounds twice the placement weight by the perimeter with an explicit logarithmic factor. -/
theorem two_log_mul_g_le_perimeter_log (y : Fin 3 → P) (k : ℕ) : F.g y * (2 * Real.log (k + 1)) ≤
    (F.d (y 0) (y 1) + F.d (y 1) (y 2) + F.d (y 2) (y 0)) * Real.log (2 * k + 1) := by
  have h1 := (F.mono _ _ y (equality_restricts_triangle_slice k) (equality_tensor_ne_zero _)).trans
    (val_min_weight_slice_le F (triangleVertexWeight (2 * k)) _ _ (by
    intro x hx
    rw [triangle_tensor_apply] at hx
    split_ifs at hx with hc
    · exact Int.ofNat_le.1 (by rw [triangle_weight_sum_eq_sq hc]
                               bound)
    simp_all) y)
  have h3 := F.graphTensor triangleEndpoint (fun _ => Fin (2 * k + 1)) y
  rw [F.toActionUnit, Fintype.card_prod, card_fin, ← sq, cast_pow, log_pow] at h1
  simp [Fin.sum_univ_three, triangleEndpoint] at h3
  grind

end Shukta.ShiftedLatticeFiltration

namespace Shukta.WeightedValuationExtension

theorem exists_le_weighted_average {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (f : Ω → ℝ) :
    ∃ ω, f ω ≤ ∑ ω, w ω * f ω :=
  let ⟨ω, hω⟩ := @Finite.exists_min _ _ _ (by by_contra!
                                              simp_all) _ f
  ⟨ω, by simpa [← sum_mul, hw1] using sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hω i) (hw i)⟩

theorem le_floor_twice_pow_of_le_pow {k n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (h : (k : ℝ) ≤ x ^ n) :
    k ≤ ⌊2 * x⌋₊ ^ n := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · simp [Nat.cast_lt_one.1 (h.trans_lt (pow_lt_one₀ hx hx1 hn.ne'))]
  · exact_mod_cast h.trans
      (pow_le_pow_left₀ hx (by linarith [Nat.lt_floor_add_one (2 * x)] : x ≤ ⌊2 * x⌋₊) n)

theorem le_of_mul_le_add_const_log {x y a d : ℝ} (h : ∀ L : ℕ, L * x ≤ L * y + a + d * log (L + 1)) :
    x ≤ y := by
  refine ge_of_tendsto (by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat a).const_add y).add
      (((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul d)) (eventually_atTop.2 ⟨1, fun L hL => ?_⟩)
  field_simp
  linarith [h L]

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω]
  {F : TensorValuation P} {O : ThresholdClass} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Y : P ⊕ Z → Type} [∀ v, Fintype (Y v)]

/-- Some placement of a profile tensor has valuation bounded by the multiplicity-weighted average of its component valuations. -/
theorem exists_profile_val_le_weighted_sum (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, S j ≠ 0)
    {L : ℕ} (b : ι → Fin (L + 1)) : ∃ ω, F.val (placeTensor (push (elim id (σ ω)) (initialIndicatorProfile S b)) id) ≤
      ∑ j, ((b j : ℕ) + 1) * ∑ ω, w ω * F.val (placeTensor (S j) (elim id (σ ω))) := by
  obtain ⟨ω, hω⟩ := exists_le_weighted_average hw hw1
    fun ω => ∑ j, ((b j : ℕ) + 1) * F.val (placeTensor (S j) (elim id (σ ω)))
  refine ⟨ω, le_of_eq_of_le ?_ (hω.trans_eq ?_)⟩
  · rw [F.push', Function.id_comp, initialIndicatorProfile, mapGeneratedSubspace,
      F.tensorFamilyProd (fun k : (Σ j, Fin (b j + 1)) => S k.1) fun k => hS k.1, Fintype.sum_sigma]
    simp
  simp [mul_sum, mul_left_comm (w _)]
  exact sum_comm

/-- A bound on the profile component valuation controls its product with an equality tensor through the placement weight. -/
theorem val_diagonal_mul_le_profile_bound {D : P → Type} [∀ p, Fintype (D p)] {U : (∀ p, D p) → ℚ} {m : ι → ℝ}
    (hm : ∀ j, 0 ≤ m j)
    {G Λ : ℝ} (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) (hΛ : 1 ≤ Λ) {L : ℕ} {b : ι → ℕ}
    (hU : F.val (placeTensor U id) ≤ ∑ j, (b j + 1) * m j) :
    F.val (placeTensor (tensorProductLocalFactorization (equalityTensor (A := Fin ⌊2 * (Λ ^ L / ∏ j, exp (m j / G) ^ b j)⌋₊) univ) U) id) ≤
      L * (G * log Λ) + (G * log 2 + ∑ j, m j) := by
  have hq : 0 < Λ ^ L / ∏ j, exp (m j / G) ^ b j := by positivity
  have hle := Nat.floor_le (mul_pos two_pos hq).le
  generalize ⌊2 * (Λ ^ L / ∏ j, exp (m j / G) ^ b j)⌋₊ = N at hle ⊢
  have := mul_nonneg h0.le (log_nonneg one_le_two)
  have := log_nonneg hΛ
  rcases N with _ | N
  · rw [show tensorProductLocalFactorization (equalityTensor (A := Fin 0) univ) U = 0 from
      funext fun z => isEmptyElim (z (Classical.arbitrary P)).1, F.zero]
    linarith [sum_nonneg fun j (_ : j ∈ univ) => hm j,
      mul_nonneg L.cast_nonneg (mul_nonneg h0.le this)]
  have log_node_abs_le_sq : log ((N + 1 : ℕ) : ℝ) ≤ log 2 + L * log Λ - ∑ j, b j * (m j / G) := by
    refine (log_le_log (by positivity) hle).trans_eq ?_
    rw [log_mul two_ne_zero hq.ne', log_div (by positivity) (by positivity), log_pow,
      log_prod fun j _ => by positivity]
    simp [add_sub_assoc]
  have hDiagonalProductValLe := F.val_tensor_mul_le_add (equalityTensor (A := Fin (N + 1)) univ) U id
  rw [F.toActionUnit, card_fin] at hDiagonalProductValLe
  have := mul_le_mul_of_nonneg_right hG (log_nonneg (by simp : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)))
  have := mul_le_mul_of_nonneg_left log_node_abs_le_sq h0.le
  simp only [mul_sub, mul_sum, mul_div_cancel₀ _ h0.ne', mul_left_comm G] at this
  simp [add_mul, sum_add_distrib] at hU
  linarith

/-- A realizing valuation bounds its normalized exponential by the sum of exponentials of weighted pullback values of the approximating summands. -/
theorem exp_val_le_sum_exp_weighted_vals (hF : F.dist_bound_of_difference_entropy O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {B : (∀ p, X p) → ℚ}
    (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j) ∧ S j ≠ 0)
    (h : IsAsymptoticApproxRestriction O (push inl B) (∑ j, S j)) {G : ℝ}
    (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) : exp (F.val (placeTensor B id) / G) ≤
      ∑ j, exp ((∑ ω, w ω * F.val (placeTensor (S j) (elim id (σ ω)))) / G) := by
  set m : ι → ℝ := fun j => ∑ ω, w ω * F.val (placeTensor (S j) (elim id (σ ω)))
  have hm j : 0 ≤ m j := sum_nonneg fun ω _ => mul_nonneg (hw ω) (F.entropyProfile_nonneg _)
  have hι : Nonempty ι := by
    by_contra!
    rw [univ_eq_empty, sum_empty] at h
    exact push_tensor_ne_zero hB inl (eq_zero_of_approx_zero h)
  set Λ := ∑ j, exp (m j / G)
  have hc j := one_le_exp (div_nonneg (hm j) h0.le)
  have hΛ :=
    (hc (Classical.arbitrary ι)).trans
      (single_le_sum (fun j _ => zero_le_one.trans (hc j)) (mem_univ _))
  refine (exp_le_exp.2 ((div_le_iff₀ h0).2 ?_)).trans_eq
    (exp_log (zero_lt_one.trans_le hΛ))
  refine le_of_mul_le_add_const_log (a := G * log 2 + ∑ j, m j) (d := F.g id * card ι)
    fun L => ?_
  choose ω hω using exists_profile_val_le_weighted_sum (F := F) (σ := σ) (L := L) hw hw1 fun j => (hS j).2
  let N (b : ι → Fin (L + 1)) := ⌊2 * (Λ ^ L / ∏ j, exp (m j / G) ^ (b j : ℕ))⌋₊
  have : Nonempty (Fin (N 0)) := ⟨⟨0, Nat.floor_pos.2 (by simp
                                                          bound)⟩⟩
  have statusFlagWeight b := val_diagonal_mul_le_profile_bound (L := L) hm hG h0 hΛ (hω b)
  have := (hF.le' (profile_direct_sum_integral (fun j => (hS j).1) N fun b => σ (ω b))
    ((IsIntegralRestriction.component_restricts_direct_sum _ 0).transportData.target_ne_zero (tensor_mul_ne_zero (equality_tensor_ne_zero _) (push_tensor_ne_zero (tensor_family_prod_ne_zero
      fun k : (Σ j, Fin ((0 : ι → Fin (L + 1)) j + 1)) => (hS k.1).2) _)))
    (approx_power_by_profile_direct_sum hB hS h L (fun n hn b => le_floor_twice_pow_of_le_pow hn (by positivity) (card_profile_fiber_le hc n L b))
      fun b => σ (ω b)) id).trans
    (F.elim_defect_add_score_le_entropy _ id ((F.entropyProfile_nonneg _).trans (statusFlagWeight 0)) statusFlagWeight)
  rw [F.pow, card_fun, card_fin, cast_pow, log_pow] at this
  grind

end Shukta.WeightedValuationExtension

namespace Shukta.WeightedValuationExtension
open TensorValuationExtension

theorem sum_eq_sum_subtype_of_support {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure MirrorKernelPackage (P Z Ω : Type) [Fintype Ω] where
  O : ThresholdClass
  F : TensorValuation P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.dist_bound_of_difference_entropy O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace MirrorKernelPackage
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : MirrorKernelPackage P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := exp (D.F.val (placeTensor B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  exp (slopeMoment D.F D.w D.σ (placeTensor T id) / D.G)

theorem mirror_scale_pos : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.triple_valuation_exponent_nonneg _) one_pos

theorem base_exp_val_pos (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  exp_pos _

theorem base_exp_val_tensor_mul {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensorProductLocalFactorization B B') = D.φ B * D.φ B' := by
  simp [φ, D.F.mul _ _ _ h h', add_div, exp_add]

theorem lower_root_zero_eq_one : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem mirror_size_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  positivity

theorem mirror_size_le_of_resolution {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : SpectralResolution S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.lower_root_zero_eq_one.trans_le (D.mirror_size_nonneg T)
  rw [u, u, if_neg hS, if_neg (h.target_ne_zero hS), exp_le_exp, div_le_div_iff_of_pos_right D.mirror_scale_pos]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.pullbackTensorValuation _).transportData h id) (D.nonneg ω)

theorem mirror_size_tensor_mul (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensorProductLocalFactorization S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show tensorProductLocalFactorization (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, lower_root_zero_eq_one]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show tensorProductLocalFactorization S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, lower_root_zero_eq_one]
  simp [u, if_neg (tensor_mul_ne_zero hS hT), if_neg hS, if_neg hT, weighted_pullback_tensor_mul _ _ hS hT, add_div,
  exp_add]

theorem average_val_inl_eq (x : HasInjectiveSlotPlacement P) : slopeMoment D.F D.w D.σ (placeTensor x.T (inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem mirror_size_push_inl_eq {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push inl B) = D.φ B := by
  rw [u, if_neg (push_tensor_ne_zero h _)]
  exact congrArg (fun a => exp (a / D.G))
    ((weighted_pullback_push D.F D.σ (placeTensor B inl)).trans (D.average_val_inl_eq (placeTensor B id)))

/-- The tensor is a finite sum of integral tensors whose mirror sizes total at most the budget. -/
def HasIntegralSumBudget (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem HasIntegralSumBudget.mono (h : D.HasIntegralSumBudget T r) (hr : r ≤ r') : D.HasIntegralSumBudget T r' :=
  by grind [HasIntegralSumBudget]

theorem HasIntegralSumBudget.preserves_integrality (h : D.HasIntegralSumBudget T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp_all⟩

theorem HasIntegralSumBudget.add (h : D.HasIntegralSumBudget T r) (h' : D.HasIntegralSumBudget T' r') : D.HasIntegralSumBudget (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, elim S S', by simp, Sum.rec hi hi',
    by simpa using add_le_add hs hs'⟩

theorem HasIntegralSumBudget.of_coordinate_restriction (h : D.HasIntegralSumBudget T r) (hW : IsIntegralRestriction W T) : D.HasIntegralSumBudget W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => applyLocalMatrices (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => IsIntegralRestriction.preserves_integrality ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.mirror_size_le_of_resolution ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, apply_local_matrices_sum]

protected theorem HasIntegralSumBudget.tensorProductLocalFactorization (h : D.HasIntegralSumBudget T r) (hW : Integral W) :
    D.HasIntegralSumBudget (tensorProductLocalFactorization T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => tensorProductLocalFactorization (S j) W, funext fun z => ?_, fun j => (hi j).tensorProductLocalFactorization hW, ?_⟩
  · simp [tensorProductLocalFactorization, sum_mul]
  · simpa [mirror_size_tensor_mul, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.mirror_size_nonneg W)

variable [Nonempty P]

theorem HasIntegralSumBudget.le {B : (∀ p, X p) → ℚ} (h : D.HasIntegralSumBudget T r) (hB : B ≠ 0)
    (hle : IsAsymptoticApproxRestriction D.O (push inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [sum_eq_sum_subtype_of_support _ fun j hj => hj] at hle
  rw [sum_eq_sum_subtype_of_support (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.lower_root_zero_eq_one)] at hs
  refine (exp_val_le_sum_exp_weighted_vals (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.mirror_scale_pos).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => by rw [u, if_neg j.2]
                                    rfl

theorem HasIntegralSumBudget.add_approx_restrictions {S S' : (∀ v, Y'' v) → ℚ} (h : D.HasIntegralSumBudget T r) (h' : D.HasIntegralSumBudget W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : IsAsymptoticApproxRestriction D.O S T) (hS' : IsAsymptoticApproxRestriction D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, IsAsymptoticApproxRestriction D.O (S + S') U ∧ D.HasIntegralSumBudget U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := ne_iff.1 hT
  obtain ⟨w₀, -⟩ := ne_iff.1 hW
  obtain ⟨T₁, hT₁, hResolveTFromLift⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, IsIntegralRestriction T₁ T ∧ SpectralResolution T T₁ :=
    ⟨_, .subtractProfiles (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => fst) fun _ => rfl,
      (IsIntegralRestriction.sub' (fun v y => (y, w₀ v)) fun y => by simp).transportData⟩
  obtain ⟨W₁, hW₁, hResolveWFromLift⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, IsIntegralRestriction W₁ W ∧ SpectralResolution W W₁ :=
    ⟨_, .subtractProfiles (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => snd) fun _ => rfl,
      (IsIntegralRestriction.sub' (fun v y => (t₀ v, y)) fun y => by simp).transportData⟩
  have hSummandIntegrality := hT₁.preserves_integrality h.preserves_integrality
  have hSuccessorLiftShearMatched := hW₁.preserves_integrality h'.preserves_integrality
  obtain ⟨R, hR, hBlockRestrictions⟩ := exists_direct_sum_decomposition fun b => cond b T₁ W₁
  refine ⟨coordinateProduct fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using IsAsymptoticApproxRestriction.sum_restricts_direct_sum (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨hSuccessorLiftShearMatched, hResolveWFromLift.target_ne_zero hW⟩, hSummandIntegrality, hResolveTFromLift.target_ne_zero hT⟩)
      (Bool.forall_bool.2 ⟨hS'.of_restriction_right hSuccessorLiftShearMatched hResolveWFromLift, hS.of_restriction_right hSummandIntegrality hResolveTFromLift⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.of_coordinate_restriction ((hBlockRestrictions true).trans hT₁)).add (h'.of_coordinate_restriction ((hBlockRestrictions false).trans hW₁))

end MirrorKernelPackage

end Shukta.WeightedValuationExtension

namespace Shukta.WeightedValuationExtension.MirrorKernelPackage
open TensorValuationExtension

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : MirrorKernelPackage P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

/-- The tensor satisfies an integral sum budget after reduction with a nonzero integral base tensor and rescaling by its mirror size. -/
def HasStabilizedSumBudget (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ IsAsymptoticApproxRestriction D.O (tensorProductLocalFactorization (push inl B) U) T ∧ D.HasIntegralSumBudget T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

theorem HasStabilizedSumBudget.mono (h : D.HasStabilizedSumBudget U r) (hr : r ≤ r') : D.HasStabilizedSumBudget U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.base_exp_val_pos B])⟩

theorem HasStabilizedSumBudget.entropyProfile_nonneg (h : D.HasStabilizedSumBudget U r) : 0 ≤ r :=
  let ⟨X, _, B, Y', _, T, _, _, _, _, _, _, _, _, hs⟩ := h
  (mul_nonneg_iff_of_pos_right (D.base_exp_val_pos B)).1 ((sum_nonneg fun _ _ => D.mirror_size_nonneg _).trans hs)

variable [Nonempty P]

theorem HasStabilizedSumBudget.transportData {W : (∀ v, Y' v) → ℚ} (h : D.HasStabilizedSumBudget U r) (hW : SpectralResolution W U) : D.HasStabilizedSumBudget W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    .of_restriction_left hP.preserves_integrality (.tensorProductLocalFactorization (.reductionChain_refl _) hW) hT, hP⟩

/-- Every rational tensor is mutually reducible with an integral tensor by spectral resolutions. -/
theorem exists_integral_resolution_equiv {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ SpectralResolution T T' ∧ SpectralResolution T' T :=
  let ⟨q, hq, hT⟩ := exists_pos_nat_smul_integral T
  ⟨_, hT, by simpa [hq.ne'] using SpectralResolution.smul (q : ℚ)⁻¹ ((q : ℚ) • T), .smul _ T⟩

theorem HasStabilizedSumBudget.self (U : (∀ v, Y v) → ℚ) : D.HasStabilizedSumBudget U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := exists_integral_resolution_equiv U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push inl).tensorProductLocalFactorization hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    .of_tensor_restriction hI (.tensorProductLocalFactorization (.reductionChain_refl _) h),
    Unit, inferInstance, fun _ => _, by simp, fun _ => hI, le_of_eq ?_⟩
  rw [Fintype.sum_unique, D.mirror_size_tensor_mul, D.mirror_size_push_inl_eq one_ne_zero, (D.mirror_size_le_of_resolution h').antisymm (D.mirror_size_le_of_resolution h), mul_comm]

theorem HasStabilizedSumBudget.add (h : D.HasStabilizedSumBudget U r) (h' : D.HasStabilizedSumBudget U' r') : D.HasStabilizedSumBudget (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.entropyProfile_nonneg)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.entropyProfile_nonneg)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', hReindexedWeightCondition, hT', hP'⟩ := h'
  obtain ⟨V, hV, hSumResultsCompatible⟩ := (hP.tensorProductLocalFactorization (hB'.push inl)).add_approx_restrictions (hP'.tensorProductLocalFactorization (hB.push inl))
    (tensor_mul_ne_zero (fun e => tensor_mul_ne_zero (push_tensor_ne_zero h0 _) hU (eq_zero_of_approx_zero (e ▸ hT))) (push_tensor_ne_zero hReindexedWeightCondition _))
    (tensor_mul_ne_zero (fun e => tensor_mul_ne_zero (push_tensor_ne_zero hReindexedWeightCondition _) hU' (eq_zero_of_approx_zero (e ▸ hT'))) (push_tensor_ne_zero h0 _))
    (S := tensorProductLocalFactorization (push inl (tensorProductLocalFactorization B B')) U) (S' := tensorProductLocalFactorization (push inl (tensorProductLocalFactorization B B')) U')
    (.of_restriction_left (hP.preserves_integrality.tensorProductLocalFactorization (hB'.push _)) (.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.tensorProductLocalFactorization _ (hB'.push inl)))
    (.of_restriction_left (hP'.preserves_integrality.tensorProductLocalFactorization (hB.push _)) (.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.tensorProductLocalFactorization _ (hB.push inl)))
  refine ⟨fun p => X p × X' p, inferInstance, tensorProductLocalFactorization B B', _, inferInstance, V, hB.tensorProductLocalFactorization hB',
    tensor_mul_ne_zero h0 hReindexedWeightCondition, ?_, hSumResultsCompatible.mono (le_of_eq ?_)⟩
  · convert hV using 1
    ext
    simp [tensorProductLocalFactorization, mul_add]
  · rw [D.mirror_size_push_inl_eq h0, D.mirror_size_push_inl_eq hReindexedWeightCondition, D.base_exp_val_tensor_mul h0 hReindexedWeightCondition]
    ring

theorem HasStabilizedSumBudget.tensor_mul_left_budget (h : D.HasStabilizedSumBudget U r) (W : (∀ v, Y' v) → ℚ) :
    D.HasStabilizedSumBudget (tensorProductLocalFactorization W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', hResolveIntegralW⟩ := exists_integral_resolution_equiv W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    .of_restriction_left (hP.preserves_integrality.tensorProductLocalFactorization hW') ((sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold tensorProductLocalFactorization
                                                   ring).trans
    (.tensorProductLocalFactorization (.reductionChain_refl _) hWW')) (hT.tensorProductLocalFactorization _ hW'), (hP.tensorProductLocalFactorization hW').mono (le_of_eq ?_)⟩
  rw [(D.mirror_size_le_of_resolution hResolveIntegralW).antisymm (D.mirror_size_le_of_resolution hWW')]
  ring

/-- Cancelling a nonzero base tensor divides the stabilized budget by its exponential valuation. -/
theorem HasStabilizedSumBudget.cancel_base_tensor_budget {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.HasStabilizedSumBudget (tensorProductLocalFactorization (push inl T) U) r) : D.HasStabilizedSumBudget U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', hResolveIntegralT⟩ := exists_integral_resolution_equiv T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have hReindexedWeightCondition := hTT'.target_ne_zero h0
  have hφ : D.φ T' = D.φ T := by
    simp [φ, (D.F.transportData hResolveIntegralT id).antisymm (D.F.transportData hTT' id)]
  refine ⟨fun p => X₁ p × X p, inferInstance, tensorProductLocalFactorization B T', _, inferInstance, S, hB.tensorProductLocalFactorization hT',
    tensor_mul_ne_zero hB0 hReindexedWeightCondition, .of_restriction_left hP.preserves_integrality
    ((sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans (.tensorProductLocalFactorization (.reductionChain_refl _) ((hResolveIntegralT.push _).tensorProductLocalFactorization (.reductionChain_refl _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.base_exp_val_tensor_mul hB0 hReindexedWeightCondition, hφ]
  field_simp [(D.base_exp_val_pos T).ne']

variable (D)

noncomputable def ν (U : TensorRestrictionTheory.FiniteAlphabetTensor ℚ (P ⊕ Z)) : ℝ := sInf {r | D.HasStabilizedSumBudget U.f r}

variable {D} {A A' : TensorRestrictionTheory.FiniteAlphabetTensor ℚ (P ⊕ Z)}

theorem nu_le_of_approx (h : D.HasStabilizedSumBudget A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => HasStabilizedSumBudget.entropyProfile_nonneg hr⟩ h

theorem le_mirror_gauge (h : ∀ r', D.HasStabilizedSumBudget A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, HasStabilizedSumBudget.self A.f⟩ h

theorem gauge_le_mul_of_budget_transfer {c : ℝ} (hc : 0 < c) (h : ∀ r, D.HasStabilizedSumBudget A.f r → D.HasStabilizedSumBudget A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (le_mirror_gauge fun r hr => (div_le_iff₀' hc).2 (nu_le_of_approx (h r hr)))

theorem nu_is_subadditive_monotone : TensorRestrictionTheory.IsTensorValuation D.ν where
  mono S T H := le_mirror_gauge fun r hr => nu_le_of_approx (hr.transportData H)
  add X _ F G := sub_le_iff_le_add.1 (le_mirror_gauge fun r hr =>
    sub_le_comm.1 (le_mirror_gauge fun r' hr' => sub_le_iff_le_add'.2 (nu_le_of_approx (hr.add hr'))))
  zero X _ := le_antisymm (nu_le_of_approx ((HasStabilizedSumBudget.self 0).mono D.lower_root_zero_eq_one.le)) (le_mirror_gauge fun _ hr => hr.entropyProfile_nonneg)

theorem mirror_gauge_one : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [u, if_neg (by exact one_ne_zero), weighted_pullback_one]
    simp
  exact le_antisymm (nu_le_of_approx (hu ▸ HasStabilizedSumBudget.self _)) (le_mirror_gauge fun _ ⟨_, _, B, _, _, _, _, h0, hT, hP⟩ => (le_mul_iff_one_le_left (D.base_exp_val_pos B)).1 (hP.le h0
    (.of_restriction_left hP.preserves_integrality (.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT)))

end Shukta.WeightedValuationExtension.MirrorKernelPackage

namespace Shukta.WeightedValuationExtension.MirrorKernelPackage
open TensorValuationExtension TensorRestrictionTheory

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : MirrorKernelPackage P Z Ω)

theorem exists_dominated_extension_finite : ∃ G : TensorValuation (P ⊕ Z), G.dist_bound_of_difference_entropy D.O ∧ G.pullbackTensorValuation inl = D.F ∧
    ∀ x, G.val x ≤ slopeMoment D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hR⟩ := (nu_is_subadditive_monotone (D := D)).finiteCoordinateSubmodule (mirror_gauge_one (D := D))
    ({r | ∃ W : FiniteAlphabetTensor ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : HasInjectiveSlotPlacement P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, ofFiniteTensor (push (inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : FiniteAlphabetTensor ℚ (P ⊕ Z), IsAsymptoticApproxRestriction D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact gauge_le_mul_of_budget_transfer (by simp [u, hW, exp_pos]) fun r h =>
        (h.transportData (.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).tensor_mul_left_budget W.f
    · rw [← le_inv_mul_iff₀ (D.base_exp_val_pos _)]
      exact gauge_le_mul_of_budget_transfer (inv_pos.2 (D.base_exp_val_pos _)) fun r h =>
        (HasStabilizedSumBudget.cancel_base_tensor_budget (push_tensor_ne_zero hx x.y) (h.transportData (.sub'
          (fun w a => (a.1 (elim id (fun _ => default) w), a.2)) fun _ => rfl))).transportData
            (.sub' (fun _ z => z.2) fun _ => one_mul _)
    · refine gauge_le_mul_of_budget_transfer one_pos fun r ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ => ?_
      obtain ⟨U₁, hU₁, hResolveUFromIntegral, hResolveIntegralU⟩ := exists_integral_resolution_equiv U.f
      rw [one_mul]
      exact ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, .of_restriction_left hP.preserves_integrality ((sub'
        (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
        (.tensorProductLocalFactorization (.reductionChain_refl S.f) (.tensorProductLocalFactorization (.reductionChain_refl _) hResolveUFromIntegral)))
        ((hST.tensorProductLocalFactorization _ ((hB.push inl).tensorProductLocalFactorization hU₁)).trans hP.preserves_integrality
          (.of_restriction_left hP.preserves_integrality (((SpectralResolution.reductionChain_refl T.f).tensorProductLocalFactorization (.tensorProductLocalFactorization (.reductionChain_refl _) hResolveIntegralU)).trans
          (.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR)), hP⟩)
  obtain ⟨F, hCarrylessLineUniform⟩ := TensorValuation.exists_valuation_log_spectrum hψ
  have up : ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), D.G * F.val x ≤ slopeMoment D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (weighted_pullback_nonneg _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := ne_iff.1 (push_tensor_ne_zero hT y)
    have h2 : ψ (ofFiniteTensor (push y T)) ≤ D.u (ofFiniteTensor (push y T)).f := by
      simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨ofFiniteTensor (push y T), push_tensor_ne_zero hT y, rfl⟩))
    rw [u, if_neg (push_tensor_ne_zero hT y)] at h2
    rw [hCarrylessLineUniform, ← weighted_pullback_push]
    exact (le_div_iff₀' D.mirror_scale_pos).1
      ((log_le_iff_le_exp (one_pos.trans_le (hψ.one_le_of_nonzero_evaluation _ t ht))).2 h2)
  refine ⟨F.scaleFiltration D.G D.mirror_scale_pos.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.mirror_scale_pos.le
    cases isEmpty_or_nonempty V
    · rw [F.val_eq_zero_of_constant_placement S y isEmptyElim, F.val_eq_zero_of_constant_placement T y isEmptyElim]
    rw [hCarrylessLineUniform, hCarrylessLineUniform]
    obtain ⟨t, ht⟩ := ne_iff.1 (push_tensor_ne_zero hS y)
    exact log_le_log (one_pos.trans_le (hψ.one_le_of_nonzero_evaluation _ t ht)) (by simpa using hR _ (Or.inr ⟨ofFiniteTensor (push y S), ofFiniteTensor (push y T), h.push y, rfl⟩))
  refine TensorValuation.ext (funext fun x => le_antisymm ((up _).trans_eq (D.average_val_inl_eq x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.mirror_scale_pos.le (F.entropyProfile_nonneg _))
  have hExpValLeWitness : exp (D.F.val (placeTensor T y) / D.G) ≤ ψ (ofFiniteTensor (push (inl ∘ y) T)) := by
    simpa [hψ.one, φ, D.F.push _ _ _ hT] using hR _ (Or.inl (Or.inr ⟨placeTensor T y, hT, rfl⟩))
  show _ ≤ D.G * F.val (placeTensor T (inl ∘ y))
  rw [hCarrylessLineUniform, ← div_le_iff₀' D.mirror_scale_pos, le_log_iff_exp_le ((exp_pos _).trans_le hExpValLeWitness)]
  simpa

end Shukta.WeightedValuationExtension.MirrorKernelPackage

namespace Shukta

/-- A tensor valuation extends to added sites under the same admissibility condition and is bounded by the weighted average of the pullbacks. -/
theorem TensorValuation.exists_average_val_extension {P Z Ω : Type} [Fintype Ω] (F : TensorValuation P) (O : ThresholdClass)
    (hF : F.dist_bound_of_difference_entropy O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.dist_bound_of_difference_entropy O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h⟩ := TensorValuationExtension.exists_realizing_extension_empty_base F σ hw1
    aesop
  · obtain ⟨G, hG, h⟩ := TensorValuationExtension.HasFiniteWeightedExtensions.exists_extension_of_finite_extensions
      (𝒞 := fun H => H.dist_bound_of_difference_entropy O) F σ ⟨fun f h => h.pullbackTensorValuation f,
        fun F' σ' hF' => WeightedValuationExtension.MirrorKernelPackage.exists_dominated_extension_finite ⟨O, F', w, σ', hF', hw, hw1⟩⟩ hF
    aesop

end Shukta

namespace Shukta.RoutedStatusCoordinate.GridCoordinateGeometry

theorem sum_div_nat_sub_telescope {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  rw [Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)), sum_range_sub' (fun i => φ a (i + h * a))]
  ring_nf

variable {P : Type} (F : TensorValuation P) {g m h : ℕ} {κ : ℝ} (ι : IsScaledIntegral m → P) (Φ : EuclideanPlane → P)

def HasCycleDecomposition : Prop :=
  ∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def IsReductionCompatible (κ : ℝ) : Prop :=
  ∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (gridPointPosition p)| ≤ κ

/-- Measures a grid distance-drop shortfall or a classwise gain from width and alphabet changes. -/
noncomputable def distanceDefect (s : GridCell (2 * m * h)) (l : CellLeg) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (cellCenter s)) (ι (target (shiftedMeet s) l)) -
      F.d (Φ (edgeMidpoint (cellEdge s l))) (ι (target (shiftedMeet s) l)))

variable {F Φ}

theorem HasCycleDecomposition.dist_center_side_image_le (hΦ : HasCycleDecomposition F Φ) (s : GridCell g) (l : CellLeg) :
    F.d (Φ (cellCenter s)) (Φ (edgeMidpoint (cellEdge s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_grid_center_coord_le_two s) (abs_grid_edge_coord_le_two _)).trans_eq ?_
  rw [grid_center_position_eq s i, grid_side_point_eq, l1_axis_point_dist_eq_abs_sub]
  cases b <;> simp [grid_mid_sub_left_boundary, grid_mid_sub_right_boundary]

variable {ι}

/-- The total grid defect is bounded by the sum of the row estimates over both axes and directions. -/
theorem HasCycleDecomposition.sum_grid_defect_le (hΦ : HasCycleDecomposition F Φ) (hι : IsReductionCompatible F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : GridCell (2 * m * h), ∑ l, distanceDefect F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sum_grid_eq_sum_along_axis i]
  refine (sum_le_card_nsmul univ _ (2 * m * (1 / m ^ 2 + 2 * κ)) fun r _ => ?_).trans_eq (by simp)
  have hh : h ≠ 0 := by rintro rfl
                        simp_all
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (toRealCoordinates i (gridBoundaryCoord (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (evalTaggedShiftedGadget i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : distanceDefect F ι Φ (evalTaggedShiftedGadget i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    have k (b' : Bool) := (F.valuation_dist_triangle _ _ (ι (target (shiftedMeet (evalTaggedShiftedGadget i x r)) (i, b)))).trans
      (add_le_add ((F.tensor_distance_comm _ _).trans_le (hΦ.dist_center_side_image_le (evalTaggedShiftedGadget i x r) (i, b'))) le_rfl)
    have k0 := k false
    have k1 := k true
    unfold distanceDefect
    cases b <;> simp only [σ, φ, grid_index_at_axis, grid_index_at_reverse_axis, coarse_grid_index_along_axis, grid_side_point_eq,
      Bool.false_eq_true, ite_false, ite_true, div_eq_mul_one_div (2 : ℝ)] at k0 k1 ⊢ <;> linarith
  have hCoarseBlockDistDrop (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := coarse_target_signed_dist_drop_ge hm i b a r
    have hLimitModelEquiv {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (abs_axis_point_coord_le_two i (abs_grid_boundary_le_two hn) (abs_grid_midpoint_le_two r)) (target (evalTaggedShiftedGadget i a r.divNat) (i, b))
    obtain ⟨_, _⟩ := hLimitModelEquiv (Nat.mul_le_mul_right h a.isLt.le)
    obtain ⟨_, _⟩ := hLimitModelEquiv (Nat.mul_le_mul_right h a.isLt)
    cases b <;> simp only [σ, φ, Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;> linarith
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_div_nat_sub_telescope, mul_sum]
  have low := card_nsmul_le_sum univ _ _ fun a _ => hCoarseBlockDistDrop a
  simp at low ⊢
  have : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  grind

theorem IsReductionCompatible.abs_image_target_dist_sub_one_le (hι : IsReductionCompatible F ι Φ κ) (s : GridCell (2 * m * h)) (l : CellLeg) :
    |F.d (Φ (cellCenter s)) (ι (target (shiftedMeet s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (abs_grid_center_coord_le_two s) _) (abs_center_target_dist_sub_one_le s l))

theorem IsReductionCompatible.dist_boundary_image_le (hι : IsReductionCompatible F ι Φ κ) (e : HeckeAnalyticTransfer (2 * m * h)) :
    F.d (Φ (edgeMidpoint (boundaryToEdge e))) (ι (routedSlotOf (coarsenBoundary e))) ≤ κ + 1 / m := by
  linarith [(abs_sub_le_iff.mp (hι _ (abs_grid_edge_coord_le_two (boundaryToEdge e)) (routedSlotOf (coarsenBoundary e)))).1,
    dist_refined_coarse_boundary_le e]

end Shukta.RoutedStatusCoordinate.GridCoordinateGeometry

namespace Shukta

variable {P V V' : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (U v)]

def TensorValuation.IsReductionCompatible (F : TensorValuation P) (x : (∀ v, X v) → ℚ) (y : V → P) (θ δ h s : ℝ) : Prop :=
  ∃ (D : (∀ v, X v) → ℚ) (Z : (∀ v, X v) → ℤ),
    (∀ z, |θ * x z - D z - Z z| ≤ δ) ∧ (∀ z, |(D z : ℝ)| ≤ h) ∧ F.val (placeTensor D y) ≤ s

namespace TensorValuation.IsReductionCompatible

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem mono (H : F.IsReductionCompatible x y θ δ h s) {δ' h' s' : ℝ} (hδ : δ ≤ δ') (hh : h ≤ h')
    (hs : s ≤ s') : F.IsReductionCompatible x y θ δ' h' s' :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, fun z => (h1 z).trans hδ, fun z => (h2 z).trans hh, h3.trans hs⟩

/-- Substitutes coordinates by compatible local maps, including the assembly of the extended tensor coordinates from their component tuples. -/
theorem coordinateSubstitution [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (f : V → V')
    {y : V' → P} (H : F.IsReductionCompatible x (y ∘ f) θ δ h s) {S : (∀ v, X' v) → ℚ} (r : ∀ v, X' (f v) → X v)
    (hS : ∀ z, S z = x fun v => r v (z (f v))) : F.IsReductionCompatible S y θ δ h s :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨fun z => D fun v => r v (z (f v)), fun z => Z fun v => r v (z (f v)), fun z => hS z ▸ h1 _, fun z => h2 _,
    (F.val_le_of_weighted_reindex f _ D (fun _ _ => 1) r (fun z => by simp) y).trans h3⟩

theorem subtractProfiles (H : F.IsReductionCompatible x y θ δ h s) {S : (∀ v, Y v) → ℚ} (r : ∀ v, Y v → X v)
    (hS : ∀ z, S z = x fun v => r v (z v)) : F.IsReductionCompatible S y θ δ h s :=
  coordinateSubstitution id H r hS

theorem approx_of_tensor_push [Fintype V'] [DecidableEq V'] (f : V → V') {y : V' → P} (t : ∀ v, X v)
    (H : F.IsReductionCompatible (Shukta.push f x) y θ δ h s) : F.IsReductionCompatible x (y ∘ f) θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  let fill := fun (z : ∀ v, X v) v' v => if f v = v' then z v else t v
  refine ⟨fun z => D (fill z), fun z => Z (fill z),
    fun z => by simpa [Shukta.push, fill] using h1 (fill z), fun z => h2 _, ?_⟩
  rw [← F.push']
  refine (F.transportData (sub' (fun v' w => fill w v') fun w => ?_) y).trans h3
  grind [Shukta.push]

theorem move (H : F.IsReductionCompatible x y θ δ h s) {N r : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N)
    (y' : V → P) (hr : 0 ≤ r) (hy : ∀ v, F.d (y v) (y' v) ≤ r) :
    F.IsReductionCompatible x y' θ δ h (s + r * N) :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, h1, h2, (F.val_le_of_placement_dist_le ((placeTensor D y).has_log_support_bound_ambient.mono hN) y' hr hy).trans (by linarith)⟩

theorem tensorProductLocalFactorization (H : F.IsReductionCompatible x y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.IsReductionCompatible (Shukta.tensorProductLocalFactorization x b) y θ (δ * β) (h * β) (s + F.val (placeTensor b y)) := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  choose n hn using hb
  obtain rfl := funext hn
  refine ⟨Shukta.tensorProductLocalFactorization D _, fun z => Z (fun v => (z v).1) * n (fun v => (z v).2), fun z => ?_,
    fun z => ?_, (F.val_tensor_mul_le_add D _ y).trans (by linarith)⟩
  · have e := h1 fun v => (z v).1
    push_cast [Shukta.tensorProductLocalFactorization]
    rw [← mul_assoc, ← sub_mul, ← sub_mul, abs_mul]
    exact mul_le_mul e (by simp_all) (abs_nonneg _) ((abs_nonneg _).trans e)
  · simp [Shukta.tensorProductLocalFactorization, abs_mul]
    exact mul_le_mul (h2 _) (hβ _) (abs_nonneg _) ((abs_nonneg _).trans (h2 fun v => (z v).1))

omit [∀ v, Fintype (U v)] in
private theorem abs_sign_transform_error_le (A : ∀ v, U v → X v → SignType) (u : ∀ v, U v)
    {E : (∀ v, X v) → ℝ} (hE : ∀ z, |E z| ≤ δ) :
    |∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * E z| ≤ card (∀ v, X v) * δ := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ δ fun z _ => ?_).trans (by simp))
  rw [abs_mul, abs_prod]
  refine (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => ?_)).trans (hE z)
  cases A v (u v) (z v) <;> simp

omit [∀ v, Fintype (U v)] in
private theorem cast_sign_transform_apply A T
    (u : ∀ v, U v) :
    (applySignMatrices A T u : ℝ) = ∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * T z := by
  have hc : ∀ s : SignType, ((s : ℚ) : ℝ) = s := by simp
  push_cast [Shukta.applySignMatrices, Shukta.applyLocalMatrices, hc]
  rfl

theorem applySignMatrices (H : F.IsReductionCompatible x y θ δ h s) (A : ∀ v, U v → X v → SignType) :
    F.IsReductionCompatible (Shukta.applySignMatrices A x) y θ (card (∀ v, X v) * δ) (card (∀ v, X v) * h)
      s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨Shukta.applySignMatrices A D, fun u => ∑ z, (∏ v, (A v (u v) (z v) : ℤ)) * Z z, fun u => ?_,
    fun u => by rw [cast_sign_transform_apply]
                exact abs_sign_transform_error_le A u h2,
    (F.transportData ⟨_, fun _ => rfl⟩ y).trans h3⟩
  refine (le_of_eq ?_).trans (abs_sign_transform_error_le A u h1)
  rw [cast_sign_transform_apply, cast_sign_transform_apply, mul_sum]
  push_cast [SignType.intCast_cast]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  field_simp

theorem joinVal {ι : Type} [Fintype ι] {T : ι → (∀ v, X v) → ℚ} {a : ι → ℝ}
    (H : ∀ j, F.IsReductionCompatible (T j) y (a j) δ h s) (hs : 0 ≤ s) {acc : ℝ} {Z₀ : (∀ v, X v) → ℤ}
    (hx : ∀ z, |θ * x z - ∑ j, a j * T j z - Z₀ z| ≤ acc) :
    F.IsReductionCompatible x y θ (acc + card ι * δ) (card ι * h)
      (s + F.g y * log (card ι)) := by
  choose D Z h1 h2 h3 using H
  refine ⟨∑ j, D j, Z₀ + ∑ j, Z j, fun z => ?_, fun z => ?_, ?_⟩
  · refine le_of_eq_of_le ?_ ((abs_add_le _ _).trans (add_le_add (hx z) ((abs_sum_le_sum_abs (fun j => a j * T j z - D j z - Z j z) _).trans
      (by simpa using sum_le_card_nsmul univ _ δ fun j _ => h1 j z))))
    push_cast [Finset.sum_apply, Pi.add_apply, sum_sub_distrib]
    ring
  · simpa using (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ h fun j _ => h2 j z)
  · by_cases h0 : ∑ j, D j = 0
    · rw [h0, F.zero]
      exact add_nonneg hs (mul_nonneg (F.triple_valuation_exponent_nonneg y) (log_natCast_nonneg _))
    · exact F.comparison_bound_of_compatibility D y (fun j _ => h3 j) h0

end TensorValuation.IsReductionCompatible

end Shukta

namespace Shukta

namespace CongruenceApproximationBounds

/-- A rational with pairwise coprime denominator factors is a sum of bounded fractions with those denominators plus an integer. -/
theorem exists_coprime_fraction_decomp {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (hCoordIdentity : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (c : ℤ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      (c : ℝ) / ∏ i ∈ S, (q i : ℝ) = ∑ i ∈ S, (k i : ℝ) / q i + n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime hS (s := fun i => (q i : ℤ))).2
    ((pairwise_subtype_iff_pairwise_finset' _ fun i => (q i : ℤ)).2
      (hCoordIdentity.mono' fun i j => Nat.isCoprime_iff_coprime.2))
  refine ⟨fun i => c * μ i % q i, ∑ i ∈ S, c * μ i / q i, fun i hi => ?_, ?_⟩
  · have := hq i hi
    exact (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le
  rw [← mul_one (c : ℝ), ← show ∑ i ∈ S, (μ i : ℝ) * ∏ j ∈ S \ {i}, (q j : ℝ) = 1 by
    exact_mod_cast hμ, mul_sum, sum_div, Int.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem hi, ← mul_assoc, mul_div_mul_right _ _
    (prod_ne_zero_iff.2 fun j hj => by exact_mod_cast (hq j (mem_sdiff.1 hj).1).ne'),
    ← show ((c * μ i % q i : ℤ) : ℝ) + q i * ((c * μ i / q i : ℤ) : ℝ) = c * μ i by
      exact_mod_cast Int.emod_add_mul_ediv (c * μ i) (q i),
    add_div, mul_div_cancel_left₀ _ (by exact_mod_cast (hq i hi).ne')]

end CongruenceApproximationBounds

variable {P V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {F : TensorValuation P}
  {x : (∀ v, X v) → ℚ} {y : V → P} {δ h s : ℝ}

/-- A residue tensor with bounded height and valuation yields an exact fractional approximation at any numerator bounded by the modulus. -/
theorem TensorValuation.IsReductionCompatible.approx_of_single_congruence {w : (∀ v, X v) → ℚ} {q : ℕ} (hq : 0 < q)
    (hw : ∀ z, ∃ n : ℤ, x z - w z = q * n) (hh : ∀ z, |(w z : ℝ)| ≤ h) (hs : F.val (placeTensor w y) ≤ s)
    {k : ℤ} (hk : |k| ≤ q) : F.IsReductionCompatible x y (k / q) 0 h s := by
  choose n hn using hw
  have hq' : (0 : ℝ) < q := by simp_all
  refine ⟨((k : ℚ) / q) • w, fun z => k * n z, fun z => ?_, fun z => ?_, ?_⟩
  · push_cast [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, (by exact_mod_cast hn z : ((x z : ℚ) : ℝ) - w z = q * n z), ← mul_assoc, div_mul_cancel₀ _ hq'.ne', sub_self, abs_zero]
  · push_cast [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_div, Nat.abs_cast, div_le_one hq']
                                                    exact_mod_cast hk)).trans (hh z)
  · rcases eq_or_ne k 0 with rfl | hk0
    · simpa [F.zero] using (F.entropyProfile_nonneg _).trans hs
    · rwa [F.smul (by positivity)]

/-- Simultaneous bounded residues at pairwise coprime moduli give a fractional approximation for every real multiplier with explicit height and valuation budgets. -/
theorem TensorValuation.IsReductionCompatible.approx_of_coprime_residues {ι : Type} (S : Finset ι) {q : ι → ℕ} (hq : ∀ i ∈ S, 0 < q i)
    (hCoordIdentity : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) {w : ι → (∀ v, X v) → ℚ}
    (hx : Integral x) (hw : ∀ i ∈ S, ∀ z, ∃ n : ℤ, x z - w i z = q i * n)
    (hh : ∀ i ∈ S, ∀ z, |(w i z : ℝ)| ≤ h) (hs0 : 0 ≤ s) (hs : ∀ i ∈ S, F.val (placeTensor (w i) y) ≤ s)
    (hδ : ∀ z, |(x z : ℝ)| ≤ δ * ∏ i ∈ S, (q i : ℝ)) (θ : ℝ) :
    F.IsReductionCompatible x y θ δ (#S * h) (s + F.g y * Real.log #S) := by
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => by simp_all
  obtain ⟨k, n, hk, he⟩ := CongruenceApproximationBounds.exists_coprime_fraction_decomp S q hq hCoordIdentity ⌊θ * ∏ i ∈ S, (q i : ℝ)⌋
  have hθ : |θ - ∑ i ∈ S, (k i : ℝ) / q i - n| * ∏ i ∈ S, (q i : ℝ) ≤ 1 := by
    rw [sub_sub, ← he, ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, div_mul_cancel₀ _ hQ.ne',
      Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  choose m hm using hx
  simpa using joinVal (Z₀ := (n * m ·)) (acc := δ)
    (fun j : S => approx_of_single_congruence (hq j j.2) (hw j j.2) (hh j j.2) (hs j j.2) (hk j j.2)) hs0 fun z => by
      rw [sum_coe_sort S fun i => (k i : ℝ) / q i * x z, ← sum_mul, Int.cast_mul,
        ← (by simp_all : ((x z : ℚ) : ℝ) = m z), ← sub_mul,
        ← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hδ z) (abs_nonneg _)).trans (by nlinarith [(abs_nonneg _).trans (hδ z)])

end Shukta

namespace Shukta

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace CongruenceApproximationBounds

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem abs_tensor_pow_coeff_le {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ)
    (z : ∀ v, Fin n → X v) :
    |(approx_tensor_pow n x z : ℝ)| ≤ M ^ n := by
  push_cast [approx_tensor_pow, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exists_exp_coeff_bound (x : (∀ v, X v) → ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A :=
  ⟨∑ z, |(x z : ℝ)|, by positivity, fun z => by
    linarith [add_one_le_exp (∑ z, |(x z : ℝ)|),
      single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)]⟩

omit [DecidableEq V] in
theorem prod_card_le_exp_of_sum_log_le {B : ℝ} (hX : ∑ v, log (card (X v)) ≤ B) :
    ∏ v, (card (X v) : ℝ) ≤ exp B :=
  (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => le_exp_log _).trans
    ((exp_sum _ _).symm.trans_le (exp_le_exp.2 hX))

theorem card_product_words_le_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  push_cast [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, card_fin]
  rw [prod_pow, prod_mul_distrib, show 2 * B * l = l * (B + B) by ring, exp_nat_mul,
    exp_add]
  gcongr
  exacts [prod_card_le_exp_of_sum_log_le hX, prod_card_le_exp_of_sum_log_le hY]

omit [DecidableEq V] in
theorem sum_log_card_words_le {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simpa [← mul_sum, mul_comm] using mul_le_mul_of_nonneg_right hN l.cast_nonneg

end CongruenceApproximationBounds

namespace TensorValuation.IsReductionCompatible

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem tensor_pow_product_equiv {l : ℕ} (H : F.IsReductionCompatible (approx_tensor_pow l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.IsReductionCompatible (approx_tensor_pow l (Shukta.tensorProductLocalFactorization x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (placeTensor b y)) := by
  simpa only [F.pow] using (H.tensorProductLocalFactorization (hb.approx_tensor_pow l) (CongruenceApproximationBounds.abs_tensor_pow_coeff_le hβ l)).subtractProfiles (S := approx_tensor_pow l (Shukta.tensorProductLocalFactorization x b))
    (fun v w => (fst ∘ w, snd ∘ w)) fun z => by
      simp [approx_tensor_pow, Shukta.tensorProductLocalFactorization, prod_mul_distrib]

theorem zeroPadBits {m r l ϱ : ℕ} (H : F.IsReductionCompatible (approx_tensor_pow m x) y θ δ h s) (hx : Integral x) {M : ℝ}
    (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) :
    F.IsReductionCompatible (approx_tensor_pow l (approx_tensor_pow ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (placeTensor x y)) := by
  have e := (finSumFinEquiv.trans (finCongr hm)).trans finProdFinEquiv.symm
  simpa only [F.pow] using (H.tensorProductLocalFactorization (hx.approx_tensor_pow r) (CongruenceApproximationBounds.abs_tensor_pow_coeff_le hM r)).subtractProfiles (S := approx_tensor_pow l (approx_tensor_pow ϱ x))
    (fun v w => (Function.uncurry w ∘ e ∘ .inl, Function.uncurry w ∘ e ∘ .inr)) fun z => by
      simp [approx_tensor_pow, Shukta.tensorProductLocalFactorization, Function.uncurry_def]
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]

/-- A signed tensor reduction transfers fractional approximation bounds with explicit dimension and summand overhead. -/
theorem approx_of_bounded_sign_reduction {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : HasDyadicSignApprox θ acc J S x)
    (H : ∀ θ', F.IsReductionCompatible x y θ' δ h s) :
    F.IsReductionCompatible S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, integerNodeProjectiveConv⟩ := hS
  simpa only [card_fin] using joinVal (x := S) (fun j => (H (2 ^ k j)⁻¹).applySignMatrices (A j))
    (let ⟨_, _, _, _, h3⟩ := H θ; (F.entropyProfile_nonneg _).trans h3) fun z => by simpa only [inv_mul_eq_div] using integerNodeProjectiveConv z

end TensorValuation.IsReductionCompatible

end Shukta
end
end
end
