module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import TensorRestriction.Spectral.ValuationFoundations
public import Valuation.Dyadic.LaurentEncoding
public import TensorValuation.Graph.IntegralRestrictions
import TensorRestriction.Combinatorics.SortingNetworks

/-! Relates placed spectral points to logarithmic tensor valuations and bounds the valuation of grid contractions by their placed cell costs. -/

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
  rw [placedSpectrumValue, show push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) from funext fun z ↦ by simp [push, Finset.sum_apply]]
  exact h.joinVal s _

/-- The spectral value of a sum is bounded by the larger summand value times the Boolean equality tensor value. -/
theorem placed_spectrum_add_le_max_mul [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    placedSpectrumValue φ y (S + T) ≤
      max (placedSpectrumValue φ y S) (placedSpectrumValue φ y T) *
        placedSpectrumValue φ y (equalityTensor (A := Bool) (univ : Finset V)) := by
  set m := max (placedSpectrumValue φ y S) (placedSpectrumValue φ y T)
  set u := placedSpectrumValue φ y (equalityTensor (A := Bool) (univ : Finset V))
  have := placed_pos h y hS
  have : 0 < m := this.trans_le (le_max_left _ _)
  have : 0 < u := placed_pos h y (equality_tensor_ne_zero _)
  have : 0 ≤ placedSpectrumValue φ y T := h.entropyProfile_nonneg _
  refine TensorRestrictionTheory.le_of_pow_le_polynomial_mul_pow (C := 1) 1 (by positivity) fun n ↦ ?_
  obtain ⟨W, hW, hres⟩ := exists_tensor_binomial_decomposition S T n
  rw [← placed_spectrum_tensor_pow h y, hW]
  refine (placed_spectrum_sum_le h y _ _).trans $ (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk ↦ (placed_spectrum_mono h y (hres k)).trans ?_).trans (by simp)
  simp only [placed_spectrum_tensor_mul h, placed_spectrum_tensor_pow h, mul_pow]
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
  have : push y T = fun z ↦ T (z p) := funext fun z ↦ by simp only [push, hp]
  rw [placedSpectrumValue, this, le_antisymm (h.single_site_tensor_valuation_le_one p T)
    (h.one_le_of_nonzero_evaluation _ (fun _ ↦ t) ht), log_one]

omit y in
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
    (by simpa [smul_smul, hc] using transportData F (.smul c⁻¹ (c • T)) y)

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
  simp
  exact le_antisymm ((transportData F (.sub' (fun _ _ ↦ ()) fun _ ↦ by rfl) y).trans (binary_complement_index_sum F y).le)
    (entropyProfile_nonneg F _)
  · rw [sum_insert hj, ← ih, ← mul F _ _ y (h j)]
    swap
    choose w hw using fun i ↦ Function.ne_iff.1 (h i)
    exact Function.ne_iff.2 ⟨fun v i ↦ w i v, prod_ne_zero_iff.2 fun i _ ↦ hw i⟩
    refine F.congr ⟨.sub' (fun _ x ↦ (x j, x)) fun x ↦ ?_, .sub' (fun _ x ↦ Function.update x.2 j x.1) fun x ↦ ?_⟩ y
      <;> simp [tensorProductLocalFactorization, hj]
    exact .inl (prod_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi hj])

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
    F.val (placeTensor (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v)))
        y) =
      F.val (placeTensor S (y ∘ .inl)) + F.val (placeTensor T (y ∘ .inr)) := open Function in by
  obtain ⟨s, -⟩ := ne_iff.1 hS
  obtain ⟨t, -⟩ := ne_iff.1 hT
  simp only [← push' F]
  rw [← mul F _ _ _ (push_tensor_ne_zero hS _) (push_tensor_ne_zero hT _)]
  refine F.congr ⟨.sub' (Sum.rec (fun v x ↦ (update s v (l v x), t))
      (fun v x ↦ (s, update t v (r v x)))) ?_,
    .sub' (Sum.rec (fun v x ↦ (l v).symm (x.1 v)) (fun v x ↦ (r v).symm (x.2 v)))
      ?_⟩ y <;> intro z <;> simp [tensorProductLocalFactorization, Shukta.push]

protected theorem toActionUnit {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (placeTensor (equalityTensor (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := open Real Fintype in by
  cases isEmpty_or_nonempty A
  simp [Fintype.card_eq_zero]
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
  simp [e, ← w, log_pow] at a b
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
  ext
  simp [eq_comm, or_comm]

protected theorem graphTensor {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (placeTensor
        (graphTensor en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  simp [PlaneLineIndex.graph_tensor_eq_prod_edge_tensors,
    F.tensorFamilyProd _ fun _ ↦ equality_tensor_ne_zero _, equality_tensor_pair F]

theorem tensor_distance_nonneg (p q : P) : 0 ≤ F.d p q := triple_valuation_exponent_nonneg F _

theorem tensor_distance_self (p : P) : F.d p p = 0 := by simp [d, g, val_eq_zero_of_constant_placement F]

theorem tensor_distance_comm (p q : P) : F.d p q = F.d q p := g_eq_of_range_eq F (by ext; simp [or_comm])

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
  simp [ha, sum_insert ha]
  linarith

theorem valuation_dist_triangle (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have e : Function.update ![p, q] 1 r = ![p, r] := by simp [funext_iff, Fin.forall_fin_two]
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
  simp at hs
  rcases s.eq_empty_or_nonempty with rfl | e
  simpa [zero F] using hb
  obtain ⟨i, rfl⟩ := card_eq_one.1 (hs.antisymm e.card_pos)
  simpa using h i (by simp)
  obtain ⟨t, ht, e⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
  rw [pow_succ] at hs
  have a := ih (s \ t) (by rw [card_sdiff_of_subset ht]
                           omega) fun i hi ↦ h i (sdiff_subset hi)
  have d := ih t (by omega) fun i hi ↦ h i (ht hi)
  rw [← sum_sdiff ht]
  have l := add F (X := X)
  simp [F.toActionUnit] at l
  grind [max_def, zero, entropyProfile_nonneg, Nat.cast_succ, add_mul]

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
    (sum_le_card_nsmul univ _ _ fun j _ ↦ by grw [t j])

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
  apply h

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

@[simp] theorem comap_d_eq (f : Q → P) (p q : Q) : (F.pullbackTensorValuation f).d p q = F.d (f p) (f q) := congrArg F.g (by ext i; fin_cases i <;> rfl)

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
    exact le_of_tendsto_of_tendsto (h _) (h _) (H.mono fun _ hi ↦ by apply hi <;> assumption)⟩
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
  simp only [TensorRestrictionTheory.ofFiniteTensor]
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
  simp [TensorRestrictionTheory.d, TensorRestrictionTheory.g, e, expValuation,
    ofFiniteTensor, equality_tensor_ne_zero, equality_tensor_pair F]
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

theorem cell_edge_at_axis (i : Fin 2) (a n : Fin g) (b : Bool) :
    cellEdge (cellAtAxis i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by fin_cases i <;> decide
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
    rintro ⟨rfl, hx⟩
    exact ⟨fun ⟨i, b, n⟩ ↦ by cases b <;> simp [boundaryToEdge, hx], fun _ _ _ ↦ rfl⟩
  simp only [routedStatusFiberSum, combineSideInputs, Fintype.prod_boole, ← ite_and]
  rw [sum_congr rfl fun e _ ↦ if_congr (key e) rfl rfl]
  simp [ite_and, boundaryEqualityTensor]

theorem contract_grid_zero_of_cell_zero {B : GridCell g → (CellLeg → Q) → ℚ} {s : GridCell g} (h : B s = 0) : routedStatusFiberSum B = 0 := by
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
  simp only [Finset.sum_apply, apply_local_matrices_weighted_subst, push, tensorFamilyProd, routedStatusFiberSum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp
                                      exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem boundary_equality_pow_apply (n : ℕ) (x : HeckeAnalyticTransfer g → Fin n → Q) :
    approx_tensor_pow n (boundaryEqualityTensor g Q) x = boundaryEqualityTensor g _ x := by
  simp only [approx_tensor_pow, boundaryEqualityTensor, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h i j ↦ funext fun a ↦ h a i j, fun h a i j ↦ congrFun (h i j) a⟩

end GridTensorExpansion

open GridTensorExpansion

theorem contract_grid_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : GridCell g → ι → (CellLeg → Q) → ℚ) :
    routedStatusFiberSum (fun s => ∑ i, B s i) = ∑ i : GridCell g → ι, routedStatusFiberSum fun s => B s (i s) := by
  funext x
  simp only [routedStatusFiberSum, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ by split_ifs <;> simp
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
  simp only [boundary_equality_pow_apply, boundaryEqualityTensor]
  refine if_congr ⟨fun hx d L ↦ by simp [coarsenBoundary, hx], fun hx d l ↦ funext fun i ↦ ?_⟩ rfl rfl
  simpa [coarsenBoundary, Prod.mk.eta, ι.injective.extend_apply] using congrFun (congrFun (hx d (Fin.mkDivMod l (ι i).1)) (ι i).2.1) (ι i).2.2

namespace GridTensorExpansion

section DivisibilityBounds
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem sum_fixed_twos_eq_prod (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have h : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
      ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := fun p ↦ by
    by_cases hp : p ∈ S <;> simp [hp, Fin.sum_univ_three]
  simp_rw [h, Fintype.prod_sum, prod_ite_zero]
  exact sum_congr rfl fun w _ ↦ by simp [Finset.ext_iff]

/-- The sum over words with sufficiently many even factors is an integer multiple of the corresponding power of two. -/
theorem sum_many_twos_mem_zmultiples (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n)
    (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈
      AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose n hn using hs
  choose m hm using h2
  rw [← sum_fiberwise univ fun w : P → Fin 3 ↦ ({p | w p = 2} : Finset P)]
  refine sum_mem fun S _ ↦ ?_
  simp +contextual only [sum_filter]
  by_cases h : A ≤ #S
  simp only [if_pos h]
  rw [sum_fixed_twos_eq_prod]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then m p else n p - 2 * m p, ?_⟩
  push_cast [zsmul_eq_mul]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h, show (2 : ℚ) ^ #S = ∏ p, if p ∈ S then 2 else 1 by simp [prod_ite_mem], ← prod_mul_distrib]
  exact prod_congr rfl fun p _ ↦ by split_ifs <;> linarith [hm p, hn p]
  simp [h, zero_mem]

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
  have : (⌊Int.fract θ * 2 ^ A⌋ : ℝ) / 2 ^ A ≤ Int.fract θ := (div_le_iff₀ h2).2 h1
  have : 0 ≤ 1 / (2 : ℝ) ^ A := by positivity
  linarith

abbrev IsGeneratedSubspace (g k j : ℕ) := Fin j → GridCell g → Fin k → Fin 3

abbrev HasApproximatePairingLowerBound (g k j : ℕ) := Fin j × GridCell g × Fin k

variable {j : ℕ}

def flat : IsGeneratedSubspace g k j ≃ (HasApproximatePairingLowerBound g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def projectiveGridSize (ω : IsGeneratedSubspace g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem color_count_eq_sum_cell_counts (ω : IsGeneratedSubspace g k j) (c : Fin 3) : projectiveGridSize ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [projectiveGridSize, card_filter, Fintype.sum_prod_type]
  rfl

/-- Records the multiplicity of each color at every cell for a fixed assignment layer. -/
def coloringProfile (ω : IsGeneratedSubspace g k j) (i : Fin j) : CellColorProfile g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem profile_mem_iff_counts_lt (ω : IsGeneratedSubspace g k j) (A A' : ℕ) :
    coloringProfile ω ∈ pairCompatibility g k j A A' ↔ projectiveGridSize ω 2 < A ∧ projectiveGridSize ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s ↦ by
    rw [← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _]
    simp
  simp [pairCompatibility, coloringProfile, color_count_eq_sum_cell_counts, h]

variable (L : Fin 3 → (CellLeg → Q) → ℚ)

def evalTensorPresentation (ω : IsGeneratedSubspace g k j) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, routedStatusFiberSum (fun s => mapGeneratedSubspace L (ω i s)) fun e => x e i

/-- The boundary equality tensor power expands into the sum of all contracted three-color assignments. -/
theorem boundary_pow_eq_sum_colorings (h : L 0 + L 1 + L 2 = combineSideInputs Q) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    approx_tensor_pow j (boundaryEqualityTensor g (Fin k → Q)) x = ∑ ω : IsGeneratedSubspace g k j, evalTensorPresentation L ω x := by
  rw [← contract_grid_opposite_eq_boundary, opposite_equality_eq_sum_words L h, contract_grid_sum]
  simp only [approx_tensor_pow, Finset.sum_apply, evalTensorPresentation]
  rw [Fintype.prod_sum]

/-- A profile tensor is the sum of contracted words having the prescribed cellwise multiplicities. -/
theorem profile_tensor_eq_sum_words (τ : CellColorProfile g k) : initialIndicatorProfile L τ = ∑ w : GridCell g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then routedStatusFiberSum fun s => mapGeneratedSubspace L (w s) else 0 := by
  have h : ∀ s, unpackInputCoordinates L k (fun c ↦ (τ s c : ℕ)) = ∑ w : Fin k → Fin 3,
      if ∀ c, #{l | w l = c} = (τ s c : ℕ) then mapGeneratedSubspace L w else 0 := fun s ↦ by
    funext z
    simp [unpackInputCoordinates, mapGeneratedSubspace, Finset.sum_apply, ite_apply]
  simp only [initialIndicatorProfile, h, contract_grid_sum, contract_grid_ite_zero]

/-- The tensor product of profile tensors expands over colorings matching the given sequence of profiles. -/
theorem prod_profiles_eq_sum_colorings (τ : Fin j → CellColorProfile g k) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    tensorFamilyProd (X := fun _ _ => Fin k → Q) (fun i => initialIndicatorProfile L (τ i)) x =
      ∑ ω : IsGeneratedSubspace g k j, if coloringProfile ω = τ then evalTensorPresentation L ω x else 0 := by
  simp only [tensorFamilyProd, profile_tensor_eq_sum_words, Finset.sum_apply, ite_apply, Pi.zero_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [prod_ite_zero]
  simp [funext_iff, Fin.ext_iff, coloringProfile, evalTensorPresentation]

/-- Summing over admissible profiles equals summing contraction terms over colorings satisfying both multiplicity bounds. -/
theorem sum_profiles_eq_sum_good_colorings (A A' : ℕ) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    ∑ τ ∈ pairCompatibility g k j A A', tensorFamilyProd (X := fun _ _ => Fin k → Q) (fun i => initialIndicatorProfile L (τ i)) x =
      ∑ ω : IsGeneratedSubspace g k j, if projectiveGridSize ω 2 < A ∧ projectiveGridSize ω 1 < A' then evalTensorPresentation L ω x else 0 := by
  simp only [prod_profiles_eq_sum_colorings]
  rw [sum_comm]
  simp only [sum_ite_eq, profile_mem_iff_counts_lt]

/-- A contraction term can be expressed explicitly as a sum over compatible internal labels. -/
theorem term_eq_contraction_sum (ω : IsGeneratedSubspace g k j) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    evalTensorPresentation L ω x = ∑ E : Fin j → GridEdge g → Fin k → Q, if ∀ i p, E i (boundaryToEdge p) = x p i then
      ∏ p : HasApproximatePairingLowerBound g k j, L (flat ω p) (fun l => E p.1 (cellEdge p.2.1 l) p.2.2) else 0 := by
  simp only [evalTensorPresentation, routedStatusFiberSum, mapGeneratedSubspace]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun E _ => by rw [prod_ite_zero]
                                    simp [Fintype.prod_prod_type, flat]

variable {L} {e b : ℝ}

/-- The contribution of colorings with at least the threshold number of color-two positions is divisible by the corresponding power of two. -/
theorem coloring_tail_eq_two_pow_mul_int (h : IsSplitCodimOne L e b) (A : ℕ) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    ∑ ω : IsGeneratedSubspace g k j, (if A ≤ projectiveGridSize ω 2 then evalTensorPresentation L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  simp only [← sum_filter, term_eq_contraction_sum]
  rw [sum_comm]
  refine sum_mem fun E _ ↦ ?_
  have hm := sum_many_twos_mem_zmultiples (fun (p : HasApproximatePairingLowerBound g k j) c ↦ L c fun l ↦ E p.1 (cellEdge p.2.1 l) p.2.2)
    (fun p ↦ by
      have := congrFun h.sum fun l ↦ E p.1 (cellEdge p.2.1 l) p.2.2
      simp only [Pi.add_apply, combineSideInputs] at this
      split_ifs at this
      exacts [⟨1, by simpa⟩, ⟨0, by simpa⟩])
    (fun p ↦ h.even _) A
  rwa [← flat.sum_comp, ← sum_filter] at hm

/-- A coloring term with many occurrences of the small component has the corresponding multiplicative absolute bound. -/
theorem abs_coloring_term_le_of_one_count (h : IsSplitCodimOne L e b) {A' : ℕ} {ω : IsGeneratedSubspace g k j} (hω : A' ≤ projectiveGridSize ω 1)
    (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) : |(evalTensorPresentation L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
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
  simp [filter_mem_eq_inter, filter_not, card_univ_diff, hcard]
  left
  ring_nf

/-- The contribution from colorings with many occurrences of color one satisfies an exponential absolute bound. -/
theorem abs_sum_large_one_count_le (h : IsSplitCodimOne L e b) (A A' : ℕ) (x : HeckeAnalyticTransfer g → Fin j → Fin k → Q) :
    |((∑ ω : IsGeneratedSubspace g k j, if projectiveGridSize ω 2 < A ∧ A' ≤ projectiveGridSize ω 1 then evalTensorPresentation L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have hB : 0 ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') :=
    mul_nonneg (pow_nonneg ((sum_nonneg fun _ _ ↦ abs_nonneg _).trans h.small) _) (pow_nonneg (zero_le_one.trans h.one_le) _)
  have hc : Fintype.card (IsGeneratedSubspace g k j) = 3 ^ (j * k * g ^ 2) := by
    simp
    ring
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) fun ω _ ↦ ?_).trans ?_)
  · split_ifs with hω
    exacts [abs_coloring_term_le_of_one_count h hω.2 x, by simpa using hB]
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
      fun x => by simp only [boundary_equality_pow_apply, boundaryEqualityTensor]
                  split_ifs <;> simp⟩
  refine ⟨t / 2 ^ A, fun x ↦ m * ι x + t * n x, fun x ↦ ?_⟩
  have hP := (boundary_pow_eq_sum_colorings L h.sum x).trans (sum_congr rfl fun ω _ ↦
    (by split_ifs <;> simp_all <;> omega : evalTensorPresentation L ω x =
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
  have hc : (t : ℝ) / 2 ^ A * 2 ^ A = t := div_mul_cancel₀ _ (by positivity)
  all_goals first | ring1 |
    linear_combination (θ - t / 2 ^ A) * (hι x).1 + t / 2 ^ A * hP' + n x * hc

end RoutedStatusCoordinate

namespace RoutedStatusCoordinate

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
  FourPointObstruction.FourCycleContraction.contractTensorWithCovector t.table fun v => z (cycleLeg v)

theorem abs_cell_cycle_sum_le (t : FourCycleTensorPresentation u) (x) : |t.evalTensorPresentation x| ≤ 2 ^ (2 * u) := by
  have h := FourPointObstruction.FourCycleContraction.abs_cycle_contract_le t.table x
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' t.hp] at h
  rw [FourPointObstruction.FourCycleContraction.term_eq_contraction_sum, abs_div, abs_pow, abs_two, pow_mul']
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ one_le_two)).trans (by exact_mod_cast h)

/-- The integer cell cycle sum is an integral restriction of the four-cycle graph tensor with the specified edge widths. -/
theorem cell_cycle_sum_restricts_graph (t : FourCycleTensorPresentation u) : IsIntegralRestriction (fun z => (cellCycleSum t z : ℚ))
    (graphTensor cellCycleEndpoint fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine IsIntegralRestriction.of_local_edge_factors cycleLeg
    ![fun x y ↦ t.table 0 x (y 0) (y 2), fun x y ↦ t.table 1 x (y 0) (y 3),
      fun x y ↦ t.table 2 x (y 1) (y 3), fun x y ↦ t.table 3 x (y 1) (y 2)] (fun f x y y' h ↦ ?_) fun z ↦ ?_
  fin_cases f <;> simp_all [AgreeOnIncidentEdges, Fin.forall_fin_succ, cellCycleEndpoint, cycleLeg, ValuationConstructions.cycleIncidence]
  simp only [cellCycleSum, FourPointObstruction.FourCycleContraction.contractTensorWithCovector, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul, ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

theorem opposite_equality_eq_crossing (z : CellLeg → Fin (2 ^ u)) :
    combineSideInputs _ z = fourCycleDiagonalIndicator u fun v => z (cycleLeg v) := by
  unfold combineSideInputs fourCycleDiagonalIndicator
  push_cast
  exact if_congr (by simp [Fin.forall_fin_two, cycleLeg, eq_comm]) rfl rfl

theorem sum_abs_cell_le_card_mul {T : (CellLeg → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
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
  have one n : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have h43 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 ^ (3 * u))
  set D := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z ↦ (cellCycleSum (t j) z : ℚ)
  set Z' := fun z : CellLeg → Fin (2 ^ u) ↦ 2 * (Z fun v ↦ z (cycleLeg v) : ℚ)
  have key z : |((D z : ℚ) : ℝ)| ≤ 2 ^ u * 2 ^ (3 * u) ∧
      |(((combineSideInputs (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 2 ^ u * 2 ^ (3 * u) := by
    set x := fun v ↦ z (cycleLeg v)
    have hs : |∑ j, (t j).evalTensorPresentation x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans $ sum_le_sum
            fun j _ ↦ abs_cell_cycle_sum_le _ _
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp
                                      gcongr
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).evalTensorPresentation x := by
      simp [D, x, cellCycleSum, FourPointObstruction.FourCycleContraction.term_eq_contraction_sum, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := le_self_pow₀ one_le_two (by omega)
    have hc : (0 : ℝ) ≤ fourCycleDiagonalIndicator u x ∧ (fourCycleDiagonalIndicator u x : ℝ) ≤ 1 := by
      unfold fourCycleDiagonalIndicator
      split_ifs <;> norm_num
    obtain ⟨a₁, a₂⟩ := abs_le.1 (integerNodeProjectiveConv x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    have := one ((C₀ + 5) * u)
    simp only [Pi.sub_apply, Z', opposite_equality_eq_crossing, abs_le]
    push_cast [hD]
    and_intros <;> linarith
  refine ⟨![D, combineSideInputs _ - D - Z', Z'], t, rfl, ⟨?_, fun z ↦ ⟨Z _, rfl⟩,
    (sum_abs_cell_le_card_mul fun z ↦ (key z).2.1).trans ?_, one _, one_le_pow₀ one_le_two,
    (sum_abs_cell_le_card_mul fun z ↦ (key z).1).trans (le_of_eq (by ring)),
    (sum_abs_cell_le_card_mul fun z ↦ (key z).2.2).trans (le_of_eq (by ring))⟩⟩
  ext
  simp
  ring
  rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
  have : (0 : ℝ) < 2 ^ (C₀ * u) := by positivity
  field_simp
  nlinarith

end RoutedStatusCoordinate

namespace RoutedStatusCoordinate

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The equality tensor admits an integral four-cycle graph representation with explicit edge alphabet sizes. -/
theorem equality_tensor_cycle_representation :
    HasLocalTensorFactorization cellCycleEndpoint (equalityTensor (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine .trans (.sub' (fun _ a (_ : Fin 3) ↦ a) fun x ↦ ?_) (graph_tensor_merge_parallel_edges Fin.castSucc fun e ↦ by simp [show ∀ e, #{e' | Fin.castSucc e' = e} = ![1, 1, 1, 0] e by decide])
  simp [equalityTensor, graphTensor, Fin.forall_fin_succ, cellCycleEndpoint, ValuationConstructions.cycleIncidence, cycleLeg, Prod.forall, Fin.forall_fin_two]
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

end RoutedStatusCoordinate

namespace RoutedStatusCoordinate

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

theorem profile_eq_sum_refinements (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) :
    unpackInputCoordinates L k τ = ∑ ν, refinedProfileTensor L R τ ν := by
  funext z
  have hp (c w) : ∑ o, selectedGradedLayers L R c o w = L c w := by
    fin_cases c <;> simp [selectedGradedLayers, Fintype.sum_option, h]
  simp only [unpackInputCoordinates, refinedProfileTensor, Finset.sum_apply, ← hp, Fintype.prod_sum]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

theorem refined_profile_smul (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    refinedProfileTensor (q • L) (q • R) τ ν = q ^ k • refinedProfileTensor L R τ ν := by
  funext z
  simp only [refinedProfileTensor, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, ← Fin.prod_const,
    ← prod_mul_distrib]
  congr! with ω _ _ i
  cases ν i <;> by_cases hc : ω i = 0 <;> simp [selectedGradedLayers, hc]

/-- The combined absolute sum of all refined profiles is bounded by a power of the total component mass. -/
theorem sum_abs_refined_profiles_le (τ : Fin 3 → ℕ) :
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
theorem refined_profile_eq_prod_mul_residual (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : CellLeg → Fin k → Q) :
    refinedProfileTensor L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * profileResidual L τ ν fun l i => z l i := by
  simp only [refinedProfileTensor, profileResidual, mul_sum, mul_ite, mul_zero]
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
  simp [hC]

theorem profile_residual_integral (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (profileResidual L τ ν) := by
  choose f hf using h
  exact fun z => ⟨_, by simp only [profileResidual, hf]
                        norm_cast⟩

theorem refined_profile_zero_of_count_ne {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    refinedProfileTensor L R τ ν = 0 := by
  funext z
  rw [refined_profile_eq_prod_mul_residual, Pi.zero_apply, profileResidual]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun ω _ ↦ if_neg ?_)
  rintro ⟨hC, hD⟩
  exact h (by rw [← hC 0]
              congr 1
              ext i
              simp [hD i])

variable {u : ℕ} {p : Fin J → ℕ}

/-- A refined profile has a cycle representation whose edge widths combine the selected components and remaining positions. -/
theorem refined_profile_cycle_representation (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, HasLocalTensorFactorization cellCycleEndpoint (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    HasLocalTensorFactorization cellCycleEndpoint (refinedProfileTensor L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by rw [hQ]
                                                   positivity)
  have h1 : HasLocalTensorFactorization cellCycleEndpoint (tensorFamilyProd fun i : Fin k ↦ (ν i).elim 1 R) fun e ↦
      ∏ i, 2 ^ ![(ν i).elim 0 p, (ν i).elim 0 p, (ν i).elim 0 (u - p ·),
        (ν i).elim 0 (u - p ·)] e := by
    refine HasLocalTensorFactorization.tensorFamilyProd fun i ↦ ?_
    cases ν i
    exacts [HasLocalTensorFactorization.trivialObject.mono fun _ ↦ Nat.one_le_two_pow, hR _]
  refine HasLocalTensorFactorization.mono ((IsIntegralRestriction.sub' (fun _ x ↦ (x, fun i ↦ x i)) (refined_profile_eq_prod_mul_residual τ ν)).trans (h1.tensorProductLocalFactorization (cycle_representation_of_integral (profile_residual_integral hL τ ν)))) fun e ↦ le_of_eq ?_
  rw [prod_pow_eq_pow_sum, Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul,
    ← pow_add]
  fin_cases e <;> simp [ha, hb, mul_assoc]

/-- Grouping refined profiles by their selected bit sum gives a cycle representation with explicit edge sizes. -/
theorem grouped_profile_cycle_representation (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, HasLocalTensorFactorization cellCycleEndpoint (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (P : ℕ) :
    HasLocalTensorFactorization cellCycleEndpoint (∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = P then refinedProfileTensor L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
        2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  refine HasLocalTensorFactorization.mono ((IsIntegralRestriction.joinVal fun ν ↦ ?_).trans (equality_tensor_cycle_representation.tensorProductLocalFactorization (.reductionChain_refl _))) fun e ↦ Nat.mul_le_mul (by simp) le_rfl
  split_ifs with hP
  by_cases hτ : #{i | ν i ≠ none} = τ 0
  have hk : P + ∑ i, (ν i).elim 0 (u - p ·) = u * τ 0 := by
    rw [← hP, ← hτ, ← sum_add_distrib, card_filter, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    cases ν i <;> simp [hp]
  have := card_filter_add_card_filter_not (s := univ) (ν · = none)
  have h2 : #{i | ¬ν i = none} = τ 0 := hτ
  simp only [card_univ, Fintype.card_fin] at this
  exact refined_profile_cycle_representation hQ hL hR τ ν (by omega) (by omega) (by omega)
  rw [refined_profile_zero_of_count_ne hτ]
  exact HasLocalTensorFactorization.inducedConstruction
  exact HasLocalTensorFactorization.inducedConstruction

/-- The total logarithmic edge size is bounded in terms of the alphabet width, profile multiplicity and number of summands. -/
theorem sum_log_edge_sizes_le {m : ℕ} (shift_scale_tendsto_atTop : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
      2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have hJ1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_cast
                                              omega)
  have hab : (min P (u * m) : ℝ) + ((u * m - P : ℕ) : ℝ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  norm_num [Fin.sum_univ_four, Real.log_mul, Real.log_pow, Nat.cast_sub hm, (by positivity : ((J : ℝ) + 1) ^ k ≠ 0)]
  nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤ 3 * k), hab,
    Real.log_nonneg one_le_two]

end RoutedStatusCoordinate

namespace RoutedStatusCoordinate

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
    ⟨fun _ ↦ 0, by simpa using hZeroTermFiniteOrScalePos, fun _ ↦ ⟨0, u.zero_le, HasLocalTensorFactorization.inducedConstruction.transportData⟩⟩, hS⟩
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
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast hScalarSignOrAnnihilation) hB0, fun k τ hτ ↦
    ⟨fun P ↦ ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then refinedProfileTensor L R₀ τ ν else 0,
    _, ?_, fun P ↦ ⟨fun i ↦ by positivity,
      ⟨q ^ k, pow_pos hScalarSignOrAnnihilation k, by push_cast
                                                      gcongr
                                                      linarith, ?_⟩, ?_, sum_log_edge_sizes_le shift_scale_tendsto_atTop hτ P⟩⟩⟩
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
  simp only [Finset.sum_apply, Rat.cast_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ ↦ by split_ifs <;> simp)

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
  simp only [contract_grid_smul] at hz
  exact hz

end RoutedStatusCoordinate

namespace TensorValuationExtension

open Real

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

/-- The first tensor restricts from the product of the second tensor and an equality tensor of the given cardinality. -/
def HasDiagonalRestriction (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  SpectralResolution S (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) T)

theorem HasDiagonalRestriction.of_equality_factor_card {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : SpectralResolution S (tensorProductLocalFactorization (equalityTensor (A := A) univ) T)) :
    HasDiagonalRestriction J S T :=
  h.trans (.sub' (fun _ z ↦ (Fintype.equivFinOfCardEq hA z.1, z.2)) fun _ ↦ by simp [tensorProductLocalFactorization, equalityTensor])

protected theorem HasDiagonalRestriction.tensorProductLocalFactorization {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : HasDiagonalRestriction J S T) (h' : HasDiagonalRestriction J' S' T') :
    HasDiagonalRestriction (J * J') (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  refine .of_equality_factor_card (A := Fin J × Fin J') (by simp) $ (SpectralResolution.tensorProductLocalFactorization h h').trans $
    .trans ?_ ((equality_tensor_prod_equiv univ).1.transportData.tensorProductLocalFactorization (.reductionChain_refl _))
  exact .sub' (fun v z ↦ ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ ↦ by simp only [tensorProductLocalFactorization]
               ring

protected theorem HasDiagonalRestriction.approx_tensor_pow {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : HasDiagonalRestriction J S T)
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
        nlinarith [mul_le_mul_of_nonneg_left hn' hη.le, mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))) (by positivity : (0 : ℝ) ≤ m * (n / (m * k) : ℕ))]

end TensorValuationExtension

end Shukta
end
end
