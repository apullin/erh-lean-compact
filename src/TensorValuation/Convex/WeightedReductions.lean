module

public import TensorValuation.Geometry.PlanarPerimeter
public import TensorValuation.Geometry.ValuationSquares
public import TensorValuation.Convex.ParameterizedValuations

/-! Develops weighted tensor valuations under integral polynomial reductions and proves graded power and log-sum-exp bounds. -/

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- An integer-polynomial matrix family reduces the target tensor to the source at the specified leading order. -/
def IsIntegralPolynomialReduction (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ) (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  IsTensorDegeneration (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T

/-- A valuation on tensors over fixed sites with subset growth costs and laws for reductions, tensor powers, sums, and unit tensors. -/
structure FixedIndexTensorValuation (V : Type) [Fintype V] [DecidableEq V] where
  val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G : ℝ
  g : Finset V → ℝ
  g_nonneg : ∀ S, 0 ≤ g S
  subset_growth_le_global : ∀ S, g S ≤ G
  mono : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ}, IsIntegralRestriction S T → S ≠ 0 → val S ≤ val T
  tensor_product_val_le_add : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ}, S ≠ 0 → T ≠ 0 → val (tensorProductLocalFactorization S T) ≤ val S + val T
  pow : ∀ {X : V → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (n : ℕ), T ≠ 0 →
    val (approx_tensor_pow n T) = n * val T
  sum_le : ∀ {X : V → Type} {ι : Type} [∀ v, Fintype (X v)] [Fintype ι]
    (T : ι → (∀ v, X v) → ℚ) {s : ℝ}, (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 →
    val (∑ i, T i) ≤ s + G * Real.log (Fintype.card ι)
  inducedRankedMorphism : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, IsIntegralPolynomialReduction A e S T →
    S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]
    [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V), T ≠ 0 →
    val (tensorProductLocalFactorization T (equalityTensor (A := M) S)) = val T + g S * Real.log (Fintype.card M)

def selectedGradedLayers {Λ : V → Type} (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then approx_tensor_pow n T z else 0

/-- Sums the coordinate weights with multiplicities prescribed by the profile. -/
def profileWeight {Λ : V → Type} [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) (τ : ∀ v, Λ v → ℕ) : ℝ :=
  ∑ v, ∑ l, β v l * τ v l

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V)

/-- Takes the supremum of normalized values of nonzero tensor-power slices after adding their coordinate weights. -/
def weightedTensorValue (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ selectedGradedLayers (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (selectedGradedLayers (fun _ a => a) T n τ) + profileWeight wt τ) / n}

end FixedIndexTensorValuation
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def comparisonMap (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem label_count_lt_length_succ (c : A → L) (a : Fin n → A) (l : L) : comparisonMap c a l < n + 1 :=
  Nat.lt_succ_of_le <| (card_filter_le _ _).trans (card_univ.trans (Fintype.card_fin n)).le

theorem sum_labels_eq_weighted_count [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * comparisonMap c a l := by
  classical
  rw [← sum_fiberwise univ (fun i => c (a i))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, mul_comm, comparisonMap]

theorem label_counts_eq_of_symbol_counts_eq (c : A → L) {a b : Fin n → A}
    (h : comparisonMap (fun x => x) a = comparisonMap (fun x => x) b) : comparisonMap c a = comparisonMap c b := by
  classical
  funext l
  have key : ∀ a : Fin n → A,
      (comparisonMap c a l : ℝ) = ∑ x, (if c x = l then (1 : ℝ) else 0) * comparisonMap (fun x => x) a x := fun a => by
    rw [← sum_labels_eq_weighted_count (fun x => x) a fun x => if c x = l then (1 : ℝ) else 0]; simp [comparisonMap]
  exact_mod_cast (key a).trans (by rw [h, ← key b] : _ = (comparisonMap c b l : ℝ))

end count

theorem restrict_subst_is_coordinate_reduction {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v)
    (p : ∀ v, X v → Prop) (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) : IsIntegralRestriction R T := by
  classical
  refine IsIntegralRestriction.subtractProfiles (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hx : ∀ v, p v (x v)
  · simp [hR x hx, hx]
  · obtain ⟨v, statusFlagWeight⟩ := not_forall.1 hx
    rw [hZeroCondition x hx, prod_eq_zero (mem_univ v) (by simp [statusFlagWeight]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem graded_layer_apply_of_profile_eq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, comparisonMap (c v) (z v) = τ v) : selectedGradedLayers c T n τ z = approx_tensor_pow n T z :=
  ite_eq_left fun v l => congrFun (h v) l

theorem graded_layer_apply_of_profile_ne {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ¬∀ v, comparisonMap (c v) (z v) = τ v) : selectedGradedLayers c T n τ z = 0 :=
  ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem profile_eq_of_graded_layer_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : selectedGradedLayers c T n τ z ≠ 0) : ∀ v, comparisonMap (c v) (z v) = τ v :=
  not_not.1 fun hn => h (graded_layer_apply_of_profile_ne c T hn)

theorem tensor_pow_apply_ne_zero_of_layer {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : selectedGradedLayers c T n τ z ≠ 0) : approx_tensor_pow n T z ≠ 0 := by
  rwa [graded_layer_apply_of_profile_eq c T (profile_eq_of_graded_layer_ne_zero h)] at h

theorem profile_weight_eq_sum_coord_weights [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ}
    {z : ∀ v, Fin n → X v} (h : ∀ v, comparisonMap (c v) (z v) = τ v) :
    profileWeight β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_labels_eq_weighted_count (c v) (z v) (β v), h v]

theorem graded_layer_coordinate_reduction (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    IsIntegralRestriction (selectedGradedLayers c T n τ) (approx_tensor_pow n T) :=
  restrict_subst_is_coordinate_reduction (fun _ w => w) (fun v w => comparisonMap (c v) w = τ v) (fun _ => graded_layer_apply_of_profile_eq c T)
    fun _ => graded_layer_apply_of_profile_ne c T

/-- Records each coordinate's label multiplicities as finite indices bounded by the word length. -/
def boundedCountProfile (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) :=
  ⟨comparisonMap (c v) (z v) l, label_count_lt_length_succ ..⟩

theorem sum_profile_supported_apply [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, comparisonMap (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0)
    (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = U (boundedCountProfile c z) z := by
  rw [Finset.sum_apply, sum_eq_single (boundedCountProfile c z) _ (by simp)]
  intro τ _ hτ
  refine hU τ z fun h => hτ ?_
  funext v l
  exact Fin.ext (congrFun (h v) l).symm

theorem sum_graded_layers_eq_tensor_pow [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v)
    (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), selectedGradedLayers c T n (fun v l => τ v l) = approx_tensor_pow n T := by
  funext z
  exact (sum_profile_supported_apply _ (fun τ _ h => graded_layer_apply_of_profile_ne c T h) z).trans
    (graded_layer_apply_of_profile_eq c T fun _ => rfl)

theorem log_card_count_profiles [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) =
      (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [Fintype.card_pi, prod_pow_eq_pow_sum, Real.log_pow]

/-- Equates arrays with two finite indices and arrays indexed by the product of their sizes. -/
def finMulArrowEquiv2 (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem tensor_pow_mul_apply_flatten {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (approx_tensor_pow (m * n) T fun v => finMulArrowEquiv2 (X v) m n (z v)) = approx_tensor_pow m (approx_tensor_pow n T) z := by
  rw [approx_tensor_pow, ← finProdFinEquiv.prod_comp]
  simp [finMulArrowEquiv2, approx_tensor_pow, Fintype.prod_prod_type]

theorem sum_fin_mul_arrow_eq_sum_sum {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (finMulArrowEquiv2 A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← finProdFinEquiv.sum_comp]
  simp [finMulArrowEquiv2, Fintype.sum_prod_type]

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

set_option linter.unusedSectionVars false

/-- Applies the integer-polynomial coordinate matrices to a rational tensor and returns its polynomial coefficient at the chosen input. -/
def intPolynomialTensorAction (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    Polynomial ℚ :=
  ∑ z : ∀ v, Y v, (∏ v, (A v (x v) (z v)).map (Int.castRingHom ℚ)) * Polynomial.C (T z)

/-- An integral polynomial reduction is equivalent to factoring out the prescribed power and obtaining the source coefficient as the constant term. -/
theorem polynomial_reduction_iff_factorization {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} : IsIntegralPolynomialReduction A e S T ↔
      ∀ x, ∃ q : Polynomial ℚ, intPolynomialTensorAction A T x = Polynomial.X ^ e * q ∧ q.coeff 0 = S x := by
  change (∀ x, ∀ i ≤ e, (intPolynomialTensorAction A T x).coeff i = if i = e then S x else 0) ↔ _
  refine forall_congr' fun x => ⟨fun h => ?_, fun ⟨q, hq, h0⟩ i hi => ?_⟩
  · obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.2 fun d (hd : d < e) => by
      simpa [hd.ne] using h d hd.le
    exact ⟨q, hq, by simpa [hq, Polynomial.coeff_X_pow_mul'] using h e le_rfl⟩
  rw [hq, Polynomial.coeff_X_pow_mul']
  rcases hi.lt_or_eq with hi | rfl
  · simp [hi.ne, not_le.2 hi]
  · simp [h0]

theorem IsIntegralPolynomialReduction.of_same_polynomial_action {A : ∀ v, X v → Y v → Polynomial ℤ}
    {B : ∀ v, X v → Z v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (hB : ∀ x, intPolynomialTensorAction B U x = intPolynomialTensorAction A T x) :
    IsIntegralPolynomialReduction B e S U :=
  fun x i hi => (congrArg (Polynomial.coeff · i) (hB x)).trans (h x i hi)

theorem IsIntegralPolynomialReduction.target_ne_zero {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x => by simpa using (h x e le_rfl).symm)

theorem polynomial_action_tensor_pow_apply (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (n : ℕ)
    (x : ∀ v, Fin n → X v) :
    intPolynomialTensorAction (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (approx_tensor_pow n T) x =
      ∏ i, intPolynomialTensorAction A T fun v => x v i := by
  simp only [intPolynomialTensorAction]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun (v : V) (_ : Fin n) => Y v) _ _ fun z => ?_
  simp only [Polynomial.map_prod, approx_tensor_pow, map_prod, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem IsIntegralPolynomialReduction.approx_tensor_pow {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (n : ℕ) :
    IsIntegralPolynomialReduction (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (e * n)
      (approx_tensor_pow n S) (approx_tensor_pow n T) := by
  choose q hq h0 using polynomial_reduction_iff_factorization.1 h
  refine polynomial_reduction_iff_factorization.2 fun x => ⟨∏ i, q fun v => x v i, ?_, ?_⟩
  · simp only [polynomial_action_tensor_pow_apply, hq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      pow_mul]
  · simp [Polynomial.coeff_zero_prod, h0, Shukta.approx_tensor_pow]

/-- An integral polynomial tensor reduction whose nonzero matrix entries and target coefficients respect the source and target weights. -/
def IsWeightMonotoneReduction (S : (∀ v, X v) → ℚ) (ws : (∀ v, X v) → ℝ) (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) :
    Prop :=
  ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), IsIntegralPolynomialReduction A e S T ∧
    ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z

namespace IsWeightMonotoneReduction
variable {S : (∀ v, X v) → ℚ} {ws : (∀ v, X v) → ℝ} {T : (∀ v, Y v) → ℚ} {wt : (∀ v, Y v) → ℝ}

theorem of_local_vertex_factors (A : ∀ v, X v → Y v → ℤ) (h : ∀ x, S x = applyLocalMatrices (fun v a b => (A v a b : ℚ)) T x)
    (hw : ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z) : IsWeightMonotoneReduction S ws T wt := by
  refine ⟨fun v a b => Polynomial.C (A v a b), 0, polynomial_reduction_iff_factorization.2 fun x => ⟨_, (one_mul _).symm, ?_⟩,
    fun x z hz hA => hw x z hz fun v => by simpa using hA v⟩
  simp [intPolynomialTensorAction, h, applyLocalMatrices, Polynomial.coeff_zero_prod]

theorem reductionChain_refl (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : IsWeightMonotoneReduction T wt T wt := by
  classical
  refine of_local_vertex_factors (fun v a b => if a = b then 1 else 0) (fun x => ?_) fun x z _ hA => ?_
  · simp [applyLocalMatrices, Fintype.prod_boole, ← funext_iff]
  · obtain rfl : x = z := funext fun v => by simpa using hA v
    exact le_rfl

theorem approx_tensor_pow (h : IsWeightMonotoneReduction S ws T wt) (n : ℕ) :
    IsWeightMonotoneReduction (approx_tensor_pow n S) (fun x => ∑ i, ws fun v => x v i) (approx_tensor_pow n T) fun z => ∑ i, wt fun v => z v i := by
  obtain ⟨A, e, hL, hw⟩ := h
  exact ⟨_, e * n, hL.approx_tensor_pow n, fun x z hz hA => sum_le_sum fun i _ =>
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ _)) fun v => prod_ne_zero_iff.1 (hA v) i (mem_univ _)⟩

theorem pullbackTensorValuation (h : IsWeightMonotoneReduction S ws T wt) (f : ∀ v, Z v → X v) (p : ∀ v, Z v → Prop)
    {R : (∀ v, Z v) → ℚ} {wr : (∀ v, Z v) → ℝ}
    (hR : ∀ x, (∀ v, p v (x v)) → R x = S fun v => f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hr : ∀ x, (∀ v, p v (x v)) → wr x ≤ ws fun v => f v (x v)) : IsWeightMonotoneReduction R wr T wt := by
  classical
  obtain ⟨A, e, hL, hw⟩ := h
  choose q hq h0 using polynomial_reduction_iff_factorization.1 hL
  refine ⟨fun v c b => if p v c then A v (f v c) b else 0, e, polynomial_reduction_iff_factorization.2 fun x => ?_,
    fun x z hz hB => ?_⟩
  · by_cases hx : ∀ v, p v (x v)
    · exact ⟨q fun v => f v (x v), by rw [← hq]; simp [intPolynomialTensorAction, hx], by rw [h0, hR x hx]⟩
    refine ⟨0, ?_, by simp [hZeroCondition x hx]⟩
    obtain ⟨v, statusFlagWeight⟩ := not_forall.1 hx
    rw [mul_zero]
    exact sum_eq_zero fun z _ => by rw [prod_eq_zero (mem_univ v) (by simp [statusFlagWeight]), zero_mul]
  have hx : ∀ v, p v (x v) := fun v => by_contra fun statusFlagWeight => hB v (by simp [statusFlagWeight])
  exact (hr x hx).trans (hw _ z hz fun v => by simpa [hx v] using hB v)

theorem rename (h : IsWeightMonotoneReduction S ws T wt) (e : ∀ v, Z v ≃ Y v) {U : (∀ v, Z v) → ℚ}
    {targetWeight : (∀ v, Z v) → ℝ} (hU : ∀ z, U z = T fun v => e v (z v))
    (hu : ∀ z, (wt fun v => e v (z v)) ≤ targetWeight z) : IsWeightMonotoneReduction S ws U targetWeight := by
  obtain ⟨A, k, hL, hw⟩ := h
  refine ⟨fun v a b => A v a (e v b), k, hL.of_same_polynomial_action fun x => ?_, fun x z hz hA =>
    (hw x _ (by rwa [← hU]) hA).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z => by rw [hU]; rfl

theorem restrictToDigitInterval {w : ℝ} (h : IsWeightMonotoneReduction S (fun _ => w) T wt) {U : (∀ v, Y v) → ℚ}
    (hU : ∀ z, w ≤ wt z → U z = T z) (hDistinguishedDigitCondition : ∀ z, wt z < w → U z = 0) :
    ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), IsIntegralPolynomialReduction A e S U := by
  obtain ⟨A, k, hL, hw⟩ := h
  refine ⟨A, k, hL.of_same_polynomial_action fun x => sum_congr rfl fun z _ => ?_⟩
  rcases le_or_gt w (wt z) with hz | hz
  · rw [hU z hz]
  by_cases hT : T z = 0
  · simp [hDistinguishedDigitCondition z hz, hT]
  obtain ⟨v, statusFlagWeight⟩ : ∃ v, A v (x v) (z v) = 0 := by
    by_contra! hA; exact (hw x z hT hA).not_gt hz
  have : ∏ u, (A u (x u) (z u)).map (Int.castRingHom ℚ) = 0 :=
    prod_eq_zero (mem_univ v) (by simp [statusFlagWeight])
  simp [hDistinguishedDigitCondition z hz, this]

end IsWeightMonotoneReduction
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem le_of_mul_le_add_log_mul_succ {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V)

theorem val_tensor_pow_zero (T : (∀ v, X v) → ℚ) : φ.val (approx_tensor_pow 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : IsIntegralRestriction (approx_tensor_pow 0 U) (approx_tensor_pow 0 W) :=
    restrict_subst_is_coordinate_reduction (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [approx_tensor_pow]) (by simp)
  have h0 : approx_tensor_pow 0 (approx_tensor_pow 0 T) ≠ 0 := fun h => by simpa [approx_tensor_pow] using congrFun h fun _ i => i.elim0
  have h1 : approx_tensor_pow 0 T ≠ 0 := fun h => by simpa [approx_tensor_pow] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (approx_tensor_pow 0 T)) h1) (this ▸ φ.mono (z (approx_tensor_pow 0 T) T) h0)

theorem graded_layer_val_le_pow_mul {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : selectedGradedLayers c T n τ ≠ 0) : φ.val (selectedGradedLayers c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (graded_layer_coordinate_reduction c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [val_tensor_pow_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => tensor_pow_apply_ne_zero_of_layer hz ?_
  simp [hT, approx_tensor_pow, hn.ne']

/-- Each nonzero tensor-power slice has value plus weight bounded by the power times the slope with logarithmic overhead. -/
def HasWeightedSliceBound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, selectedGradedLayers (fun _ a => a) T n τ ≠ 0 →
    φ.val (selectedGradedLayers (fun _ a => a) T n τ) + profileWeight wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem HasWeightedSliceBound.prime_weight_le_log_ratio (h : φ.HasWeightedSliceBound T wt s C)
    (hR : IsWeightMonotoneReduction R (fun _ => w) (approx_tensor_pow n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ profileWeight wt fun v l => (τ v l : ℕ) then selectedGradedLayers (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, comparisonMap (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [graded_layer_apply_of_profile_ne _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then approx_tensor_pow n T z else 0 := by
    have ht : ∀ v, comparisonMap (fun a => a) (z v) = fun l => (boundedCountProfile (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [sum_profile_supported_apply _ hU, ← profile_weight_eq_sum_coord_weights wt ht]
    simp only [U]; split_ifs <;> simp [graded_layer_apply_of_profile_eq _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.restrictToDigitInterval (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.target_ne_zero h0)
  rw [log_card_count_profiles] at hb
  linarith [φ.inducedRankedMorphism hA h0]

theorem HasWeightedSliceBound.le (h : φ.HasWeightedSliceBound T wt s C)
    (hR : IsWeightMonotoneReduction R (fun _ => w) (approx_tensor_pow n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine le_of_mul_le_add_log_mul_succ (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.approx_tensor_pow m).rename (fun v => (finMulArrowEquiv2 (X v) m n).symm) (U := approx_tensor_pow (m * n) T)
    (targetWeight := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← tensor_pow_mul_apply_flatten]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (sum_fin_mul_arrow_eq_sum_sum (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.prime_weight_le_log_ratio hm (tensor_power_ne_zero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem bdd_above_weighted_slice_values (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ selectedGradedLayers (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (selectedGradedLayers (fun _ a => a) T n τ) + profileWeight wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), profile_weight_eq_sum_coord_weights wt (profile_eq_of_graded_layer_ne_zero hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.graded_layer_val_le_pow_mul hp]

theorem has_weighted_slice_bound_at_sup (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.HasWeightedSliceBound T wt (φ.weightedTensorValue T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [profile_weight_eq_sum_coord_weights wt (profile_eq_of_graded_layer_ne_zero hz)] using φ.graded_layer_val_le_pow_mul hp
  have : _ ≤ φ.weightedTensorValue T wt := le_csSup (φ.bdd_above_weighted_slice_values T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

/-- A nonzero weighted reduction to a tensor power has value plus its weight bounded by the power times the weighted tensor value. -/
theorem val_add_weight_le_weighted_pow (hR : IsWeightMonotoneReduction R (fun _ => w) (approx_tensor_pow n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedTensorValue T wt :=
  (φ.has_weighted_slice_bound_at_sup T wt).le hR h0

/-- A nonzero coordinate restriction of a tensor power with uniformly bounded-below selected weights satisfies the corresponding weighted valuation bound. -/
theorem val_add_weight_le_of_slice_subst (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = approx_tensor_pow n T fun v => f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedTensorValue T wt :=
  φ.val_add_weight_le_weighted_pow ((IsWeightMonotoneReduction.reductionChain_refl _ _).pullbackTensorValuation f p hR hZeroCondition hw) h0

theorem weighted_tensor_value_le (h0 : T ≠ 0) (h : ∀ n τ, selectedGradedLayers (fun _ a => a) T n τ ≠ 0 →
    φ.val (selectedGradedLayers (fun _ a => a) T n τ) + profileWeight wt τ ≤ n * s) : φ.weightedTensorValue T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => comparisonMap (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [graded_layer_apply_of_profile_eq (τ := fun v => comparisonMap (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, approx_tensor_pow,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.Shukta.TensorValuations.IsWeightMonotoneReduction.selectedGradedLayers {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {targetWeight : (∀ v, Y v) → ℝ}
    (h : IsWeightMonotoneReduction (approx_tensor_pow n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U targetWeight) :
    IsWeightMonotoneReduction (selectedGradedLayers c T n τ) (fun _ => profileWeight β τ) U targetWeight :=
  h.pullbackTensorValuation (fun _ a => a) (fun v a => comparisonMap (c v) a = τ v) (fun _ hx => graded_layer_apply_of_profile_eq c T hx)
    (fun _ hx => graded_layer_apply_of_profile_ne c T hx) fun _ hx => (profile_weight_eq_sum_coord_weights β hx).le

theorem HasWeightedSliceBound.weighted_tensor_value_le {φ : FixedIndexTensorValuation V} (h : φ.HasWeightedSliceBound T wt s C) (h0 : T ≠ 0) :
    φ.weightedTensorValue T wt ≤ s :=
  φ.weighted_tensor_value_le h0 fun n _ hp => h.le ((IsWeightMonotoneReduction.reductionChain_refl (approx_tensor_pow n T) _).selectedGradedLayers (fun _ a => a) wt) hp

end FixedIndexTensorValuation
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section fixedIndexValuation
variable (F : TensorValuation P) (y : V → P)

/-- The subset copy tensor adds subset growth times the logarithm of its alphabet size to the original tensor valuation. -/
theorem val_tensor_subset_copy {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (placeTensor (tensorProductLocalFactorization T (equalityTensor (A := M) S)) y) =
      F.val (placeTensor T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (equality_tensor_ne_zero _), F.val_equality_tensor_finset]

/-- Restricts a tensor valuation to a fixed family of sites, using the growth of each subset of sites as its local cost. -/
def fixedIndexValuation : FixedIndexTensorValuation V where
  val T := F.val (placeTensor T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.triple_valuation_exponent_nonneg _
  subset_growth_le_global _ := F.g_le_of_range_subset (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.transportData h0
  tensor_product_val_le_add hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.comparison_bound_of_compatibility T y h h0
  inducedRankedMorphism h _ := F.inducedRankedMorphism h y
  unit := val_tensor_subset_copy F y

@[simp] theorem fixed_index_valuation_val (T : (∀ v, X v) → ℚ) : (fixedIndexValuation F y).val T = F.val (placeTensor T y) := rfl
@[simp] theorem fixed_index_valuation_global_growth : (fixedIndexValuation F y).G = F.g y := rfl
@[simp] theorem fixed_index_valuation_subset_growth (S : Finset V) : (fixedIndexValuation F y).g S = F.g fun v : S => y v := rfl
end fixedIndexValuation

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem graded_val_add_weight_le_mul_sup (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : selectedGradedLayers c T n τ ≠ 0) :
    φ.val (selectedGradedLayers c T n τ) + profileWeight β τ ≤ n * φ.weightedTensorValue T fun v a => β v (c v a) :=
  φ.val_add_weight_le_weighted_pow (.selectedGradedLayers c β (.reductionChain_refl _ _)) h

theorem weighted_val_zero_weight_eq {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.weightedTensorValue T 0 = φ.val T := by
  refine le_antisymm (φ.weighted_tensor_value_le h0 fun _ _ h => by simpa [profileWeight] using φ.graded_layer_val_le_pow_mul h) ?_
  simpa using φ.val_add_weight_le_of_slice_subst (n := 1) (w := 0) (wt := 0) (fun _ a _ => a)
    (fun _ _ => True) (by simp [approx_tensor_pow]) (by simp) (by simp) h0

theorem weighted_val_le_add_of_weight_bound {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt comparisonWeight : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, comparisonWeight v (x v) + c) : φ.weightedTensorValue T wt ≤ φ.weightedTensorValue T comparisonWeight + c := by
  refine φ.weighted_tensor_value_le h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw w := (profile_weight_eq_sum_coord_weights w (profile_eq_of_graded_layer_ne_zero hz)).trans sum_comm
  have hb := sum_le_sum fun i hi =>
    h _ (prod_ne_zero_iff.1 (tensor_pow_apply_ne_zero_of_layer hz) i hi)
  simp [sum_add_distrib] at hb
  have := φ.graded_val_add_weight_le_mul_sup (fun _ a => a) comparisonWeight T n τ hp
  rw [hw] at this ⊢
  linarith only [hb, this]

private theorem weighted_val_le_of_monotone_reduction {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : IsWeightMonotoneReduction S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.weightedTensorValue S ws ≤
        φ.weightedTensorValue T wt := by
  refine φ.weighted_tensor_value_le h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.approx_tensor_pow n
  exact φ.val_add_weight_le_weighted_pow
    (.selectedGradedLayers (fun _ => id) ws ⟨A, e, hl, fun x z hz hA => sum_comm.trans_le ((hw x z hz hA).trans_eq sum_comm)⟩) hp

/-- A weight-monotone integer matrix action cannot increase the weighted valuation of a nonzero tensor. -/
theorem weighted_val_le_of_int_matrix {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = applyLocalMatrices (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt :=
  φ.weighted_val_le_of_monotone_reduction (.of_local_vertex_factors A h hw) h0

/-- A weight-monotone integral polynomial reduction cannot increase the weighted valuation of a nonzero tensor. -/
theorem weighted_val_le_of_int_poly_reduction {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : IsIntegralPolynomialReduction A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt :=
  φ.weighted_val_le_of_monotone_reduction ⟨A, e, h, hw⟩ h0

theorem weighted_val_le_of_coordinate_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt :=
  φ.weighted_val_le_of_monotone_reduction ((IsWeightMonotoneReduction.reductionChain_refl T _).pullbackTensorValuation
    f (fun _ _ => True) (fun x _ => h x) (by simp) fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

/-- The weighted valuation of a tensor product with additive coordinate weights is at most the sum of the weighted valuations. -/
theorem weighted_tensor_mul_val_le_add {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.weightedTensorValue (tensorProductLocalFactorization S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.weightedTensorValue S ws + φ.weightedTensorValue T
        wt := by
  refine φ.weighted_tensor_value_le (tensor_mul_ne_zero hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hsig := profile_eq_of_graded_layer_ne_zero hz
  let τ := fun v => comparisonMap Prod.fst (z v)
  let κ := fun v => comparisonMap Prod.snd (z v)
  let A := selectedGradedLayers (fun _ a => a) S n τ
  let B := selectedGradedLayers (fun _ a => a) T n κ
  let p v (a : Fin n → X v × Y v) := comparisonMap (fun a => a) a = σ v
  let f v (a : Fin n → X v × Y v) := (fun i => (a i).1, fun i => (a i).2)
  have heq : ∀ x, (∀ v, p v (x v)) →
      selectedGradedLayers (fun _ a => a) (tensorProductLocalFactorization S T) n σ x =
        tensorProductLocalFactorization A B (fun v => f v (x v)) := by
    intro x hx
    have h v := (hx v).trans (hsig v).symm
    simp only [A, B, f, tensorProductLocalFactorization, graded_layer_apply_of_profile_eq _ _ hx,
      graded_layer_apply_of_profile_eq (τ := τ) (fun _ a => a) _ (fun v => label_counts_eq_of_symbol_counts_eq Prod.fst (h v)),
      graded_layer_apply_of_profile_eq (τ := κ) (fun _ a => a) _ (fun v => label_counts_eq_of_symbol_counts_eq Prod.snd (h v)),
      approx_tensor_pow, prod_mul_distrib]
  have hn := heq z hsig ▸ hz
  have ha : A ≠ 0 := fun h => hn (by simp [tensorProductLocalFactorization, h])
  have hb : B ≠ 0 := fun h => hn (by simp [tensorProductLocalFactorization, h])
  have hr := (φ.mono (restrict_subst_is_coordinate_reduction f p heq fun _ h => graded_layer_apply_of_profile_ne _ _ h) hp).trans
    (φ.tensor_product_val_le_add ha hb)
  simp only [profile_weight_eq_sum_coord_weights _ hsig, sum_add_distrib,
    ← profile_weight_eq_sum_coord_weights ws (c := fun _ => Prod.fst) (z := z) (fun _ => rfl),
    ← profile_weight_eq_sum_coord_weights wt (c := fun _ => Prod.snd) (z := z) (fun _ => rfl)]
  linarith only [hr, φ.graded_val_add_weight_le_mul_sup (fun _ a => a) ws S n τ ha,
    φ.graded_val_add_weight_le_mul_sup (fun _ a => a) wt T n κ hb]

private theorem weighted_tensor_prod_val_le_sum {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.weightedTensorValue (tensorFamilyProd fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.weightedTensorValue (T (u i)) wt := by
  induction n with
  | zero =>
    change φ.weightedTensorValue _ 0 ≤ 0
    rw [φ.weighted_val_zero_weight_eq (tensor_family_prod_ne_zero hu)]
    exact (φ.val_tensor_pow_zero 0).le
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h (i : Fin n) := hu i.succ
    refine le_trans ?_ (add_le_add_right (ih _ h) _)
    refine le_trans ?_ (φ.weighted_tensor_mul_val_le_add (hu 0) (tensor_family_prod_ne_zero h) wt _)
    exact φ.weighted_val_le_of_coordinate_map (fun _ a => (a 0, fun i => a i.succ))
      (fun _ => by simp only [tensorFamilyProd, tensorProductLocalFactorization, Fin.prod_univ_succ])
      (tensor_family_prod_ne_zero hu) fun _ _ => (Fin.sum_univ_succ _).le

/-- Tensor powers multiply the weighted valuation by the exponent when their coordinate weights are summed across factors. -/
theorem weighted_tensor_pow_val_eq_mul {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.weightedTensorValue (approx_tensor_pow n T) (fun v a => ∑ i, wt v (a i)) = n * φ.weightedTensorValue T wt := by
  refine le_antisymm ?_ ?_
  · rw [tensor_pow_eq_family_prod]
    simpa using φ.weighted_tensor_prod_val_le_sum (fun _ : Fin n => T) wt id fun _ => h0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change _ ≤ φ.weightedTensorValue _ 0
    simpa [φ.val_tensor_pow_zero] using (φ.weighted_val_zero_weight_eq (tensor_power_ne_zero h0 0)).ge
  have hn' : (0 : ℝ) < n := by positivity
  rw [← le_div_iff₀' hn']
  refine φ.weighted_tensor_value_le h0 fun m τ hp => ?_
  rw [mul_div_assoc', le_div_iff₀ hn']
  have := φ.val_add_weight_le_of_slice_subst (T := approx_tensor_pow n T) (wt := fun v a => ∑ i, wt v (a i))
    (w := n * profileWeight wt τ) (fun _ a j i => a i j) (fun v a => ∀ i, comparisonMap (fun a => a) (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (tensor_power_ne_zero hp n)
  · linarith only [this, φ.pow n hp]
  · simpa only [approx_tensor_pow, graded_layer_apply_of_profile_eq _ _ (fun v => hx v _)] using prod_comm
  · push Not at hx
    obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (graded_layer_apply_of_profile_ne _ _ fun h => hi (h v))
  · have e i := profile_weight_eq_sum_coord_weights wt fun v => hx v i
    apply le_of_eq
    calc (n : ℝ) * profileWeight wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

theorem weighted_val_mono_of_slice_comparison (ψ : FixedIndexTensorValuation V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, selectedGradedLayers (fun _ a => a) T n τ ≠ 0 →
      φ.val (selectedGradedLayers (fun _ a => a) T n τ) ≤ ψ.val (selectedGradedLayers (fun _ a => a) T n τ)) :
    φ.weightedTensorValue T wt ≤ ψ.weightedTensorValue T wt :=
  φ.weighted_tensor_value_le h0 fun n τ hp => by
    linarith only [h n τ hp, ψ.graded_val_add_weight_le_mul_sup (fun _ a => a) wt T n τ hp]

/-- A graded layer of a sum power decomposes into graded products bounded by the sum of their factors' weighted valuations. -/
private theorem exists_graded_sum_prod_expansion {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      selectedGradedLayers (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + profileWeight wt τ ≤ ∑ i, φ.weightedTensorValue (T (u i)) wt := by
  classical
  let p v (a : Fin n → X v) := ∀ l, comparisonMap (fun a => a) a l = τ v l
  refine ⟨fun u z => if ∀ v, p v (z v) then tensorFamilyProd (fun i => T (u i)) z else 0, ?_, fun u hu => ?_⟩
  · ext z
    simp [selectedGradedLayers, p, comparisonMap, Finset.sum_apply, sum_ite_irrel, approx_tensor_pow, tensorFamilyProd, Fintype.prod_sum]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hT i (h : T (u i) = 0) := hz (by
    simp only [Pi.zero_apply, ite_eq_right_iff, tensorFamilyProd]
    exact fun _ => prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.weighted_tensor_prod_val_le_sum T wt u hT)⟩
  simpa using φ.val_add_weight_le_of_slice_subst (n := 1) (wt := fun v a => ∑ i, wt v (a i))
    (fun _ a _ => a) p (fun _ h => by simp [approx_tensor_pow, h]) (fun _ h => ite_eq_right h)
    (fun _ h => by simp [profile_weight_eq_sum_coord_weights wt (fun v => funext (h v))]) hu

/-- A nonzero weighted sum has value at most a common summand bound plus the logarithmic cost of the index set. -/
theorem weighted_sum_val_le_add_log_card {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.weightedTensorValue (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.weightedTensorValue (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.weighted_tensor_value_le hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.exists_graded_sum_prod_expansion T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - profileWeight wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have := sum_le_sum (s := univ) fun i _ => h _ (hT i)
    simp at this
    linarith only [this, hle]) hp
  simp [Real.log_pow] at this
  linarith only [this]

/-- The exponential of a nonzero sum's weighted valuation is bounded by the sum of exponentials over its nonzero summands. -/
theorem exp_weighted_sum_val_le_sum_exp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.weightedTensorValue (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.weightedTensorValue (T m) wt / G) := by
  classical
  let N := {m // T m ≠ 0}
  let U (m : N) := T m
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  let s m := φ.weightedTensorValue (U m) wt
  let a := ∑ m, Real.exp (s m / G)
  rw [← sum_filter_ne_zero (f := T)] at hs ⊢
  simp only [sum_subtype (univ.filter (T · ≠ 0)) (p := (T · ≠ 0)) (by simp)] at hs ⊢
  rw [← Real.le_log_iff_exp_le (show 0 < a from
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩), div_le_iff₀' h0]
  refine HasWeightedSliceBound.weighted_tensor_value_le (C := φ.G * Fintype.card N) ?_ hs
  intro n τ hp
  obtain ⟨W, hW, hb⟩ := φ.exists_graded_sum_prod_expansion U wt n τ
  let cl (u : Fin n → N) := boundedCountProfile (fun _ a => a) (fun _ : Unit => u) ()
  let b (k : N → Fin (n + 1)) := ∑ m, s m * (k m : ℕ)
  have ec u : (∑ i, s (u i)) = b (cl u) := sum_labels_eq_weighted_count (fun a => a) u s
  have hE : _ = a ^ n := (Fintype.sum_pow _ _).symm
  simp_rw [← Real.exp_sum, ← sum_div, ec] at hE
  rw [hW, ← Fintype.sum_fiberwise cl W] at hp ⊢
  have hF := φ.sum_le _ (s := n * (G * Real.log a) - profileWeight wt τ) (fun k hk => ?_) hp
  · simp [Real.log_pow] at hF
    linarith only [hF]
  have hf := φ.sum_le (fun u : {u // cl u = k} => W u) (s := b k - profileWeight wt τ) (fun u hu =>
    le_sub_iff_add_le.2 ((hb u hu).2.trans_eq ((ec u).trans (congrArg b u.2)))) hk
  have he := sum_le_univ_sum_of_nonneg (s := univ.filter (fun u => cl u = k))
    (f := fun u => Real.exp (b (cl u) / G)) (by intro; positivity)
  rw [sum_subtype _ (p := fun u => cl u = k) (by simp), hE] at he
  simp [show ∀ u : {u // cl u = k}, cl u = k from Subtype.property, nsmul_eq_mul] at he
  have : Nonempty {u // cl u = k} := ⟨(exists_ne_zero_of_sum_ne_zero hk).choose⟩
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hl
  field_simp at hl
  grw [hG] at hf
  linarith only [hf, hl]

theorem exists_common_top_time (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, selectedGradedLayers c T n τ ≠ 0 ∧ n * (φ.weightedTensorValue T fun v a => β v (c v a)) ≤ φ.val (selectedGradedLayers c T n τ) + profileWeight β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  let L (τ : ∀ v, Λ v → Fin (n + 1)) := selectedGradedLayers c T n fun v l => τ v l
  let w v (a : Fin n → X v) := ∑ i, β v (c v (a i))
  have e : ∑ τ, L τ = approx_tensor_pow n T := sum_graded_layers_eq_tensor_pow c T n
  have hs : ∑ τ, L τ ≠ 0 := e.symm ▸ tensor_power_ne_zero h0 n
  obtain ⟨τ, ht, hmax⟩ := exists_max_image _ (fun τ => φ.weightedTensorValue (L τ) w)
    (filter_nonempty_iff.2 (exists_ne_zero_of_sum_ne_zero hs))
  have h := φ.weighted_sum_val_le_add_log_card L w (fun u hu => hmax u (by simpa)) hs
  simp only [e, w, log_card_count_profiles, φ.weighted_tensor_pow_val_eq_mul h0 (fun v a => β v (c v a))] at h
  have ht := (mem_filter.1 ht).2
  refine ⟨fun v l => τ v l, ht, h.trans (add_le_add_left ?_ _)⟩
  rw [← φ.weighted_val_zero_weight_eq ht]
  exact φ.weighted_val_le_add_of_weight_bound ht fun x hx =>
    by simp [profile_weight_eq_sum_coord_weights β (profile_eq_of_graded_layer_ne_zero hx)]

end FixedIndexTensorValuation
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
open Flat (halfSupportIntegral)
open PlanarSupport hiding continuous_planar_support
variable {V V' : Type} [Fintype V] [Fintype V']

theorem family_perimeter_eq_semiperimeter (y : V → EuclideanPlane) : halfSupportIntegral y = supportSemiperimeter (Set.range y) := by
  simp only [Flat.halfSupportIntegral, supportSemiperimeter, support_range_eq_iSup]

section sets
variable {K K' : Set EuclideanPlane}

theorem continuous_planar_support (hK : Bornology.IsBounded K) : Continuous (fixedPart K) :=
  PlanarSupport.continuous_planar_support hK

theorem semiperimeter_singleton (p : EuclideanPlane) : supportSemiperimeter {p} = 0 := by
  simp only [supportSemiperimeter, support_singleton, integral_projection_full_circle, zero_div]

private theorem semiperimeter_empty : supportSemiperimeter ∅ = 0 := by simp [supportSemiperimeter, support_empty_set]

private theorem semiperimeter_mono_of_nonempty (h : K ⊆ K') (hSideCondition : K.Nonempty)
    (hK' : Bornology.IsBounded K') : supportSemiperimeter K ≤ supportSemiperimeter K' := by
  simpa using semiperimeter_le_of_support_offset (hK'.subset h) hK' 0 0 fun θ => by
    simpa [projection_zero] using support_mono_of_nonempty h hSideCondition hK' θ

theorem semiperimeter_nonneg (hK : Bornology.IsBounded K) : 0 ≤ supportSemiperimeter K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact semiperimeter_empty.ge
  · exact (semiperimeter_singleton p).ge.trans (semiperimeter_mono_of_nonempty (by simpa using hp) ⟨p, rfl⟩ hK)

theorem semiperimeter_mono (h : K ⊆ K') (hK' : Bornology.IsBounded K') : supportSemiperimeter K ≤ supportSemiperimeter K' := by
  rcases K.eq_empty_or_nonempty with rfl | hSideCondition
  · exact semiperimeter_empty.le.trans (semiperimeter_nonneg hK')
  · exact semiperimeter_mono_of_nonempty h hSideCondition hK'

theorem semiperimeter_convex_hull (hK : Bornology.IsBounded K) : supportSemiperimeter (convexHull ℝ K) = supportSemiperimeter K := by
  rw [supportSemiperimeter, supportSemiperimeter, support_convex_hull_eq hK]

private theorem semiperimeter_two_point_range (p q : EuclideanPlane) : supportSemiperimeter (Set.range ![p, q]) = dist p q := by
  simp only [supportSemiperimeter, support_two_points_eq_max, integral_max_projection_full_circle]; ring

theorem dist_le_semiperimeter_of_mem (hK : Bornology.IsBounded K) {p q : EuclideanPlane} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ supportSemiperimeter K := by
  rw [← semiperimeter_two_point_range]
  exact semiperimeter_mono (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem semiperimeter_minkowski_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : supportSemiperimeter (K + K') = supportSemiperimeter K + supportSemiperimeter K' := by
  simp only [supportSemiperimeter, support_minkowski_add hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_planar_support hK).intervalIntegrable _ _)
    ((continuous_planar_support hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem semiperimeter_smul_nonneg (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : supportSemiperimeter (t • K) = t * supportSemiperimeter K := by
  simp only [supportSemiperimeter, support_smul_nonneg K ht, intervalIntegral.integral_const_mul]; ring

theorem semiperimeter_le_of_directed_dist (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : supportSemiperimeter K ≤ supportSemiperimeter K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hSideCondition
  · rw [semiperimeter_empty]; exact add_nonneg (semiperimeter_nonneg hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine semiperimeter_le_of_support_offset hK hK' 0 δ fun θ => support_le_of_projection_le hSideCondition fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [projection_le_add_dist θ p q, projection_le_support_of_mem hK' hq θ, projection_zero θ]

/-- Every nonempty bounded planar set has a nonempty finite subset with semiperimeter arbitrarily close to its own. -/
theorem exists_finset_semiperimeter_ge (hK : Bornology.IsBounded K) (hSideCondition : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧ supportSemiperimeter K - ε ≤ supportSemiperimeter S := by
  obtain ⟨t, hFiniteApproxContainment, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have tendsto_of_approximation : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set EuclideanPlane), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := hSideCondition
  refine ⟨htf.toFinset, ?_, by simpa using hFiniteApproxContainment, ?_⟩
  · obtain ⟨q, hq, -⟩ := tendsto_of_approximation p hp
    exact ⟨q, by simpa using hq⟩
  · have := semiperimeter_le_of_directed_dist (Finset.finite_toSet _).isBounded (by positivity) tendsto_of_approximation
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem upper_add_lower_support_integral (y : V → EuclideanPlane) : upperSupportIntegral y + lowerSupportIntegral y = halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter, supportSemiperimeter, upperSupportIntegral, lowerSupportIntegral, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (continuous_support_finite_range y).intervalIntegrable _ _

theorem family_perimeter_nonneg (y : V → EuclideanPlane) : 0 ≤ halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter]; exact semiperimeter_nonneg (is_bounded_finite_point_range y)

theorem family_perimeter_le_of_hull_mem (y : V → EuclideanPlane) (y' : V' → EuclideanPlane)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : halfSupportIntegral y ≤ halfSupportIntegral y' := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_convex_hull (is_bounded_finite_point_range y')]
  exact semiperimeter_mono (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (is_bounded_finite_point_range y'))

theorem family_perimeter_eq_of_range_eq (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : Set.range y = Set.range y') :
    halfSupportIntegral y = halfSupportIntegral y' := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, h]

theorem family_perimeter_smul_nonneg (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : halfSupportIntegral (fun v => t • y v) = t * halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_smul_nonneg (is_bounded_finite_point_range y) ht, Set.smul_set_range]

theorem family_perimeter_translate (y : V → EuclideanPlane) (c : EuclideanPlane) : halfSupportIntegral (fun v => y v + c) = halfSupportIntegral y := by
  cases isEmpty_or_nonempty V
  · exact congrArg halfSupportIntegral (funext fun v => isEmptyElim v)
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, supportSemiperimeter, supportSemiperimeter]
  simp only [support_range_translate]
  rw [intervalIntegral.integral_add ((continuous_support_finite_range y).intervalIntegrable _ _)
    ((continuous_directional_projection c).intervalIntegrable _ _), integral_projection_full_circle, add_zero]

theorem family_perimeter_const (p : EuclideanPlane) : halfSupportIntegral (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [family_perimeter_eq_semiperimeter, Set.range_eq_empty, semiperimeter_empty]
  · rw [family_perimeter_eq_semiperimeter, Set.range_const, semiperimeter_singleton]

theorem family_perimeter_le_of_pointwise_dist (y y' : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    halfSupportIntegral y ≤ halfSupportIntegral y' + Real.pi * δ := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter]
  exact semiperimeter_le_of_directed_dist (is_bounded_finite_point_range y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem family_perimeter_two_points (p q : EuclideanPlane) : halfSupportIntegral ![p, q] = dist p q := by rw [family_perimeter_eq_semiperimeter, semiperimeter_two_point_range]

theorem family_perimeter_three_points (p q r : EuclideanPlane) : halfSupportIntegral ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |directionalProjection θ d| := fun d => (continuous_directional_projection d).abs
  have h2 := two_mul_semiperimeter_eq_width_int (is_bounded_finite_point_range ![p, q, r])
  simp only [triangle_width_eq_half_proj_variation] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    integral_abs_projection_half_circle, integral_abs_projection_half_circle, integral_abs_projection_half_circle] at h2
  · rw [family_perimeter_eq_semiperimeter, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem dist_ultralimit_representatives (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, plane_norm_eq_sqrt_sum_sq]; congr 1; simp; ring

theorem family_perimeter_trapezoid_eq {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    halfSupportIntegral ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := two_mul_semiperimeter_eq_half_sums (is_bounded_finite_point_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [interval_integral_congr_Icc (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => trapezoid_support_of_cos_nonneg ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    interval_integral_congr_Icc (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => trapezoid_support_of_cos_nonpos ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    integral_max_projection_half_circle, integral_max_projection_half_circle, dist_ultralimit_representatives, dist_ultralimit_representatives,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [family_perimeter_eq_semiperimeter]; simp at h2 ⊢; linarith

theorem sqrt_length_sq_add_sq_bounds {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem y_coord_le_upper_support_integral (k : V → EuclideanPlane) (i : V) : k i 1 ≤ upperSupportIntegral k := by
  have := interval_integral_mono_continuous Real.pi_pos.le (continuous_directional_projection (k i)) (continuous_support_finite_range k)
    fun θ _ => projection_le_support_range k i θ
  rw [integral_projection_zero_pi] at this
  rw [upperSupportIntegral]; linarith

theorem neg_y_coord_le_lower_support_integral (k : V → EuclideanPlane) (i : V) : -k i 1 ≤ lowerSupportIntegral k := by
  have := interval_integral_mono_continuous (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (continuous_directional_projection (k i))
    (continuous_support_finite_range k) fun θ _ => projection_le_support_range k i θ
  rw [integral_projection_pi_two_pi] at this
  rw [lowerSupportIntegral]; linarith

theorem upper_support_integral_translate [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) :
    upperSupportIntegral (fun v => k v + c) = upperSupportIntegral k + c 1 := by
  simp only [upperSupportIntegral, support_range_translate]
  rw [intervalIntegral.integral_add ((continuous_support_finite_range k).intervalIntegrable _ _)
    ((continuous_directional_projection c).intervalIntegrable _ _), integral_projection_zero_pi]; ring

/-- With the horizontal extremes attained, appending the bottom pair gives the upper support integral plus the depth and half the span. -/
theorem perimeter_add_bottom_pair (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    halfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperSupportIntegral k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have hLevelLe : a ≤ a' := hi ▸ (h i).2.1
  have hUniformUpperOrConvexity : upperSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperSupportIntegral k := by
    rw [upperSupportIntegral, upperSupportIntegral, interval_integral_congr_Icc Real.pi_pos.le fun θ hθ => support_add_bottom_pair_of_sin_nonneg k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have hUniformPointwiseBound : lowerSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [lowerSupportIntegral, interval_integral_congr_Icc (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => bottom_pair_support_of_sin_nonpos k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, integral_max_projection_half_circle, dist_ultralimit_representatives]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hLevelLe)]; ring
  rw [← upper_add_lower_support_integral, hUniformUpperOrConvexity, hUniformPointwiseBound]; ring

/-- A translated perturbation above a horizontal base gives a semiperimeter lower bound with explicit corrections for the two horizontal spans. -/
theorem perimeter_translate_union_lower_bound (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    halfSupportIntegral (fun o : Option V => o.elim !₂[0, H] base) + upperSupportIntegral k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      halfSupportIntegral (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, hGradedIndep⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hGradedIndep ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := support_insert_le_translated_union base k !₂[0, H] ⟨i0, hGradedIndep⟩
  let f θ := fixedPart (Set.range B) θ - fixedPart (Set.range A) θ - fixedPart (Set.range k) θ
  have hf : Continuous f := ((continuous_support_finite_range B).sub (continuous_support_finite_range A)).sub
    (continuous_support_finite_range k)
  have finite_alphabet_instance := const_mul_le_integral_of_le hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, support_perturbation_le_of_small_angle hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have alphabet_auxiliary_instance := const_mul_le_integral_of_le hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [support_insert_add_le_translate_union base k !₂[0, H] (θ := θ) fun v =>
      horizontal_projection_le_apex hH hϖ hY (hb v) hθ.1 hθ.2]
  have fintype_source_slots := const_mul_le_integral_of_le (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, support_range_le_of_norm_le (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (upperSupportIntegral B - upperSupportIntegral A - upperSupportIntegral k) := by
    simp only [f, upperSupportIntegral]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (continuous_support_finite_range _).intervalIntegrable _ _
      | exact ((continuous_support_finite_range _).sub (continuous_support_finite_range _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : lowerSupportIntegral A ≤ lowerSupportIntegral B := by
    rw [lowerSupportIntegral, lowerSupportIntegral]; gcongr
    exact interval_integral_mono_continuous (by linarith [Real.pi_pos]) (continuous_support_finite_range A)
      (continuous_support_finite_range B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← upper_add_lower_support_integral A, ← upper_add_lower_support_integral B]
  nlinarith

/-- A point inserted on the opposite side of the vertical segment changes the semiperimeter by the corresponding triangle excess. -/
theorem perimeter_insert_diff_eq_triangle (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (statusFlagWeight : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    halfSupportIntegral (fun o : Option V => o.elim b y) - halfSupportIntegral y = halfSupportIntegral ![0, !₂[0, H], b] - H := by
  have e := support_insert_diff_eq_triangle_diff y hu statusFlagWeight hy b hb
  have key := le_antisymm
    (semiperimeter_sub_le_of_support (is_bounded_finite_point_range _) (is_bounded_finite_point_range _) (is_bounded_finite_point_range _)
      (is_bounded_finite_point_range _) fun θ => (e θ).le)
    (semiperimeter_sub_le_of_support (is_bounded_finite_point_range _) (is_bounded_finite_point_range _) (is_bounded_finite_point_range _)
      (is_bounded_finite_point_range _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [statusFlagWeight] using (hy v).2.1
  have hE : halfSupportIntegral ![(0 : EuclideanPlane), !₂[0, H]] = H := by
    rw [family_perimeter_two_points, dist_comm, dist_zero_right, plane_norm_eq_sqrt_sum_sq]; simp [Real.sqrt_sq hH]
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, key, ← family_perimeter_eq_semiperimeter ![(0 : EuclideanPlane), !₂[0, H]], hE]

/-- A normalized flat admits a normalized reflected valuation with values obtained by reflecting the tensor positions. -/
theorem exists_reflected_normalized_flat (F : Flat) (h : F.IsPlacementHomogeneous) : ∃ G : Flat, G.IsPlacementHomogeneous ∧
    ∀ x : HasInjectiveSlotPlacement EuclideanPlane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : EuclideanPlane → EuclideanPlane := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [dist_ultralimit_representatives, dist_eq_norm, plane_norm_eq_sqrt_sum_sq]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : EuclideanPlane), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.toTensorValuation.pullbackTensorValuation r, fun p q => by rw [TensorValuation.comap_d_eq, F.d_eq_euclidean_dist, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace GradedSubspaceFamily

theorem exists_binary_specialization_prod [Fintype B] [DecidableEq B] [Fintype Z] (T : GradedSubspaceFamily B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.approx_tensor_pow (m * ν)).specializeParameters u' θ' x =
        ∏ s, (T.approx_tensor_pow ν).specializeParameters (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  ParameterizedTensorReduction.exists_binary_specialization_prod T m ν u θ hθ

end GradedSubspaceFamily

/-- Returns the set of planar positions of nodes lying in the given block. -/
def nodeFiberImage (node : A → B) (pos : A → EuclideanPlane) (b : B) : Set EuclideanPlane := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace ParameterizedTensorValuation
variable (ψ : ParameterizedTensorValuation P B G)

theorem entropyProfile_nonneg (T : GradedSubspaceFamily B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  ParameterizedTensorReduction.entropyProfile_nonneg ψ T y
theorem pow (T : GradedSubspaceFamily B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.approx_tensor_pow n) y = n * ψ.val T y :=
  ParameterizedTensorReduction.pow ψ T y n
theorem val_specialize_parameters_le (T : GradedSubspaceFamily B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (GradedSubspaceFamily.ofOrdinaryTensor B (T.specializeParameters u θ)) y ≤ ψ.val T y :=
  ParameterizedTensorReduction.val_specialize_parameters_le ψ T y u θ
theorem exists_realizing_log_valuation (hG : 0 < G) : ∃ F : TensorValuation P, ψ.ExtendsTensorValuation F id id :=
  ParameterizedTensorReduction.exists_realizing_log_valuation ψ hG
set_option linter.unusedVariables false in
theorem val_attach_labels_eq_add_info (hG : 0 < G) {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (allowedLabels : B → Finset M) (hM : ∀ b, (allowedLabels b).Nonempty) :
    ψ.val (T.attachIndexedLabels node allowedLabels) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (allowedLabels b).card :=
  ParameterizedTensorReduction.val_attach_labels_eq_add_info ψ h0 y node pos allowedLabels hM
theorem block_info_le_of_precomp {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  ParameterizedTensorReduction.block_info_le_of_precomp ψ b pos f
theorem subset_growth_le_block_info {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  ParameterizedTensorReduction.subset_growth_le_block_info ψ hF b pos
theorem block_info_insert_le_growth_diff (hG : 0 < G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) [Nonempty A] (b : B)
    (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  ParameterizedTensorReduction.block_info_insert_le_growth_diff ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem block_info_le_add_total_dist (hG : 0 < G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  ParameterizedTensorReduction.block_info_le_add_total_dist ψ hF b pos pos'

theorem exists_limit_of_valuation_cauchy {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → ParameterizedTensorValuation P B G) :
    ∃ ψ : ParameterizedTensorValuation P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : GradedSubspaceFamily B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  ParameterizedTensorReduction.exists_limit_of_valuation_cauchy hG 𝒰 Ψ
end ParameterizedTensorValuation

section ext
variable {Q P₀ : Type} (F : TensorValuation Q) (ι : P₀ → Q) (hRequiredSideCondition : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include hRequiredSideCondition hG

theorem exists_val_of_specialization_bounds [Nonempty V] {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B)
    (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, HasTensorSpecializationUpperBound F (T.approx_tensor_pow n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : ParameterizedTensorValuation P₀ B G, ψ.ExtendsTensorValuation F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  ParameterizedTensorReduction.exists_val_of_specialization_bounds hRequiredSideCondition (F := F.pullbackTensorValuation ι) hG h0 y node pos s r fun n M _ allowedLabels u θ hSideCondition => by
    rw [TensorValuation.comap_val_placed, Sum.comp_elim]; exact h n M allowedLabels u θ hSideCondition

theorem exists_val_of_contraction_bounds {J : Type} [Fintype J] (p₀ : P₀) {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → DependsOnAddedFibers y φ → contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ) ≠ 0 →
      F.val (placeTensor (contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤
        n * s) :
    ∃ ψ : ParameterizedTensorValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F ι Sum.inl ∧ ψ.val T y ≤ s :=
  ParameterizedTensorReduction.exists_val_of_contraction_bounds hRequiredSideCondition (F := F.pullbackTensorValuation ι) hG p₀ h0 y s h
end ext

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace Shukta.TensorValuations.CompactConvexSpecialization

def IsReductionCompatible (δ : ℝ) (K K' : Set EuclideanPlane) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convex_of_closed_hausdorff_approx {K : Set EuclideanPlane} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set EuclideanPlane, Convex ℝ K' ∧ IsReductionCompatible δ K K' ∧ IsReductionCompatible δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hK', h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hScaleGrowthBound⟩ := h1 q hq
  obtain ⟨z, hz, hNewDetNeZero⟩ := h2 _ (hK' hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  obtain rfl : b = 1 - a := by linarith
  exact ⟨z, hz, by nlinarith [mul_le_mul_of_nonneg_left hpp ha, mul_le_mul_of_nonneg_left hScaleGrowthBound hb]⟩

/-- An ultrafilter of nonempty compact convex subsets of a fixed compact set has a nonempty compact convex Hausdorff limit. -/
theorem exists_convex_compact_ultralimit {ι : Type} (𝒰 : Ultrafilter ι) {L : Set EuclideanPlane} (hL : IsCompact L)
    (secondCoordinateFamily : ι → Set EuclideanPlane)
    (h : ∀ i, (secondCoordinateFamily i).Nonempty ∧ IsCompact (secondCoordinateFamily i) ∧ Convex ℝ (secondCoordinateFamily i) ∧ secondCoordinateFamily i ⊆ L) :
    ∃ K : Set EuclideanPlane, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), IsReductionCompatible δ K (secondCoordinateFamily i) ∧ IsReductionCompatible δ (secondCoordinateFamily i) K := by
  let f : ι → NonemptyCompacts EuclideanPlane := fun i => ⟨⟨secondCoordinateFamily i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, hLimitSubsetOrScaledLe, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), IsReductionCompatible δ C (secondCoordinateFamily i) ∧ IsReductionCompatible δ (secondCoordinateFamily i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd : Metric.hausdorffDist (secondCoordinateFamily i) C < δ := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h => ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h => ⟨h.1, h.2.le⟩⟩
  exact ⟨C, ⟨C.nonempty, C.isCompact, convex_of_closed_hausdorff_approx C.isCompact.isClosed fun δ hδ =>
    let ⟨i, hi⟩ := (key δ hδ).exists; ⟨secondCoordinateFamily i, (h i).2.2.1, hi⟩, hLimitSubsetOrScaledLe⟩, key⟩

def exists_three_step_width_amplification (c : EuclideanPlane) (τ : ℝ) (p : EuclideanPlane) : EuclideanPlane := (1 - τ) • p + τ • c

open Pointwise in
theorem semiperimeter_contract_image {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) (hSideCondition : K.Nonempty) (c : EuclideanPlane)
    {τ : ℝ} (hτ : τ ≤ 1) :
    supportSemiperimeter (exists_three_step_width_amplification c τ '' K) = (1 - τ) * supportSemiperimeter K := by
  have hImageSetIdentity : exists_three_step_width_amplification c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]; rfl
  rw [hImageSetIdentity, semiperimeter_minkowski_add (hK.smul₀ _) Bornology.isBounded_singleton hSideCondition.smul_set
    (Set.singleton_nonempty _), semiperimeter_smul_nonneg hK (by linarith), semiperimeter_singleton, add_zero]

/-- A finite hull in a nonempty set contains a neighborhood of a center along the directions spanned by point differences. -/
private theorem exists_finite_hull_absorbs_directions {K : Set EuclideanPlane} (hSideCondition : K.Nonempty) : ∃ (S : Set EuclideanPlane) (c : EuclideanPlane) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hSpanningFamily, hind⟩ := exists_affineIndependent ℝ EuclideanPlane K
  have hFiniteSetNonempty : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨p, hp⟩ := hSideCondition
    simpa [← hSpanningFamily, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 hFiniteSetNonempty.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hSpanningFamily]; exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy; exact this, hr, fun p hp q hq t ht => ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq, dist_eq_norm] using ht)

/-- There is a center in the compact convex set such that each positive contraction toward it lies in a finite hull from the set. -/
theorem exists_finite_hull_covers_contraction {K : Set EuclideanPlane} (hSideCondition : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧
      exists_three_step_width_amplification c τ '' K ⊆ convexHull ℝ (S : Set EuclideanPlane) := by
  obtain ⟨S₀, c, r, hAuxiliaryCardBound, hCoreFiniteSubset, hc₀, hr, hS⟩ := exists_finite_hull_absorbs_directions hSideCondition
  refine ⟨c, convexHull_min hCoreFiniteSubset hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, hApproxSubset, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ hAuxiliaryCardBound.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simpa using Set.union_subset hApproxSubset hCoreFiniteSubset, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith) hτ.le
  have hContractionFactorCancel : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have hw := hS p hp q (hApproxSubset hq) ((1 - τ) / τ) (by
    rw [norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hpq.le ht, mul_pos hτ hr,
      (by field_simp : (1 - τ) / τ * (τ * r) = (1 - τ) * r)])
  have heq : exists_three_step_width_amplification c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [exists_three_step_width_amplification, smul_add, smul_smul, hContractionFactorCancel, smul_sub]; abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hq]))
    (convexHull_mono (by simp) hw) (by linarith) hτ.le
    (by ring)

end Shukta.TensorValuations.CompactConvexSpecialization
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.CompactConvexSpecialization
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set EuclideanPlane} {G : ℝ} {F : Flat} {ψ : ParameterizedTensorValuation R B G}

theorem flat_growth_eq_image_semiperimeter (F : Flat) (y : A → EuclideanPlane) : F.g y = supportSemiperimeter (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [TensorValuation.g, F.val_eq_zero_of_constant_placement _ y isEmptyElim, zero_div, ← family_perimeter_eq_semiperimeter,
      Subsingleton.elim y fun _ => 0, family_perimeter_const]
  · rw [F.flat_growth_eq_perimeter, family_perimeter_eq_semiperimeter]

theorem block_info_mono_range (ψ : ParameterizedTensorValuation R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.block_info_le_of_precomp b pos' f

section
variable (hG : 0 < G) (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
include hG h

private theorem block_info_le_of_range_subset_insert [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (supportSemiperimeter (Subtype.val '' insert q (Set.range pos)) - supportSemiperimeter (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.block_info_insert_le_growth_diff hG (F := F.toTensorValuation.pullbackTensorValuation Subtype.val) (fun T y => h T y) b pos q
  simp only [TensorValuation.comap_g_eq, flat_growth_eq_image_semiperimeter, Set.range_comp, e] at h1
  linarith [block_info_mono_range ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem block_info_le_of_finite_enlargement [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (supportSemiperimeter (Subtype.val '' (Set.range pos' ∪ Z)) - supportSemiperimeter (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using block_info_mono_range ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := block_info_le_of_range_subset_insert hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

/-- Within a bounded set, block information is at most its semiperimeter plus the gap of any nonempty comparison family. -/
theorem block_info_le_semiperimeter_add_gap [Nonempty A'] (b : B) {K : Set EuclideanPlane} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlane) ∈ K) :
    ψ.I b pos ≤ supportSemiperimeter K + (ψ.I b pos' - supportSemiperimeter (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : supportSemiperimeter (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ supportSemiperimeter K :=
    semiperimeter_mono (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [block_info_le_of_finite_enlargement hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem block_info_le_add_card_mul_error (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : EuclideanPlane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.block_info_le_add_total_dist hG (F := F.toTensorValuation.pullbackTensorValuation Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.d_eq_euclidean_dist] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : EuclideanPlane) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end Shukta.TensorValuations.CompactConvexSpecialization
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.CompactConvexSpecialization
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M]
  {T : GradedSubspaceFamily B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem tensor_power_ne_zero (h0 : T ≠ 0) (n : ℕ) : T.approx_tensor_pow n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  exact Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_,
    prod_ne_zero_iff.2 fun _ _ => hx⟩⟩⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
/-- Specializing a tensor with attached labels sums ordinary specializations over admissible blockwise label choices. -/
theorem attach_labels_specialize_eq_sum (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (x : ∀ p, projectiveFiberConstruction X (fun _ : A => M) p) :
    (T.attachIndexedLabels node allowedLabels).specializeParameters u θ x = ∑ m ∈ Fintype.piFinset allowedLabels,
      if ∀ a, x (.inr a) = m (node a) then
      T.specializeParameters (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [GradedSubspaceFamily.specializeParameters, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) (fun _ => M)).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine (sum_subset (subset_univ (Fintype.piFinset allowedLabels)) fun m _ hm => ?_).symm.trans
    (sum_congr rfl fun m hm => ?_)
  · have : ¬ ∀ b, m b ∈ allowedLabels b := fun h => hm (Fintype.mem_piFinset.2 h)
    simp [Equiv.arrowProdEquivProdArrow, GradedSubspaceFamily.attachIndexedLabels, this]
  · by_cases h : ∀ a, x (.inr a) = m (node a) <;>
      simp [Equiv.arrowProdEquivProdArrow, GradedSubspaceFamily.attachIndexedLabels, GradedSubspaceFamily.specializeParameters, h, Fintype.mem_piFinset.1 hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem allowed_labels_nonempty_of_spec_ne {node : A → B} {allowedLabels : B → Finset M} {u : B → Z × M → W}
    {θ : B → Z × M → ℚ} (h : (T.attachIndexedLabels node allowedLabels).specializeParameters u θ ≠ 0) (b : B) : (allowedLabels b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [attach_labels_specialize_eq_sum, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty]
  rfl

omit [Fintype W] in
/-- A uniform specialization value bound extends to attached labels with overhead controlled by the common growth bound. -/
theorem specialization_bound_of_value_bound (F : TensorValuation Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G)
    (h : ∀ u θ, T.specializeParameters u θ ≠ 0 → F.val (placeTensor (T.specializeParameters u θ) y) ≤ s) :
    HasTensorSpecializationUpperBound F T y node pos s fun _ => G := by
  classical
  intro M _ allowedLabels u θ h0
  have hSideCondition := allowed_labels_nonempty_of_spec_ne h0
  have hS := funext (attach_labels_specialize_eq_sum T node allowedLabels u θ)
  simp only [← Finset.sum_fn] at hS
  rw [hS, ← sum_coe_sort] at h0 ⊢
  refine (F.comparison_bound_of_compatibility _ _ (fun m hm => (F.val_le_of_weighted_reindex Sum.inl _
    (T.specializeParameters (fun b z => u b (z, m.1 b)) (fun b z => θ b (z, m.1 b)))
    (fun p => p.rec (fun _ _ => 1) fun a x => if x = m.1 (node a) then 1 else 0) (fun _ x => x)
    (fun z => ?_) _).trans
    (h _ _ fun hc => hm (funext fun z => ?_))) h0).trans ?_
  · by_cases hc : ∀ a, z (.inr a) = m.1 (node a) <;>
      simp [hc, Fintype.prod_sum_type, Fintype.prod_boole]
  · simp [hc]
  · rw [Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod,
      Real.log_prod fun b _ => Nat.cast_ne_zero.2 (hSideCondition b).card_pos.ne', mul_sum]
    exact add_le_add le_rfl
      (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right hG (Real.log_natCast_nonneg _))

open Classical in
/-- Returns the local weight contributed by one block after fixing the original parameter assignments. -/
private def specializationSliceFactor (node : A → B) (allowedLabels : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (z : B → Z) (w : B → W) :
    V ⊕ B → (∀ p, projectiveFiberConstruction X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ allowedLabels b,
    if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
/-- After merging the nodes by block, the specialization is a sum of tensor slices multiplied by their blockwise local factors. -/
private theorem pushed_specialization_eq_slice_sum (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, projectiveFiberConstruction X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.attachIndexedLabels node allowedLabels).specializeParameters u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, specializationSliceFactor node allowedLabels u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  rw [Shukta.push, attach_labels_specialize_eq_sum]
  symm
  rw [Fintype.sum_prod_type]
  trans ∑ z : B → Z, ∑ m ∈ Fintype.piFinset allowedLabels, if ∀ a, ξ (.inr (node a)) (.inr a) = m (node a)
    then (∏ b, θ b (z b, m b)) * T z (fun b => u b (z b, m b)) fun v => ξ (.inl v) (.inl v) else 0
  · refine sum_congr rfl fun z _ => ?_
    simp only [Fintype.prod_sum_type, specializationSliceFactor, prod_const_one, one_mul, prod_univ_sum,
      Fintype.prod_ite_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_eq_single (fun b => u b (z b, m b))
      fun w hw => ite_eq_right fun h => hw (funext fun b => (h b).2.symm)]
    exact if_congr ⟨fun h a => (h _).1 a rfl, fun h b => ⟨fun a ha => ha ▸ h a, rfl⟩⟩ rfl rfl
  · rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [h, GradedSubspaceFamily.specializeParameters]

/-- A uniform bound on slice values gives a specialization bound for collapsed block positions with zero label overhead. -/
theorem specialization_bound_of_collapsed_nodes (F : TensorValuation Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (placeTensor (T z w) y) ≤ s) : HasTensorSpecializationUpperBound F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ allowedLabels u θ h0
  set S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, projectiveFiberConstruction X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, specializationSliceFactor node allowedLabels u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hp : Shukta.push (Sum.map id node) ((T.attachIndexedLabels node allowedLabels).specializeParameters u θ) = ∑ l, S l := by
    funext ξ
    rw [pushed_specialization_eq_slice_sum, Finset.sum_apply]
  have e : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  rw [e, ← F.push' (Sum.map id node), hp]
  refine (F.comparison_bound_of_compatibility S _ (fun l _ => (F.val_le_of_weighted_reindex Sum.inl (S l) (T l.1 l.2)
    (specializationSliceFactor node allowedLabels u θ l.1 l.2) (fun v mergedCoordinateInput => mergedCoordinateInput (.inl v)) (fun _ => rfl) _).trans (h _ _))
    (by rw [← hp]; exact push_tensor_ne_zero h0 _)).trans ?_
  simp

theorem val_le_growth_mul_log_card_sum (F : TensorValuation Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (placeTensor S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · rw [F.val_eq_zero_of_constant_placement S y fun u => isEmptyElim u]
    exact mul_nonneg (F.triple_valuation_exponent_nonneg y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  · exact F.val_le_radius_mul_log_support (placeTensor S y).has_log_support_bound_ambient (y v₀) (F.triple_valuation_exponent_nonneg y) fun v => F.pair_dist_le_g y v₀ v

/-- When all nodes in a block share one site, a fixed nonnegative constant bounds every power specialization linearly. -/
theorem exists_uniform_collapsed_node_bound (F : TensorValuation Q) (T : GradedSubspaceFamily B Z W V X) (y : V → Q) (c : B → Q) :
    ∃ C, 0 ≤ C ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasTensorSpecializationUpperBound F (T.approx_tensor_pow n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))),
    add_nonneg (mul_nonneg (F.triple_valuation_exponent_nonneg y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.triple_valuation_exponent_nonneg _) (Real.log_natCast_nonneg _)), fun A _ _ node n => ?_⟩
  have hc : (Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) : ℝ) =
      (Fintype.card ((B → Z) × (B → W)) : ℝ) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hs : ∀ z w, F.val (placeTensor (T.approx_tensor_pow n z w) y) ≤ n * (F.g y * ∑ v, Real.log (Fintype.card (X v))) :=
    fun z w => (val_le_growth_mul_log_card_sum F _ y).trans_eq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
      ring)
  convert specialization_bound_of_collapsed_nodes F y node c hs using 1
  rw [hc, Real.log_pow]
  ring

omit [Fintype W] in
/-- Specialization upper bounds interpolate linearly when the node positions are interpolated between two configurations. -/
theorem specialization_bound_convex_comb {F : Flat} {y : V → EuclideanPlane} {node : A → B} {pos pos' : A → EuclideanPlane}
    {s s' τ : ℝ} {r r' : B → ℝ} (h : HasTensorSpecializationUpperBound F.toTensorValuation T y node pos s r)
    (h' : HasTensorSpecializationUpperBound F.toTensorValuation T y node pos' s' r') (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    HasTensorSpecializationUpperBound F.toTensorValuation T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ allowedLabels u θ hReindexedWeightCondition
  have e : Sum.elim y (fun a => (1 - τ) • pos a + τ • pos' a) =
      (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' := by
    funext p
    cases p <;> simp [← add_smul]
  rw [e]
  refine ((F.convex_on_val_placement ((T.attachIndexedLabels node allowedLabels).specializeParameters u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (by ring)).trans ?_
  simp only [smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (h _ _ _ _ hReindexedWeightCondition) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (h' _ _ _ _ hReindexedWeightCondition) h0]

end Shukta.TensorValuations.CompactConvexSpecialization
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.CompactConvexSpecialization
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

/-- Every coefficient used for the parameter specialization is either zero or one. -/
def HasBinaryWeights (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem tensor_pow_specialization_eq (T : GradedSubspaceFamily B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    approx_tensor_pow m (T.specializeParameters u θ) = (T.approx_tensor_pow m).specializeParameters (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [Shukta.approx_tensor_pow, GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Z) _ _ fun p => ?_
  simp only [Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem specialize_mul_pow_apply_split (T : GradedSubspaceFamily B Z W V X) (m ν : ℕ)
    (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.approx_tensor_pow (m * ν)).specializeParameters (fun b z => (split m ν W).symm (u b (split m ν Z z)))
        (fun b z => θ b (split m ν Z z)) x =
      ((T.approx_tensor_pow ν).approx_tensor_pow m).specializeParameters u θ fun v => split m ν (X v) (x v) := by
  simp only [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => split m ν Z) _ _ fun z => ?_
  simp only [Equiv.piCongrRight_apply]
  congr 1
  rw [← Fintype.prod_prod_type']
  refine Eq.symm (Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_)
  exact congrArg (fun w => T _ w _) (funext fun b => congrArg
    (fun q : Fin m × Fin ν => u b (split m ν Z (z b)) q.1 q.2)
    (finProdFinEquiv.symm_apply_apply p).symm)

/-- A specialization with weights depending on a finite class label decomposes into finitely many indicator-weight specializations. -/
private theorem specialize_eq_sum_weight_classes {J : Type} [Fintype J] [DecidableEq J] (T : GradedSubspaceFamily B Z W V X)
    (u : B → Z → W) (key : Z → J) (c : B → J → ℚ) : T.specializeParameters u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.specializeParameters u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [GradedSubspaceFamily.specializeParameters, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single fun b => key (z b)]
  · simp
  · intro γ _ hγ
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hγ
    exact mul_eq_zero_of_right _
      (mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (ite_eq_right hb.symm)) _)
  · simp

/-- Counts the occurrences of a symbol in a word and returns the count as a bounded finite index. -/
private def wordSymbolCount [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem le_of_nat_mul_le_add_log {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => c * (Real.log (m + 1) / m)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul c
  refine sub_nonpos.1 (ge_of_tendsto h1 ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 hm)]
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : TensorValuation Q) {T : GradedSubspaceFamily B Z W V X}
  (y : V → Q)

/-- Binary-weight bounds on all positive powers control the valuation of a nonzero specialization with arbitrary weights. -/
private theorem val_specialize_le_of_binary_pow_bound {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, HasBinaryWeights θ →
    (T.approx_tensor_pow m).specializeParameters u θ ≠ 0 → F.val (placeTensor ((T.approx_tensor_pow m).specializeParameters u θ) y) ≤ m * s) (u : B → Z → W)
    (θ : B → Z → ℚ) (h0 : T.specializeParameters u θ ≠ 0) :
    F.val (placeTensor (T.specializeParameters u θ) y) ≤ s := by
  classical
  refine le_of_nat_mul_le_add_log (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have h1 := Shukta.tensor_power_ne_zero h0 m
  rw [← F.pow]
  rw [tensor_pow_specialization_eq, funext₂ fun b (z : Fin m → Z) =>
      ((prod_fiberwise univ z fun i => θ b (z i)).symm.trans (prod_congr rfl fun a _ =>
        (prod_congr rfl fun i hi => congrArg (θ b) (mem_filter.1 hi).2).trans (prod_const _)) :
        _ = ∏ a, θ b a ^ (wordSymbolCount z a : ℕ)),
    specialize_eq_sum_weight_classes _ _ wordSymbolCount fun b k => ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.comparison_bound_of_compatibility _ y (s := m * s) (fun γ hγ => ?_) h1).trans ?_
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    exact h m hm _ _ (fun _ _ => (ite_eq_or_eq _ _ _).symm) (smul_ne_zero_iff.1 hγ).2
  · push_cast [Fintype.card_fun, Fintype.card_fin, Real.log_pow]
    linarith

/-- A linear bound for all nonzero binary-weight specializations of tensor powers extends to arbitrary rational weights. -/
theorem specialization_bound_of_binary_bounds {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, HasBinaryWeights θ →
    (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0 → F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0) :
    F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) ≤ ν * s := by
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using val_le_growth_mul_log_card_sum F ((T.approx_tensor_pow 0).specializeParameters u θ) y
  refine val_specialize_le_of_binary_pow_bound F y (fun m hm u' θ' hz hSideCondition => ?_) u θ h0
  have integerNodeProjectiveConv := IntegrallyEquivalent.of_coordinate_equivs (fun v => split m ν (X v)) (specialize_mul_pow_apply_split T m ν u' θ')
  rw [← F.congr integerNodeProjectiveConv y]
  exact (h _ (Nat.mul_pos hm hν) _ _ (fun b z => hz b _) (integerNodeProjectiveConv.2.transportData.target_ne_zero hSideCondition)).trans_eq
    (by push_cast; ring)

end Shukta.TensorValuations.CompactConvexSpecialization
end
end
end
