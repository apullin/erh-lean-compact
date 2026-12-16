module

public import TensorValuation.Grid.MirrorSourceBounds
public import TensorValuation.Geometry.HomogeneousTangentFlats
public import TensorValuation.Obstructions.ApproximationDuality
import TensorValuation.Graph.IntegralRestrictions
public import TensorValuation.Geometry.GeodesicExtensions
import TensorValuation.Obstructions.CycleAndPermutationBounds

/-! Uses diagonally corrected grid profiles and controlled tensor-power approximations to prove mirror reduction and Diophantine valuation bounds. -/

section
@[expose] public section

open Finset Filter Topology

namespace Shukta
open Real

open RoutedStatusCoordinate

namespace MirrorTensorReduction

/-- A grid multiplicity profile paired with a chosen count in each cell bounded by that cell's zero-type multiplicity. -/
abbrev SelectedGridProfile g k := {p : CellColorProfile g k × (GridCell g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

/-- Returns the count extracted from the profile, summing the chosen cell multiplicities for a grid profile. -/
def profileCount {g k : ℕ} (p : SelectedGridProfile g k) := ∑ s, (p.1.2 s : ℕ)

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

/-- Tensors a folded boundary tensor with a diagonal tensor whose alphabet consists of correction words. -/
def diagonalCorrectedTensor q (B : (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) → ℚ) :
    (IsScaledIntegral m → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensorProductLocalFactorization (push (fun e ↦ routedSlotOf (coarsenBoundary e)) B) (diagonalEmbedding m (Fin (h * k * q) → Q))

/-- Computes the combined cost of unselected grid factors, approximation error, and the diagonal correction. -/
noncomputable def profileOverhead (ε : ℝ) (q : ℕ) (p : SelectedGridProfile (2 * m * h) k) :=
  (k * (2 * m * h : ℕ) ^ 2 - profileCount p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem profile_overhead_nonneg (hEps : 0 ≤ ε) (p : SelectedGridProfile (2 * m * h) k) : 0 ≤ profileOverhead ε q p := by
  have : (profileCount p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (show profileCount p ≤ k * (2 * m * h) ^ 2 from
      (sum_le_card_nsmul _ _ k fun s _ ↦ Nat.le_of_lt_succ (p.1.2 s).2).trans (by simp [mul_comm]))
  exact add_nonneg (div_nonneg (by nlinarith) (Nat.cast_nonneg _)) (by positivity)

open Nat Fintype in
/-- The corrected profile value is bounded by the selected count times the component budget and an overhead times the logarithmic alphabet size. -/
theorem corrected_profile_val_le_budget [Nonempty Q] (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (card Q)) (L : Fin 3 → (CellLeg → Q) → ℚ)
    (p : SelectedGridProfile (2 * m * h) k) (F : TensorValuation (IsScaledIntegral m)) σ
    (hb' : F.val (placeTensor (initialIndicatorProfile L p.1.1) fun e ↦ routedSlotOf (coarsenBoundary e)) +
        h * k * q * Real.log (card Q) * diagonalDistanceSum F.d ≤
      ((∑ s, ((p.1.2 s : ℕ) : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, ((p.1.2 s : ℕ) : ℝ)) * (4 * Real.log (card Q)) +
        4 * ∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (card Q)) :
    F.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤
      profileCount p / (2 * m * h : ℕ) * σ + profileOverhead ε q p * Real.log (card Q) := by
  have hd : F.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤
      F.val (placeTensor (initialIndicatorProfile L p.1.1) fun e ↦ routedSlotOf (coarsenBoundary e)) +
        h * k * q * Real.log (card Q) * diagonalDistanceSum F.d := by
    refine (F.val_tensor_mul_le_add _ _ id).trans (le_of_eq ?_)
    rw [F.push', diagonal_tensor_val_eq, Function.id_comp, Fintype.card_fun, Fintype.card_fin, cast_pow, Real.log_pow]
    push_cast
    ring
  have hc : ∑ s, Real.log (k.choose (p.1.2 s)) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * (k * Real.log 2) := by
    refine (sum_le_card_nsmul _ _ (k * Real.log 2) fun s _ ↦ ?_).trans (by simp)
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast choose_pos (le_of_lt_succ (p.1.2 s).2))
      (by exact_mod_cast choose_le_two_pow k _)
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := cast_pos.2 (mul_pos (mul_pos two_pos hm) hh)
  have h4 : 4 * (∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) ≤
      4 * (ε * k * (2 * m * h : ℕ) * Real.log (card Q)) := by
    rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * k)]
  simp only [profileOverhead, profileCount, cast_sum]
  linear_combination hd + hb' + h4

end MirrorTensorReduction

namespace MirrorTensorReduction

section
variable {V : Type} {X X' Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {S' : (∀ v, X' v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {θ acc J H : ℝ}

theorem approx_of_coordinate_subst (h : HasBoundedTensorApprox θ acc J H S' T) (g : ∀ v, X v → X' v)
    (hg : ∀ x, S x = S' fun v ↦ g v (x v)) :
    HasBoundedTensorApprox θ acc J H S T := by
  obtain ⟨ι, _, R, c, Z, hc, hR, h⟩ := h
  refine ⟨ι, _, fun i x ↦ R i fun v ↦ g v (x v), c, fun x ↦ Z fun v ↦ g v (x v), hc,
    fun i ↦ ⟨(IsIntegralRestriction.sub' g fun _ ↦ rfl).trans_bounded_restriction (hR i).1, fun _ ↦ (hR i).2 _⟩, fun x ↦ ?_⟩
  rw [hg]
  exact h _

/-- The tensor is a sum of at most the given number of pieces with bounded coefficients and bounded reductions to the target. -/
def HasBoundedTensorDecomposition (J H : ℝ) (P : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ P = ∑ t, R t ∧
    ∀ t, HasBoundedDenomRestriction H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

/-- A congruence approximation by a sum of bounded decompositions inherits their common height bound and total count bound. -/
theorem approx_of_sum_bounded_pieces {κ : Type} (s : Finset κ) (P : κ → (∀ v, X v) → ℚ)
    (hP : ∀ τ ∈ s, HasBoundedTensorDecomposition J H (P τ) T) (th1 : ℝ) (Z : (∀ v, X v) → ℤ)
    (h : ∀ x, |θ * S x - th1 * ∑ τ ∈ s, (P τ x : ℝ) - Z x| ≤ acc) :
    HasBoundedTensorApprox θ acc (#s * J) H S T := by
  choose n R hn hsum hR using hP
  refine ⟨Σ τ : s, Fin (n τ.1 τ.2), inferInstance, fun i ↦ R i.1.1 i.1.2 i.2, fun _ ↦ th1, Z, ?_,
    fun i ↦ hR _ _ _, fun x ↦ ?_⟩
  · simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    exact (sum_le_sum (f := fun τ : s ↦ (n τ.1 τ.2 : ℝ)) (g := fun _ ↦ J)
      fun τ _ ↦ hn τ.1 τ.2).trans (by simp)
  · convert h x using 3
    rw [Fintype.sum_sigma, ← sum_coe_sort s, mul_sum]
    simp [hsum, mul_sum]

/-- Exponentially accurate tensor-power approximations of arbitrarily small growth yield an asymptotic reduction to the integral target. -/
theorem reduces_of_tensor_pow_approximations [Nonempty V] (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∀ C : ℝ, 1 ≤ C → ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ,
      HasBoundedTensorApprox θ (exp (-C * n)) (exp (η * n)) (exp (exp (η * n)))
        (approx_tensor_pow n S) (approx_tensor_pow n T)) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds S T := by
  refine IsAsymptoticApproxRestriction.of_forall_pos_approximation hT fun η hEta ↦ ⟨fun C ↦ if hC : 1 ≤ C then
    ((eventually_atTop.1 (h η hEta C hC)).choose : ℝ) else 0, trivial, fun C hC n hn θ ↦ ?_⟩
  simp only [hC, dite_true] at hn
  exact (eventually_atTop.1 (h η hEta C hC)).choose_spec n (by exact_mod_cast hn) θ

end

/-- Uniform valuation bounds yield eventual decompositions of tensor products with controlled counts and heights for prescribed target exponents. -/
theorem exists_approx_tensor_prod_of_val_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {ι : Type} [Fintype ι]
    {W Y1 Y2 : Λ → Type} [∀ v, Fintype (W v)] [∀ v, Fintype (Y1 v)] [∀ v, Fintype (Y2 v)]
    (B : ι → (∀ v, W v) → ℚ) (T1 : (∀ v, Y1 v) → ℚ) (T2 : (∀ v, Y2 v) → ℚ)
    (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i (F : TensorValuation Λ),
      F.val (placeTensor (B i) id) ≤ a i * F.val (placeTensor T1 id) + c i * F.val (placeTensor T2 id)) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) + j ≤ α →
      ∑ i, c (ω i) + j ≤ β →
      HasBoundedTensorDecomposition (exp j) (exp (r * (j + α + β))) (tensorFamilyProd (X := fun _ ↦ W) fun i ↦ B (ω i))
        (tensorProductLocalFactorization (approx_tensor_pow α T1) (approx_tensor_pow β T2)) := by
  have hB : ∀ i (F : TensorValuation Λ), F.val (placeTensor (B i) id) ≤
      ⌈a i⌉₊ * F.val (placeTensor T1 id) + ⌈c i⌉₊ * F.val (placeTensor T2 id) := fun i F ↦ by
    have := h i F
    nlinarith [Nat.le_ceil (a i), Nat.le_ceil (c i), F.entropyProfile_nonneg (placeTensor T1 id), F.entropyProfile_nonneg (placeTensor T2 id)]
  obtain ⟨r, hr⟩ := exists_subexp_mixed_decomposition B T1 T2 hI1 hI2 _ _ hB one_pos
  refine ⟨r, hr.mono fun j hj ω α β hAlp hBet ↦ ?_⟩
  have key : ∀ e : ι → ℝ, (∀ i, 0 ≤ e i) → ∀ γ : ℕ, ∑ i, e (ω i) + j ≤ γ →
      ∑ i, ⌈e (ω i)⌉₊ ≤ γ := fun e he γ hGa ↦ by
    have : ∑ i, (⌈e (ω i)⌉₊ : ℝ) ≤ ∑ i, (e (ω i) + 1) :=
      sum_le_sum fun i _ ↦ (Nat.ceil_lt_add_one (he _)).le
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans hGa
  obtain ⟨J, R, shift_scale_tendsto_atTop, hs, hR⟩ := hj ω α β (key a ha α hAlp) (key c hc β hBet)
  exact ⟨J, R, by simpa using shift_scale_tendsto_atTop, hs, hR⟩

theorem exists_sum_eq_of_le_sum_nat {ι : Type} [Fintype ι] (τ : ι → ℕ) {M} (h : M ≤ ∑ i, τ i) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => exact ⟨0, fun _ ↦ Nat.zero_le _, by simp⟩
  | succ M ih =>
    obtain ⟨μ, hMu, hs⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ + Pi.single i 1, fun k ↦ ?_, by simp [sum_add_distrib, hs]⟩
    rcases eq_or_ne k i with rfl | hk
    · simpa using hi
    · simpa [hk] using hMu k

theorem eventually_linear_le_exp c {η} (hEta : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ exp (η * n) := by
  filter_upwards [eventually_ge_atTop ⌈2 * |c| / η ^ 2⌉₊] with n hn
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 2 * |c| ≤ n * η ^ 2 := (div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 hn)
  nlinarith [quadratic_le_exp_of_nonneg (mul_nonneg hEta.le h0),
    mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_right (le_abs_self c) h0,
    mul_nonneg hEta.le h0]

theorem exists_log_cost_lt_linear_budget G (ϱ : ℕ) {η} (hEta : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ G * log (k * ϱ + 1) + 1 ≤ η * k := by
  set δ := η / (2 * (|G| + 1)) with hDel
  have total_error_nonneg : 0 < δ := by positivity
  obtain ⟨k, h1, h2, h3⟩ := ((eventually_linear_le_exp ((ϱ : ℝ) + 1) total_error_nonneg).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop ⌈2 / η⌉₊))).exists
  refine ⟨k, h2, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have three_le_node_count := (div_le_iff₀ hEta).1 (Nat.ceil_le.1 h3)
  have hShiftNonneg : (0 : ℝ) ≤ ϱ := ϱ.cast_nonneg
  have hLogArgumentGeOne : 0 ≤ log (k * ϱ + 1) := log_nonneg (by nlinarith)
  have log_node_abs_le_sq : log (k * ϱ + 1) ≤ δ * k := by
    rw [← log_exp (δ * k)]
    exact log_le_log (by positivity) (by nlinarith)
  have hGDel : |G| * δ ≤ η / 2 := by
    rw [hDel, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg G]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self G) hLogArgumentGeOne,
    mul_le_mul_of_nonneg_left log_node_abs_le_sq (abs_nonneg G),
    mul_le_mul_of_nonneg_right hGDel (by linarith : (0 : ℝ) ≤ k)]

end MirrorTensorReduction

open RoutedStatusCoordinate

namespace MirrorTensorReduction

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

theorem tensor_prod_corrected_profile_apply (B : Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) → ℚ)
    (z : IsScaledIntegral m → Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    tensorFamilyProd (X := fun _ _ ↦ _) (fun i ↦ diagonalCorrectedTensor q (B i)) z =
      tensorFamilyProd (X := fun _ _ ↦ Fin k → Q) B (fun e i ↦ (z (routedSlotOf (coarsenBoundary e)) i).1 e) *
        approx_tensor_pow j (diagonalEmbedding m (Fin (h * k * q) → Q)) fun v i ↦ (z v i).2 := by
  simp only [tensorFamilyProd, diagonalCorrectedTensor, tensorProductLocalFactorization, push, approx_tensor_pow, prod_mul_distrib]

theorem diagonal_tensor_pow_apply {A} [DecidableEq A] (z : IsScaledIntegral m → Fin j → Bool → A) :
    approx_tensor_pow j (diagonalEmbedding m A) z =
      if ∀ e, (fun i ↦ z (diagonalCornerIndex m e false) i e) = fun i ↦ z (diagonalCornerIndex m e true) i e then 1
      else 0 := by
  simp only [approx_tensor_pow, diagonalEmbedding, graphTensor, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

/-- The split expansion gives a congruence approximation for powers of the diagonally corrected grid tensor. -/
theorem exists_corrected_pow_congr_approx {L : Fin 3 → (CellLeg → Q) → ℚ} {e b : ℝ} (hL : IsSplitCodimOne L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (th1 : ℝ)
      (Z : (IsScaledIntegral m → Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin k → Q))) z - th1 * ∑ τ ∈ pairCompatibility (2 * m * h) k j A A',
        (tensorFamilyProd (X := fun _ _ ↦ _) (fun i ↦ diagonalCorrectedTensor q (initialIndicatorProfile L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨th1, Z, integerNodeProjectiveConv⟩ := step_comparison_of_split_truncation _ hL (2 * m * h) k j A A' θ
  refine ⟨th1, fun z ↦ if approx_tensor_pow j (diagonalEmbedding m _) (fun v i ↦ (z v i).2) = 1 then
    Z fun e i ↦ (z (routedSlotOf (coarsenBoundary e)) i).1 e else 0, fun z ↦ ?_⟩
  have := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [tensor_pow_eq_family_prod j (diagonalCorrectedTensor _ _), tensor_prod_corrected_profile_apply, diagonal_tensor_pow_apply]
  split_ifs <;> simp_all [← sum_mul, tensor_pow_eq_family_prod]
  positivity

/-- Admissible profiles can be equipped with bounded selected counts whose sum is any permitted total. -/
theorem exists_selected_profiles_sum_eq {g A A' M : ℕ} {τ : Fin j → CellColorProfile g k} (hTau : τ ∈ pairCompatibility g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → SelectedGridProfile g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, profileCount (ω i) = M := by
  simp only [pairCompatibility, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hTau
  obtain ⟨hk, h2, h1⟩ := hTau
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hMu, hM'⟩ := exists_sum_eq_of_le_sum_nat (fun p : Fin j × GridCell g ↦ (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i ↦ ⟨(τ i, fun s ↦ ⟨μ (i, s), by have := hMu (i, s); have := (τ i s 0).2; omega⟩),
    fun s ↦ hMu (i, s)⟩, fun _ ↦ rfl, ?_⟩
  simpa [profileCount, Fintype.sum_prod_type] using hM'

theorem profile_set_card_le_exp g k j A A' :
    (#(pairCompatibility g k j A A') : ℝ) ≤ exp (3 * g ^ 2 * log (k + 1) * j) := by
  calc (#(pairCompatibility g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem grid_tensor_apply_injective {g : ℕ} {A B} [DecidableEq A] [DecidableEq B] {f}
    (hf : Function.Injective f)
    (x : HeckeAnalyticTransfer g → A) : boundaryEqualityTensor g B (fun e ↦ f (x e)) = boundaryEqualityTensor g A x := by
  simp only [boundaryEqualityTensor, hf.eq_iff]

open Function in
/-- A coordinate map pulls back the amplified corrected grid tensor to the given power of the mirror source. -/
theorem exists_mirror_pow_coordinate_map [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (HeckeAnalyticTransfer (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, approx_tensor_pow n (source_of_mirror m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin (k * ϱ) → Q))) fun v ↦ r (x v) := by
  obtain ⟨rZ, hr⟩ := exists_boundary_power_refinement (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i ↦ (fun e ↦ f (rZ e (fun a ↦ (y a).1 (coarsenBoundary e)) i),
    fun b t ↦
      extend φ (fun p ↦ (y p.1).2 b p.2) (fun _ ↦ Classical.arbitrary Q) (i, t)),
    fun x ↦ ?_⟩
  simp only [tensor_pow_eq_family_prod j (diagonalCorrectedTensor _ _), tensor_prod_corrected_profile_apply]
  rw [show approx_tensor_pow n _ x =
      approx_tensor_pow n (boundaryEqualityTensor (2 * m) _) (fun e a ↦ (x (routedSlotOf e) a).1 e) * approx_tensor_pow n (diagonalEmbedding m _) fun v a ↦ (x v a).2
    by simp only [approx_tensor_pow, source_of_mirror, tensorProductLocalFactorization, push, prod_mul_distrib]]
  congr 1
  · simp only [approx_tensor_pow, tensorFamilyProd, grid_tensor_apply_injective f.injective] at hr ⊢
    exact hr _
  · rw [diagonal_tensor_pow_apply, diagonal_tensor_pow_apply]
    refine if_congr ⟨fun H e ↦ funext fun i ↦ funext fun t ↦ ?_,
      fun H e ↦ funext fun a ↦ funext fun s ↦ ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end MirrorTensorReduction

namespace MirrorTensorReduction

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (CellLeg → Q) → ℚ} {Y1 Y2 : IsScaledIntegral m → Type} [∀ v, Fintype (Y1 v)] [∀ v, Fintype (Y2 v)]
  {T1 : (∀ v, Y1 v) → ℚ} {T2 : (∀ v, Y2 v) → ℚ}

/-- Computes the aggregate unselected, approximation, and diagonal correction costs at the amplification scale. -/
noncomputable def mirrorAmplificationOverhead (ε : ℝ) (m q ϱ : ℕ) := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem mirror_overhead_nonneg (hEps : 0 ≤ ε) (hShiftNonneg : 1 ≤ ϱ) : 0 ≤ mirrorAmplificationOverhead ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast hShiftNonneg
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def BoundedLevel (ε : ℝ) (q : ℕ) (L : Fin 3 → (CellLeg → Q) → ℚ) (T1 : (∀ v, Y1 v) → ℚ)
    (T2 : (∀ v, Y2 v) → ℚ) :=
  ∀ h k : ℕ, 0 < h → ∀ (p : SelectedGridProfile (2 * m * h) k) (F : TensorValuation (IsScaledIntegral m)),
    F.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤
      profileCount p / (2 * m * h : ℕ) * F.val (placeTensor T1 id) + profileOverhead ε q p * F.val (placeTensor T2 id)

theorem sum_selected_profile_coeff_eq (hm : 0 < m) (hh : 0 < h) {ω : Fin j → SelectedGridProfile (2 * m * h) (k * ϱ)}
    (hOm : ∑ i, profileCount (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (profileCount (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hOm]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sum_profile_overhead_eq (hh : 0 < h) {ω : Fin j → SelectedGridProfile (2 * m * h) (k * ϱ)}
    (hOm : ∑ i, profileCount (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, profileOverhead ε q (ω i) = mirrorAmplificationOverhead ε m q ϱ * (h * k * j : ℕ) := by
  simp only [profileOverhead, sum_add_distrib, ← sum_div, ← sum_mul,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hOm, mirrorAmplificationOverhead]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem split_tail_error_le_two_div_pow (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hL.small
  have hp :=
    pow_le_pow_left₀ (by positivity) hRequiredEstimate M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

/-- Split decay and profile bounds give eventual controlled approximations of corrected tensor powers by products of two target powers. -/
theorem eventually_corrected_pow_approx (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BoundedLevel ε q L T1 T2) (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (hEps : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) k :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      mirrorAmplificationOverhead ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        HasBoundedTensorApprox θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (exp ((3 * (2 * m * h : ℕ) ^ 2 * log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (exp (r * (j + α + β))) (approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensorProductLocalFactorization (approx_tensor_pow α T1) (approx_tensor_pow β T2)) := by
  obtain ⟨r, hr⟩ := exists_approx_tensor_prod_of_val_le
    (fun p : SelectedGridProfile (2 * m * h) (k * (ρ + 2)) ↦ diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) T1 T2 hI1 hI2 _ _
    (fun _ ↦ by positivity) (profile_overhead_nonneg hEps) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hAlp hBet θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨th1, Z, integerNodeProjectiveConv⟩ :=
    exists_corrected_pow_congr_approx (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (approx_of_sum_bounded_pieces (J := exp j) _ _ (fun τ hTau ↦ ?_) th1 Z
    fun z ↦ (integerNodeProjectiveConv z).trans (split_tail_error_le_two_div_pow hL hRequiredEstimate hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (profile_set_card_le_exp ..) (exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, hProfileOrScaleIdentity, hSelectedCountTotal⟩ := exists_selected_profiles_sum_eq hTau (by linarith)
    simpa only [hProfileOrScaleIdentity] using hj ω α β (by simpa only [sum_selected_profile_coeff_eq hm hh hSelectedCountTotal])
      (by simpa only [sum_profile_overhead_eq hh hSelectedCountTotal])
  · rw [← exp_add]
    congr 1
    push_cast
    ring

theorem two_div_pow_two_le_exp_neg {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← exp_log (two_pos (α := ℝ)), ← exp_nat_mul,
    ← exp_add]
  exact exp_le_exp.2 (by nlinarith [log_two_gt_d9])

open Nat in
theorem div_add_one_block_bounds {w} (hw : 2 ≤ w) n :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := div_add_mod n w
  have h2 := mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := mul_le_mul_right _ hw
  rw [mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

open Nat in
/-- A split profile with sufficient decay and a uniform valuation budget yields a reduction of the mirror source to two target powers. -/
theorem mirror_source_reduces_to_two_powers [Nonempty Q] (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BoundedLevel ε q L T1 T2) (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (hEps : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hBet : mirrorAmplificationOverhead ε m q (ρ + 2) + 1 ≤ β) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds (source_of_mirror m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (tensorProductLocalFactorization (approx_tensor_pow (2 * m + 1) T1) (approx_tensor_pow β T2)) := by
  refine reduces_of_tensor_pow_approximations (V := IsScaledIntegral m) ((hI1.1.approx_tensor_pow _).tensorProductLocalFactorization (hI2.1.approx_tensor_pow _)) fun η hEta C hC ↦ ?_
  set h := ⌈2 * C⌉₊
  have hTwiceDecayScaleLeRefinement : 2 * C ≤ h := le_ceil _
  have hh : 0 < h := ceil_pos.2 (by linarith)
  obtain ⟨k, hCastUpper, hk⟩ := exists_log_cost_lt_linear_budget (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hEta)
  obtain ⟨r, hr⟩ := eventually_corrected_pow_approx hL hRequiredEstimate hB hI1 hI2 hEps hm hh k
  have hw := le_mul_of_one_le_of_le hh hCastUpper
  have hR := mirror_overhead_nonneg (m := m) (q := q) hEps (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n ↦ n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + mirrorAmplificationOverhead ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hEta 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 hTensorPowerThreshold θ
  obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time⟩ := div_add_one_block_bounds hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := exists_mirror_pow_coordinate_map (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) val_table_size_le_pow
  have hCardNatPos := le_of_add_le_right hn2
  have hIndexBound := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have shiftedCellLabel : 1 ≤ h := hh
  rify at val_table_size_le_pow two_mul_denom_lt_pow first_block_card_le_two_pow_time hCardNatPos hIndexBound hm1 shiftedCellLabel
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right shiftedCellLabel (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((approx_of_coordinate_subst (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left two_mul_denom_lt_pow m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left two_mul_denom_lt_pow hR, mul_le_mul_of_nonneg_left hBet n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ ↦ s) hs).right
    ((((tensor_pow_mul_equiv T1 n _).1.tensorProductLocalFactorization (tensor_pow_mul_equiv T2 n β).1).trans (tensor_pow_product_equiv _ _ n).2).to_bounded_denom_restriction le_rfl)).mono ?_
    (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hEta.le])) ?_
  · rw [neg_mul]
    refine two_div_pow_two_le_exp_neg (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left val_table_size_le_pow h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right hTwiceDecayScaleLeRefinement n.cast_nonneg]
  · rw [mul_one, exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right hTensorPowerThreshold n.cast_nonneg, mul_nonneg hEta.le n.cast_nonneg,
      quadratic_le_exp_of_nonneg (mul_nonneg hEta.le n.cast_nonneg)]

end MirrorTensorReduction

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate MirrorTensorReduction

/-- Under flat admissibility, reduction to a product of two powers bounds the source valuation by the corresponding linear combination. -/
private theorem val_le_two_pow_cost_of_reduces {Λ} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y1 Y2 : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y1 v)] [∀ v, Fintype (Y2 v)]
    {S : (∀ v, X v) → ℚ} {T1 : (∀ v, Y1 v) → ℚ} {T2 : (∀ v, Y2 v) → ℚ} {F : TensorValuation Λ} (hF : F.RespectsUnrestrictedApproximation)
    (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) {a β : ℕ}
    (h : IsAsymptoticApproxRestriction ThresholdClass.allThresholds S (tensorProductLocalFactorization (approx_tensor_pow a T1) (approx_tensor_pow β T2))) :
    F.val (placeTensor S id) ≤ a * F.val (placeTensor T1 id) + β * F.val (placeTensor T2 id) := by
  refine (TensorValuation.dist_bound_of_difference_entropy.le' hF ((hI1.1.approx_tensor_pow a).tensorProductLocalFactorization (hI2.1.approx_tensor_pow β))
    (tensor_mul_ne_zero (tensor_power_ne_zero hI1.2 a) (tensor_power_ne_zero hI2.2 β)) h id).trans ?_
  exact (F.val_tensor_mul_le_add _ _ id).trans_eq (by rw [F.pow, F.pow])

open Fintype Nat in
/-- Lower-bounds the flat approximation value of the canonical Q-tensor by 8 * (4 - ε) * log |Q| for large |Q|. -/
private theorem canonical_approx_val_ge (K ε : ℝ) (hEps : 0 < ε) :
    ∃ qZ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q], qZ ≤ card Q → ∀ F : Flat, F.RespectsUnrestrictedApproximation →
    ∀ s : ℝ,
      F.IsReductionCompatible (combineSideInputs Q) shiftedCrossPoint (1 / 2) (1 / (card Q : ℝ) ^ 6) ((card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (card Q)) ≤ s := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set eps1 := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hEps1
  have hEps0 : 0 < eps1 := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hAuxiliaryThreshold⟩ := ((eventually_grid_profile_budget hEps0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := exists_flat_tensor_bounds hm
  have hr := mirror_overhead_nonneg (m := m) (q := q) hEps0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈mirrorAmplificationOverhead eps1 m q (ρ + 2) + 1⌉₊
  have hExponentOrBudgetBound : (β : ℝ) ≤ mirrorAmplificationOverhead eps1 m q (ρ + 2) + 2 := by
    linarith [ceil_lt_add_one (show 0 ≤ mirrorAmplificationOverhead eps1 m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / eps1) ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F' hF' s ⟨D, Z, hE, hD, hs⟩ ↦ ?_⟩
  obtain ⟨F, hG, hF⟩ := F'.exists_flat_of_similarity (fun p ↦ !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num)
    fun p q ↦ by simp [dist_smul₀]
  have h2 : (fun p ↦ !₂[0, -3] + (8 : ℝ) • p) ∘ signedAxisPoint = shiftedCrossPoint := by
    funext l; ext i; simp [shiftedCrossPoint, signedAxisPoint]
  have h3 := hG (placeTensor D signedAxisPoint)
  rw [TensorValuation.comap_val_placed, h2] at h3
  replace hF : F.RespectsUnrestrictedApproximation := hF _ hF'
  suffices (4 - ε) * Real.log (card Q) ≤ F.val (placeTensor D signedAxisPoint) by linarith
  have hAlphabetOrCoordinateCondition : 2 ≤ card Q :=
    le_trans (by have := one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := card_pos_iff.1 (by omega)
  have hAlphabetScaleGeOne : (1 : ℝ) ≤ card Q := one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hAlphabetScaleGeOne)).2
    ((le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hEps0).1 ((le_max_left _ _).trans hML)
  have hS := split_profile_of_small_residual hAlphabetOrCoordinateCondition (fun z ↦ by simpa [div_eq_inv_mul] using hE z) fun z ↦ (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hAlphabetScaleGeOne (le_ceil K))
  have hV : ∀ {e b} {L : Fin 3 → (CellLeg → Q) → ℚ}, IsSplitCodimOne L e b → 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2 →
      (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (card Q) ≤
        (2 * m + 1) * (F.val (placeTensor (L 0) signedAxisPoint) + c) + β * (Real.log (card Q) + c) := by
    intro e b L hL hR
    obtain ⟨D, hGrowthCoeffOrShift, hD0, hProfileBound⟩ := exists_integral_of_ordered_family (L 0)
    have hI1 : Integral (gridStepJoin m D) ∧ gridStepJoin m D ≠ 0 := ⟨translated_family_tensor_integral hGrowthCoeffOrShift, translated_family_tensor_ne_zero hm hD0⟩
    have hB : BoundedLevel eps1 q L (gridStepJoin m D) (edgeSumTensor (controlEdges m) gridEdgeLength (Real.log (card Q))) := fun h k hh p G ↦ by
      obtain ⟨s, hs0, hRepresentativeReconstruction, hsg⟩ := G.exists_endomorphism_with_blocks (control_edge_length_pos hm)
      have hU := Real.log_natCast_nonneg (card Q)
      have key : ∀ s' > s, G.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤ profileCount p / (2 * m * h : ℕ) *
          G.val (placeTensor (gridStepJoin m D) id) + profileOverhead eps1 q p * Real.log (card Q) * s' := by
        intro s' hs'
        have h0 := hs0.trans_lt hs'
        have hi := inv_nonneg.2 h0.le
        have hoff := normalized_dist_bound_of_edges G h0 fun e he ↦
          (hRepresentativeReconstruction e he).trans (mul_le_mul_of_nonneg_right hs'.le (control_edge_length_pos hm e he).le)
        have := corrected_profile_val_le_budget hm hh hu L p _ _ (hb h k hh Q L p.1.1 (fun s ↦ p.1.2 s) p.2 (G.scaleFiltration s'⁻¹ hi)
          (s'⁻¹ * G.val (placeTensor (gridStepJoin m D) id)) hoff
          fun α ↦ by
            rw [TensorValuation.rescale_val_eq]
            exact mul_le_mul_of_nonneg_left ((hProfileBound _ G _).ge.trans (val_translate_le_family_tensor_val G D α)) hi)
        rw [TensorValuation.rescale_val_eq, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
          mul_inv_cancel_left₀ h0.ne'] at this
        linarith
      refine (ge_of_tendsto (x := 𝓝[>] s)
        ((Continuous.tendsto (f := fun s' : ℝ ↦ _ + _ * s') (by fun_prop) s).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s' hs' ↦ key s' hs')).trans ?_
      have := mul_le_mul_of_nonneg_left (hsg _ hU) (profile_overhead_nonneg (q := q) hEps0.le p)
      linarith
    have h := val_le_two_pow_cost_of_reduces (TensorValuation.dist_bound_of_difference_entropy.pullbackTensorValuation hF gridPointPosition) hI1
      ⟨edge_sum_tensor_integral, edge_sum_tensor_ne_zero (control_edges_nonempty hm)⟩ (mirror_source_reduces_to_two_powers hL hR hB hI1
      ⟨edge_sum_tensor_integral, edge_sum_tensor_ne_zero (control_edges_nonempty hm)⟩ hEps0.le hm (le_ceil _))
    have h0 := mirror_source_flat_val_ge (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
    simp only [Fintype.card_fun, Fintype.card_fin, cast_pow, Real.log_pow] at h0
    have h3 :=
      mul_le_mul_of_nonneg_left (((hc F).1 Q D).trans_eq (by rw [hProfileBound])) (cast_nonneg (2 * m + 1))
    have h4 :=
      mul_le_mul_of_nonneg_left ((hc F).2 _ (Real.log_natCast_nonneg (card Q))) (cast_nonneg β)
    push_cast at h h0 h3 ⊢
    linarith
  replace hV := hV hS (split_decay_le_half_of_card_ge (by exact_mod_cast le_of_max_le_left hQ))
  rw [splitProfile, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hEps).1 (ceil_le.1 hAuxiliaryThreshold)
  set L := Real.log (card Q)
  have hZeroTermFiniteOrScalePos : 0 ≤ L := Real.log_natCast_nonneg _
  have hAuxiliaryNumericBound : 10 * eps1 * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hEps1]; field_simp
  have hScaledBudgetBound := mul_le_mul_of_nonneg_right hExponentOrBudgetBound hZeroTermFiniteOrScalePos
  unfold mirrorAmplificationOverhead at hScaledBudgetBound
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) hZeroTermFiniteOrScalePos, mul_nonneg hEps.le hZeroTermFiniteOrScalePos]

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- Predicate asserting that arbitrarily large tensor powers of x admit fractional approximations of controlled height and flat value. -/
def TensorValuation.HasDiophantineApproxProfile {P} (F : TensorValuation P) (x : (∀ v, X v) → ℚ) y s H c :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * approx_tensor_pow l x z - D z - Z z| ≤ exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ exp (H * l)) ∧
      F.val (placeTensor D y) ≤ s * l

/-- Identifies the l-th tensor power of the canonical Q-tensor with the canonical (Fin l → Q)-tensor. -/
private theorem tensorPow_canonical_eq Q [DecidableEq Q] l :
    approx_tensor_pow l (combineSideInputs Q) = combineSideInputs (Fin l → Q) := by
  funext z
  simp only [approx_tensor_pow, combineSideInputs, funext_iff]
  rw [prod_ite_zero]
  simp [forall_comm]

open Fintype in
theorem Flat.subst (F : Flat) (hF : F.RespectsUnrestrictedApproximation) (pos : Λ → EuclideanPlane) (e : CellLeg → Λ)
    (he : ∀ l, pos (e l) = shiftedCrossPoint l)
    {Q} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : IsAsymptoticApproxRestriction ThresholdClass.allThresholds (push e (combineSideInputs Q)) (tensorProductLocalFactorization x b)) {B s H c : ℝ}
    (hX : ∑ v, log (card (X v)) ≤ B) (hY : ∑ v, log (card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ exp B) (hQ : log (card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.HasDiophantineApproxProfile x pos s H c) : 32 * log (card Q) ≤ s + F.val (placeTensor b pos) := by
  have hu := log_le_log (by norm_num)
    (by exact_mod_cast Fintype.one_lt_card : (2 : ℝ) ≤ card Q)
  have hLowerEstimate : 0 < log 2 := log_pos (by norm_num)
  have ex : ∀ a b, a ≤ b - log 2 → exp a ≤ exp b / 2 := fun a b h ↦
    (exp_le_exp.2 h).trans_eq (by rw [exp_sub, exp_log two_pos])
  generalize hud : log (card Q) = u at hu hQ ⊢
  have key : ∀ η : ℝ, 0 < η → η ≤ log 2 / 2 →
      8 * ((4 - η) * u) ≤ s + F.val (placeTensor b pos) + F.g pos * η := by
    intro η hEta hApproximationSizeBound
    obtain ⟨qZ, hqZ⟩ := canonical_approx_val_ge ((η + 3 * B + H) / u) η hEta
    obtain ⟨nZ, -, hnZ⟩ := h η hEta
    obtain ⟨l, hl, hPowerAtLeastTwo, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and
      ((eventually_ge_atTop qZ).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (nZ (7 * B + 1)))))).exists
    obtain ⟨J, shift_scale_tendsto_atTop, hA⟩ := hnZ (7 * B + 1) (by linarith) l hln (1 / 2)
    have hJ' : log J ≤ η * l := by
      rcases J.eq_zero_or_pos with rfl | hIdealNeBot
      · simp; positivity
      · exact (log_le_iff_le_exp (by exact_mod_cast hIdealNeBot)).2 shift_scale_tendsto_atTop
    have key : ∀ a : ℝ, (J : ℝ) * (card (∀ v, Fin l → X v × Y v) *
        (exp (a * l) * exp B ^ l)) ≤ exp ((η + 3 * B + a) * l) := fun a ↦ by
      calc _ ≤ exp (η * l) * (exp (2 * B * l) * (exp (a * l) * exp B ^ l)) := by
            gcongr; exact CongruenceApproximationBounds.card_product_words_le_exp hX hY l
        _ = _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]; ring_nf
    have H1 := ((TensorValuation.IsReductionCompatible.approx_of_bounded_sign_reduction hA fun θ ↦
      TensorValuation.IsReductionCompatible.tensor_pow_product_equiv (hl θ) hb hb').subtractProfiles
      (S := push e (combineSideInputs (Fin l → Q))) (fun _ w i k ↦ w k i)
      fun z ↦ (congrFun (tensorPow_canonical_eq Q l) _).symm).approx_of_tensor_push e (fun _ _ ↦ Classical.arbitrary Q)
    rw [show pos ∘ e = shiftedCrossPoint from funext he] at H1
    have hPositiveLimitOrScale : (2 : ℝ) ≤ l := by exact_mod_cast hPowerAtLeastTwo
    have hc : (card (Fin l → Q) : ℝ) = exp (u * l) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ← exp_log (by positivity : (0 : ℝ) < card Q), hud,
        ← exp_nat_mul, mul_comm]
    have hq : qZ ≤ card (Fin l → Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    have h3 := hqZ (Fin l → Q) hq F hF ((s + F.val (placeTensor b pos) + F.g pos * η) * l)
      (H1.mono ((add_le_add le_rfl ((key (-c)).trans_eq (by rw [← sub_eq_add_neg]))).trans ?_) ((key H).trans ?_)
      (by nlinarith [mul_le_mul_of_nonneg_left hJ' (F.triple_valuation_exponent_nonneg pos)]))
    · rw [hc, log_exp] at h3
      exact le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < l)
    · rw [hc, one_div, ← exp_nat_mul, ← exp_neg]
      push_cast
      linarith [ex (-(7 * B + 1) * l) (-(6 * (u * l))) (by nlinarith),
        ex ((η + 3 * B - c) * l) (-(6 * (u * l))) (by nlinarith)]
    · rw [hc, ← exp_mul]
      exact le_of_eq (by field_simp [(show 0 < u by linarith).ne'])
  refine le_of_forall_pos_le_add fun ε hEps ↦ ?_
  have hd : 0 < 8 * u + F.g pos := by linarith [F.triple_valuation_exponent_nonneg pos]
  have h1 := key _ (lt_min (by positivity) (div_pos hEps hd)) (min_le_left _ _)
  have h2 := (le_div_iff₀ hd).1 (min_le_right (log 2 / 2) (ε / _))
  nlinarith

theorem TensorValuation.HasDiophantineApproxProfile.move {P} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c N r : ℝ} (h : F.HasDiophantineApproxProfile x y s H c) (hN : ∑ v, log (Fintype.card (X v)) ≤ N)
    (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.HasDiophantineApproxProfile x y' (s + r * N) H c := h.mono fun l hl θ ↦ (TensorValuation.IsReductionCompatible.move (hl θ) (CongruenceApproximationBounds.sum_log_card_words_le hN l) y' hr hy).mono le_rfl
    le_rfl (le_of_eq (by ring))

theorem TensorValuation.HasDiophantineApproxProfile.push {P LamP} [Fintype LamP] [DecidableEq LamP] {F : TensorValuation P}
    {x : (∀ v, X v) → ℚ}
    f {y : LamP → P} {s H c : ℝ} (h : F.HasDiophantineApproxProfile x (y ∘ f) s H c) :
    F.HasDiophantineApproxProfile (Shukta.push f x) y s H c := h.mono fun l hl θ ↦ TensorValuation.IsReductionCompatible.coordinateSubstitution f (hl θ) (fun v w i ↦ w i v) fun _ ↦ rfl

open Nat in
/-- Transfers HasDiophantineApproxProfile from x to its ϱ-th tensor power with ε-slack. -/
theorem TensorValuation.HasDiophantineApproxProfile.approx_tensor_pow {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} (hx : Integral x)
    {y : Λ → P} {s H c : ℝ}
    (h : F.HasDiophantineApproxProfile x y s H c) {ϱ} (hShiftNonneg : 0 < ϱ) {ε} (hEps : 0 < ε) :
    F.HasDiophantineApproxProfile (approx_tensor_pow ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, -, hA⟩ := CongruenceApproximationBounds.exists_exp_coeff_bound x
  obtain ⟨T, hSlackMaxFormula⟩ : ∃ T, T = max 0 (max (c + A) (max (A - H) (F.val (placeTensor x y) - s))) := ⟨_, rfl⟩
  obtain ⟨hT, t1, t2, hSecondTriangleEstimate⟩ : 0 ≤ T ∧ c + A ≤ T ∧ A - H ≤ T ∧ F.val (placeTensor x y) - s ≤ T := by simp [hSlackMaxFormula]
  obtain ⟨LZ, hLargeIndexEstimate⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop.const_mul_atTop hEps).eventually_ge_atTop (ϱ * T))
  rw [TensorValuation.HasDiophantineApproxProfile, frequently_atTop] at h ⊢
  intro L
  obtain ⟨m, hm, hP⟩ := h (max L LZ * ϱ)
  have hLimitPreservesConstraint := (le_div_iff_mul_le hShiftNonneg).2 hm
  refine ⟨m / ϱ + 1, by omega, fun θ ↦ ?_⟩
  have hr : ((ϱ - m % ϱ : ℕ) : ℝ) ≤ ϱ := by exact_mod_cast sub_le _ _
  have hml : m + (ϱ - m % ϱ) = (m / ϱ + 1) * ϱ := by
    have := div_add_mod m ϱ; have := mod_lt m hShiftNonneg; rw [add_mul, one_mul, mul_comm]; omega
  have hK := hLargeIndexEstimate (m / ϱ + 1) (by omega)
  have H1 := TensorValuation.IsReductionCompatible.zeroPadBits (hP θ) hx hA hml
  rw [← exp_nat_mul, ← exp_add, ← exp_add] at H1
  generalize m / ϱ + 1 = l at H1 hK hml ⊢
  generalize ϱ - m % ϱ = r at H1 hr hml
  have hm' : (m : ℝ) = l * ϱ - r := by rw [eq_sub_iff_add_eq]; exact_mod_cast hml
  have hScaledTermLeBudget : ∀ a ≤ T, (r : ℝ) * a ≤ ϱ * T := fun a ha ↦ by
    nlinarith [mul_le_mul_of_nonneg_left ha r.cast_nonneg]
  rw [hm'] at H1
  refine H1.mono ?_ ?_ ?_
  · rw [exp_le_exp]; nlinarith [hScaledTermLeBudget _ t1]
  · rw [exp_le_exp]; nlinarith [hScaledTermLeBudget _ t2]
  · nlinarith [hScaledTermLeBudget _ hSecondTriangleEstimate]

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate

namespace Liouville

open Metric in
/-- There is a finite labeled net of the unit disk containing the four distinguished cross points. -/
theorem exists_finite_disk_net_with_cross {κ : ℝ} (hKap : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellLeg → Λ) (pj : EuclideanPlane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = shiftedCrossPoint l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (pj p)) ≤ κ ∧ ‖pos (pj p)‖ ≤ 1 := by
  classical
  obtain ⟨t, scalarExtensionGaloisAction, ht⟩ := (isCompact_closedBall (0 : EuclideanPlane) 1).elim_nhds_subcover
    (fun x ↦ ball x κ) fun x _ ↦ ball_mem_nhds x hKap
  let S := t ∪ univ.image shiftedCrossPoint
  let e : CellLeg → S := fun l ↦ ⟨shiftedCrossPoint l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p ↦
    if h : ∃ c ∈ t, p ∈ ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ ↦ rfl, fun p hp ↦ ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (scalarExtensionGaloisAction _ h.choose_spec.1)⟩

theorem shifted_cross_point_injective : Function.Injective shiftedCrossPoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : EuclideanPlane ↦ (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [shiftedCrossPoint] at h'

theorem cross_dist_sq_horizontal_vertical b c : dist (shiftedCrossPoint (0, b)) (shiftedCrossPoint (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [shiftedCrossPoint, dist_eq]

variable {Λ : Type} {pos : Λ → EuclideanPlane} {e : CellLeg → Λ}

/-- Identifies pairs other than the two orders of each distinguished opposite-arm pair. -/
def IsControlledPair (e : CellLeg → Λ) p q := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

open Prod in
theorem cross_axis_pair_is_controlled (he : ∀ l, pos (e l) = shiftedCrossPoint l) b c :
    IsControlledPair e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h ↦ shifted_cross_point_injective (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg fst (inj (mk.inj h).1)).trans
    (congrArg fst (inj (mk.inj h).2)).symm)

/-- Controlling the other pair distances by a scaled Euclidean metric bounds the sum of opposite-arm distances. -/
theorem cross_dist_sum_le_of_edge_control (he : ∀ l, pos (e l) = shiftedCrossPoint l) (f : TensorValuation Λ) {s} (hs : 0 ≤ s)
    (h : ∀ p q, IsControlledPair e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side := fun b c ↦ by
    have := pow_le_pow_left₀ (f.tensor_distance_nonneg _ _) (h _ _ (cross_axis_pair_is_controlled he b c)) 2
    rwa [mul_pow, he, he, cross_dist_sq_horizontal_vertical] at this
  have hq := f.cat0_four_point_bound (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.tensor_distance_comm (e (1, true)) (e (0, false)), f.tensor_distance_comm (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

/-- The canonical tensor valuation is bounded by the sum of opposite-arm distances times the logarithm of the alphabet size. -/
theorem canonical_tensor_val_le_cross_sum (f : TensorValuation Λ) (e : CellLeg → Λ) Q [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (placeTensor (combineSideInputs Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * log (Fintype.card Q) := by
  have hSideCondition : combineSideInputs Q ≠ 0 := fun h ↦ by simpa [combineSideInputs] using congrFun h fun _ ↦ Classical.ofNonempty
  refine (f.mono _ (graphTensor (fun (i : Fin 2) b ↦ (i, !b)) fun _ ↦ Q) e
    (SpectralResolution.sub' (fun _ q _ ↦ q) fun z ↦ by simp [combineSideInputs, graphTensor]) hSideCondition).trans_eq ?_
  rw [f.graphTensor, sum_mul]
  rfl

end Liouville

end Shukta
namespace Shukta
open Real

open TensorApproxBounds

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

/-- Indexes each controlled edge together with a replication label of cardinality given by the rounded exponential budget. -/
abbrev EdgeReplicationIndex (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) ρ :=
  Σ e : E, Fin ⌈exp (ρ / len e)⌉₊

/-- Combines each powered branch with a distance tensor carrying its remaining valuation budget. -/
noncomputable def edgeBudgetTensor E (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    a (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × EdgeReplicationIndex E len (ρ i)) → ℚ :=
  coordinateProduct (X := fun i p ↦ (Fin a → A i p) × EdgeReplicationIndex E len (ρ i)) fun i ↦
    tensorProductLocalFactorization (approx_tensor_pow a (ℓ i)) (edgeSumTensor E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem abs_budget_tensor_coeff_le [Nonempty Λ] (z) :
    |(edgeBudgetTensor E len ℓ a ρ z : ℝ)| ≤ exp ((∑ i, scale_at_least_one (ℓ i)) * a) := by
  by_cases hz : edgeBudgetTensor E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]; positivity
  obtain ⟨i, x, rfl⟩ := exists_tag_of_direct_sum_ne_zero hz
  rw [edgeBudgetTensor, tensor_direct_sum_apply_mk, tensorProductLocalFactorization, Rat.cast_mul, abs_mul]
  calc _ ≤ scale_at_least_one (approx_tensor_pow a (ℓ i)) * 1 :=
        mul_le_mul (abs_entry_le_tensor_l1 _ _) (abs_edge_sum_tensor_le_one _) (abs_nonneg _) (tensor_l1_nonneg _)
    _ ≤ _ := (mul_one _).trans_le ((tensor_power_l1_le_exp a _).trans (exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ ↦ tensor_l1_nonneg (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

open Fintype in
/-- Bounds the logarithmic size of the augmented fiber by its tensor power size and the largest edge replication budget. -/
theorem log_card_augmented_fiber_le {lZ Γ} (hlZ : 0 < lZ) (hlen : ∀ e ∈ E, lZ ≤ len e) (hGam : 0 ≤ Γ)
    (hRho : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) p :
    log (card (Σ i, (Fin a → A i p) × EdgeReplicationIndex E len (ρ i))) ≤
      card ι + ((∑ i, (card (A i p) : ℝ)) * a + (log #E + Γ / lZ + 1)) := by
  have hK : 0 ≤ log #E + Γ / lZ + 1 := by have := div_nonneg hGam hlZ.le; positivity
  rcases (Nat.cast_nonneg (α := ℝ)
    (card (Σ i, (Fin a → A i p) × EdgeReplicationIndex E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, log_zero]; positivity
  rw [log_le_iff_le_exp h0, exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (exp ((∑ i, (card (A i p) : ℝ)) * a +
    (log #E + Γ / lZ + 1))) fun i _ ↦ ?_).trans ?_
  · have hG : (card (EdgeReplicationIndex E len (ρ i)) : ℝ) ≤
        exp (log #E + Γ / lZ + 1) := by
      rcases (Nat.cast_nonneg (α := ℝ) (card (EdgeReplicationIndex E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]; positivity
      rw [← log_le_iff_le_exp h1]
      refine (log_card_edge_sum_alphabet_le (hRho i).1 hlZ hlen).trans ?_
      gcongr
      exact (hRho i).2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [exp_add]
    refine mul_le_mul ((pow_le_exp_mul_bound (Nat.cast_nonneg _) a).trans (exp_le_exp.2 ?_)) hG
      (Nat.cast_nonneg _) (exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j ↦ (card (A j p) : ℝ))
      (fun j _ ↦ Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact self_le_real_exp _

/-- The budget tensor value dominates each nonzero powered branch together with its auxiliary distance tensor. -/
theorem branch_val_le_budget_tensor_val (f : TensorValuation Λ) (hE : E.Nonempty) {i} (h : ℓ i ≠ 0) :
    a * f.val (placeTensor (ℓ i) id) + f.val (placeTensor (edgeSumTensor E len (ρ i)) id) ≤
      f.val (placeTensor (edgeBudgetTensor E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (tensor_power_ne_zero h a) (edge_sum_tensor_ne_zero hE)]
  exact f.val_le_val_direct_sum (fun i ↦ tensorProductLocalFactorization (approx_tensor_pow a (ℓ i)) (edgeSumTensor E len (ρ i))) id i

open Fintype in
/-- Constructs a nonzero integral tensor with controlled size and value that bounds each branch together with its scaled edge budget. -/
theorem exists_integral_edge_budget_tensor [Nonempty Λ] (F : TensorValuation Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hEll : ∀ i, Integral (ℓ i)) {iZ : ι} (hI0 : ℓ iZ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (placeTensor (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, log (card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ exp (c * (Γ + a + 1))) ∧
        F.val (placeTensor b id) ≤ Γ + c ∧
        ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + (Γ - a * F.val (placeTensor (ℓ i) id)) * s ≤
            f.val (placeTensor b id) := by
  obtain ⟨eZ, heZ, hMinimizerCondition⟩ := E.exists_min_image len hE
  have hlZ := hlen eZ heZ
  have hL := sum_nonneg fun e he ↦ (hlen e he).le
  have hg := F.triple_valuation_exponent_nonneg (id : Λ → Λ)
  have hcZ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * log #E +
      F.g (id : Λ → Λ) * log (card ι) := by positivity
  have hcA : 0 ≤ ∑ i, scale_at_least_one (ℓ i) := sum_nonneg fun i _ ↦ tensor_l1_nonneg (ℓ i)
  have hcB : 0 ≤ ∑ p, ∑ i, (card (A i p) : ℝ) := by positivity
  have hcC : 0 ≤ card Λ / len eZ := div_nonneg (Nat.cast_nonneg _) hlZ.le
  have hcD : 0 ≤ card Λ * (card ι + log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hcZ hcA) hcB) hcC) hcD,
    fun a Γ hBranchBudgetLe ↦ ?_⟩
  have hGam := (mul_nonneg a.cast_nonneg (F.entropyProfile_nonneg _)).trans (hBranchBudgetLe iZ)
  have hRho : ∀ i, 0 ≤ Γ - a * F.val (placeTensor (ℓ i) id) ∧ Γ - a * F.val (placeTensor (ℓ i) id) ≤ Γ := fun i ↦
    ⟨by linarith [hBranchBudgetLe i], by linarith [mul_nonneg a.cast_nonneg (F.entropyProfile_nonneg (placeTensor (ℓ i) id))]⟩
  have ha := a.cast_nonneg (α := ℝ)
  refine ⟨_, fun _ ↦ inferInstance, edgeBudgetTensor E len ℓ a fun i ↦ Γ - a * F.val (placeTensor (ℓ i) id),
    Integral.coordinateProduct fun i ↦ ((hEll i).approx_tensor_pow a).tensorProductLocalFactorization edge_sum_tensor_integral,
    (IsIntegralRestriction.component_restricts_direct_sum _ iZ).transportData.target_ne_zero (tensor_mul_ne_zero (tensor_power_ne_zero hI0 a) (edge_sum_tensor_ne_zero hE)), ?_, fun z ↦ (abs_budget_tensor_coeff_le z).trans ?_, ?_,
    fun f ↦ ?_⟩
  · refine (sum_le_sum fun p _ ↦ log_card_augmented_fiber_le hlZ (fun e he ↦ hMinimizerCondition e he) hGam hRho p).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · exact exp_le_exp.2 (by nlinarith)
  · have hg' := mul_nonneg hg (log_natCast_nonneg #E)
    refine (F.elim_defect_add_score_le_entropy _ id (s := Γ + ∑ e ∈ E, len e + F.g id * log #E) (by linarith)
      fun i ↦ (F.val_tensor_mul_le_add _ _ id).trans ?_).trans ?_
    · rw [F.pow]
      linarith [F.val_edge_sum_tensor_le (hRho i).1 hL fun e he ↦ ⟨hlen e he, single_le_sum (fun e he ↦ (hlen e he).le) he, hF e he⟩]
    linarith
  · obtain ⟨s, hs, hd, statusFlagWeight⟩ := f.exists_endomorphism_with_blocks hlen
    exact ⟨s, hs, hd, fun i hi ↦ by
      linarith [statusFlagWeight _ (hRho i).1,
        branch_val_le_budget_tensor_val (len := len) (a := a) (ρ := fun i ↦ Γ - a * F.val (placeTensor (ℓ i) id)) f hE hi]⟩

end Liouville

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlane} {e : CellLeg → Λ}

open Classical in
noncomputable def controlEdges (e : CellLeg → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ IsControlledPair e z.1 z.2}

theorem mem_control_edges_iff {p q : Λ} : (p, q) ∈ controlEdges e ↔ p ≠ q ∧ IsControlledPair e p q := by
  simp [controlEdges]

theorem control_edges_nonempty (he : ∀ l, pos (e l) = shiftedCrossPoint l) : (controlEdges e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_control_edges_iff.2 ⟨fun h ↦ ?_, cross_axis_pair_is_controlled he true true⟩⟩
  have := shifted_cross_point_injective ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

open TensorValuation in
/-- A comparison bound against admissible valuations yields a reduction of the canonical tensor using the auxiliary budget tensor. -/
theorem canonical_reduction_of_budget_bound (he : ∀ l, pos (e l) = shiftedCrossPoint l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (hAuxiliaryEdgeValueControl : ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ controlEdges e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + ρ i * s ≤ f.val (placeTensor b id))
    (h : ∀ f : TensorValuation Λ, f.RespectsUnrestrictedApproximation → (∀ p q, IsControlledPair e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + ρ i ≤ f.val (placeTensor b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * log (Fintype.card Q) ≤ f.val (placeTensor x id) +
          f.val (placeTensor b id)) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds (push e (combineSideInputs Q)) (tensorProductLocalFactorization x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds (hx.1.tensorProductLocalFactorization hb.1) (tensor_mul_ne_zero hx.2 hb.2) fun f hf ↦ ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (canonical_tensor_val_le_cross_sum f e Q).trans ?_
  obtain ⟨s, hs, hd, statusFlagWeight⟩ := hAuxiliaryEdgeValueControl f
  have hd' : ∀ p q, IsControlledPair e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq ↦ by
    rcases eq_or_ne p q with rfl | hSideCondition
    · simp [f.tensor_distance_self]
    · exact hd (p, q) (mem_control_edges_iff.2 ⟨hSideCondition, hpq⟩)
  have hL : 0 ≤ log (Fintype.card Q) := log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [cross_dist_sum_le_of_edge_control he f le_rfl hd', f.entropyProfile_nonneg (placeTensor x id), f.entropyProfile_nonneg (placeTensor b id)]
  have hsi := inv_nonneg.2 hs
  have key := h _ (hf.scaleFiltration _ hsi)
    (fun p q hpq ↦ by rw [rescale_d_eq, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi ↦ by
      simp only [rescale_val_eq]
      linarith [mul_le_mul_of_nonneg_left (statusFlagWeight i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [rescale_d_eq, rescale_val_eq, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

end Liouville

/-- The closed set of flats satisfying both the core admissibility predicate and normalization. -/
def admissibleFlatSet : Set Flat := {G | G.RespectsUnrestrictedApproximation ∧ G.IsPlacementHomogeneous}

open Function Fintype Liouville in
/-- Deduces the lower bound v - κ * N ≤ s from a HasDiophantineApproxProfile witness for an admissible flat. -/
theorem lower_bound_of_approx_profile (F : Flat) (hF : F ∈ admissibleFlatSet) (L : List (HasInjectiveSlotPlacement EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hDel : 0 < δ) (hKap : 0 < κ) :
    ∃ C : ℝ, ∀ (x : HasInjectiveSlotPlacement EuclideanPlane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logAmbientSize ≤ N →
      (∀ G ∈ admissibleFlatSet, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.HasDiophantineApproxProfile x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨hF, hF'⟩ := hF
  let one : HasInjectiveSlotPlacement EuclideanPlane := ⟨Unit, fun _ ↦ Unit, fun _ ↦ 1, fun _ ↦ 0⟩
  set l := (one :: L).get
  have hl : ∀ i v, ‖(l i).y v‖ ≤ 1 := by
    have : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun _ ↦ by simp [one], hL⟩
    exact fun i ↦ this _ (List.get_mem _ _)
  haveI : Subsingleton (l 0).V := inferInstanceAs (Subsingleton Unit)
  have hI0 : (l 0).T ≠ 0 := fun h ↦ one_ne_zero (congrFun h fun _ ↦ ())
  obtain ⟨kk, hkk, rfl⟩ : ∃ kk, 0 < kk ∧ κ = 3 * kk := ⟨κ / 3, by positivity, by ring⟩
  have hn : ∀ i, 0 ≤ (l i).logAmbientSize := fun i ↦ sum_nonneg fun _ _ ↦ log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).logAmbientSize + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ hn i]
  obtain ⟨kap, hkap, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ kk / 4 ∧ m * (4 * (∑ i, (l i).logAmbientSize + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  have hNetReferenceErrorLe i : 4 * (kap * (l i).logAmbientSize) ≤ δ := by
    linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ hn j) (mem_univ i)) hkap.le]
  obtain ⟨γ, hGa, hrX⟩ := exists_flat_of_near_extreme_cross kap hkap
  obtain ⟨Λ, _, _, pos, e, pj, hpos, he, hPi⟩ := exists_finite_disk_net_with_cross hkap
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, hPushedReferenceIntegral, hBasePos, hPushedReferenceValEq⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : TensorValuation Λ) i, G.val (placeTensor (ℓ i) id) = G.val (placeTensor (l i).T (pj ∘ (l i).y)) := by
    choose q hq hScaledIntegral using fun i ↦ exists_pos_nat_smul_integral (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i ↦ by exact_mod_cast (hq i).ne'
    refine ⟨fun i ↦ push (pj ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i ↦ (hScaledIntegral i).push _,
      fun i hi ↦ push_tensor_ne_zero (smul_ne_zero (hq' i) hi) _, fun G i ↦ ?_⟩
    rw [G.push', id_comp, G.smul (hq' i)]
  have hPulledValIdentity : ∀ i, (F.pullbackTensorValuation pos).val (placeTensor (ℓ i) id) = F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) :=
    fun i ↦ hPushedReferenceValEq _ i
  obtain ⟨c, hc, hBudgetTensorConstruction⟩ := exists_integral_edge_budget_tensor (F.pullbackTensorValuation pos)
    (control_edges_nonempty he) (len := fun z ↦ dist (pos z.1) (pos z.2))
    (fun z hz ↦ dist_pos.2 (hpos.ne (mem_control_edges_iff.1 hz).1))
    (fun z _ ↦ by rw [TensorValuation.comap_d_eq, F.d_eq_euclidean_dist])
    hPushedReferenceIntegral (hBasePos 0 hI0)
  obtain ⟨ϱ, hShiftNonneg⟩ := exists_nat_gt (2 * c / kk)
  have hLiftNonneg := (div_nonneg (by linarith) hkk.le).trans_lt hShiftNonneg
  have hTwiceConstantLtScaledMesh := (div_lt_iff₀ hkk).1 hShiftNonneg
  obtain ⟨M, hReferenceFamilyBound⟩ := Finite.exists_le fun i ↦ F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y))
  have hNormNonzeroOrSign := (F.entropyProfile_nonneg _).trans (hReferenceFamilyBound 0)
  set α : ℝ := 4 * ϱ / δ + 1 with hAlp
  have hAlp0 : 0 ≤ α := by rw [hAlp]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have hReplicationDivGapNonneg : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have hPositiveOrNonneg : 0 < t := by rw [ht]; linarith [mul_nonneg hAlp0 hNormNonzeroOrSign]
  have hChainSubset : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ϱ * card Λ + (t + 1) + c * (32 * (t + 1) + α + 1) := ⟨_, rfl⟩
  have hBB : (ϱ * card Λ : ℝ) ≤ B := by linarith
  have hrho0 : 0 < ϱ := by exact_mod_cast hLiftNonneg
  have hB0 := le_trans (by positivity) hBB
  refine ⟨10 * B + 1, fun x N v s H hxI hx0 hxy hN hNormalizationBound sFW ha ↦ ?_⟩
  have statusFlagWeight : ∀ G : Flat, G.RespectsUnrestrictedApproximation → G.IsPlacementHomogeneous →
      (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x :=
    fun G hG hG' hLC ↦ sFW G ⟨hG, hG'⟩ fun l' hl' ↦ by obtain ⟨i, rfl⟩ := List.get_of_mem hl'; exact hLC i.succ
  have hScalarNeZero : 0 ≤ N := by linarith
  have hNodeInRange := (statusFlagWeight F hF hF' fun i ↦ by linarith).trans <| by
    simpa using F.val_le_radius_mul_log_support (x.has_log_support_bound_ambient.mono hNormalizationBound) 0 zero_le_one fun u ↦ by
      rw [F.d_eq_euclidean_dist, dist_zero_left]; exact hxy u
  have hy : 0 < t * N := mul_pos hPositiveOrNonneg (by linarith)
  have hce := Nat.le_ceil (exp (t * N))
  have hce' := Nat.ceil_lt_add_one (exp_pos (t * N)).le
  have hw : 1 < (⌈exp (t * N)⌉₊ : ℝ) := by linarith [one_lt_exp_iff.2 hy]
  obtain ⟨w, hCompanionIdentity, hwl, hwu⟩ : ∃ w : ℕ, 2 ≤ w ∧ t * N ≤ log w ∧ log w ≤ t * N + 1 :=
    ⟨⌈exp (t * N)⌉₊, by exact_mod_cast hw, (le_log_iff_exp_le (by linarith)).2 hce, by
      rw [log_le_iff_le_exp (by linarith), exp_add]; nlinarith [add_one_le_exp 1, one_lt_exp_iff.2 hy]⟩
  have hConstructedExpressionEq : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have hScaledBudgetLeGapLog : (ϱ : ℝ) * N ≤ γ * log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ log w := by
      linarith [mul_nonneg (mul_nonneg hAlp0 hNormNonzeroOrSign) hScalarNeZero, mul_nonneg hLiftNonneg.le hScalarNeZero]
    linarith [(div_le_iff₀ hGa).1 h1]
  set u := max 0 (v - 2 * kap * N) with hu
  have hu1 := hu ▸ le_max_right _ _
  have hScaledInputBudgetLe :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le hScalarNeZero (by linarith [mul_nonneg hkap.le hScalarNeZero])) hLiftNonneg.le
  obtain ⟨a, hFirstConstraint, hSecondConstraint⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hDel).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hAlp]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * log w - ϱ * u with hGam
  obtain ⟨Y, _, b, hWitnessIntegral, hWitnessSecondCondition, hAuxiliarySizeBound, hbz, hbF, hbs⟩ := hBudgetTensorConstruction a Γ fun i ↦ by
    rw [hPulledValIdentity]
    linarith [mul_le_mul hSecondConstraint (hReferenceFamilyBound i) (F.entropyProfile_nonneg _) (mul_nonneg hAlp0 hScalarNeZero),
      div_nonneg (mul_nonneg hLiftNonneg.le hScalarNeZero) hGa.le,
      mul_nonneg (mul_nonneg hAlp0 hNormNonzeroOrSign) hScalarNeZero, mul_nonneg hLiftNonneg.le hScalarNeZero]
  have hB : c * (Γ + a + 1) ≤ B * N := by
    rw [hBdef]
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg hLiftNonneg.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * card Λ) hPositiveOrNonneg.le) hScalarNeZero]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  have hT := canonical_reduction_of_budget_bound he (Fin w)
    ⟨(hxI.push (pj ∘ x.y)).approx_tensor_pow ϱ, tensor_power_ne_zero (push_tensor_ne_zero hx0 _) _⟩
    ⟨hWitnessIntegral, hWitnessSecondCondition⟩ ℓ a _ hbs fun f hf hd hBranchValueWithBudgetLe ↦ by
    rw [Fintype.card_fin, f.pow, f.push', id_comp]
    have hax := cross_dist_sum_le_of_edge_control he f zero_le_one (by simpa using hd)
    have hb := hBranchValueWithBudgetLe 0 (hBasePos 0 hI0)
    rw [hPulledValIdentity, F.val_eq_zero_of_constant_placement _ _ fun u v ↦ by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg hLiftNonneg.le (f.entropyProfile_nonneg (placeTensor x.T (pj ∘ x.y)))
    have hBudgetLeAuxiliaryVal : Γ ≤ f.val (placeTensor b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.entropyProfile_nonneg (placeTensor (ℓ 0) id))]
    by_cases h1 : ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ
    · linarith [mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg w)]
    by_cases h2 : ∃ i, F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) + δ / 4 ≤ f.val (placeTensor (l i).T (pj ∘ (l i).y))
    · obtain ⟨i, hi⟩ := h2
      have hTi : (l i).T ≠ 0 := fun h ↦ by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := hBranchValueWithBudgetLe i (hBasePos i hTi)
      rw [hPushedReferenceValEq, hPulledValIdentity] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (log_natCast_nonneg w)]
    push_neg at h1 h2
    obtain ⟨GX, hGX, hGX', hMX⟩ := hrX Λ pos e he ThresholdClass.allThresholds f hf hd h1.le
    have backX : ∀ z : HasInjectiveSlotPlacement EuclideanPlane, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.HasLogSupportBound M →
        GX.val z ≤ f.val (placeTensor z.T (pj ∘ z.y)) + 2 * kap * M := fun z hz M hM ↦ by
      have h4 :=
        GX.val_le_of_placement_dist_le (x := placeTensor z.T (pos ∘ pj ∘ z.y)) hM z.y hkap.le fun u ↦ by
          rw [GX.d_eq_euclidean_dist, dist_comm]; exact (hPi _ (hz u)).1
      linarith [hMX (placeTensor z.T (pj ∘ z.y)) M hM fun u ↦ (hPi _ (hz u)).2]
    have hvxX := statusFlagWeight GX hGX hGX' fun i ↦ by
      have hTerminalRelation : F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) ≤ F.val (l i) + kap * (l i).logAmbientSize :=
        F.val_le_of_placement_dist_le (x := l i) (l i).has_log_support_bound_ambient _ hkap.le fun u ↦ by
          rw [F.d_eq_euclidean_dist]; exact (hPi _ (hl i u)).1
      linarith [backX (l i) (hl i) _ (l i).has_log_support_bound_ambient, h2 i, hNetReferenceErrorLe i]
    obtain ⟨AX, hAX, hAX'⟩ := x.has_log_support_bound_ambient
    have h3 : v - 2 * kap * N ≤ f.val (placeTensor x.T (pj ∘ x.y)) := by
      linarith [backX x hxy N ⟨AX, hAX, hAX'.trans hNormalizationBound⟩]
    linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.entropyProfile_nonneg _) h3 : u ≤ _) hLiftNonneg.le,
      mul_le_mul_of_nonneg_right hax (log_natCast_nonneg w)]
  have ray : F.val (placeTensor b pos) ≤ 32 * log w - ϱ * (v - kk * N) := by
    rw [TensorValuation.comap_val_placed, comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 hLiftNonneg.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : kap ≤ kk / 4) hLiftNonneg.le) hScalarNeZero,
      le_mul_of_one_le_right (mul_nonneg hLiftNonneg.le hkk.le) hN]

  have hwB : log w ≤ B * N := by
    rw [hBdef]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * card Λ) hScalarNeZero, mul_nonneg hChainSubset hScalarNeZero]
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hCompanionIdentity
  have hEps : 0 < min kk 1 := by positivity
  have hReplicationCastGeOne : (1 : ℝ) ≤ ϱ := by exact_mod_cast hrho0
  have hX : ∑ _ : Λ, log (card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (card (x.X u) : ℝ) ≠ 0 := fun u ↦ by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      log_pow, log_prod fun u _ ↦ this u, sum_const, card_univ, nsmul_eq_mul]
    have hInputLogCardSumLe : ∑ u, log (card (x.X u)) ≤ N := hNormalizationBound
    linarith [mul_le_mul_of_nonneg_left hInputLogCardSumLe
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (card Λ))),
      mul_le_mul_of_nonneg_right hBB (zero_le_one.trans hN)]
  have key := F.subst hF pos e he hWitnessIntegral hT hX (hAuxiliarySizeBound.trans hB) (fun z ↦ (hbz z).trans (exp_le_exp.2 hB))
    (by simpa using hwB) ?_
    (((ha.move hNormalizationBound (pos ∘ (pj ∘ x.y)) (by positivity) fun u ↦ (F.d_eq_euclidean_dist _ _).trans_le
      ((hPi _ (hxy u)).1.trans (by linarith : kap ≤ kk))).push _).approx_tensor_pow (hxI.push _) hrho0 hEps)
  · rw [Fintype.card_fin] at key
    have h1 : kk ≤ kk * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hReplicationCastGeOne hN)
    have h2 : (ϱ : ℝ) * (v - 3 * kk * N) ≤ ϱ * s := by linarith [min_le_left kk 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · linarith [min_le_right kk 1, mul_le_mul_of_nonneg_left hReplicationCastGeOne
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem HasRealizingFlatValuation.nonempty_extremal_flat_package (h : HasUnrestrictedRealizingFlat) : Nonempty MinimalFlatValuationData := by
  obtain ⟨FZ, hFZ⟩ := h
  obtain ⟨G, hG, -, hMellinTermsMeasurable⟩ := FZ.exists_homogeneous_below
  have hK := (is_closed_realizing_flats ThresholdClass.allThresholds).inter is_closed_homogeneous_flats
  obtain ⟨F, hF, hMinimizerCondition⟩ := exists_minimal_flat_of_closed hK ⟨G, hMellinTermsMeasurable _ hFZ, hG⟩
  refine ⟨⟨admissibleFlatSet, hK, fun G hG ↦ hG.2, F, hF, hMinimizerCondition, fun L δ κ hL hDel hKap ↦ ?_⟩⟩
  have hEps := half_pos hKap
  obtain ⟨C, hC⟩ := lower_bound_of_approx_profile F hF L δ (κ / 2) hL hDel hEps
  refine ⟨C, fun x N v s H S hx hx0 hy hN hNormalizationBound hS statusFlagWeight ha ↦ ?_⟩
  obtain ⟨A, hAN, hA, integerNodeProjectiveConv⟩ := HasInjectiveSlotPlacement.HasLogSupportBound.exists_small_entry_of_triangle_sum (T := x.T) (y := x.y) hNormalizationBound
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (placeTensor (fun z : ∀ v, A v ↦ x.T fun v ↦ z v) x.y) N v _ _ (fun z ↦ hx _)
    (Function.ne_iff.2 ⟨fun v ↦ ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [HasInjectiveSlotPlacement.logAmbientSize] using hAN)
    (fun G hG hl ↦ (statusFlagWeight G hG hl).trans_eq (G.toTensorValuation.congr integerNodeProjectiveConv x.y))
    ((show F.HasDiophantineApproxProfile x.T x.y (max s 0 + κ / 2) (H + κ / 2) (C * N) by
      refine (ha.and_eventually (((tendsto_natCast_atTop_atTop.const_mul_atTop hEps).eventually_ge_atTop (log #S)).and
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hEps).eventually_ge_atTop (F.g x.y * log #S)))).mono fun m ⟨⟨b, y, hy, hc⟩, h1, h2⟩ θ ↦ ?_
      have hs' : ∀ p ∈ S, F.val (placeTensor (y p) x.y) ≤ max s 0 * m := fun p hp ↦ by
        by_cases h0 : y p = 0
        · rw [h0, F.zero]; positivity
        · exact ((hy p hp).2.2.2 h0).trans (by gcongr; exact le_max_left _ _)
      refine (TensorValuation.IsReductionCompatible.approx_of_coprime_residues S (q := fun p ↦ p ^ b p) (fun p hp ↦ pow_pos (hS p hp).pos _)
        (fun p hp p' hp' hSideCondition ↦ Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') hSideCondition) (hx.approx_tensor_pow m)
        (fun p hp z ↦ by obtain ⟨n, hn⟩ := (hy p hp).2.2.1 z; exact ⟨n, by exact_mod_cast hn⟩)
        (fun p hp ↦ (hy p hp).2.1) (by positivity) hs' (fun z ↦ by
          rw [neg_mul, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _)]
          push_cast; exact hc z) θ).mono le_rfl ?_ (by linarith)
      rw [add_mul, exp_add]
      nlinarith [exp_pos (H * m), (le_exp_log (#S : ℝ)).trans (exp_le_exp.2 h1)]
      ).mono fun l hl θ ↦ TensorValuation.IsReductionCompatible.subtractProfiles (hl θ)
        (S := approx_tensor_pow l fun z : ∀ v, A v ↦ x.T fun v ↦ z v) (fun v w i ↦ (w i : x.X v)) fun _ ↦ rfl)
  nlinarith

end Shukta
end
end
