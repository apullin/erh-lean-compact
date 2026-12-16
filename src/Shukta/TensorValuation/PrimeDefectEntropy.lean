module

public import Shukta.TensorValuation.EquivariantTensorLabels
public import Shukta.TensorValuation.GaussianMatrixLaws

/-! Constructs stabilized prime defect functionals and uses oriented presentations and transport subgradients from near-maximal tensor layers to bound weighted defects and centered gaps by entropy. -/

section
section
@[expose] public section
noncomputable section
namespace Shukta.TensorValuations
open Finset Filter Topology
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

section cl
variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (hRequiredSideCondition : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hRequiredSideCondition

theorem le_of_continuous_bounds_on_closure (hT : Integral T) (h0 : T ≠ 0) : valuationClosure F ℓ G T y ≤ F.val (placeTensor T y) := by
  haveI := Fact.mk hℓ
  exact HasPadicDecompositionCost.le_of_continuous_bounds_on_closure hRequiredSideCondition (n := 1) (HasPadicDecompositionCost.mono hRequiredSideCondition (HasPadicDecompositionCost.of_coordinate_restriction hRequiredSideCondition (tensor_pow_one_equiv T).1
    (HasPadicDecompositionCost.graphRestriction (HasPadicEntryBound.padic_bound_zero_of_integral hT))) (by simp)) h0 one_pos

theorem generated_subspace_closure_mono (h : IsIntegralRestriction S T) (h0 : S ≠ 0) : valuationClosure F ℓ G S y ≤ valuationClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_power_padic_cost_of_lt hRequiredSideCondition (h.transportData.target_ne_zero h0) ha
  exact (hd.of_coordinate_restriction hRequiredSideCondition (h.approx_tensor_pow n)).le_of_continuous_bounds_on_closure hRequiredSideCondition h0 hn

theorem asymptotic_padic_value_mul_le (hS : S ≠ 0) (hT : T ≠ 0) :
    valuationClosure F ℓ G (tensorProductLocalFactorization S T) y ≤ valuationClosure F ℓ G S y + valuationClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((eventually_power_padic_cost_of_lt hRequiredSideCondition hS (lt_add_of_pos_right (valuationClosure F ℓ G S y) h2)).and
    (eventually_power_padic_cost_of_lt hRequiredSideCondition hT (lt_add_of_pos_right (valuationClosure F ℓ G T y) h2)))).exists
  have := (HasPadicDecompositionCost.of_coordinate_restriction hRequiredSideCondition (tensor_pow_product_equiv S T n).1 (hS'.tensorProductLocalFactorization hRequiredSideCondition hT')).mono hRequiredSideCondition (mul_add _ _ _).symm.le
  linarith [this.le_of_continuous_bounds_on_closure hRequiredSideCondition (tensor_mul_ne_zero hS hT) hn]

theorem asymptotic_padic_value_pow (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    valuationClosure F ℓ G (approx_tensor_pow n T) y = n * valuationClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by simp_all
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      exists_power_padic_cost_of_lt hRequiredSideCondition h0 (lt_add_of_pos_right (valuationClosure F ℓ G T y) (div_pos hε hn'))
    have := HasPadicDecompositionCost.of_coordinate_restriction hRequiredSideCondition (S := approx_tensor_pow m (approx_tensor_pow n T)) (T := approx_tensor_pow n (approx_tensor_pow m T))
      (IsIntegralRestriction.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.approx_tensor_pow hRequiredSideCondition n)
    have := (this.mono hRequiredSideCondition (mul_left_comm _ _ _).le).le_of_continuous_bounds_on_closure hRequiredSideCondition (tensor_power_ne_zero h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := exists_power_padic_cost_of_lt hRequiredSideCondition (tensor_power_ne_zero h0 n) ha
    have := (HasPadicDecompositionCost.of_coordinate_restriction hRequiredSideCondition (tensor_pow_mul_equiv T m n).1 hd).power_asymptotic_padic_value_le_cost hRequiredSideCondition h0
    exact le_of_mul_le_mul_left (by grind) (Nat.cast_pos.2 hm)

theorem asymptotic_padic_value_smul (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    valuationClosure F ℓ G (c • T) y = valuationClosure F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  have H {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
      valuationClosure F ℓ G (c • T) y ≤ valuationClosure F ℓ G T y - padicValRat ℓ c := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn, hd⟩ := exists_power_padic_cost_of_lt hRequiredSideCondition h0 (lt_add_of_pos_right (valuationClosure F ℓ G T y) hε)
    have := (hd.smul hRequiredSideCondition (c ^ n)).mono hRequiredSideCondition
      (s := n * (valuationClosure F ℓ G T y + ε - padicValRat ℓ c))
      (le_of_eq (by rw [padicValRat.pow]
                    push_cast
                    ring))
    rw [show c ^ n • approx_tensor_pow n T = approx_tensor_pow n (c • T) from funext fun _ => by
      simp [approx_tensor_pow, Finset.prod_mul_distrib]] at this
    linarith [this.le_of_continuous_bounds_on_closure hRequiredSideCondition (smul_ne_zero hc h0) hn]
  have := H (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  grind

private theorem asymptotic_padic_value_mono_deg {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : IsIntegralPolynomialReduction A e S T)
    (h0 : S ≠ 0) :
    valuationClosure F ℓ G S y ≤ valuationClosure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_power_padic_cost_of_lt hRequiredSideCondition (h.target_ne_zero h0) ha
  have := HasPadicDecompositionCost.asymptotic_padic_value_le_of_deg hG hRequiredSideCondition (h.approx_tensor_pow n) (tensor_power_ne_zero h0 n) hd
  rw [asymptotic_padic_value_pow hℓ hG hRequiredSideCondition h0 hn] at this
  simp_all

theorem exists_integral_padic_approx (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, approx_tensor_pow n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (placeTensor T y) - valuationClosure F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (placeTensor U y) ≤ n * F.val (placeTensor T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [eventually_power_padic_cost_of_lt hRequiredSideCondition h0 (lt_add_of_pos_right (valuationClosure F ℓ G T y) hε)] with n hd η
  exact (hd.exists_integral_padic_approx hG hRequiredSideCondition (hT.approx_tensor_pow n) _).imp fun b ⟨U, hU, hc, hb, statusFlagWeight⟩ =>
    ⟨U, hU, hc, hb, fun h => (statusFlagWeight h).trans_eq (by ring)⟩

private theorem asymptotic_padic_value_mul_test_le (hS : S ≠ 0) (hT : T ≠ 0) (hU : IsEqualityProductTensor U) :
    valuationClosure F ℓ G (tensorProductLocalFactorization S (tensorProductLocalFactorization T U)) y ≤ valuationClosure F ℓ G (tensorProductLocalFactorization S T) y + F.val (placeTensor U y) := by
  linarith [generated_subspace_closure_mono hℓ hG hRequiredSideCondition (tensor_mul_assoc_equiv S T U).2 (tensor_mul_ne_zero hS (tensor_mul_ne_zero hT hU.target_ne_zero)),
    asymptotic_padic_value_mul_le hℓ hG hRequiredSideCondition (tensor_mul_ne_zero hS hT) hU.target_ne_zero, le_of_continuous_bounds_on_closure hℓ hG hRequiredSideCondition hU.preserves_integrality hU.target_ne_zero]

private theorem test_cost_le_of_product_equiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (hS : S ≠ 0) (z : ι → EqualityTensorFactors V) {w : EqualityTensorFactors V}
    (hw : IntegrallyEquivalent w.toRationalTensor (tensorFamilyProd fun j => (z j).toRationalTensor)) (i : ι) :
    valuationClosure F ℓ G (tensorProductLocalFactorization S w.toRationalTensor) y - F.val (placeTensor w.toRationalTensor y) ≤
      valuationClosure F ℓ G (tensorProductLocalFactorization S (z i).toRationalTensor) y - F.val (placeTensor (z i).toRationalTensor y) := by
  let U := tensorFamilyProd fun j : {j // j ≠ i} => (z j).toRationalTensor
  have e : IntegrallyEquivalent (tensorFamilyProd fun j => (z j).toRationalTensor)
      (tensorProductLocalFactorization (z i).toRationalTensor U) :=
    IntegrallyEquivalent.of_coordinate_equivs (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).toRationalTensor fun v => x v j) i
  have hU : IsEqualityProductTensor U := .tensorFamilyProd fun j => .toRationalTensor (z j.1)
  rw [F.congr hw y, F.congr e y, F.mul _ _ y (z i).to_rational_tensor_ne_zero hU.target_ne_zero]
  linarith [generated_subspace_closure_mono hℓ hG hRequiredSideCondition
    ((IsIntegralRestriction.reductionChain_refl S).tensorProductLocalFactorization (hw.1.trans e.1))
    (tensor_mul_ne_zero hS w.to_rational_tensor_ne_zero),
    asymptotic_padic_value_mul_test_le hℓ hG hRequiredSideCondition hS (z i).to_rational_tensor_ne_zero hU]

omit hℓ hG hRequiredSideCondition in
private theorem le_stabilized_padic_value_of_tests {a : ℝ}
    (h : ∀ z : EqualityTensorFactors V, a ≤ valuationClosure F ℓ G (tensorProductLocalFactorization T z.toRationalTensor) y - F.val (placeTensor z.toRationalTensor y)) :
    a ≤ stabilizedPadicTensorValue F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by simp_all)

variable (ht : IsRegularShiftedSystem F ℓ G y)
include ht

theorem stabilized_padic_value_le_test_cost (h0 : T ≠ 0) (z : EqualityTensorFactors V) :
    stabilizedPadicTensorValue F ℓ G T y ≤ valuationClosure F ℓ G (tensorProductLocalFactorization T z.toRationalTensor) y - F.val (placeTensor z.toRationalTensor y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := generated_subspace_closure_mono hℓ hG hRequiredSideCondition (S := T x • w.toRationalTensor) (T := tensorProductLocalFactorization T w.toRationalTensor)
    (IsIntegralRestriction.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.to_rational_tensor_ne_zero)
  rw [asymptotic_padic_value_smul hℓ hG hRequiredSideCondition w.to_rational_tensor_ne_zero hx] at this
  linarith [ht w]

private theorem stabilized_padic_value_le_mul_test (h0 : T ≠ 0) (hU : IsEqualityProductTensor U) :
    stabilizedPadicTensorValue F ℓ G T y ≤ valuationClosure F ℓ G (tensorProductLocalFactorization T U) y - F.val (placeTensor U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [generated_subspace_closure_mono hℓ hG hRequiredSideCondition (IsIntegralRestriction.tensorProductLocalFactorization (IsIntegralRestriction.reductionChain_refl T) e.1) (tensor_mul_ne_zero h0 w.to_rational_tensor_ne_zero),
    stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht h0 w, F.congr e y]

theorem stabilized_padic_value_le_integral_val (hT : Integral T) (h0 : T ≠ 0) : stabilizedPadicTensorValue F ℓ G T y ≤ F.val (placeTensor T y) := by
  let z : EqualityTensorFactors V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht h0 z, F.mul _ _ y h0 z.to_rational_tensor_ne_zero,
    le_of_continuous_bounds_on_closure hℓ hG hRequiredSideCondition (hT.tensorProductLocalFactorization z.preserves_integrality) (tensor_mul_ne_zero h0 z.to_rational_tensor_ne_zero)]

theorem stabilized_padic_value_smul_prime (h0 : T ≠ 0) : stabilizedPadicTensorValue F ℓ G ((ℓ : ℚ) • T) y = stabilizedPadicTensorValue F ℓ G T y - 1 := by
  have hBasePos : (ℓ : ℚ) ≠ 0 := by aesop
  have hk (z : EqualityTensorFactors V) :
      valuationClosure F ℓ G (tensorProductLocalFactorization ((ℓ : ℚ) • T) z.toRationalTensor) y = valuationClosure F ℓ G (tensorProductLocalFactorization T z.toRationalTensor) y - 1 := by
    rw [show tensorProductLocalFactorization ((ℓ : ℚ) • T) z.toRationalTensor = (ℓ : ℚ) • tensorProductLocalFactorization T z.toRationalTensor from
        funext fun _ => by simp [tensorProductLocalFactorization, mul_assoc],
      asymptotic_padic_value_smul hℓ hG hRequiredSideCondition (tensor_mul_ne_zero h0 z.to_rational_tensor_ne_zero) hBasePos, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (le_stabilized_padic_value_of_tests fun z => ?_)) (le_stabilized_padic_value_of_tests fun z => ?_) <;>
    linarith [hk z, stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht (smul_ne_zero hBasePos h0) z, stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht h0 z]

theorem stabilized_padic_value_mul_le (hS : S ≠ 0) (hT : T ≠ 0) :
    stabilizedPadicTensorValue F ℓ G (tensorProductLocalFactorization S T) y ≤ stabilizedPadicTensorValue F ℓ G S y + stabilizedPadicTensorValue F ℓ G T y :=
  sub_le_iff_le_add.1 <| le_stabilized_padic_value_of_tests fun z => sub_le_comm.1 <| le_stabilized_padic_value_of_tests fun w => by
    linarith [stabilized_padic_value_le_mul_test hℓ hG hRequiredSideCondition ht (tensor_mul_ne_zero hS hT) ((IsEqualityProductTensor.toRationalTensor z).tensorProductLocalFactorization (IsEqualityProductTensor.toRationalTensor w)),
      generated_subspace_closure_mono hℓ hG hRequiredSideCondition (S := tensorProductLocalFactorization (tensorProductLocalFactorization S T) (tensorProductLocalFactorization z.toRationalTensor w.toRationalTensor)) (T := tensorProductLocalFactorization (tensorProductLocalFactorization S z.toRationalTensor) (tensorProductLocalFactorization T w.toRationalTensor))
        (IsIntegralRestriction.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by grind [tensorProductLocalFactorization])
        (tensor_mul_ne_zero (tensor_mul_ne_zero hS hT) (tensor_mul_ne_zero z.to_rational_tensor_ne_zero w.to_rational_tensor_ne_zero)),
      asymptotic_padic_value_mul_le hℓ hG hRequiredSideCondition (tensor_mul_ne_zero hS z.to_rational_tensor_ne_zero) (tensor_mul_ne_zero hT w.to_rational_tensor_ne_zero),
      F.mul _ _ y z.to_rational_tensor_ne_zero w.to_rational_tensor_ne_zero]

def primeDefectFunctional : FixedIndexTensorValuation V where
  val T := stabilizedPadicTensorValue F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.triple_valuation_exponent_nonneg _
  subset_growth_le_global U := ((fixedIndexValuation F y).subset_growth_le_global U).trans hG
  mono h h0 := by
    exact le_stabilized_padic_value_of_tests fun z => by
      linarith [stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht h0 z,
        generated_subspace_closure_mono hℓ hG hRequiredSideCondition (IsIntegralRestriction.tensorProductLocalFactorization h (IsIntegralRestriction.reductionChain_refl z.toRationalTensor)) (tensor_mul_ne_zero h0 z.to_rational_tensor_ne_zero)]
  tensor_product_val_le_add := stabilized_padic_value_mul_le hℓ hG hRequiredSideCondition ht
  pow := @fun _ _ T n h0 => by
    rcases n with _ | n
    · refine le_antisymm ?_ (le_stabilized_padic_value_of_tests fun z => ?_)
      · simpa [F.pow] using
          stabilized_padic_value_le_integral_val hℓ hG hRequiredSideCondition ht (T := approx_tensor_pow 0 T) (fun _ => ⟨1, by simp [approx_tensor_pow]⟩) (tensor_power_ne_zero h0 0)
      · push_cast
        linarith [ht z, generated_subspace_closure_mono hℓ hG hRequiredSideCondition (S := z.toRationalTensor) (T := tensorProductLocalFactorization (approx_tensor_pow 0 T) z.toRationalTensor)
          (IsIntegralRestriction.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensorProductLocalFactorization, approx_tensor_pow]) z.to_rational_tensor_ne_zero]
    have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
    refine le_antisymm ((div_le_iff₀' hm').1 (le_stabilized_padic_value_of_tests fun z => ?_)) (le_stabilized_padic_value_of_tests fun z => ?_)
    · rw [div_le_iff₀ hm']
      linarith [stabilized_padic_value_le_mul_test hℓ hG hRequiredSideCondition ht (tensor_power_ne_zero h0 (n + 1)) ((IsEqualityProductTensor.toRationalTensor z).approx_tensor_pow (n + 1)),
        generated_subspace_closure_mono hℓ hG hRequiredSideCondition (tensor_pow_product_equiv T z.toRationalTensor (n + 1)).2
          (tensor_mul_ne_zero (tensor_power_ne_zero h0 _) (tensor_power_ne_zero z.to_rational_tensor_ne_zero _)),
        asymptotic_padic_value_pow hℓ hG hRequiredSideCondition (tensor_mul_ne_zero h0 z.to_rational_tensor_ne_zero) n.succ_pos, F.pow z.toRationalTensor y (n + 1)]
    · have := mul_le_mul_of_nonneg_left (stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht h0 z) hm'.le
      have := asymptotic_padic_value_pow hℓ hG hRequiredSideCondition (tensor_mul_ne_zero h0 z.to_rational_tensor_ne_zero) n.succ_pos
      have := generated_subspace_closure_mono hℓ hG hRequiredSideCondition (S := approx_tensor_pow (n + 1) (tensorProductLocalFactorization T z.toRationalTensor))
        (T := tensorProductLocalFactorization (approx_tensor_pow (n + 1) T) (tensorProductLocalFactorization z.toRationalTensor (approx_tensor_pow n z.toRationalTensor)))
        (IsIntegralRestriction.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
          simp only [approx_tensor_pow, tensorProductLocalFactorization, Fin.prod_univ_succ, Finset.prod_mul_distrib])
        (tensor_power_ne_zero (tensor_mul_ne_zero h0 z.to_rational_tensor_ne_zero) _)
      push_cast at *
      linarith [asymptotic_padic_value_mul_test_le hℓ hG hRequiredSideCondition (tensor_power_ne_zero h0 (n + 1)) z.to_rational_tensor_ne_zero ((IsEqualityProductTensor.toRationalTensor z).approx_tensor_pow n),
        F.pow z.toRationalTensor y n]
  sum_le := @fun _ ι _ _ T s h h0 => by
    haveI := Fact.mk hℓ
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let d : ι → EqualityTensorFactors V → ℝ := fun i z => valuationClosure F ℓ G (tensorProductLocalFactorization (T i) z.toRationalTensor) y - F.val (placeTensor z.toRationalTensor y)
    have hz : ∀ i, ∃ z : EqualityTensorFactors V, T i ≠ 0 → d i z < s + ε := fun i => by
      by_contra! hc
      exact ((h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).trans_lt (lt_add_of_pos_right s hε)).not_ge (le_stabilized_padic_value_of_tests fun z => (hc z).2)
    choose z hz using hz
    classical
    obtain ⟨w, hw⟩ := IsEqualityProductTensor.tensorFamilyProd fun i => IsEqualityProductTensor.toRationalTensor (z i)
    have := asymptotic_padic_value_sum_le hRequiredSideCondition (fun i => tensorProductLocalFactorization (T i) w.toRationalTensor) (s := s + ε + F.val (placeTensor w.toRationalTensor y))
      (fun i hi => by
        have h' : T i ≠ 0 := fun h => hi (by ext; simp [h, tensorProductLocalFactorization])
        have := (test_cost_le_of_product_equiv hℓ hG hRequiredSideCondition h' z hw i).trans_lt (hz i h')
        linarith)
      (by rw [← tensor_product_sum_left T w.toRationalTensor]; exact tensor_mul_ne_zero h0 w.to_rational_tensor_ne_zero)
    rw [← tensor_product_sum_left T w.toRationalTensor] at this
    linarith [stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht h0 w]
  inducedRankedMorphism h h0 := by
    exact le_stabilized_padic_value_of_tests fun z => by
      obtain ⟨B, hB⟩ := h.exists_integral_degeneration_mul z.toRationalTensor
      linarith [stabilized_padic_value_le_test_cost hℓ hG hRequiredSideCondition ht h0 z, asymptotic_padic_value_mono_deg hℓ hG hRequiredSideCondition hB (tensor_mul_ne_zero h0 z.to_rational_tensor_ne_zero)]
  unit := @fun _ M _ _ _ _ T U h0 => by
    have hu := F.val_equality_tensor_finset (A := M) U y
    have hu0 := equality_tensor_ne_zero (A := M) U
    refine le_antisymm ?_ (le_stabilized_padic_value_of_tests fun z => ?_)
    · linarith [stabilized_padic_value_mul_le hℓ hG hRequiredSideCondition ht h0 hu0, stabilized_padic_value_le_integral_val hℓ hG hRequiredSideCondition ht (equality_tensor_integral (A := M) U) hu0]
    · linarith [generated_subspace_closure_mono hℓ hG hRequiredSideCondition (tensor_mul_assoc_equiv T (equalityTensor (A := M) U) z.toRationalTensor).2
          (tensor_mul_ne_zero h0 (tensor_mul_ne_zero hu0 z.to_rational_tensor_ne_zero)),
        stabilized_padic_value_le_mul_test hℓ hG hRequiredSideCondition ht h0 ((IsEqualityProductTensor.equalityTensor (M := M) U).tensorProductLocalFactorization (IsEqualityProductTensor.toRationalTensor z)),
        F.mul _ _ y hu0 z.to_rational_tensor_ne_zero]
end cl

end Shukta.TensorValuations

namespace Shukta.TensorValuations.PrimeWeightedTensorDefects
open Real (log exp)
open Finset
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section TensorEquivalenceLaws
variable {Z : V → Type} [∀ v, Fintype (Z v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem tensor_equiv_trans {U : (∀ v, Z v) → ℚ} (h : IntegrallyEquivalent S T) (h' : IntegrallyEquivalent T U) : IntegrallyEquivalent S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem replication_slope_of_alphabet_equiv (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat}
    {y : V → EuclideanPlane} {c : ℝ}
    (hT : HasTensorReplicationSlope G T y c) : HasTensorReplicationSlope G S y c :=
  (HasTensorReplicationSlope.extendFromDenseImage (fun v => (e v).symm) (fun v => (e v).symm.injective) (by simp_all)
    fun x _ v => (e v).symm.surjective _).2 hT

end TensorEquivalenceLaws

/-- This sums the logarithms of the sizes of the auxiliary coordinate alphabets. -/
def auxAlphabetLogSize (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, log (Fintype.card (Wo v))

def HasBoundedTensorPresentation (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (primaryAlphabet Wo : V → Type) (_ : ∀ v, Fintype (primaryAlphabet v)) (_ : ∀ v, Fintype (Wo v))
    (O : (∀ v, primaryAlphabet v × Wo v) → ℚ),
    IntegrallyEquivalent O T ∧ HasOrderedProductBound O ord h ∧ ∀ G ∈ 𝒢, HasTensorReplicationSlope G O y (auxAlphabetLogSize Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {h h' j j' : ℝ}
  {𝒢 : Set Flat}

theorem HasBoundedTensorPresentation.congr (hS : HasBoundedTensorPresentation S y ord h j 𝒢) (e : IntegrallyEquivalent S T) : HasBoundedTensorPresentation T y ord h j 𝒢 := by
  obtain ⟨primaryAlphabet, Wo, _, _, O, hO, ht⟩ := hS
  exact ⟨primaryAlphabet, Wo, _, _, O, tensor_equiv_trans hO e, ht⟩

private theorem aux_log_size_prod_alphabets {Wo secondAuxAlphabet : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (secondAuxAlphabet v)]
    (w : ∀ v, Wo v) (w' : ∀ v, secondAuxAlphabet v) :
    auxAlphabetLogSize (fun v => Wo v × secondAuxAlphabet v) = auxAlphabetLogSize Wo + auxAlphabetLogSize secondAuxAlphabet := by
  simp [auxAlphabetLogSize, Nat.cast_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v _ =>
    Real.log_mul (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne')
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne')

theorem HasBoundedTensorPresentation.tensorProductLocalFactorization (hS : HasBoundedTensorPresentation S y ord h j 𝒢) (hT : HasBoundedTensorPresentation T y ord h' j' 𝒢) (hS0 : S ≠ 0)
    (hTargetNonzero : T ≠ 0) :
    HasBoundedTensorPresentation (tensorProductLocalFactorization S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨primaryAlphabet, Wo, _, _, O, hO, hc, ht⟩ := hS
  obtain ⟨secondPrimaryAlphabet, secondAuxAlphabet, _, _, O', hSecondSupportAvoidance, hc', ht'⟩ := hT
  have h0 := hO.2.transportData.target_ne_zero hS0
  have hReindexedWeightCondition := hSecondSupportAvoidance.2.transportData.target_ne_zero hTargetNonzero
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 hReindexedWeightCondition
  let e v := Equiv.prodProdProdComm (primaryAlphabet v) (secondPrimaryAlphabet v) (Wo v) (secondAuxAlphabet v)
  refine ⟨fun v => primaryAlphabet v × secondPrimaryAlphabet v, fun v => Wo v × secondAuxAlphabet v, inferInstance, inferInstance, pairedTensorProduct O O',
    tensor_equiv_trans (IntegrallyEquivalent.of_coordinate_equivs e fun _ => rfl)
      ⟨hO.1.tensorProductLocalFactorization hSecondSupportAvoidance.1, hO.2.tensorProductLocalFactorization hSecondSupportAvoidance.2⟩,
    hc.pairedTensorProduct hc', fun G hG => ?_⟩
  convert replication_slope_of_alphabet_equiv (S := pairedTensorProduct O O') e (fun _ => rfl) ((ht G hG).tensorProductLocalFactorization h0 hReindexedWeightCondition (ht' G hG)) using 1
  rw [aux_log_size_prod_alphabets (fun v => (x v).2) fun v => (x' v).2]
  ring

def coordinateCutSide (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    simp_all
  right_inv a := by simp

/-- A function type from a proposition to a finite type is finite. -/
instance fintypePropArrow (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem subsingleton_arrow_of_false {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun hp => (h hp).elim⟩

theorem aux_log_size_prop_arrow_eq_sum (out : V → Prop) [DecidablePred out] :
    auxAlphabetLogSize (fun v => out v → X v) = ∑ v with out v, log (Fintype.card (X v)) := by
  rw [auxAlphabetLogSize, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with statusFlagWeight
  · haveI := uniqueProp statusFlagWeight
    rw [Fintype.card_congr (Equiv.piUnique fun _ => X v)]
  simp_all

theorem bounded_presentation_equality_tensor {M : Type} [Fintype M] [DecidableEq M] [Nonempty V] [Nonempty M] (hCoordinateOrder : Function.Injective ord) (U : Finset V) :
    HasBoundedTensorPresentation (equalityTensor (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty generalizing U
  · convert this {Classical.arbitrary V} (by simp) using 1
    grind [equalityTensor]
  obtain ⟨s, hs, hMinimizerCondition⟩ := U.exists_min_image ord hU
  have hc : #({v | v = s ∨ v ∉ U} : Finset V) = 1 + #Uᶜ := by
    rw [show ({v | v = s ∨ v ∉ U} : Finset V) = insert s Uᶜ by aesop,
      card_insert_of_notMem (by simp_all), add_comm]
  refine ⟨fun v => ¬(v = s ∨ v ∉ U) → M, fun v => (v = s ∨ v ∉ U) → M, inferInstance,
    inferInstance, fun x => equalityTensor U fun v => coordinateCutSide _ M (x v),
    IntegrallyEquivalent.of_coordinate_equivs (fun v => coordinateCutSide _ M) fun _ => rfl,
    ⟨fun v x => if v = s ∨ v ∉ U then 1 else if coordinateCutSide _ M (x v) = coordinateCutSide _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩, fun G _ => ?_⟩
  · by_cases statusFlagWeight : v = s ∨ v ∉ U
    · simp_all
    · simp [coordinateCutSide, statusFlagWeight, h1, h2 s ((hMinimizerCondition v (by tauto)).lt_of_ne fun h => (by tauto : v ≠ s) (hCoordinateOrder h).symm)]
  · by_cases statusFlagWeight : v = s ∨ v ∉ U
    · simp_all
    · simp [statusFlagWeight, Function.update_of_ne (Ne.symm (not_or.1 statusFlagWeight).1), coordinateCutSide, sum_boole, Nat.cast_le_one]
      exact card_le_one.2 fun a ha b hb =>
        funext fun _ => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · dsimp only
    rw [Real.exp_zero, one_mul]
    unfold equalityTensor
    split_ifs with hPointwiseSquaredBound
    · rw [Rat.cast_one, abs_one]
      exact (prod_eq_one fun v _ => by
        aesop).ge
    · rw [Rat.cast_zero, abs_zero]
      positivity
  convert replication_slope_of_alphabet_equiv (fun v => coordinateCutSide (v = s ∨ v ∉ U) M) (fun _ => rfl)
    (replication_slope_equality_tensor G hU y) using 1
  rw [aux_log_size_prop_arrow_eq_sum (X := fun _ => M), sub_zero, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_one]


private theorem bounded_presentation_prod_zero_bounds [Nonempty V] (hCoordinateOrder : Function.Injective ord) {m : ℕ}
    {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, HasBoundedTensorPresentation (T i) y ord 0 0 𝒢) : HasBoundedTensorPresentation (tensorFamilyProd T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine HasBoundedTensorPresentation.congr (bounded_presentation_equality_tensor (M := Unit) hCoordinateOrder ∅)
      (IntegrallyEquivalent.of_coordinate_equivs (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    rfl
  | succ m ih =>
    have := (hT 0).tensorProductLocalFactorization (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0)
      (tensor_family_prod_ne_zero fun i => h0 i.succ)
    simp at this
    exact this.congr (And.symm (IntegrallyEquivalent.of_coordinate_equivs (fun v => (Fin.consEquiv fun i => X i v).symm)
      fun _ => Fin.prod_univ_succ _))

theorem bounded_presentation_test_factors [Nonempty V] (hCoordinateOrder : Function.Injective ord) (z : EqualityTensorFactors V) :
    HasBoundedTensorPresentation z.toRationalTensor y ord 0 0 𝒢 :=
  bounded_presentation_prod_zero_bounds hCoordinateOrder (fun _ => equality_tensor_ne_zero _) fun _ => bounded_presentation_equality_tensor hCoordinateOrder _

theorem exists_injective_order_with_first (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else (Fintype.equivFin V v : ℕ) + 1, fun a b hab => ?_,
    fun v statusFlagWeight => by simp_all⟩
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp_all [Fin.val_inj]

/-- A first-coordinate fiber bound and a replication slope give a bounded tensor presentation. -/
theorem bounded_presentation_of_first_fiber (hCoordinateOrder : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v)
    (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (hReplicationSlope : ∀ G ∈ 𝒢, HasTensorReplicationSlope G S y (log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ exp h) :
    HasBoundedTensorPresentation S y ord h j 𝒢 := by
  let F : ∀ v, Finset (X v) := Function.update (fun v => univ) t A
  let e v (a : (¬v = t → F v) × (v = t → F v)) : X v := (coordinateCutSide (v = t) (F v) a).1
  have he v : Function.Injective (e v) := Subtype.val_injective.comp (coordinateCutSide _ _).injective
  have h0 x (hx : S x ≠ 0) v : x v ∈ Set.range (e v) := ⟨(coordinateCutSide _ _).symm ⟨x v, (by grind)⟩, by simp [e]⟩
  refine ⟨fun v => ¬v = t → F v, fun v => v = t → F v, inferInstance, inferInstance,
    fun z => S fun v => e v (z v), ⟨IsIntegralRestriction.sub' e fun _ => rfl, IsIntegralRestriction.extendFromDenseImage e he (fun _ => rfl) h0⟩,
    ?_,
    fun G hG => ?_⟩
  · haveI := subsingleton_arrow_of_false (not_not.2 (rfl : t = t)) (F t)
    refine ordered_product_bound_of_first_fibers hCoordinateOrder t ht (fun v statusFlagWeight => subsingleton_arrow_of_false statusFlagWeight _) fun a =>
      le_trans ?_ (hh (e t a))
    refine (sum_map _ ⟨fun x v => e v (x v), fun x x' hxx => funext fun v => he v (congr_fun hxx v)⟩
      fun x' => |(S x' : ℝ)|).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    bound
  · simpa [aux_log_size_prop_arrow_eq_sum fun v => v = t, filter_eq', F]
      using (HasTensorReplicationSlope.extendFromDenseImage e he (fun _ => rfl) h0).1 (hReplicationSlope G hG)


open Finset Filter Topology
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section primeDefect
variable {P : Type}

/-- The prime-ℓ defect F.val (T, y) - valuationClosure F ℓ G T y of a tensor T at flat F. -/
def primeDefect (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (placeTensor T y) - valuationClosure F ℓ G T y

variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hRequiredSideCondition : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hRequiredSideCondition

/-- Shows that primeDefect is invariant under tensor equivalence. -/
theorem primeDefect_congr (h : IntegrallyEquivalent S T) (hT : T ≠ 0) : primeDefect F ℓ G S y = primeDefect F ℓ G T y := by
  rw [primeDefect, primeDefect, F.congr h y, le_antisymm (generated_subspace_closure_mono hℓ hG hRequiredSideCondition h.1
    (h.2.transportData.target_ne_zero hT)) (generated_subspace_closure_mono hℓ hG hRequiredSideCondition h.2 hT)]

end primeDefect

/-- Shows that any two flats assign the same value to a EqualityTensorFactors test tensor. -/
theorem flat_val_test_tensor_eq (F G : Flat) (z : EqualityTensorFactors V) (y : V → EuclideanPlane) :
    F.val (placeTensor z.toRationalTensor y) = G.val (placeTensor z.toRationalTensor y) := by
  rw [EqualityTensorFactors.toRationalTensor, F.tensorFamilyProd _ (fun _ => equality_tensor_ne_zero _), G.tensorFamilyProd _ (fun _ => equality_tensor_ne_zero _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.val_equality_tensor_finset, G.val_equality_tensor_finset]
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp [TensorValuation.g, F.val_eq_zero_of_constant_placement _ _ fun u => isEmptyElim u, G.val_eq_zero_of_constant_placement _ _ fun u => isEmptyElim u]
  · rw [F.flat_growth_eq_perimeter, G.flat_growth_eq_perimeter]

/-- Deduces a ≤ b if n * a ≤ n * b + c holds for all sufficiently large natural numbers n. -/
private theorem le_of_eventually_nat_mul_le_add {a b : ℝ} : (∃ c, ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) →
    a ≤ b := fun ⟨c, h⟩ => by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

/-- Deduces D ≤ c from (1 - κ) * (D - κ * L) ≤ c for all κ ∈ (0, 1) by taking κ → 0⁺. -/
private theorem le_of_forall_one_sub_mul_le {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

/-- For any x ≥ 0, finds a positive integer R with x ≤ log R ≤ x + log 2. -/
private theorem exists_pos_nat_log_between {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ log R ∧ log R ≤ x + log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {primaryAlphabet Wo : V → Type} [∀ v, Fintype (primaryAlphabet v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, primaryAlphabet v × Wo v) → ℚ} {y : V → EuclideanPlane} {s c : ℝ}

private theorem equiv_paired_pow_tensor_pow {n : ℕ} (U : (∀ v, Fin n → primaryAlphabet v × Wo v) → ℚ) :
    IntegrallyEquivalent (fun x : ∀ v, (Fin n → primaryAlphabet v) × (Fin n → Wo v) => U fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) U :=
  IntegrallyEquivalent.of_coordinate_equivs (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem flat_val_paired_pow (F : TensorValuation EuclideanPlane) (n : ℕ) :
    F.val (placeTensor (pairedTensorPower n O) y) = n * F.val (placeTensor O y) :=
  (F.congr (equiv_paired_pow_tensor_pow (approx_tensor_pow n O)) y).trans (F.pow O y n)

end oriented

/-- Bounds ∑ ℓ ∈ S, log ℓ * primeDefect C.F ℓ G T y by h + j for any tensor T admitting an orientation witness. -/
theorem HasBoundedTensorPresentation.sum_log_mul_primeDefect_le (C : MinimalFlatValuationData) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → EuclideanPlane} {ord : V → ℕ} {stabilityMargin h j G : ℝ} (support_error_nonneg : 0 < stabilityMargin)
    (hj : 0 ≤ j) (hG : Flat.halfSupportIntegral y ≤ G) (hRequiredSideCondition : 0 < G)
    (hHorizontalOrPresentationBound : HasBoundedTensorPresentation T y ord h j {F | C.F.val (placeTensor T y) - stabilityMargin ≤ F.val (placeTensor T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, log ℓ * primeDefect C.F.toTensorValuation ℓ G T y ≤ h + j := by
  obtain ⟨A, Wo, _, _, O, hP, hh, hRS⟩ := hHorizontalOrPresentationBound
  have hO := hP.2.transportData.target_ne_zero h0
  have hI := hP.1.preserves_integrality hT
  have hG' := (C.F.flat_growth_eq_perimeter y).le.trans hG
  have hv (F' : Flat) := F'.toTensorValuation.congr hP y
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (log ℓ * ·) (primeDefect_congr (hS ℓ hℓ) hG' hRequiredSideCondition hP h0)]
  refine le_of_forall_one_sub_mul_le (L := ∑ ℓ ∈ S, log ℓ) fun κ hκ => le_of_eventually_nat_mul_le_add ?_
  obtain ⟨η, hη⟩ : ∃ η, Flat.halfSupportIntegral y * log 4 < κ * η :=
    ⟨(Flat.halfSupportIntegral y * log 4 + 1) / κ, by rw [mul_div_cancel₀ _ hκ.1.ne']
                                                      linarith⟩
  refine ⟨log 2 + (1 - κ) * η * ∑ ℓ ∈ S, log ℓ, ?_⟩
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => exists_integral_padic_approx (F := C.F.toTensorValuation)
    (hS ℓ hℓ) hG' hRequiredSideCondition hI hO hκ.1, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, hR1, hRescaledBudget⟩ := exists_pos_nat_log_between (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, log (Fintype.card (Fin n → Wo v)) = n * auxAlphabetLogSize Wo := by
    simp [auxAlphabetLogSize, Finset.mul_sum]
  have key := sum_prime_divisibility_le_of_liouville C (T := pairedTensorPower n O) (fun x => hI.approx_tensor_pow n _)
    ((equiv_paired_pow_tensor_pow (approx_tensor_pow n O)).2.transportData.target_ne_zero (tensor_power_ne_zero hO n)) y (hh.pairedTensorPower n) support_error_nonneg
    (fun G' hG' => by
      rw [flat_val_paired_pow, flat_val_paired_pow] at hG'
      exact replication_slope_of_alphabet_equiv (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
        (HasTensorReplicationSlope.approx_tensor_pow hO (hRS G' (by
          change C.F.val (placeTensor T y) - stabilityMargin ≤ G'.val (placeTensor T y)
          rw [← hv C.F, ← hv G']
          nlinarith [(Nat.one_le_cast.2 hn1 : (1 : ℝ) ≤ n)])) n)) hR
    (by linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun hSideCondition =>
      (C.F.congr (equiv_paired_pow_tensor_pow (U ℓ)) y).le.trans
        (((hU ℓ hℓ).2.2.2 ((equiv_paired_pow_tensor_pow (U ℓ)).1.transportData.target_ne_zero hSideCondition)).trans_eq (by rw [flat_val_paired_pow]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, log ℓ * primeDefect C.F.toTensorValuation ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, log ℓ) - η * ∑ ℓ ∈ S, log ℓ ≤ ∑ ℓ ∈ S, b ℓ * log ℓ := by
    simp [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [primeDefect]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

end Shukta.TensorValuations.PrimeWeightedTensorDefects

-- @@R2
namespace Shukta.TensorValuations
open Finset
open Real (log exp)
section
open PrimeWeightedTensorDefects
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-- Shows that the prime-ℓ defect functional satisfies the nonnegativity condition on all test tensors. -/
theorem prime_gap_nonneg_on_test_tensors (C : MinimalFlatValuationData) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → EuclideanPlane) {G : ℝ}
    (hG : Flat.halfSupportIntegral y ≤ G)
    (hRequiredSideCondition : 0 < G) : IsRegularShiftedSystem C.F.toTensorValuation ℓ G y := by
  intro z
  obtain ⟨ord, hCoordinateOrder, -⟩ := exists_injective_order_with_first (Classical.arbitrary V)
  have := HasBoundedTensorPresentation.sum_log_mul_primeDefect_le C z.preserves_integrality z.to_rational_tensor_ne_zero one_pos le_rfl hG
    hRequiredSideCondition (bounded_presentation_test_factors hCoordinateOrder z) (S := {ℓ}) (by simp_all)
  rw [sum_singleton, primeDefect] at this
  nlinarith [Real.log_pos (Nat.one_lt_cast.2 hℓ.one_lt)]

/-- Bounds the prime-log weighted sum of infimum prime defects of T by h + j. -/
theorem sum_log_prime_mul_inf_gap_le (C : MinimalFlatValuationData) {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {stabilityMargin j h G : ℝ} (support_error_nonneg : 0 < stabilityMargin) (hj : 0 ≤ j)
    (hG : Flat.halfSupportIntegral y ≤ G) (hRequiredSideCondition : 0 < G)
    (hReplicationSlope : ReductionLiftData T y (C.F.val (placeTensor T y) - stabilityMargin) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (placeTensor T y) - stabilizedPadicTensorValue C.F.toTensorValuation ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hWeightedErrorLt⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, log ℓ)
  have hz (ℓ : ℕ) : ∃ z : EqualityTensorFactors V, valuationClosure C.F.toTensorValuation ℓ G (tensorProductLocalFactorization T z.toRationalTensor) y - C.F.val (placeTensor z.toRationalTensor y) <
      stabilizedPadicTensorValue C.F.toTensorValuation ℓ G T y + ε := by
    by_contra! hc
    exact (lt_add_of_pos_right _ hε).not_ge (le_stabilized_padic_value_of_tests hc)
  choose z hz using hz
  haveI : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := IsEqualityProductTensor.tensorFamilyProd fun i : S => IsEqualityProductTensor.toRationalTensor (z i)
  obtain ⟨ord, hCoordinateOrder, ht⟩ := exists_injective_order_with_first t
  have := HasBoundedTensorPresentation.sum_log_mul_primeDefect_le C (hT.tensorProductLocalFactorization w.preserves_integrality)
    (tensor_mul_ne_zero h0 w.to_rational_tensor_ne_zero) support_error_nonneg (by linarith) hG hRequiredSideCondition
    ((bounded_presentation_of_first_fiber hCoordinateOrder ht A hA (fun F hF => hReplicationSlope F (by
      rw [Set.mem_setOf_eq, C.F.mul _ _ y h0 w.to_rational_tensor_ne_zero, F.mul _ _ y h0 w.to_rational_tensor_ne_zero] at hF
      linarith [flat_val_test_tensor_eq C.F F w y])) hh).tensorProductLocalFactorization
      (bounded_presentation_test_factors hCoordinateOrder w) h0 w.to_rational_tensor_ne_zero) hS
  calc _ ≤ ∑ ℓ ∈ S, (log ℓ * primeDefect C.F.toTensorValuation ℓ G (tensorProductLocalFactorization T w.toRationalTensor) y + log ℓ * ε) :=
        sum_le_sum fun ℓ hℓ => by
          have key := test_cost_le_of_product_equiv (hS ℓ hℓ) ((C.F.flat_growth_eq_perimeter y).trans_le hG)
            hRequiredSideCondition h0 (fun i : S => z i) hw ⟨ℓ, hℓ⟩
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ)
          unfold primeDefect
          linarith [hz ℓ, C.F.mul _ _ y h0 w.to_rational_tensor_ne_zero]
    _ ≤ _ := by rw [sum_add_distrib, ← sum_mul]
                linarith

/-- Constructs the prime-ℓ defect functional structure on V from an extremal flat package C. -/
def _root_.Shukta.MinimalFlatValuationData.primeDefectFunctional (C : MinimalFlatValuationData) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (y : V → EuclideanPlane) (hy : 0 < Flat.halfSupportIntegral y) : FixedIndexTensorValuation V :=
  TensorValuations.primeDefectFunctional hℓ (C.F.flat_growth_eq_perimeter y).le hy (prime_gap_nonneg_on_test_tensors C hℓ y le_rfl hy)
end
namespace FiltrationTensorCounts
section
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem log_nat_cast_mono {a b : ℕ} (h : a ≤ b) : log a ≤ log b := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  gcongr

theorem exists_perm_of_same_letter_counts {a b : Fin n → A} (h : comparisonMap (fun x => x) a = comparisonMap (fun x => x) b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, a (σ k) = b k := by
  classical
  exact ⟨_, Equiv.ofFiberEquiv_map fun l => Fintype.equivOfCardEq
    (by simpa [Fintype.card_subtype, comparisonMap] using (congrFun h l).symm)⟩

omit [Fintype A] [Fintype B] in
theorem letter_count_eq_of_fiber_iff {L L' : Type} {c : A → L} {c' : B → L'} {a : Fin n → A} {b : Fin n → B}
    {l : L} {l' : L'}
    (h : ∀ k, c (a k) = l ↔ c' (b k) = l') : comparisonMap c a l = comparisonMap c' b l' := by
  unfold comparisonMap
  congr 1
  aesop


theorem sum_letter_counts_eq_length (a : Fin n → A) : ∑ l, comparisonMap (fun x => x) a l = n := by
  classical
  simpa [comparisonMap] using
    (card_eq_sum_card_fiberwise (f := a) (s := univ) (t := univ) fun _ _ => mem_univ _).symm

/-- This records pair counts for two words or assembles the block matrix for a paired presentation. -/
def indexedPairingMatrix (r : Fin n → A) (i : Fin n → B) (a : A) (b : B) : ℕ :=
  comparisonMap (fun x => x) (fun k => (r k, i k)) (a, b)

theorem sum_pairs_eq_sum_joint_counts (r : Fin n → A) (i : Fin n → B) (f : A → B → ℝ) :
    ∑ k, f (r k) (i k) = ∑ a, ∑ b, f a b * indexedPairingMatrix r i a b := by
  simpa [indexedPairingMatrix, Fintype.sum_prod_type] using
    sum_labels_eq_weighted_count (fun x => x) (fun k => (r k, i k)) fun p => f p.1 p.2

omit [Fintype A] [Fintype B] in
theorem joint_count_eq_zero_iff {r : Fin n → A} {i : Fin n → B} {a : A} {b : B} :
    indexedPairingMatrix r i a b = 0 ↔ ∀ k, r k = a → i k ≠ b := by
  simp [indexedPairingMatrix, comparisonMap]

omit [Fintype A] in
theorem sum_joint_count_over_columns (r : Fin n → A) (i : Fin n → B) (a : A) :
    ∑ b, indexedPairingMatrix r i a b = comparisonMap (fun x => x) r a := by
  classical
  simp [indexedPairingMatrix, comparisonMap]
  rw [card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  aesop

omit [Fintype B] in
theorem sum_joint_count_over_rows (r : Fin n → A) (i : Fin n → B) (b : B) :
    ∑ a, indexedPairingMatrix r i a b = comparisonMap (fun x => x) i b := by
  rw [← sum_joint_count_over_columns i r b]
  exact sum_congr rfl fun a _ => letter_count_eq_of_fiber_iff fun k => by aesop


/-- This multiplies the log-weight sum plus conditional entropy of an empirical joint distribution by the word length. -/
def weightedConditionalLogCount (w : A → B → ℝ) (n : ℕ) (π : A → B → ℕ) : ℝ :=
  n * (∑ a, ∑ b, (π a b / n * log (w a b) + Real.negMulLog (π a b / n)) -
    ∑ a, Real.negMulLog ((∑ b, π a b : ℕ) / n))

theorem weighted_conditional_log_count_eq (w : A → B → ℝ) (hn : 0 < n) (π : A → B → ℕ) : weightedConditionalLogCount w n π =
    ∑ a, ∑ b, log (w a b) * π a b -
      ∑ a, ∑ b, log (π a b / (∑ b, π a b : ℕ)) * π a b := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [weightedConditionalLogCount, mul_sub, mul_sum]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hm : (n : ℝ) * Real.negMulLog ((∑ b, π a b : ℕ) / n) =
      ∑ b, -log ((∑ b, π a b : ℕ) / n) * π a b := by
    rw [← mul_sum, Real.negMulLog]
    push_cast
    field_simp
  rw [hm, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases (π a b).eq_zero_or_pos with h | h
  · simp_all
  have hm0 : ((∑ b, π a b : ℕ) : ℝ) ≠ 0 := mod_cast (h.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b))).ne'
  have hp : (π a b : ℝ) ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.log_div hp hn', Real.log_div hm0 hn', Real.log_div hp hm0]
  grind

/-- The weight sum in a fixed joint type is bounded by the exponential of its weighted conditional log count. -/
theorem sum_weight_le_exp_conditional_log (w : A → B → ℝ) (hn : 0 < n) (r : Fin n → A) (π : A → B → ℕ)
    (W : Finset (Fin n → B))
    (hπ : ∀ i ∈ W, indexedPairingMatrix r i = π) (hw : ∀ i ∈ W, ∀ k, 0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k, w (r k) (i k) ≤ exp (weightedConditionalLogCount w n π) := by
  have key : ∀ i ∈ W, ∏ k, w (r k) (i k) = exp (weightedConditionalLogCount w n π) *
      ∏ k, (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun i hi => by
    have hpos : ∀ k, 0 < (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun k => by
      have h0 := Nat.pos_of_ne_zero fun h =>
        joint_count_eq_zero_iff.1 ((congrFun₂ (hπ i hi) _ _).trans h) k rfl rfl
      exact div_pos (mod_cast h0)
        (mod_cast h0.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
    have hl : ∑ k, log (w (r k) (i k)) = weightedConditionalLogCount w n π +
        ∑ k, log ((π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ)) := by
      rw [weighted_conditional_log_count_eq w hn, sum_pairs_eq_sum_joint_counts r i fun a b => log (w a b),
        sum_pairs_eq_sum_joint_counts r i fun a b => log ((π a b : ℝ) / ((∑ b, π a b : ℕ) : ℝ)), hπ i hi]
      ring
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← Real.exp_sum, hl, Real.exp_add,
      Real.exp_sum]
    exact congrArg _ (prod_congr rfl fun k _ => Real.exp_log (hpos k))
  rw [sum_congr rfl key, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (((sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => by positivity).trans_eq
    (Fintype.prod_sum fun k b => (π (r k) b : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ)).symm).trans
    (prod_le_one₀ (fun k _ => sum_nonneg fun b _ => by positivity) fun k _ => ?_))
  rw [← sum_div, ← Nat.cast_sum]
  bound


/-- A uniform bound per joint count class controls the full sum by the number of possible count arrays. -/
theorem sum_le_joint_class_count_mul (r : Fin n → A) (W : Finset (Fin n → B)) (f : (Fin n → B) → ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ i ∈ W, open Classical in ∑ i' ∈ W with indexedPairingMatrix r i' = indexedPairingMatrix r i, f i' ≤ M) :
    ∑ i ∈ W, f i ≤ (n + 1) ^ (Fintype.card A * Fintype.card B) * M := by
  classical
  let cl : (Fin n → B) → A → B → Fin (n + 1) := fun i a b => ⟨indexedPairingMatrix r i a b, label_count_lt_length_succ ..⟩
  rw [← sum_fiberwise W cl f]
  refine (sum_le_sum fun c _ => (?_ : _ ≤ M)).trans ?_
  · by_cases he : ∃ i ∈ W, cl i = c
    · obtain ⟨i, hSelectedWitness, rfl⟩ := he
      exact (sum_congr (filter_congr fun i' _ => by simp [cl, funext_iff, Fin.ext_iff]) fun _ _ => rfl).trans_le (h i hSelectedWitness)
    simp_all
  · simp [← pow_mul, mul_comm]
end
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FiltrationMatrixInput BinaryIndex ρ κ} {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem filtration_tensor_entry_injective {r r' : ρ} {i i' : κ} {ω ω' : BalancedWindowWord I j}
    (h : filtrationTensorEntry s I E j r i ω = filtrationTensorEntry s I E j r' i' ω') :
    r = r' ∧ i = i' ∧ ω = ω' := by
  have h0 := congrFun h (.inl false)
  have h1 := congrFun h (.inl true)
  simp [filtrationTensorEntry, Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact ⟨h1.1, h0.1, BalancedWindowWord.indexed_step_bot_injective h0.2⟩

theorem encoded_input_apply_tensor_entry (r : ρ) (i : κ) (ω : BalancedWindowWord I j) :
    encodedInput s I E j (filtrationTensorEntry s I E j r i ω) = s.v r i := by
  classical
  have key : ∀ r' i' ω', filtrationTensorEntry s I E j r i ω = filtrationTensorEntry s I E j r' i' ω' ↔
      r = r' ∧ i = i' ∧ ω = ω' :=
    fun _ _ _ => ⟨filtration_tensor_entry_injective, by simp_all⟩
  simp [encodedInput, key, ite_and]

theorem exists_input_of_encoded_entry_ne_zero {z : BreakpointCoordinate E → FiltrationTensorLabel ρ κ I j} (h : encodedInput s I E j z ≠ 0) :
    ∃ r i ω, z = filtrationTensorEntry s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ω, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, i, ω, by_contra fun hz => h (if_neg hz), fun e => h (by simp_all)⟩

def signedRelRank (r : ρ) (i : κ) : BreakpointCoordinate E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

def indicatorTensor (s : FiltrationMatrixInput BinaryIndex ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → BalancedWindowWord I j)
    (v : BreakpointCoordinate E) (k : Fin n) : FiltrationTensorLabel ρ κ I j :=
  filtrationTensorEntry s I E j (r k) (i k) (ω k) v

/-- The row and column words determine the required grade counts and select only nonzero matrix entries. -/
structure IsSupportedMatrixWord (s : FiltrationMatrixInput BinaryIndex ρ κ) (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) :
    Prop where
  type : ∀ v, comparisonMap (fun a => a) (fun k => signedRelRank (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

section
variable {r : Fin n → ρ} {i : Fin n → κ}

theorem filtration_word_label_counts (ω : Fin n → BalancedWindowWord I j) (v : BreakpointCoordinate E) :
    comparisonMap (fun a => a.1) (indicatorTensor s E r i ω v) = comparisonMap (fun a => a) fun k => signedRelRank (r k) (i k) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem IsSupportedMatrixWord.filtration_layer_apply_eq_prod_entries (h : IsSupportedMatrixWord s τ r i) (ω : Fin n → BalancedWindowWord I j) :
    filtrationTensorLayer s I E j n τ (indicatorTensor s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) :=
  (graded_layer_apply_of_profile_eq _ _ fun v => (filtration_word_label_counts ω v).trans (h.type v)).trans
    (prod_congr rfl fun k _ => encoded_input_apply_tensor_entry _ _ _)


theorem exists_matrix_word_of_layer_entry {z : BreakpointCoordinate E → Fin n → FiltrationTensorLabel ρ κ I j} (h : filtrationTensorLayer s I E j n τ z ≠ 0) :
    ∃ r i ω, IsSupportedMatrixWord s τ r i ∧ z = indicatorTensor s E r i ω := by
  choose r i ω hz statusFlagWeight using fun k =>
    exists_input_of_encoded_entry_ne_zero (prod_ne_zero_iff.1 (tensor_pow_apply_ne_zero_of_layer h) k (mem_univ k))
  obtain rfl : z = indicatorTensor s E r i ω := by grind [indicatorTensor]
  exact ⟨r, i, ω, ⟨fun v => (filtration_word_label_counts ω v).symm.trans (profile_eq_of_graded_layer_ne_zero h v), statusFlagWeight⟩, rfl⟩

theorem exists_supported_word_of_layer_ne_zero (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → BalancedWindowWord I j), IsSupportedMatrixWord s τ r i :=
  (Function.ne_iff.1 h).elim fun _ hz => (exists_matrix_word_of_layer_entry hz).imp fun _ ⟨i, ω, ho, _⟩ => ⟨i, ω, ho⟩

omit [Fintype ρ] [Fintype κ] in
theorem IsSupportedMatrixWord.localFiltrationBoxDefect (h : IsSupportedMatrixWord s τ r i) : comparisonMap (fun a => a) i = sourceColumnCount τ := by
  funext l
  exact (letter_count_eq_of_fiber_iff fun k => Sum.inl_injective.eq_iff.symm).trans (congrFun (h.type (.inl false)) _)

omit [Fintype ρ] [Fintype κ] in
theorem IsSupportedMatrixWord.row (h : IsSupportedMatrixWord s τ r i) : comparisonMap (fun a => a) r = matrixRowSupportCount τ := by
  funext l
  exact (letter_count_eq_of_fiber_iff fun k => Sum.inr_injective.eq_iff.symm).trans (congrFun (h.type (.inl true)) _)
end

/-- This subgroup consists of coordinatewise alphabet permutations preserving every tensor entry. -/
def tensorSymmetrySubgroup {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

/-- This projects a tensor symmetry to its alphabet permutation at one coordinate. -/
def tensorSymmetryAt {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    tensorSymmetrySubgroup T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (tensorSymmetrySubgroup T).subtype

theorem graded_layer_eq_of_slot_symmetry {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    selectedGradedLayers c T n τ (fun v k => e k v (z v (σ k))) = selectedGradedLayers c T n τ z := by
  have hn (v) : comparisonMap (c v) (fun k => e k v (z v (σ k))) = comparisonMap (c v) (z v) :=
    funext fun _ => (letter_count_eq_of_fiber_iff fun k => by rw [hc]).trans (card_equiv σ (by simp))
  by_cases h : ∀ v, comparisonMap (c v) (z v) = τ v
  · rw [graded_layer_apply_of_profile_eq c T fun v => (hn v).trans (h v), graded_layer_apply_of_profile_eq c T h, approx_tensor_pow, approx_tensor_pow]
    simp [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [graded_layer_apply_of_profile_ne c T h, graded_layer_apply_of_profile_ne c T fun h' => h fun v => (hn v).symm.trans (h' v)]


/-- This permutes the word slots of a tensor label while preserving its row or column tag. -/
def permuteWordLabel (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (FiltrationTensorLabel ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

theorem perm_tensor_label_apply_entry (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : BalancedWindowWord I j)
    (v : BreakpointCoordinate E) :
    permuteWordLabel g (filtrationTensorEntry s I E j r i ω v) = filtrationTensorEntry s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem encoded_input_perm_word_label (g : Equiv.Perm (Fin (2 ^ j))) (z : BreakpointCoordinate E → FiltrationTensorLabel ρ κ I j) :
    encodedInput s I E j (fun v => permuteWordLabel g (z v)) = encodedInput s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := BalancedWindowWord I j) g)]
  classical
  simp [funext_iff, MulAction.toPerm_apply, ← perm_tensor_label_apply_entry]


private theorem endpoint_word_eq {A : Type} {f : A → κ ⊕ ρ} (hf : Function.Injective f)
    {a a' : Fin n → A} {ω ω' : Fin n → BalancedWindowWord I j}
    (h : (fun k => (f (a k), (ω k).indexedStep ⊥)) = fun k => (f (a' k), (ω' k).indexedStep ⊥)) :
    a = a' ∧ ω = ω' :=
  ⟨funext fun k => hf (congrArg Prod.fst (congrFun h k)),
    funext fun k => BalancedWindowWord.indexed_step_bot_injective (congrArg Prod.snd (congrFun h k))⟩

theorem scale_parameter_pos (j : ℕ) : 0 < windowLogWidth j := by simp [windowLogWidth]

theorem breakpoint_positions_eq_chain_positions (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    breakpointPositions E j L = tensorChainPositions (fun e : E => e * windowLogWidth j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

/-- A nonzero filtration tensor layer from monotone partitions satisfies the equivariant tensor chain conditions. -/
theorem filtration_layer_is_tensor_chain (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (hNormNonzeroOrSign : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    IsEquivariantTensorChain (filtrationTensorLayer s I E j n τ) (fun e : E => e * windowLogWidth j) (M * windowLogWidth j)
      (tensorSymmetrySubgroup (filtrationTensorLayer s I E j n τ)) (tensorSymmetryAt _) := by
  have hw := (scale_parameter_pos j).le
  refine ⟨h, mul_nonneg hNormNonzeroOrSign hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, ?_⟩
  on_goal 3 => intro b
  all_goals
    intro x x' hx hx'
    obtain ⟨r, i, ω, ho, rfl⟩ := exists_matrix_word_of_layer_entry hx
    obtain ⟨r', i', ω', ho', rfl⟩ := exists_matrix_word_of_layer_entry hx'
  · intro he e
    obtain ⟨rfl, rfl⟩ := endpoint_word_eq Sum.inl_injective he
    rfl
  · intro e e' hee he
    funext k
    have h1 := congrFun he k
    simp [indicatorTensor, filtrationTensorEntry, Prod.mk.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, BalancedWindowWord.indexed_step_eq_of_partition_le (hmono _ (le_of_mul_le_mul_right hee (scale_parameter_pos j))) hl⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_of_same_letter_counts ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
    choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
    refine ⟨⟨fun _ => (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => permuteWordLabel (g k)), 
      graded_layer_eq_of_slot_symmetry σ (fun k _ => permuteWordLabel (g k)) (fun k => encoded_input_perm_word_label (g k)) fun _ _ _ => rfl⟩,
      funext fun k => ?_⟩
    have e := hσ k
    show permuteWordLabel (g k) (filtrationTensorEntry s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
    rw [perm_tensor_label_apply_entry, hg k]
    cases b <;> simp only [signedRelRank, indicatorTensor, filtrationTensorEntry, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]
section projectiveFiberConstruction
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}


theorem log_support_le_of_label_cover (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ exp c) :
    logCoordinateSupport T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  grind

end projectiveFiberConstruction


theorem card_word_type_eq_exp (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = exp (n * log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem nonempty_indices_of_layer_ne_zero (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (BalancedWindowWord I j) :=
  let ⟨r, i, ω, _⟩ := exists_supported_word_of_layer_ne_zero h; ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem layer_source_log_support_le (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl false) ≤ n * filteredLattice I j + n * log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := nonempty_indices_of_layer_ne_zero hn h
  refine log_support_le_of_label_cover h (univ : Finset ((Fin n → BalancedWindowWord I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).indexedStep ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := exists_matrix_word_of_layer_entry hx
    aesop
  · rw [filteredLattice, card_univ, Fintype.card_prod, Nat.cast_mul, card_word_type_eq_exp, card_word_type_eq_exp,
      Real.exp_add]

private theorem layer_target_support_le_row_cover (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, comparisonMap (fun a => a) r = matrixRowSupportCount τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ exp c) :
    logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl true) ≤ n * filteredLattice I j + c := by
  obtain ⟨-, -, hω⟩ := nonempty_indices_of_layer_ne_zero hn h
  refine log_support_le_of_label_cover h ((univ : Finset (Fin n → BalancedWindowWord I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).indexedStep ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := exists_matrix_word_of_layer_entry hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_word_type_eq_exp, Real.exp_add]
    bound

/-- The target log support of the layer is bounded by the word log count plus the entropy of its row counts. -/
theorem layer_target_log_support_le_entropy (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl true) ≤
      n * filteredLattice I j + n * ∑ r, Real.negMulLog (matrixRowSupportCount τ r / n) := by
  obtain ⟨r, _, -, hr⟩ := exists_supported_word_of_layer_ne_zero h
  have hs : ∑ b, matrixRowSupportCount τ b = n := by rw [← hr.row]
                                                     exact sum_letter_counts_eq_length r
  refine layer_target_support_le_row_cover hn h {u | comparisonMap (fun a => a) u = matrixRowSupportCount τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩) ?_
  simpa [weightedConditionalLogCount, hs, hn.ne'] using sum_weight_le_exp_conditional_log (fun (_ : Unit) (_ : ρ) => (1 : ℝ)) hn (fun _ => ())
    (fun _ b => matrixRowSupportCount τ b) {u | comparisonMap (fun a => a) u = matrixRowSupportCount τ}
    (fun i hi => by ext ⟨⟩ b
                    rw [← congrFun (mem_filter.1 hi).2 b]
                    simpa using sum_joint_count_over_rows (fun _ => ()) i b)
    fun _ _ _ => one_pos

theorem layer_target_log_support_le (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl true) ≤ n * filteredLattice I j + n * log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := nonempty_indices_of_layer_ne_zero hn h
  exact layer_target_support_le_row_cover hn h univ (fun r _ => mem_univ r) (card_word_type_eq_exp ρ n).le

theorem word_log_count_le_layer_target_support (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    n * filteredLattice I j ≤ logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := exists_supported_word_of_layer_ne_zero h
  rw [logCoordinateSupport, filter_congr_decidable]
  refine Eq.trans_le ?_ (log_nat_cast_mono (card_le_card_of_injOn (s := univ)
    (fun ω => indicatorTensor s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, (hr.filtration_layer_apply_eq_prod_entries ω).trans_ne
      (prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (hr.ne k)), rfl⟩))
    fun ω _ ω' _ e => (endpoint_word_eq Sum.inr_injective e).2))
  aesop

/-- The breakpoint support is bounded by the column log count term plus the column-weighted partition word log counts. -/
theorem layer_breakpoint_log_support_le (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) (e : E) :
    logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inr e) ≤
      n * log (Fintype.card κ) + ∑ c, sourceColumnCount τ c * partitionWordLogCount (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := nonempty_indices_of_layer_ne_zero hn h
  simp [mul_comm (sourceColumnCount τ _ : ℝ)]
  refine log_support_le_of_label_cover h (({i | comparisonMap (fun a => a) i = sourceColumnCount τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (BalancedWindowWord.indexedStep (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := exists_matrix_word_of_layer_entry hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.localFiltrationBoxDefect⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (exp (∑ c, partitionWordLogCount (s.x c e) I j * sourceColumnCount τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← sum_labels_eq_weighted_count,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (card_word_type_eq_exp κ n).le) (Real.exp_pos _).le

theorem scale_parameter_sq (j : ℕ) : windowLogWidth j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem window_log_width_sq_le_two (j : ℕ) : windowLogWidth j ^ 2 ≤ 2 :=
  (scale_parameter_sq j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))


theorem word_log_count_mul_width_sq_le (I : Finset BinaryIndex) (j : ℕ) :
    filteredLattice I j * windowLogWidth j ^ 2 ≤ 2 * log (Fintype.card (WindowConfiguration I)) := by
  have := log_nat_cast_mono (Fintype.card_le_of_injective
    (Subtype.val : BalancedWindowWord I j → Fin (2 ^ j) → WindowConfiguration I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [scale_parameter_sq, mul_div_left_comm, filteredLattice]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)
section
open MeasureTheory

theorem partition_word_log_count_antitone {Y Y' : ConstraintTerm BinaryIndex} (h : Y ≤ Y') : partitionWordLogCount Y' I j ≤ partitionWordLogCount Y I j := by
  have hf : (BalancedWindowWord.indexedStep Y' : BalancedWindowWord I j → IsFrameOrthogonal I j).FactorsThrough (BalancedWindowWord.indexedStep Y) :=
    fun _ _ => BalancedWindowWord.indexed_step_eq_of_partition_le h
  refine log_nat_cast_mono (card_le_card_of_surjOn (Function.extend (BalancedWindowWord.indexedStep Y) (BalancedWindowWord.indexedStep Y') id) fun _ hb => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_partition_word_log_count {x : IndexedPartitionFiltration BinaryIndex} (hx : x.IsSupportedFiltration I) (j : ℕ) :
    IntegrableOn (fun t => partitionWordLogCount (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => partitionWordLogCount (x t) I j := fun _ _ h => partition_word_log_count_antitone (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    partition_word_log_count_top]


/-- The layer's integrated support is bounded by the sum of column-weighted filtration entropies plus a uniform column term. -/
theorem layer_chain_support_integral_le (hx : ∀ c, (s.x c).IsSupportedFiltration I) {M : ℝ} (hNormNonzeroOrSign : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    integratedChainSupport (filtrationTensorLayer s I E j n τ) (fun e : E => e * windowLogWidth j) ≤
      ∑ c, sourceColumnCount τ c * integratedWordEntropy (s.x c) I j + M * log (Fintype.card κ) * n := by
  have hw := scale_parameter_pos j
  have hL : 0 ≤ (n : ℝ) * log (Fintype.card κ) := by positivity
  generalize hA : (Set.Ioc 0 (M * windowLogWidth j)).indicator (fun _ => n * log (Fintype.card κ)) = A
  generalize hB : (fun c t => sourceColumnCount τ c * partitionWordLogCount (s.x c (t * (windowLogWidth j)⁻¹)) I j) = B
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => partitionWordLogCount (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using integrable_partition_word_log_count (hx c) j)).const_mul _
  have hEventualTailBound : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * windowLogWidth j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : integratedChainSupport (filtrationTensorLayer s I E j n τ) (fun e : E => e * windowLogWidth j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [integratedChainSupport, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ite_nonneg (Real.log_natCast_nonneg _) le_rfl) (hEventualTailBound.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    split_ifs with hte
    · subst hA hB
      dsimp only
      rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * windowLogWidth j) from ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
      exact (layer_breakpoint_log_support_le hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (partition_word_log_count_antitone ((hx c).mono (by simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)))) (Nat.cast_nonneg _)))
    simp_all
  have hAint : ∫ t in Set.Ioi 0, A t = M * windowLogWidth j * (n * log (Fintype.card κ)) := by
    aesop
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (sourceColumnCount τ c * integratedWordEntropy (s.x c) I j) := by
    subst hB
    have h := integral_comp_mul_right_Ioi (fun t => partitionWordLogCount (s.x c t) I j) 0 (inv_pos.2 hw)
    simp at h
    rw [integral_const_mul, h, integratedWordEntropy]
    ring
  rw [integral_add hEventualTailBound hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp [hBint, ← mul_sum] at key
  nlinarith [show windowLogWidth j ≤ 2 by nlinarith [window_log_width_sq_le_two j], mul_nonneg hNormNonzeroOrSign hL]
end


/-- Some supported row and column word gives a common exponential bound on the absolute mass of all target fibers. -/
theorem exists_row_fiber_mass_bound (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), IsSupportedMatrixWord s τ r₀ i₀ ∧ ∀ (a : Fin n → FiltrationTensorLabel ρ κ I j)
      (W : Finset (BreakpointCoordinate E → Fin n → FiltrationTensorLabel ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(filtrationTensorLayer s I E j n τ x : ℝ)| ≤
        exp (weightedConditionalLogCount (fun r i => |(s.v r i : ℝ)|) n (indexedPairingMatrix r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * log (n + 1)) := by
  let w (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|
  classical
  obtain ⟨r, i, -, ho⟩ := exists_supported_word_of_layer_ne_zero h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p => IsSupportedMatrixWord s τ p.1 p.2).exists_max_image
      (fun p => weightedConditionalLogCount w n (indexedPairingMatrix p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW => ?_⟩
  by_cases h0 : ∃ x ∈ W, filtrationTensorLayer s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, _, ω, -, rfl⟩ := exists_matrix_word_of_layer_entry h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (IsSupportedMatrixWord s τ r)).image (indicatorTensor s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, hSideCondition⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := exists_matrix_word_of_layer_entry (Rat.cast_ne_zero.1 (abs_ne_zero.1 hSideCondition))
      obtain ⟨rfl, rfl⟩ := endpoint_word_eq Sum.inr_injective ((hW _ hxW).trans (hW _ hx₀).symm)
      grind
    rw [sum_image fun i _ i' _ h => (endpoint_word_eq Sum.inl_injective (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le ((sum_le_joint_class_count_mul r _ (fun i => ∏ k, w (r k) (i k))
      (Real.exp_nonneg (weightedConditionalLogCount w n (indexedPairingMatrix r₀ i₀))) fun i hi => ?_).trans_eq ?_)
    · rw [(mem_filter.1 hi).2.filtration_layer_apply_eq_prod_entries]
      push_cast
      exact abs_prod _ _
    · refine (sum_weight_le_exp_conditional_log w hn r (indexedPairingMatrix r i) _ (fun i' hi' => (mem_filter.1 hi').2)
        fun i' hi' k => ?_).trans
        (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩)))
      exact abs_pos.2 (mod_cast (mem_filter.1 (mem_filter.1 hi').1).2.ne k)
    · rw [Real.exp_add, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
      ring
  · push_neg at h0
    exact (sum_eq_zero fun x hx => by simp [h0 x hx]).trans_le (by positivity)
end FiltrationTensorCounts
end Shukta.TensorValuations

-- @@R3
namespace Shukta.TensorValuations
open Real (log exp)
open Finset Filter Topology
open FiltrationTensorCounts
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset BinaryIndex} {E : Finset ℝ}


omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem filtration_weights_eq_label_weights (s : FiltrationMatrixInput BinaryIndex ρ κ) (j : ℕ) : filtrationTensorWeights s I E j = fun v a => filtrationLabelWeights s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem encoded_input_ne_zero_of_admissible [Nonempty ρ] {s : FiltrationMatrixInput BinaryIndex ρ κ} {Q : IndexedPartitionFiltration BinaryIndex → Prop} (hs : s.IsAdmissibleInput Q) {j : ℕ}
    (hj : #I ≤ j) :
    encodedInput s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := BalancedWindowWord.nonempty_of_construction hj
  exact fun h0 => by simpa [encoded_input_apply_tensor_entry, hi r] using congrFun h0 (filtrationTensorEntry s I E j r i ω)

theorem integral_filtration_encoded_input (s : FiltrationMatrixInput BinaryIndex ρ κ) (j : ℕ) : Integral (encodedInput s I E j) := by
  intro z
  by_cases h : encodedInput s I E j z = 0
  · aesop
  obtain ⟨r, i, ω, rfl, -⟩ := exists_input_of_encoded_entry_ne_zero h
  exact ⟨_, encoded_input_apply_tensor_entry r i ω⟩

theorem layer_endpoint_counts_sum_eq {s : FiltrationMatrixInput BinaryIndex ρ κ} {j n : ℕ} {τ} (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    ∑ i, sourceColumnCount τ i = n ∧ ∑ r, matrixRowSupportCount τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exists_supported_word_of_layer_ne_zero h
  exact ⟨by rw [← ho.localFiltrationBoxDefect, sum_letter_counts_eq_length], by rw [← ho.row, sum_letter_counts_eq_length]⟩

/-- This measures total size using the sum of absolute values of the relevant data. -/
private def totalAbsSize (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem total_abs_size_nonneg (E : Finset ℝ) : 0 ≤ totalAbsSize E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem breakpoint_le_total_abs_size {e : ℝ} (he : e ∈ E) : e ≤ totalAbsSize E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

private theorem breakpoint_height_le_spread (E : Finset ℝ) (j : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    L ≤ Flat.halfSupportIntegral (breakpointPositions E j L) := by
  rw [family_perimeter_eq_semiperimeter]
  simpa [breakpointPositions, EuclideanSpace.dist_eq, Real.sqrt_sq hL] using
    dist_le_semiperimeter_of_mem (Set.finite_range (breakpointPositions E j L)).isBounded
      ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩

section profile_rounding_bounds
variable {s : FiltrationMatrixInput BinaryIndex ρ κ} {j n : ℕ} {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ}

private theorem admissible_layer_is_tensor_chain (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    IsEquivariantTensorChain (filtrationTensorLayer s I E j n τ) (fun e : E => e * windowLogWidth j) (totalAbsSize E * windowLogWidth j)
      (tensorSymmetrySubgroup (filtrationTensorLayer s I E j n τ)) (tensorSymmetryAt _) := by
  obtain ⟨-, i, -, -⟩ := exists_supported_word_of_layer_ne_zero h
  exact filtration_layer_is_tensor_chain (fun c => (hs.1 c).2.1.mono) (total_abs_size_nonneg E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, breakpoint_le_total_abs_size he⟩) h

/-- This combines the squared breakpoint size with logarithmic alphabet and matrix sizes to bound the scaled layer support. -/
private def layerSupportWidthBound (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset BinaryIndex) (E : Finset ℝ) : ℝ :=
  totalAbsSize E ^ 2 * (2 * (log (Fintype.card (WindowConfiguration I)) + log (Fintype.card ρ) +
    log (Fintype.card κ)))

private theorem layer_support_mul_width_sq_le (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) (b : Bool) :
    logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl b) * (totalAbsSize E * windowLogWidth j) ^ 2 ≤ layerSupportWidthBound ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hL : logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl b) ≤
      n * (filteredLattice I j + (log (Fintype.card ρ) + log (Fintype.card κ))) := by
    cases b
    · linarith [layer_source_log_support_le hn h, mul_nonneg n.cast_nonneg h1]
    · linarith [layer_target_log_support_le hn h, mul_nonneg n.cast_nonneg h2]
  have hc : 0 ≤ (n : ℝ) * totalAbsSize E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (word_log_count_mul_width_sq_le I j) hc
  have h4 := mul_le_mul_of_nonneg_left (window_log_width_sq_le_two j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (totalAbsSize E * windowLogWidth j))
  unfold layerSupportWidthBound
  linarith

/-- An admissible layer with a sufficiently large value has a uniform replication slope near its target support. -/
private theorem exists_layer_replication_slope (hs : s.IsAdmissibleInput (PrimeLocalData I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → filtrationTensorLayer s I E j n τ ≠ 0 →
    n * L * (filteredLattice I j + log (Fintype.card ρ)) + ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j - D ≤ f →
    ReductionLiftData (filtrationTensorLayer s I E j n τ) (breakpointPositions E j L) (f - 1)
      (logCoordinateSupport (filtrationTensorLayer s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := total_abs_size_nonneg E
  have hQ : 0 ≤ layerSupportWidthBound ρ κ I E := by unfold layerSupportWidthBound
                                                     positivity
  have hMatrixOrScalarRelation := mul_nonneg hM hc
  refine ⟨4 * (1 + totalAbsSize E * log (Fintype.card κ) + log (Fintype.card κ) +
    layerSupportWidthBound ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by simpa
  have hReplicationSlope := (admissible_layer_is_tensor_chain hs hn h).primeReductionLift (D := D + totalAbsSize E * log (Fintype.card κ) * n + 1)
    (δ := n * log (Fintype.card κ)) (Q := layerSupportWidthBound ρ κ I E * n) hL
    (by positivity) (by positivity) (by linarith [layer_source_log_support_le hn h, word_log_count_le_layer_target_support h])
    (layer_support_mul_width_sq_le hn h)
  rw [← breakpoint_positions_eq_chain_positions E j L] at hReplicationSlope
  have h2 := mul_le_mul_of_nonneg_left (layer_target_log_support_le hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := layer_chain_support_integral_le (fun c => (hs.1 c).2.1) hM (fun _ he => breakpoint_le_total_abs_size he) hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (hReplicationSlope G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [family_perimeter_nonneg k, mul_nonneg hMatrixOrScalarRelation hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end profile_rounding_bounds

/-- The flat value of each nonzero layer has a uniform upper bound in terms of row entropy and column filtration integrals. -/
theorem filtration_layer_val_le_entropy {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → filtrationTensorLayer s I E j n τ ≠ 0 →
    G.val (placeTensor (filtrationTensorLayer s I E j n τ) (breakpointPositions E j L)) ≤
      n * L * (filteredLattice I j + ∑ r, Real.negMulLog (matrixRowSupportCount τ r / n)) +
        ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j + K * n := by
  refine ⟨log (Fintype.card κ) + totalAbsSize E * log (Fintype.card κ) +
    layerSupportWidthBound ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (admissible_layer_is_tensor_chain hs hn h).inf_le_convolution_of_add_eq G hL
  rw [← breakpoint_positions_eq_chain_positions E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (layer_target_log_support_le_entropy hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [layer_source_log_support_le hn h, word_log_count_le_layer_target_support h, layer_chain_support_integral_le (fun c => (hs.1 c).2.1) (total_abs_size_nonneg E) (fun _ he => breakpoint_le_total_abs_size he) hn h, layer_support_mul_width_sq_le hn h false]

open Classical in
/-- A replication slope and a target fiber mass bound give an adelic bound for an arbitrary finite set of primes. -/
private theorem sum_prime_gap_le_of_target_fiber_mass (C : MinimalFlatValuationData) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → EuclideanPlane} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.halfSupportIntegral y)
    (hReplicationSlope : ReductionLiftData T y (C.F.val (placeTensor T y) - 1) (logCoordinateSupport T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (placeTensor T y) - stabilizedPadicTensorValue C.F.toTensorValuation ℓ (Flat.halfSupportIntegral y) T y) ≤ h + j :=
  sum_log_prime_mul_inf_gap_le C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy hReplicationSlope
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

/-- A large flat layer value yields a coupling of its row and column counts that bounds the sum of prime-weighted defects. -/
theorem exists_layer_prime_defect_bound (C : MinimalFlatValuationData) {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → filtrationTensorLayer s I E j n τ ≠ 0 →
      n * L * (filteredLattice I j + Real.log (Fintype.card ρ)) + ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j - D ≤
        C.F.val (placeTensor (filtrationTensorLayer s I E j n τ) (breakpointPositions E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = matrixRowSupportCount τ r) ∧
        (∀ i, ∑ r, π r i = sourceColumnCount τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (placeTensor (filtrationTensorLayer s I E j n τ) (breakpointPositions E j L)) -
          stabilizedPadicTensorValue C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (breakpointPositions E j L)) (filtrationTensorLayer s I E j n τ) (breakpointPositions E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (matrixRowSupportCount τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK0, hK⟩ := exists_layer_replication_slope hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := exists_row_fiber_mass_bound hn h
  have hCoordinateFormula (r : ρ) :=
    (sum_joint_count_over_columns r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨indexedPairingMatrix r₀ i₀, fun r i statusFlagWeight => joint_count_eq_zero_iff.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ statusFlagWeight),
    hCoordinateFormula, fun i => (sum_joint_count_over_rows r₀ i₀ i).trans (congrFun ho.localFiltrationBoxDefect i), fun S hS => ?_⟩
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hCombinedSizeCondition := add_nonneg hD n.cast_nonneg
  have hIntegral : Integral (filtrationTensorLayer s I E j n τ) := fun z => by
    unfold filtrationTensorLayer selectedGradedLayers
    split
    · exact ((integral_filtration_encoded_input s j).approx_tensor_pow n) z
    · exact ⟨0, by simp⟩
  have h1 := sum_prime_gap_le_of_target_fiber_mass C hIntegral h (div_nonneg (mul_nonneg hK0 hCombinedSizeCondition) hL0)
    ((by linarith : 0 < L).trans_le (breakpoint_height_le_spread E j hL0))
    (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [weightedConditionalLogCount, hCoordinateFormula] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) hCombinedSizeCondition) hL0]


instance instNeBotProdNatFiltrationLimitFilter : filtrationLimitFilter.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in filtrationLimitFilter, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

/-- This is an ultrafilter extending the filter used to take the filtration limits. -/
def filtrationLimitUltrafilter : Ultrafilter (ℕ × ℕ) := Ultrafilter.of filtrationLimitFilter

/-- A family of tensor functionals has the specified geometric scales, a flat upper bound, and bounded normalized values on admissible inputs. -/
structure FiltrationLimitFamily (F : Flat) (I : Finset BinaryIndex) (E : Finset ℝ) where
  Φ : ℕ × ℕ → FixedIndexTensorValuation (BreakpointCoordinate E)
  scale_eq_breakpoint_spread : ∀ p, 0 < p.1 → (Φ p).G = Flat.halfSupportIntegral (breakpointPositions E p.2 p.1)
  local_size_eq : ∀ p S, (Φ p).g S = F.g fun v : S => breakpointPositions E p.2 p.1 v
  le : ∀ p {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
    T ≠ 0 → (Φ p).val T ≤ F.val (placeTensor T (breakpointPositions E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ),
    s.IsAdmissibleInput (PrimeLocalData I E) → ∃ K : ℝ, ∀ᶠ p in filtrationLimitFilter, |normalizedFiltrationVal (Φ p) s I p.2 p.1| ≤ K

open Classical in
def FiltrationLimitFamily.q {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ} (Φ : FiltrationLimitFamily F I E) : FiltrationFunctional BinaryIndex :=
  fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (filtrationLimitUltrafilter : Filter (ℕ × ℕ)) fun p => normalizedFiltrationVal (Φ.Φ p) s I p.2 p.1
  else 0

/-- The normalized values of admissible inputs converge along the ultrafilter to the limit functional. -/
theorem FiltrationLimitFamily.tendsto_normalized_val_to_limit {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ} (Φ : FiltrationLimitFamily F I E)
    {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    Tendsto (fun p => normalizedFiltrationVal (Φ.Φ p) s I p.2 p.1) filtrationLimitUltrafilter (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    (filtrationLimitUltrafilter.map fun p => normalizedFiltrationVal (Φ.Φ p) s I p.2 p.1)
    (le_principal_iff.2 (Ultrafilter.of_le filtrationLimitFilter (hK.mono fun _ hp => abs_le.1 hp)))
  rw [FiltrationLimitFamily.q, dite_eq_left ⟨inferInstance, inferInstance⟩]
  convert tendsto_nhds_limUnder ⟨x, hx⟩

section degree_bounds_at_two_thousand
variable (I : Finset BinaryIndex) (E : Finset ℝ) (f : FiltrationFunctional BinaryIndex)

/-- The degree is monotone under invertible row changes and column operations compatible with the filtrations and shifts. -/
def IsDegreeMonotoneUnderMatrixChange : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (p : Matrix ρ' ρ ℤ)
  (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ), s.IsAdmissibleInput (PrimeLocalData I E) → s'.IsAdmissibleInput (PrimeLocalData I E) →
  p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

/-- The degree of the block diagonal join is bounded by that of the corresponding block upper triangular input. -/
def HasTriangularDegreeBound : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput BinaryIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ'),
  s.IsAdmissibleInput (PrimeLocalData I E) → s'.IsAdmissibleInput (PrimeLocalData I E) → (s.initialIndicatorProfile u s').IsAdmissibleInput (PrimeLocalData I E) →
  f (s.joinVal s') ≤ f (s.initialIndicatorProfile u s')

/-- Scaling a column by the designated prime and increasing its shift by one preserves the degree. -/
def IsPrimeScaleShiftInvariant (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  [DecidableEq κ] (s : FiltrationMatrixInput BinaryIndex ρ κ) (i : κ), s.IsAdmissibleInput (PrimeLocalData I E) →
  (s.scaleColAndShift i ℓ 1).IsAdmissibleInput (PrimeLocalData I E) → f (s.scaleColAndShift i ℓ 1) = f s

/-- Renaming the filtration coordinates in one admissible block preserves the degree of the join. -/
def IsBlockRenamingInvariant : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (g : Equiv.Perm (ConfigSpace BinaryIndex)),
  s.IsAdmissibleInput (PrimeLocalData I E) → s'.IsAdmissibleInput (PrimeLocalData I E) → Renaming g I →
  f ((s.mapFiltrations (IndexedPartitionFiltration.move g)).joinVal s') = f (s.joinVal s')

/-- Adding a filtration on disjoint coordinates to one block preserves its joined degree. -/
def IsDisjointContextInvariant : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (I₁ I₂ : Finset BinaryIndex)
  (x' : IndexedPartitionFiltration BinaryIndex), s.IsAdmissibleInput (PrimeLocalData I E) → s'.IsAdmissibleInput (PrimeLocalData I E) → s.IsFinitelySupportedSubspace I₁ → PrimeLocalData I E x' →
  x'.IsSupportedFiltration I₂ → Disjoint I₁ I₂ → I₁ ⊆ I → I₂ ⊆ I →
  f ((s.mapFiltrations fun x => x.add x').joinVal s') = f (s.joinVal s')

/-- Uniformly shifting the columns of one joined input raises the degree by the shift times its number of rows. -/
def HasBlockShiftDegreeLaw : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (c : ℝ),
  s.IsAdmissibleInput (PrimeLocalData I E) → s'.IsAdmissibleInput (PrimeLocalData I E) →
  f ((s.withShifts fun i => s.β i + c).joinVal s') = f (s.joinVal s') + Fintype.card ρ * c

/-- The degree of the join of two admissible inputs is bounded by the sum of their degrees. -/
def IsDegreeJoinSubadditive : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ'), s.IsAdmissibleInput (PrimeLocalData I E) →
  s'.IsAdmissibleInput (PrimeLocalData I E) → f (s.joinVal s') ≤ f s + f s'

/-- Joining any admissible input with itself doubles its degree. -/
def IsDegreeSelfJoinHomogeneous : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ),
  s.IsAdmissibleInput (PrimeLocalData I E) → f (s.joinVal s) = 2 * f s

/-- The degree of the join of two admissible inputs equals the sum of their degrees. -/
def IsDegreeJoinAdditive : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ'), s.IsAdmissibleInput (PrimeLocalData I E) →
  s'.IsAdmissibleInput (PrimeLocalData I E) → f (s.joinVal s') = f s + f s'

/-- The degree of an admissible diagonal input is the sum of its shifts. -/
def HasDiagonalDegreeLaw : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → IndexedPartitionFiltration BinaryIndex) (β : ρ → ℝ),
  (∀ j, PrimeLocalData I E (x j)) → f (FiltrationMatrixInput.diagonalEmbedding x β) = ∑ j, β j

/-- The functional is at most the reference degree on all admissible inputs. -/
def IsDegreeBoundedBy (J : FiltrationFunctional BinaryIndex) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  (s : FiltrationMatrixInput BinaryIndex ρ κ), s.IsAdmissibleInput (PrimeLocalData I E) → f s ≤ J s

/-- The finite prime-weighted degree gaps are bounded by the entropy of a transport weight realizing a subgradient, up to arbitrary error. -/
def HasPrimeGapEntropyBound (J : FiltrationFunctional BinaryIndex) (P : Finset ℕ) (Δ : ℕ → FiltrationFunctional BinaryIndex) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ), s.IsAdmissibleInput (PrimeLocalData I E) →
    ∀ ε > 0, ∃ sh w, IsSubgradientAt J s sh ∧ IsTransportWeight s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ weightedLogEntropy s.v w + ε

/-- The functional satisfies comparison, prime shift, renaming, disjoint context, translation, and reference degree bounds. -/
structure HasPrimeDegreeLaws (J : FiltrationFunctional BinaryIndex) (ℓ : ℕ) : Prop where
  mono : IsDegreeMonotoneUnderMatrixChange I E f
  upperTriangularBound : HasTriangularDegreeBound I E f
  prime : IsPrimeScaleShiftInvariant I E f ℓ
  move : IsBlockRenamingInvariant I E f
  context : IsDisjointContextInvariant I E f
  raise : HasBlockShiftDegreeLaw I E f
  le : IsDegreeBoundedBy I E f J
end degree_bounds_at_two_thousand

end Shukta.TensorValuations

namespace Shukta.TensorValuations.FiltrationTensorPresentations
open Finset
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]


theorem ite_eq_of_prop_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  by simp_all

def taggedTensor (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then equalityTensor S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def profileCount {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem exists_code_for_restricted_coords (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp_all⟩, fun ν i hi => by simp_all⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem conditional_tensor_pow_apply z :
    approx_tensor_pow n (taggedTensor b o S m₀ T) z = approx_tensor_pow n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ profileCount (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ profileCount (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [approx_tensor_pow, taggedTensor, equalityTensor, prod_mul_distrib, profileCount, mem_filter, mem_univ]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    aesop
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    grind

private theorem selected_slots_eq_of_nonzero_pow (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : approx_tensor_pow n T x ≠ 0) (v : V) : profileCount (b v) (x v) = profileCount (b o) (x o) := filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem weighted_count_add_conditional_bonus (φ : FixedIndexTensorValuation V) wt {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, comparisonMap (fun a => a) (x v) = τ v) :
    profileWeight (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      profileWeight wt τ + #(profileCount (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [profile_weight_eq_sum_coord_weights _ h, profile_weight_eq_sum_coord_weights _ h]
  simp [sum_add_distrib]
  rw [sum_eq_single o (fun v _ statusFlagWeight => by simp_all) (by simp)]
  simp [profileCount, ← sum_filter]

private theorem val_mul_equality_power [Nonempty M] (φ : FixedIndexTensorValuation V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (tensorProductLocalFactorization R (equalityTensor (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  ring

private theorem card_selected_slots_eq_of_counts {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : comparisonMap (fun x => x) a = comparisonMap (fun x => x) a') :
    #(profileCount c fun i => f (a i)) = #(profileCount c fun i => f (a' i)) := by
  have := congrFun (label_counts_eq_of_symbol_counts_eq (fun x => c (f x)) h) true
  unfold comparisonMap at this
  simpa

theorem conditional_tensor_ne_zero (h0 : T ≠ 0) : taggedTensor b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [taggedTensor, equalityTensor] using hx⟩

/-- An auxiliary equality factor controlled by a synchronized predicate contributes a logarithmic bonus to the weights on selected letters. -/
theorem conditional_tensor_weighted_val (φ : FixedIndexTensorValuation V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.weightedTensorValue (taggedTensor b o S m₀ T) (fun v a => wt v a.1) =
      φ.weightedTensorValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.weighted_tensor_value_le (conditional_tensor_ne_zero h0) fun n σ hσ => ?_)
    (φ.weighted_tensor_value_le h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := profile_eq_of_graded_layer_ne_zero hz
    have hx : ∀ v, comparisonMap (fun a => a) (fun i => (z v i).1) = comparisonMap Prod.fst (z v) := by aesop
    rw [graded_layer_apply_of_profile_eq _ _ hzt, conditional_tensor_pow_apply] at hz
    have hK : selectedGradedLayers (fun _ a => a) T n (fun v => comparisonMap Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [graded_layer_apply_of_profile_eq _ _ hx]
                               exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, hMaskCodecLaws⟩ := exists_code_for_restricted_coords m₀ n #(profileCount (b o) fun i => (z o i).1)
    have := φ.mono (restrict_subst_is_coordinate_reduction (T := tensorProductLocalFactorization (selectedGradedLayers (fun _ a => a) T n fun v => comparisonMap Prod.fst (z v)) (equalityTensor (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (profileCount (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => comparisonMap (fun a => a) a = σ v ∧ ∀ i ∉ profileCount (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?hZeroCondition)) hσ
    case hR =>
      simp only [tensorProductLocalFactorization]
      rw [graded_layer_apply_of_profile_eq _ _ fun v => (hy v).1, conditional_tensor_pow_apply,
        graded_layer_apply_of_profile_eq (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => label_counts_eq_of_symbol_counts_eq Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hBasePowerEntryZero => ?_)
      have hm := selected_slots_eq_of_nonzero_pow hb hBasePowerEntryZero
      have hc := hMaskCodecLaws _ (card_selected_slots_eq_of_counts Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold equalityTensor; beta_reduce
      refine ite_eq_of_prop_iff ⟨fun h u hu v statusFlagWeight => ?_, fun h => ⟨fun u hu v statusFlagWeight => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]
        exact (hc.1 _ _).2 (h.1 u hu v statusFlagWeight)
      · have := h u hu v statusFlagWeight
        rw [hm u, hm v] at this
        exact (hc.1 _ _).1 this
    case hZeroCondition =>
      by_cases ht : ∀ v, comparisonMap (fun a => a) (y v) = σ v
      · rw [graded_layer_apply_of_profile_eq _ _ ht, conditional_tensor_pow_apply]
        by_cases hBasePowerEntryZero : approx_tensor_pow n T (fun v i => (y v i).1) = 0
        · rw [hBasePowerEntryZero, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← selected_slots_eq_of_nonzero_pow hb hBasePowerEntryZero v])
      · exact graded_layer_apply_of_profile_ne _ _ ht
    refine le_trans ?_ (φ.graded_val_add_weight_le_mul_sup (fun _ a => a) _ T n _ hK)
    rw [val_mul_equality_power φ hK] at this
    rw [weighted_count_add_conditional_bonus φ wt hx, profile_weight_eq_sum_coord_weights _ hzt, profile_weight_eq_sum_coord_weights wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := profile_eq_of_graded_layer_ne_zero hz
    obtain ⟨enc, dec, hMaskCodecLaws⟩ := exists_code_for_restricted_coords m₀ n #(profileCount (b o) (z o))
    refine Eq.trans_le ?eq (φ.val_add_weight_le_of_slice_subst
      (R := tensorProductLocalFactorization (selectedGradedLayers (fun _ a => a) T n τ) (equalityTensor (A := Fin #(profileCount (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (profileCount (b v) a.1) a.2 i)) (fun v a => comparisonMap (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?hZeroCondition) (fun x hx => (profile_weight_eq_sum_coord_weights wt hx).le)
      (tensor_mul_ne_zero hτ (equality_tensor_ne_zero S)))
    case eq => rw [weighted_count_add_conditional_bonus φ wt hzt, val_mul_equality_power φ hτ]
               ring
    case hR =>
      simp only [tensorProductLocalFactorization]
      rw [graded_layer_apply_of_profile_eq _ _ hx, conditional_tensor_pow_apply]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := selected_slots_eq_of_nonzero_pow hb h0x
      have hc := hMaskCodecLaws _ (card_selected_slots_eq_of_counts (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold equalityTensor
      simp_all
    case hZeroCondition => simp [tensorProductLocalFactorization, graded_layer_apply_of_profile_ne _ _ hx]


open Finset
variable {V : Type} [Fintype V] [DecidableEq V]


/-- A tensor supported on a coordinatewise pullback has no larger weighted value when the pulled-back weights decrease. -/
theorem weighted_val_le_of_supported_pullback (φ : FixedIndexTensorValuation V) {X : V → Type} [∀ v, Fintype (X v)]
    {S T : (∀ v, X v) → ℚ} (p : ∀ v, X v → Prop) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T x)
    (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0) (w : ∀ v, X v → ℝ) :
    φ.weightedTensorValue S w ≤ φ.weightedTensorValue T w := by
  have h : IsWeightMonotoneReduction S (fun x => ∑ v, w v (x v)) T fun z => ∑ v, w v (z v) :=
    (IsWeightMonotoneReduction.reductionChain_refl _ _).pullbackTensorValuation (fun _ a => a) p h1 h2 fun _ _ => le_rfl
  refine φ.weighted_tensor_value_le h0 fun n τ hp => φ.val_add_weight_le_weighted_pow (IsWeightMonotoneReduction.selectedGradedLayers (fun _ a => a) w ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.approx_tensor_pow n

structure CombinedTransferPresentation (V : Type) : Type 1 where
  U : Type
  X : Type
  [fintypePresentationTerms : Fintype U]
  [fiberFintype : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] CombinedTransferPresentation.fintypePresentationTerms CombinedTransferPresentation.fiberFintype

namespace CombinedTransferPresentation
variable (N : CombinedTransferPresentation V)

def toRationalTensor (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem presentation_tensor_apply_label (u : N.U) : N.toRationalTensor (N.l u) = N.c u := by
  rw [toRationalTensor, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp)]
  simp

variable {N} in
theorem exists_label_of_presentation_ne_zero {z : V → N.X} (h : N.toRationalTensor z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  simp_all

variable {N} in
theorem to_rational_tensor_ne_zero (h : ∃ u, N.c u ≠ 0) : N.toRationalTensor ≠ 0 :=
  h.elim fun u hu h0 => hu ((N.presentation_tensor_apply_label u).symm.trans (congrFun h0 _))

def val (φ : FixedIndexTensorValuation V) (o : V) (w : N.X → ℝ) : ℝ := φ.weightedTensorValue N.toRationalTensor fun v a => if v = o then w a else 0

variable {N} {N' : CombinedTransferPresentation V} (φ : FixedIndexTensorValuation V) (o : V)

theorem presentation_val_le_of_weight_offset (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ}
    (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.weighted_val_le_add_of_weight_bound (to_rational_tensor_ne_zero h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := exists_label_of_presentation_ne_zero hx
  simp_all

private theorem presentation_index_injective_of_fibers {e : N'.U → N.U}
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v) :
    Function.Injective e :=
  fun u u' h => N'.inj (funext fun v => hl u u' v (by simp_all))

theorem val_le_log_card_assignments (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he := presentation_index_injective_of_fibers hl
  have key : ∀ x u, (∀ v, ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v) ↔
      ∃ u', e u' = u ∧ x = N'.l u' := by
    refine fun x u => ⟨fun h => ?_, fun ⟨u', hu, hx⟩ v => ⟨u', by simp_all, by simp_all⟩⟩
    obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h => h.2
    refine ⟨u', rfl, funext fun v => ?_⟩
    obtain ⟨u'', h1, h2⟩ := h v
    grind
  refine φ.weighted_val_le_of_int_matrix (fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0)
    (fun x => ?_) (to_rational_tensor_ne_zero h0) fun x z hz hA => ?_
  · simp [applyLocalMatrices, toRationalTensor, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, Fintype.prod_boole, key]
    refine Fintype.sum_of_injective e he _ _
      (fun u hu => by simp_all) fun u' => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, he.eq_iff, hc]
  · obtain ⟨u, rfl⟩ := exists_label_of_presentation_ne_zero hz
    aesop

theorem stepBoxUnion_val_eq_measure (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have hi := Function.surjInv_eq hs
  refine le_antisymm (val_le_log_card_assignments φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0
    fun u => (hw u).le) (val_le_log_card_assignments φ o (Function.surjInv hs) (fun u => by grind)
    (fun u u' v h => ?_) (fun u _ => ⟨e u, (presentation_index_injective_of_fibers fun u u' v => (hl u u' v).1) (hi _)⟩) ?_ fun u => le_of_eq (by simp_all))
  · grind
  grind

/-- An embedding preserving coefficients, coordinate fibers, and weights gives equal values when unused coefficients vanish. -/
theorem presentation_val_eq_of_zero_complement (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0)
    (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := presentation_index_injective_of_fibers fun u u' v => (hl u u' v).1
  let N₀ : CombinedTransferPresentation V := { U := N'.U, X := N.X, c := N'.c, l := N.l ∘ e, inj := N.inj.comp he }
  rw [stepBoxUnion_val_eq_measure φ o (N := N₀) (N' := N') id Function.surjective_id (fun _ => rfl) hl h0 hw]
  exact congrArg (fun T => φ.weightedTensorValue T _) (funext fun z => by
    unfold toRationalTensor
    exact Fintype.sum_of_injective e he _ _ (fun u hu => by simp_all)
      fun u => by aesop)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V}
  (ho : o ∈ S) (m₀ : M)

include ho in
theorem conditional_extension_label_injective : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀})
    (v : V) => (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := by
  intro p q h
  have h' := fun v => Prod.ext_iff.1 (congrFun h v)
  exact Subtype.ext (Prod.ext (N.inj (funext fun v => (h' v).1)) (by grind))

def cat : CombinedTransferPresentation V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.conditional_extension_label_injective b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

include hb in
private theorem conditional_presentation_tensor_eq (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).toRationalTensor x = taggedTensor (fun _ => b) o S m₀ N.toRationalTensor x := by
  by_cases hc : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := hc
    rw [presentation_tensor_apply_label]
    obtain ⟨⟨u, m⟩, hp⟩ := p
    simp [taggedTensor, cat, presentation_tensor_apply_label]
    split_ifs with h1 h2
    · rw [equalityTensor, ite_eq_left fun a ha c hc => by simp_all, mul_one]
    · simp
    aesop
  rw [show (N.cat b ho m₀).toRationalTensor x = 0 from by_contra fun h => hc (exists_label_of_presentation_ne_zero h), eq_comm]
  by_contra hm
  apply hc
  obtain ⟨u, hu⟩ := exists_label_of_presentation_ne_zero (left_ne_zero_of_mul hm)
  have h2 := right_ne_zero_of_mul hm
  have hxv := fun v => congrFun hu v
  split_ifs at h2 with hWitnessSecondCondition hm0
  · refine ⟨⟨(u, (x o).2), Or.inl (by simp_all)⟩,
      funext fun v => Prod.ext (hxv v) ?_⟩
    by_cases statusFlagWeight : v ∈ S
    · simp only [equalityTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h2
      simpa [cat, statusFlagWeight] using h2 v statusFlagWeight o ho
    · simpa [cat, statusFlagWeight] using hx v statusFlagWeight (by simp_all)
  · exact ⟨⟨(u, m₀), Or.inr rfl⟩, funext fun v => Prod.ext (hxv v) (by simp [cat, hm0 v])⟩
  simp_all

include hb in
/-- Adjoining conditional equality labels to a presentation is equivalent to adding the corresponding conditional weight bonus. -/
theorem conditional_presentation_val_eq (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hT := to_rational_tensor_ne_zero h0
  obtain ⟨u₀, hWitnessMembership⟩ := h0
  have e1 : (N.cat b ho m₀).val φ o (fun a => w a.1) =
      φ.weightedTensorValue (taggedTensor (fun _ => b) o S m₀ N.toRationalTensor) fun v a => if v = o then w a.1 else 0 := by
    refine le_antisymm (weighted_val_le_of_supported_pullback φ (fun v a => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => conditional_presentation_tensor_eq ho m₀ hb x hx) (fun x hx => by_contra fun h => hx ?_)
      (to_rational_tensor_ne_zero ⟨⟨(u₀, m₀), Or.inr rfl⟩, hWitnessMembership⟩) _)
      (φ.weighted_val_le_of_coordinate_map (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
        (conditional_tensor_ne_zero hT) fun _ _ => le_rfl)
    · obtain ⟨p, rfl⟩ := exists_label_of_presentation_ne_zero h
      intro v statusFlagWeight _
      simp [cat, statusFlagWeight]
    rw [conditional_presentation_tensor_eq ho m₀ hb _ fun v statusFlagWeight hbv => by simp_all]
    simp [taggedTensor]
    by_cases h : N.toRationalTensor (fun v => (x v).1) = 0
    · simp_all
    obtain ⟨u, hu⟩ := exists_label_of_presentation_ne_zero h
    have hbx : ∀ v, b (x v).1 = b (x o).1 := fun v => by rw [congrFun hu v, congrFun hu o, hb]
    cases hbo : b (x o).1
    · simp_all
    · simp (config := {contextual := true}) [equalityTensor]
  refine e1.trans ((conditional_tensor_weighted_val φ hT (b := fun _ => b) (S := S) (m₀ := m₀)
    (fun x hx v => by obtain ⟨u, rfl⟩ := exists_label_of_presentation_ne_zero hx
                      simp_all)
    fun v a => if v = o then w a else 0).trans ?_)
  grind [val]

end cat
end CombinedTransferPresentation
end Shukta.TensorValuations.FiltrationTensorPresentations

-- @@R4
section
open Finset
namespace Shukta.TensorValuations.FiltrationValuationLaws
open FiltrationTensorPresentations
variable {V : Type} [Fintype V] [DecidableEq V] (φ : FixedIndexTensorValuation V)

variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

/-- Extracting the nonzero minimal degree layer cannot increase the weighted tensor value. -/
theorem weighted_val_minimal_grade_le {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ)
    (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.weightedTensorValue S wt ≤ φ.weightedTensorValue T wt := by
  classical
  refine φ.weighted_val_le_of_int_poly_reduction (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (polynomial_reduction_iff_factorization.2 fun x => ?_) h0 fun x z _ hA => ?_
  · rw [hS, intPolynomialTensorAction, sum_eq_single x (fun z _ hz => ?_) (by simp)]
    · by_cases hx : T x = 0
      · simp_all
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
      refine ⟨Polynomial.X ^ k * Polynomial.C (T x), ?_, by cases k <;> simp [hk]⟩
      simp [prod_pow_eq_pow_sum, hk, pow_add, mul_assoc]
    obtain ⟨v, statusFlagWeight⟩ := Function.ne_iff.1 hz
    rw [prod_eq_zero (mem_univ v) (by aesop), zero_mul]
  simp_all

theorem weighted_val_le_of_all_layers_le {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ)
    (h0 : S ≠ 0)
    (h : ∀ n τ, selectedGradedLayers c S n τ ≠ 0 → selectedGradedLayers c' T n τ ≠ 0 ∧
      φ.val (selectedGradedLayers c S n τ) + profileWeight β τ ≤ φ.val (selectedGradedLayers c' T n τ) + profileWeight β' τ) :
    (φ.weightedTensorValue S fun v a => β v (c v a)) ≤ φ.weightedTensorValue T fun v a => β' v (c' v a) := by
  refine le_of_mul_le_add_log_mul_succ (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.exists_common_top_time c β h0 m
  obtain ⟨hT, hST⟩ := h m τ hτ
  rw [mul_one, mul_assoc]
  linarith [φ.graded_val_add_weight_le_mul_sup c' β' T m τ hT]

variable {N N' : CombinedTransferPresentation V} (o : V)

theorem presentation_val_add_const (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c :=
  le_antisymm (CombinedTransferPresentation.presentation_val_le_of_weight_offset φ o h0 fun _ => le_rfl) <| by
    linarith [CombinedTransferPresentation.presentation_val_le_of_weight_offset φ o h0 (w := w) (w' := fun a => w a + c) (c := -c) fun _ => by simp]

section
variable {o} {M : Type} [Fintype M] [DecidableEq M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

theorem equality_extension_val_eq_add_log (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat (fun _ => true) ho m₀).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) :=
  (CombinedTransferPresentation.conditional_presentation_val_eq φ ho m₀ (fun _ _ => rfl) h0 w).trans
    (by simpa using presentation_val_add_const φ o h0 w (φ.g S * Real.log (Fintype.card M)))

end

open Classical in
/-- A product of local integer maps lowers the presentation value when its induced coefficient transformation respects the weight order. -/
theorem presentation_val_le_of_factorized_map (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ}
    {w : N.X → ℝ} (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  refine φ.weighted_val_le_of_int_matrix A (fun x => ?_) (CombinedTransferPresentation.to_rational_tensor_ne_zero h0) fun x z hz hA' => ?_
  · simp [applyLocalMatrices, CombinedTransferPresentation.toRationalTensor, mul_sum, mul_ite]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, ← Int.cast_prod, hA, Int.cast_sum, Int.cast_ite, sum_mul, ite_mul]
    rw [sum_comm]
    simp_all
  · obtain ⟨u, rfl⟩ := CombinedTransferPresentation.exists_label_of_presentation_ne_zero hz
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero ((hA u x).symm.trans_ne (prod_ne_zero_iff.2 fun v _ => hA' v))
    simp_all

end Shukta.TensorValuations.FiltrationValuationLaws

set_option warn.classDefReducibility false
namespace Shukta.TensorValuations.FiltrationTensorPresentations
open FiltrationTensorCounts (signedRelRank scale_parameter_pos)
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

/-- This family gives a common target setoid and one setoid for each column and breakpoint pair. -/
abbrev ColumnSetoidFamily (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

/-- This maps the common key to the target endpoint and a column-breakpoint key to its breakpoint coordinate. -/
def setoidKeyCoordinate : Option (κ × E) → BreakpointCoordinate E
  | none => .inl true
  | some q => .inr q.2

/-- This assigns equality at the source, the common relation at the target, and the column's relation at each breakpoint. -/
def columnCoordinateSetoid (R : ColumnSetoidFamily κ E Ω) (i : κ) : BreakpointCoordinate E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

/-- This extends the setoid family to a product by imposing equality of the new label on selected coordinates. -/
def extendSetoidsByEquality (R : ColumnSetoidFamily κ E Ω) (S : Finset (BreakpointCoordinate E)) (M : Type) : ColumnSetoidFamily κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (setoidKeyCoordinate q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem extend_setoids_rel_iff {R : ColumnSetoidFamily κ E Ω} {S : Finset (BreakpointCoordinate E)} {q} {a b : Ω × M} :
    extendSetoidsByEquality R S M q a b ↔ R q a.1 b.1 ∧ (setoidKeyCoordinate q ∈ S → a.2 = b.2) := Iff.rfl

theorem extend_column_coordinate_rel_iff {R : ColumnSetoidFamily κ E Ω} {S : Finset (BreakpointCoordinate E)} (ho : .inl false ∈ S) (i : κ)
    (p : BreakpointCoordinate E) (a b : Ω × M) :
    columnCoordinateSetoid (extendSetoidsByEquality R S M) i p a b ↔ columnCoordinateSetoid R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · exact Prod.ext_iff.trans (and_congr_right fun _ => (imp_iff_right ho).symm)
  all_goals exact Iff.rfl

structure ExpansionParameters (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : FixedIndexTensorValuation (BreakpointCoordinate E)
  v : Matrix ρ κ ℤ
  P : CombinedTransferPresentation (BreakpointCoordinate E)
  auxiliarySourceWeight : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace ExpansionParameters
variable (C : ExpansionParameters ρ κ E)

def splitProfile (R : ColumnSetoidFamily κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → BreakpointCoordinate E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (signedRelRank r i p, {ω' | columnCoordinateSetoid R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem coupled_matrix_label_eq_iff (R : ColumnSetoidFamily κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : BreakpointCoordinate E) :
    C.splitProfile R (.inl (r, i, ω)) p = C.splitProfile R (.inl (r', i', ω')) p ↔
      signedRelRank r i p = signedRelRank r' i' p ∧ columnCoordinateSetoid R i p ω ω' := by
  simp only [splitProfile, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  rw [show columnCoordinateSetoid R i' p = columnCoordinateSetoid R i p by rcases p with (_ | _) | _ <;> simp_all [columnCoordinateSetoid, signedRelRank]]
  set s := columnCoordinateSetoid R i p
  exact ⟨fun h => (Set.ext_iff.1 h ω').2 (s.refl' ω'), fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩

theorem coupled_labels_injective (R : ColumnSetoidFamily κ E Ω) : Function.Injective (C.splitProfile R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨⟨⟩, h0 : ω = ω'⟩ := (C.coupled_matrix_label_eq_iff ..).1 (congrFun h (.inl false))
    obtain ⟨⟨⟩, -⟩ := (C.coupled_matrix_label_eq_iff ..).1 (congrFun h (.inl true))
    simp_all
  any_goals cases congrFun h (.inl false)
  exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def budget_y_lower_bound (R : ColumnSetoidFamily κ E Ω) : CombinedTransferPresentation (BreakpointCoordinate E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.splitProfile R
  inj := C.coupled_labels_injective R

def wt (R : ColumnSetoidFamily κ E Ω) (β : κ → ℝ) : (C.budget_y_lower_bound R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.auxiliarySourceWeight

/-- This evaluates the combined matrix and auxiliary tensor presentation at the source coordinate with the given column shifts. -/
def coupledPresentationVal (R : ColumnSetoidFamily κ E Ω) (β : κ → ℝ) : ℝ := (C.budget_y_lower_bound R).val C.φ (.inl false) (C.wt R β)

theorem exists_nonzero_coupled_coeff [Nonempty Ω] (R : ColumnSetoidFamily κ E Ω) : ∃ u, (C.budget_y_lower_bound R).c u ≠ 0 :=
  C.ne.elim (fun ⟨r, i, h⟩ => ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩) fun ⟨u, h⟩ => ⟨.inr u, h⟩

theorem coupled_val_le_of_shift_le_add [Nonempty Ω] (R : ColumnSetoidFamily κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.coupledPresentationVal R β ≤ C.coupledPresentationVal R β' + c := by
  refine CombinedTransferPresentation.presentation_val_le_of_weight_offset _ _ (C.exists_nonzero_coupled_coeff R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

/-- An injective embedding that reflects the required equivalence relations gives a comparison of the coupled presentation values. -/
theorem coupled_val_le_of_setoid_embedding [Nonempty Ω'] {R' : ColumnSetoidFamily κ E Ω'} {R : ColumnSetoidFamily κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.coupledPresentationVal R' β ≤ C.coupledPresentationVal R β := by
  have hs : ∀ i p a b, columnCoordinateSetoid R i p (e a) (e b) → columnCoordinateSetoid R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    exacts [he hab, h _ _ _ hab, h _ _ _ hab]
  refine CombinedTransferPresentation.val_le_log_card_assignments (N := C.budget_y_lower_bound R) (N' := C.budget_y_lower_bound R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.exists_nonzero_coupled_coeff R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v statusFlagWeight
    · exact (C.coupled_matrix_label_eq_iff ..).2 (((C.coupled_matrix_label_eq_iff ..).1 statusFlagWeight).imp_right (hs _ _ _ _))
    all_goals simp_all [budget_y_lower_bound, splitProfile]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.coupled_matrix_label_eq_iff ..).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem coupled_val_eq_of_setoid_equiv [Nonempty Ω'] {R' : ColumnSetoidFamily κ E Ω'} {R : ColumnSetoidFamily κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.coupledPresentationVal R' β = C.coupledPresentationVal R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.coupled_val_le_of_setoid_embedding e e.injective (fun q a b => (h q a b).1) β)
    (C.coupled_val_le_of_setoid_embedding e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem coupled_val_eq_add_label_shift [Nonempty Ω] {k : ℕ} [Nonempty (Fin k)] (R : ColumnSetoidFamily κ E Ω) {S : Finset (BreakpointCoordinate E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.coupledPresentationVal (extendSetoidsByEquality R S (Fin k)) β = C.coupledPresentationVal R fun i => β i + C.φ.g S * Real.log k := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty (Fin k)›
  have h1 : C.coupledPresentationVal (extendSetoidsByEquality R S (Fin k)) β =
      ((C.budget_y_lower_bound R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    CombinedTransferPresentation.stepBoxUnion_val_eq_measure _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.exists_nonzero_coupled_coeff _)
      (by rintro (_ | _) <;> rfl)
  rw [h1, CombinedTransferPresentation.conditional_presentation_val_eq (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.exists_nonzero_coupled_coeff R) (C.wt R β)]
  exact CombinedTransferPresentation.stepBoxUnion_val_eq_measure _ _ id Function.surjective_id (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    (C.exists_nonzero_coupled_coeff R) (by rintro (_ | _) <;> simp [budget_y_lower_bound, wt, splitProfile, signedRelRank])
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl := hm.resolve_left (by aesop)
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp [CombinedTransferPresentation.cat, budget_y_lower_bound, Sum.elim_inl]
      rw [coupled_matrix_label_eq_iff, coupled_matrix_label_eq_iff, extend_column_coordinate_rel_iff ho]
      aesop
    all_goals simp [CombinedTransferPresentation.cat, budget_y_lower_bound, splitProfile]

/-- Adjoining several independent equality alphabets is equivalent to raising each source weight by the sum of their log contributions. -/
theorem coupled_val_eq_add_multilabel_shifts [Nonempty Ω] (R : ColumnSetoidFamily κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (BreakpointCoordinate E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : ColumnSetoidFamily κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, setoidKeyCoordinate p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.coupledPresentationVal R' β = C.coupledPresentationVal R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.coupled_val_eq_of_setoid_equiv (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.coupled_val_eq_of_setoid_equiv e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (extendSetoidsByEquality R (S 0) _) (n ·.succ) (fun _ => hn _) (S ·.succ) (fun _ => ho _)
        ?_,
      coupled_val_eq_add_label_shift _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ]
      ring
    · simp [e, h, Setoid.comap_rel, extend_setoids_rel_iff, Fin.forall_fin_succ, and_assoc]

end ExpansionParameters

def endpointBounds (E : Finset ℝ) : Finset (BreakpointCoordinate E) := {.inl false, .inl true}

def baseTower (E : Finset ℝ) : Finset (BreakpointCoordinate E) := univ.erase (.inl true)

theorem source_mem_endpoint_bounds : .inl false ∈ endpointBounds E := by simp [endpointBounds]

theorem source_mem_off_target : .inl false ∈ baseTower E := by simp [baseTower]

theorem setoid_key_mem_endpoints_iff {q : Option (κ × E)} : setoidKeyCoordinate q ∈ endpointBounds E ↔ q = none := by
  cases q <;> simp [endpointBounds, setoidKeyCoordinate]

namespace ExpansionParameters
variable (C : ExpansionParameters ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : ColumnSetoidFamily κ E Ω} {R' : ColumnSetoidFamily κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)
open Classical

private theorem coupled_val_le_of_target_separation [Nonempty Ω'] {e : Ω' → Ω}
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (hsep : ∀ a b, R' none a b → a = b) (β : κ → ℝ) :
    C.coupledPresentationVal R' β ≤ C.coupledPresentationVal R β :=
  C.coupled_val_le_of_setoid_embedding e (fun a b he => hsep _ _ (h none _ _ (he ▸ (R none).refl' _))) h β

include hτ ht' in
/-- A positive lower bound on cover multiplicity gives a coupled value comparison with an endpoint logarithmic gain. -/
theorem coupled_cover_val_lower_multiplicity {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.coupledPresentationVal R' fun i => β i + C.φ.g (endpointBounds E) * Real.log lo) ≤
      C.coupledPresentationVal R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key : ∀ q a b, extendSetoidsByEquality R univ (Fin m) q (e a) (e b) → extendSetoidsByEquality R' (endpointBounds E) (Fin lo) q a b := by
    rintro q ⟨x, k⟩ ⟨y, l⟩ ⟨hR, hc'⟩
    have hc : ((num x k : _) : Fin m) = num y l := by aesop
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := setoid_key_mem_endpoints_iff.1 hq
    obtain rfl := ht' _ _ h1
    grind
  have h := C.coupled_val_le_of_target_separation key
    (fun a b h => Prod.ext (ht' _ _ h.1) (h.2 (setoid_key_mem_endpoints_iff.2 rfl))) β
  rwa [C.coupled_val_eq_add_label_shift _ source_mem_endpoint_bounds, C.coupled_val_eq_add_label_shift _ (mem_univ _)] at h

include hτ ht ht' in
/-- An upper bound on cover multiplicity gives a coupled value comparison with explicit endpoint and off-target logarithmic terms. -/
theorem coupled_cover_val_upper_multiplicity [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.coupledPresentationVal R fun i => β i + C.φ.g (endpointBounds E) * Real.log m) ≤
      C.coupledPresentationVal R' fun i => β i + C.φ.g (baseTower E) * Real.log m + C.φ.g (endpointBounds E) * Real.log hi := by
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨Classical.arbitrary (Fin m), mem_filter.2 ⟨mem_univ _, Classical.arbitrary Ω, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    aesop
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key : ∀ q a b, extendSetoidsByEquality (extendSetoidsByEquality R' (endpointBounds E) (Fin hi)) (baseTower E) (Fin m) q (e a) (e b) →
      extendSetoidsByEquality R (endpointBounds E) (Fin m) q a b := by
    rintro q ⟨ω, c⟩ ⟨ω', c'⟩ ⟨⟨h1, h2⟩, h3⟩
    obtain rfl : c = c' := by
      rcases q with _ | q
      · exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (setoid_key_mem_endpoints_iff.2 rfl))
      · exact h3 (by simp [baseTower, setoidKeyCoordinate])
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have h := C.coupled_val_le_of_target_separation key
    (fun a b h => Prod.ext (ht _ _ h.1) (h.2 (setoid_key_mem_endpoints_iff.2 rfl))) β
  rwa [C.coupled_val_eq_add_label_shift _ source_mem_endpoint_bounds, C.coupled_val_eq_add_label_shift _ source_mem_off_target, C.coupled_val_eq_add_label_shift _ source_mem_endpoint_bounds] at h

end ExpansionParameters
open Flat (halfSupportIntegral)

structure IsFiniteStepPresentation (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem exists_filtration_representation (hE : ∀ a ∈ E, 0 < a) : ∃ n e, IsFiniteStepPresentation E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simp⟩

namespace IsFiniteStepPresentation
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : IsFiniteStepPresentation E n e)
include h

theorem exists_index_of_breakpoint_mem {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simp_all

theorem entropyProfile_nonneg (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem sum_pairing_le_pairing (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.exists_index_of_breakpoint_mem ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem breakpoint_le_last (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.exists_index_of_breakpoint_mem ha
  exact h.mono.monotone (Fin.le_last _)

theorem breakpoint_eq_zero_or_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem sum_slice_ranks_le : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp [mul_sub, sub_mul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end IsFiniteStepPresentation

open Classical in
/-- This includes both endpoints and all breakpoint coordinates at or below the threshold. -/
def breakpointPrefix (E : Finset ℝ) (y : ℝ) : Finset (BreakpointCoordinate E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem endpoint_mem_breakpoint_prefix {y : ℝ} (b : Bool) : .inl b ∈ breakpointPrefix E y := by
  simp [breakpointPrefix]

theorem breakpoint_mem_prefix_iff {y : ℝ} {a : E} : .inr a ∈ breakpointPrefix E y ↔ (a : ℝ) ≤ y := by
  simp only [breakpointPrefix, mem_filter, mem_univ, true_and]
  simp

theorem univ_eq_prefix_of_breakpoints_le {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = breakpointPrefix E y := by
  grind [breakpointPrefix]

private theorem scaled_horizontal_mem_segment {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by bound, (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem dist_ultralimit_representatives (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem euclidean_zero_eq_pair : (0 : EuclideanPlane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

section
variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem breakpoint_prefix_spread_eq (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    halfSupportIntegral (fun v : breakpointPrefix E y => breakpointPositions E j L v) =
      (L + y * windowLogWidth j + √(L ^ 2 + (y * windowLogWidth j) ^ 2)) / 2 := by
  trans halfSupportIntegral ![(0 : EuclideanPlane), !₂[0, L], !₂[y * windowLogWidth j, 0]]
  · apply le_antisymm <;> apply family_perimeter_le_of_hull_mem
    · rintro ⟨(_ | _) | a, statusFlagWeight⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (scaled_horizontal_mem_segment (hE _ a.2) (breakpoint_mem_prefix_iff.1 statusFlagWeight) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, endpoint_mem_breakpoint_prefix _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, endpoint_mem_breakpoint_prefix _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, endpoint_mem_breakpoint_prefix _⟩, ?_⟩
          simp [breakpointPositions, euclidean_zero_eq_pair]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, breakpoint_mem_prefix_iff.2 le_rfl⟩, rfl⟩
  rw [family_perimeter_three_points, euclidean_zero_eq_pair]
  simp [dist_ultralimit_representatives, Real.sqrt_sq hL, Real.sqrt_sq (mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (scale_parameter_pos j).le), add_comm, add_left_comm, add_assoc]

theorem off_target_spread_le_width (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    halfSupportIntegral (fun v : baseTower E => breakpointPositions E j L v) ≤ y * windowLogWidth j := by
  refine (family_perimeter_le_of_hull_mem _ ![(0 : EuclideanPlane), !₂[y * windowLogWidth j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, statusFlagWeight⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [baseTower] at statusFlagWeight
    · refine segment_subset_convexHull ?_ ?_ (scaled_horizontal_mem_segment (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [family_perimeter_two_points, euclidean_zero_eq_pair]
  simp [dist_ultralimit_representatives, Real.sqrt_sq (mul_nonneg hy0 (scale_parameter_pos j).le)]

omit hE

/-- The functional's exponents on sets containing the source agree with the spreads of the breakpoint positions. -/
def HasBreakpointExponents (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (BreakpointCoordinate E), .inl false ∈ S → φ.g S = halfSupportIntegral fun v : S => breakpointPositions E j L v

namespace HasBreakpointExponents
variable {j} {φ : FixedIndexTensorValuation (BreakpointCoordinate E)} (h : HasBreakpointExponents φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : IsFiniteStepPresentation E n e) (hL : 0 < L)
include h he hL

/-- The geometric exponent of a breakpoint prefix lies between its linear approximation and that approximation plus a quadratic height error. -/
theorem breakpoint_prefix_exponent_bounds (k : Fin (n + 1)) : L + e k * windowLogWidth j / 2 ≤ φ.g (breakpointPrefix E (e k)) ∧
    φ.g (breakpointPrefix E (e k)) ≤ L + e k * windowLogWidth j / 2 + (e (Fin.last n) * windowLogWidth j) ^ 2 / (4 * L) := by
  rw [h _ (endpoint_mem_breakpoint_prefix _), breakpoint_prefix_spread_eq he.sum_pairing_le_pairing j hL.le (he.breakpoint_eq_zero_or_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * windowLogWidth j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (sqrt_length_sq_add_sq_bounds (x := e k * windowLogWidth j) hL).2
  have h3 : (e k * windowLogWidth j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * windowLogWidth j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.entropyProfile_nonneg k) (scale_parameter_pos j).le)
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (scale_parameter_pos j).le) 2) (by linarith)
  grind

theorem endpoint_baseline_eq : φ.g (endpointBounds E) = L := by
  rw [show endpointBounds E = breakpointPrefix E 0 by
      ext ((_ | _) | a) <;> simp [endpointBounds, endpoint_mem_breakpoint_prefix, breakpoint_mem_prefix_iff, he.sum_pairing_le_pairing],
    h _ (endpoint_mem_breakpoint_prefix _), breakpoint_prefix_spread_eq he.sum_pairing_le_pairing j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem full_breakpoint_exponent_le : φ.g univ ≤ L + e (Fin.last n) * windowLogWidth j := by
  have hX := mul_nonneg (he.entropyProfile_nonneg (Fin.last n)) (scale_parameter_pos j).le
  rw [FiltrationTensorPresentations.univ_eq_prefix_of_breakpoints_le he.breakpoint_le_last, h _ (endpoint_mem_breakpoint_prefix _),
    breakpoint_prefix_spread_eq he.sum_pairing_le_pairing j hL.le (he.breakpoint_eq_zero_or_mem _)]
  have : √(L ^ 2 + (e (Fin.last n) * windowLogWidth j) ^ 2) ≤ L + e (Fin.last n) * windowLogWidth j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem off_target_exponent_le : φ.g (baseTower E) ≤ e (Fin.last n) * windowLogWidth j := by
  rw [h _ source_mem_off_target]
  exact off_target_spread_le_width he.sum_pairing_le_pairing j (he.entropyProfile_nonneg _) he.breakpoint_le_last

end HasBreakpointExponents
end
variable {I : Finset BinaryIndex} {j : ℕ} {L : ℝ}

/-- This uses equality at the target and the kernels of the partition label maps at each column-breakpoint pair. -/
def filtrationWordSetoids (x : κ → IndexedPartitionFiltration BinaryIndex) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : ColumnSetoidFamily κ E (BalancedWindowWord I j)
  | none => ⊥
  | some q => Setoid.ker (BalancedWindowWord.indexedStep (x q.1 q.2))

/-- This takes the product of an existing column setoid family with the relations induced by another partition filtration. -/
def adjoinFiltrationSetoids (R : ColumnSetoidFamily κ E Ω) (x' : IndexedPartitionFiltration BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    ColumnSetoidFamily κ E (Ω × BalancedWindowWord I j) := fun q =>
  (R q).prod (filtrationWordSetoids (fun _ => x') I E j q)

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : IndexedPartitionFiltration BinaryIndex}

/-- A finite partition filtration admits product coordinates encoding every setoid and expressing the integrated word entropy as a weighted log size. -/
theorem exists_filtration_setoid_frame (he : IsFiniteStepPresentation E n e) (hx : x'.ShiftedLatticeFiltration) (hE : HasFiltrationBreakpoints x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : BalancedWindowWord I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', filtrationWordSetoids (fun _ => x') I E j q ω ω' ↔
        ∀ k, setoidKeyCoordinate q ∈ breakpointPrefix E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * windowLogWidth j / 2 * Real.log (N k) = integratedWordEntropy x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → ConstraintTerm BinaryIndex := Fin.snoc (fun k => x' (e k)) ⊤
  obtain ⟨N, fr, hN, hfr⟩ := exists_finitary_map_standard_frame hj Y (by
    intro a b hab
    induction b using Fin.lastCases with
    | last => aesop
    | cast b =>
      induction a using Fin.lastCases with
      | last => simp_all
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab)))
    (by simp [Y, he.zero, h0 0 le_rfl])
    (by aesop)
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · exact fr.injective.eq_iff.symm.trans (funext_iff.trans (by simp [setoidKeyCoordinate, endpoint_mem_breakpoint_prefix]))
    · obtain ⟨α, hα⟩ := he.exists_index_of_breakpoint_mem a.2
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change BalancedWindowWord.indexedStep (x' a) ω = BalancedWindowWord.indexedStep (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [setoidKeyCoordinate, breakpoint_mem_prefix_iff, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => partitionWordLogCount (Y m) I j) (by simp [Y, partition_word_log_count_top])
    rw [integrated_word_entropy_eq_step_sum ⟨I', hI⟩ e he.mono he.zero (he.image ▸ hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]
    grind

/-- Adjoining a partition filtration amounts to a common weight shift bounded by its integrated entropy and an explicit inverse-height error. -/
theorem ExpansionParameters.exists_shift_of_adjoin_setoids (C : ExpansionParameters ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : ColumnSetoidFamily κ E Ω) (hC : HasBreakpointExponents C.φ j L) (he : IsFiniteStepPresentation E n e) (hL : 0 < L) (hx : x'.ShiftedLatticeFiltration)
    (hE : HasFiltrationBreakpoints x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.coupledPresentationVal (adjoinFiltrationSetoids R x' I j) β = C.coupledPresentationVal R fun i => β i + γ) ∧
      L * filteredLattice I j + integratedWordEntropy x' I j ≤ γ ∧
      γ ≤ L * filteredLattice I j + integratedWordEntropy x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (WindowConfiguration I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := exists_filtration_setoid_frame (κ := κ) he hx hE hj
  have := BalancedWindowWord.nonempty_of_construction hj
  have := fr.symm.nonempty
  have hN (k) := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have log_node_abs_le_sq (k) : 0 ≤ Real.log (N k) := by positivity
  have hWordLogCountDecomposition : filteredLattice I j = ∑ k, Real.log (N k) := by
    rw [filteredLattice, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  refine ⟨∑ k, C.φ.g (breakpointPrefix E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.coupled_val_eq_of_setoid_equiv ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (adjoinFiltrationSetoids R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.coupled_val_eq_add_multilabel_shifts R N hN _ (fun _ => endpoint_mem_breakpoint_prefix _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ filtrationWordSetoids (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp_all
  · rw [hWordLogCountDecomposition, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by linarith [mul_le_mul_of_nonneg_right (hC.breakpoint_prefix_exponent_bounds he hL k).1 (log_node_abs_le_sq k)]
  · refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hC.breakpoint_prefix_exponent_bounds he hL k).2 (log_node_abs_le_sq k)).trans ?_
    simp only [add_mul, sum_add_distrib, ← mul_sum, hsum, ← hWordLogCountDecomposition]
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (FiltrationTensorCounts.word_log_count_mul_width_sq_le I j)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL.le),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL.le)
        (Real.log_natCast_nonneg (Fintype.card (WindowConfiguration I)))]

end Shukta.TensorValuations.FiltrationTensorPresentations
end

-- @@R5
namespace Shukta.TensorValuations

variable {I : Finset BinaryIndex} {E : Finset ℝ}

theorem prime_local_data_renaming {x : IndexedPartitionFiltration BinaryIndex} (hx : PrimeLocalData I E x) {g : Equiv.Perm (ConfigSpace BinaryIndex)}
    (hg : Renaming g I) : PrimeLocalData I E (x.move g) := by
  obtain ⟨hc, hi⟩ := PartitionFiltrationRays.supported_valid_filtration_move ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp [IndexedPartitionFiltration.move, hx.2.2.2 s t hs hst hE]

theorem prime_local_data_add {x x' : IndexedPartitionFiltration BinaryIndex} (hx : PrimeLocalData I E x) (hx' : PrimeLocalData I E x') :
    PrimeLocalData I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ PartitionFiltrationRays.supported_valid_filtration_add_union ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp [IndexedPartitionFiltration.add, hs.not_ge, (hs.trans_le hst).not_ge, hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end Shukta.TensorValuations

namespace Shukta.TensorValuations.FiltrationTensorPresentations
open Finset Real
open FiltrationTensorCounts (signedRelRank scale_parameter_pos)
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset BinaryIndex} {j : ℕ} {L : ℝ}

private theorem indexed_step_smul_eq_iff (Y : ConstraintTerm BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : BalancedWindowWord I j) :
    (g • ω).indexedStep Y = (g • ω').indexedStep Y ↔ ω.indexedStep Y = ω'.indexedStep Y := by
  simp [BalancedWindowWord.indexed_step_smul, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

/-- After independent slot permutations, the product setoid on split words agrees with the sum-filtration setoid. -/
private theorem product_setoid_split_rel_iff (h : I ⊆ J) (h' : I' ⊆ J) (shift_scale_tendsto_atTop : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → IndexedPartitionFiltration BinaryIndex} {x' : IndexedPartitionFiltration BinaryIndex} (hx : ∀ i, (x i).IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) q (a b : BalancedWindowWord J j) :
    adjoinFiltrationSetoids (filtrationWordSetoids x I E j) x' I' j q (g • a.transportData h, g' • a.transportData h') (g • b.transportData h, g' • b.transportData h') ↔
      filtrationWordSetoids (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => BalancedWindowWord.split_injective_of_cover h h' shift_scale_tendsto_atTop
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      by rintro rfl
         simp⟩
  · have ht := hE t t.2
    show _ = _ ∧ _ = _ ↔ a.indexedStep ((x i).add x' t) = b.indexedStep ((x i).add x' t)
    rw [indexed_step_smul_eq_iff, indexed_step_smul_eq_iff, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      BalancedWindowWord.indexed_step_inf_eq_iff_split h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem log_ratio_bounds_of_cover_counts {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    log m + log A - 2 / k ≤ log lo + log B ∧
      log hi + log B ≤ log m + log A + 2 / k := by
  have hu := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := by positivity
  have hComponentIdentity : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo := (mul_pos (mul_pos hComponentIdentity hm) hA).trans_le h1
  have statusFlagWeight : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ hComponentIdentity]
    nlinarith
  have l1 := Real.one_sub_inv_le_log_of_pos hComponentIdentity
  have scaled_q_le_row_capacity := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (by positivity) h1
  have a2 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (left_ne_zero_of_mul hlo.ne') hB.ne', Real.log_mul (by positivity) hA.ne',
    Real.log_mul hComponentIdentity.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (by positivity) hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  grind

/-- Integrated word entropy is additive on disjoint supports up to an error of order width times exponent. -/
private theorem integrated_word_entropy_add_error (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : IsFiniteStepPresentation E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : IndexedPartitionFiltration BinaryIndex, PrimeLocalData (I ∪ I') E x →
      PrimeLocalData (I ∪ I') E x' → x.IsSupportedFiltration I → x'.IsSupportedFiltration I' →
        integratedWordEntropy (x.add x') (I ∪ I') j ≤ integratedWordEntropy x I j + integratedWordEntropy x' I' j ∧
        integratedWordEntropy x I j + integratedWordEntropy x' I' j ≤ integratedWordEntropy (x.add x') (I ∪ I') j + K * (windowLogWidth j * (j + 1)) := by
  obtain ⟨C, hC⟩ := partition_word_count_inf_error I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.entropyProfile_nonneg (Fin.last n)
                                       positivity,
    fun j hj x x' hx hx' hxI hSuppExtra => ?_⟩
  have hS (y) (hy : PrimeLocalData (I ∪ I') E y) :=
    integrated_word_entropy_eq_step_sum hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) := (he.entropyProfile_nonneg _).trans_lt (hs α)
  have := (scale_parameter_pos j).le
  have hAdditivityLaw (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have hStepEntropyAddBounds (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (hSuppExtra.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (prime_local_data_add hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, hAdditivityLaw α]
    simp_all
  · rw [show e (Fin.last n) * |C| / 2 * (windowLogWidth j * (j + 1)) =
        windowLogWidth j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) by
      rw [← sum_mul, he.sum_slice_ranks_le]
      ring, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, hAdditivityLaw α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(hStepEntropyAddBounds α).2]

/-- Adding a disjoint filtration preserves the corrected coupled value up to the explicit width, height, and covering errors. -/
theorem coupled_val_add_disjoint_error [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → IndexedPartitionFiltration BinaryIndex}
    {x' : IndexedPartitionFiltration BinaryIndex} (hx : ∀ i, PrimeLocalData (I ∪ I') E (x i)) (hx' : PrimeLocalData (I ∪ I') E x')
    (h : ∀ i, (x i).IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : ExpansionParameters ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      HasBreakpointExponents C.φ j L →
      |(C.coupledPresentationVal (filtrationWordSetoids (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - integratedWordEntropy ((x i).add x') (I ∪ I') j) -
        C.coupledPresentationVal (filtrationWordSetoids x I E j) fun i => β i - integratedWordEntropy (x i) I j + L * (filteredLattice (I ∪ I') j - filteredLattice I j)| ≤
      L * (2 / 2 ^ j) + K * (windowLogWidth j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := exists_filtration_representation hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := integrated_word_entropy_add_error hd he
  obtain ⟨c, hc⟩ := exists_balanced_split_translate_cover subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * log (Fintype.card (WindowConfiguration I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have hExtraWindowCardLe := (card_le_card subset_union_right).trans hj'
  haveI := BalancedWindowWord.nonempty_of_construction ((card_le_card subset_union_left).trans hj')
  haveI := BalancedWindowWord.nonempty_of_construction hExtraWindowCardLe
  haveI := BalancedWindowWord.nonempty_of_construction hj'
  obtain ⟨m, lo, hi, g, hPositiveMultiplicity, hShiftOrSizeBound, h1, h2, hKeyMultiplicityOrUniformPredicate⟩ := hc j hj
  have hc0 := hKeyMultiplicityOrUniformPredicate (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := hPositiveMultiplicity.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  have hτ := fun c =>
    product_setoid_split_rel_iff subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, hContextShiftLower, hContextShiftUpper⟩ := C.exists_shift_of_adjoin_setoids (filtrationWordSetoids x I E j) hC he hL hx'.1 hx'.2.2 hExtraWindowCardLe
  have lc := log_ratio_bounds_of_cover_counts (le_self_pow₀ (by norm_num) (by omega)) (by simpa)
    (by exact_mod_cast hPositiveMultiplicity.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have hLogMultiplicityUpper : log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 hShiftOrSizeBound)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c)]
  have := he.entropyProfile_nonneg (Fin.last n)
  have := (scale_parameter_pos j).le
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.coupled_cover_val_upper_multiplicity _ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (hKeyMultiplicityOrUniformPredicate a a').2)
      (fun i => β i - integratedWordEntropy ((x i).add x') (I ∪ I') j - L * log m)
    simp [hC.endpoint_baseline_eq he hL, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.coupled_val_le_of_shift_le_add _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.off_target_exponent_le he) hLogMultiplicityUpper (Real.log_natCast_nonneg m) (by positivity)
    simp only [filteredLattice] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have approximation_constraint := C.coupled_cover_val_lower_multiplicity _ hτ (fun _ _ => Prod.ext_iff.2) hPositiveMultiplicity
      (fun ⟨a, a'⟩ => by convert (hKeyMultiplicityOrUniformPredicate a a').1)
      (fun i => β i - integratedWordEntropy (x i) I j + L * (filteredLattice (I ∪ I') j - filteredLattice I j) - γ - L * log lo)
    simp [hC.endpoint_baseline_eq he hL, hγ] at approximation_constraint
    refine sub_le_iff_le_add'.2 (approximation_constraint.trans (C.coupled_val_le_of_shift_le_add _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.full_breakpoint_exponent_le he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (windowLogWidth j * (j + 1)) + e (Fin.last n) ^ 2 * log (Fintype.card (WindowConfiguration I')) / L :=
      by positivity
    simp only [filteredLattice] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left hLogMultiplicityUpper (by positivity : 0 ≤ e (Fin.last n) * windowLogWidth j)]


open Finset Filter Topology
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem filtration_tensor_entry_injective (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × BalancedWindowWord I j => filtrationTensorEntry s I E j u.1 u.2.1 u.2.2 :=
  fun _ _ h => let ⟨h1, h2, h3⟩ := FiltrationTensorCounts.filtration_tensor_entry_injective h; Prod.ext h1 (Prod.ext h2 h3)

/-- This presents the filtration tensor by its matrix coefficients and the labels of balanced words. -/
def filtrationTensorPresentation (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : CombinedTransferPresentation (BreakpointCoordinate E) where
  U := ρ × κ × BalancedWindowWord I j
  X := FiltrationTensorLabel ρ κ I j
  c u := s.v u.1 u.2.1
  l u := filtrationTensorEntry s I E j u.1 u.2.1 u.2.2
  inj := filtration_tensor_entry_injective s I E j

theorem presentation_val_eq_encoded_input_val (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) :
    (filtrationTensorPresentation s I E j).val φ (.inl false) (filtrationTensorWeights s I E j (.inl false)) =
      φ.weightedTensorValue (encodedInput s I E j) (filtrationTensorWeights s I E j) := by
  unfold CombinedTransferPresentation.val
  congr 1
  · funext z
    change (∑ u : ρ × κ × BalancedWindowWord I j, _) = _
    simp only [filtrationTensorPresentation, encodedInput, Fintype.sum_prod_type]
    exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by grind
  aesop

/-- This packages a matrix with the auxiliary tensor presentation and source weights of a second filtration input. -/
def filtrationJoinPresentation (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (v : Matrix ρ κ ℤ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (I : Finset BinaryIndex) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (filtrationTensorPresentation s' I E j).c u ≠ 0) : ExpansionParameters ρ κ E :=
  ⟨φ, v, filtrationTensorPresentation s' I E j, filtrationTensorWeights s' I E j (.inl false), h⟩

/-- The weighted valuation of a joined input equals the coupled presentation value with entropy-corrected shifts. -/
theorem join_weighted_val_eq_coupled_val (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (filtrationTensorPresentation s' I E j).c u ≠ 0) :
    φ.weightedTensorValue (encodedInput (s.joinVal s') I E j) (filtrationTensorWeights (s.joinVal s') I E j) =
      (filtrationJoinPresentation φ s.v s' I j h).coupledPresentationVal (filtrationWordSetoids s.x I E j) fun i => s.β i - integratedWordEntropy (s.x i) I j := by
  obtain ⟨samplePoint⟩ := BalancedWindowWord.nonempty_of_construction hj
  rw [← presentation_val_eq_encoded_input_val, ExpansionParameters.coupledPresentationVal]
  refine (CombinedTransferPresentation.presentation_val_eq_of_zero_complement φ (.inl false) (N := filtrationTensorPresentation (s.joinVal s') I E j)
    (N' := (filtrationJoinPresentation φ s.v s' I j h).budget_y_lower_bound (filtrationWordSetoids s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, samplePoint), by simpa [ExpansionParameters.budget_y_lower_bound, filtrationJoinPresentation] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [filtrationTensorPresentation, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  on_goal 2 =>
    rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp [ExpansionParameters.budget_y_lower_bound]
      rw [ExpansionParameters.coupled_matrix_label_eq_iff]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [filtrationTensorPresentation, filtrationTensorEntry, signedRelRank, BalancedWindowWord.indexed_step_bot_injective.eq_iff]
      · simp only [filtrationTensorPresentation, filtrationTensorEntry, signedRelRank, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, Prod.mk.injEq]
        aesop
    all_goals rcases v with (_ | _) | a
  all_goals
    (try rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩)) <;>
      simp [ExpansionParameters.budget_y_lower_bound, ExpansionParameters.wt, ExpansionParameters.splitProfile,
      signedRelRank, filtrationTensorPresentation, filtrationTensorEntry, filtrationTensorWeights,
      filtrationJoinPresentation, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile]

/-- The finite-width, word-count, and inverse-height errors all vanish along the filtration limit filter. -/
theorem tendsto_filtration_context_error_zero (K K' : ℝ) :
    Tendsto (fun p => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (windowLogWidth p.2 * (p.2 + 1)) + K' / p.1)
      filtrationLimitFilter (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hw : Tendsto (fun j : ℕ => windowLogWidth j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, windowLogWidth, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    grind
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (windowLogWidth j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add (((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ))))

theorem eventually_height_pos_word_exponent_ge (j₀ : ℕ) : ∀ᶠ p in filtrationLimitFilter, 0 < p.1 ∧ j₀ ≤ p.2 :=
  eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end Shukta.TensorValuations.FiltrationTensorPresentations

namespace Shukta.TensorValuations.FiltrationValuationLaws
open Finset
open FiltrationTensorPresentations FiltrationTensorCounts
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ}
  (φ : FixedIndexTensorValuation (BreakpointCoordinate E))

/-- This is the weighted tensor valuation of the encoded filtration input before centering and row normalization. -/
abbrev filtrationWeightedVal (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  φ.weightedTensorValue (encodedInput s I E j) (filtrationTensorWeights s I E j)

theorem exists_nonzero_filtration_coeff {s : FiltrationMatrixInput BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) :
    ∃ u, (filtrationTensorPresentation s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  obtain ⟨ω⟩ := BalancedWindowWord.nonempty_of_construction hj
  exact ⟨(r, i, ω), by simpa [filtrationTensorPresentation] using hi⟩

theorem encoded_input_ne_zero_of_matrix {s : FiltrationMatrixInput BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : encodedInput s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := exists_nonzero_filtration_coeff (E := E) h hj
  exact Function.ne_iff.2 ⟨_, (encoded_input_apply_tensor_entry r i ω).trans_ne hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem admissible_matrix_ne_zero [DecidableEq ρ] [Nonempty ρ] {s : FiltrationMatrixInput BinaryIndex ρ κ} {Q : IndexedPartitionFiltration BinaryIndex → Prop}
    (hs : s.IsAdmissibleInput Q) :
    s.v ≠ 0 := fun h0 => by
  inhabit ρ
  obtain ⟨i, hi⟩ := hs.2 default
  simp_all

/-- Injective row and column embeddings preserve the value when all other entries vanish and column decorations agree. -/
theorem filtration_val_eq_of_zero_padding {s : FiltrationMatrixInput BinaryIndex ρ κ} {σ : FiltrationMatrixInput BinaryIndex ρ' κ'} {f : ρ → ρ'} {g : κ → κ'}
    (hf : Function.Injective f)
    (hg : Function.Injective g) (statusFlagWeight : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) :
    filtrationWeightedVal φ σ I j = filtrationWeightedVal φ s I j := by
  simp [← presentation_val_eq_encoded_input_val]
  refine .symm (CombinedTransferPresentation.presentation_val_eq_of_zero_complement φ (.inl false)
    (fun u : ρ × κ × BalancedWindowWord I j => (f u.1, g u.2.1, u.2.2)) ?_ ?_ ?_ (exists_nonzero_filtration_coeff hs hj) ?_)
  · rintro ⟨r, i, ω⟩ hu
    by_contra hc
    obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := h0 r i (by simpa [filtrationTensorPresentation] using hc)
    exact hu ⟨(r, i, ω), rfl⟩
  on_goal 2 => rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;>
      simp [filtrationTensorPresentation, filtrationTensorEntry, hf.eq_iff, hg.eq_iff, hx]
  all_goals simp [filtrationTensorPresentation, filtrationTensorEntry, filtrationTensorWeights, statusFlagWeight, hx, hβ]

def finMulArrowEquiv (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    FiltrationMatrixInput BinaryIndex (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.joinVal s').x, (s.joinVal s').β⟩

theorem filtration_val_zero_right_block {s : FiltrationMatrixInput BinaryIndex ρ κ} (s' : FiltrationMatrixInput BinaryIndex ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    filtrationWeightedVal φ (finMulArrowEquiv s s' s.v 0) I j = filtrationWeightedVal φ s I j :=
  filtration_val_eq_of_zero_padding φ Sum.inl_injective Sum.inl_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [finMulArrowEquiv])
    (fun _ => rfl) (fun _ => rfl) hs hj

theorem filtration_val_zero_left_block (s : FiltrationMatrixInput BinaryIndex ρ κ) {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    filtrationWeightedVal φ (finMulArrowEquiv s s' 0 s'.v) I j = filtrationWeightedVal φ s' I j :=
  filtration_val_eq_of_zero_padding φ Sum.inr_injective Sum.inr_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [finMulArrowEquiv])
    (fun _ => rfl) (fun _ => rfl) hs hj

private theorem join_encoded_input_eq_add_blocks (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') :
    encodedInput (s.joinVal s') I E j = encodedInput (finMulArrowEquiv s s' s.v 0) I E j + encodedInput (finMulArrowEquiv s s' 0 s'.v) I E j := by
  funext z
  simp only [encodedInput, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  have hl (v v') :
      filtrationTensorEntry (finMulArrowEquiv s s' v v') I E j r i ω = filtrationTensorEntry (s.joinVal s') I E j r i ω := rfl
  rw [hl, hl]
  split_ifs <;> rcases r with r | r <;> rcases i with i | i <;> simp [finMulArrowEquiv, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile]

/-- The exponential of the normalized joined value is bounded by the sum of the corresponding exponentials for the blocks. -/
theorem exp_filtration_join_val_le_sum {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0)
    (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (filtrationWeightedVal φ (s.joinVal s') I j / φ.G) ≤
      Real.exp (filtrationWeightedVal φ s I j / φ.G) + Real.exp (filtrationWeightedVal φ s' I j / φ.G) := by
  have h := φ.exp_weighted_sum_val_le_sum_exp
    (fun b => bif b then encodedInput (finMulArrowEquiv s s' s.v 0) I E j else encodedInput (finMulArrowEquiv s s' 0 s'.v) I E j)
    (filtrationTensorWeights (s.joinVal s') I E j) le_rfl hG
  simp [← join_encoded_input_eq_add_blocks] at h
  rw [← filtration_val_zero_right_block φ s' hs hj, ← filtration_val_zero_left_block φ s hs' hj]
  exact ((h (encoded_input_ne_zero_of_matrix (fun h0 => hs (Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)).1) hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ => by positivity)).trans_eq (Fintype.sum_bool _)

theorem filtration_val_self_join {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    filtrationWeightedVal φ (s.joinVal s) I j = filtrationWeightedVal φ s I j + φ.g univ * Real.log 2 := by
  have h := equality_extension_val_eq_add_log φ (S := univ) (mem_univ (.inl false)) true (exists_nonzero_filtration_coeff hs hj) (filtrationTensorWeights s I E j (.inl false))
  rw [Fintype.card_bool, Nat.cast_ofNat, presentation_val_eq_encoded_input_val] at h
  rw [← h, filtrationWeightedVal, ← presentation_val_eq_encoded_input_val]
  refine .symm (CombinedTransferPresentation.presentation_val_eq_of_zero_complement φ (.inl false)
    (N' := (filtrationTensorPresentation s I E j).cat (fun _ => true) (mem_univ (.inl false)) true)
    (fun p => bif p.1.2 then (.inl p.1.1.1, .inl p.1.1.2.1, p.1.1.2.2)
      else (.inr p.1.1.1, .inr p.1.1.2.1, p.1.1.2.2)) ?_ ?_ ?_
    ((exists_nonzero_filtration_coeff hs hj).elim fun u hu => ⟨⟨(u, true), .inl rfl⟩, hu⟩) ?_)
  · rintro ⟨r | r, i | i, ω⟩ hu
    on_goal 4 => exact absurd ⟨⟨((r, i, ω), false), .inl rfl⟩, rfl⟩ hu
    on_goal 1 => exact absurd ⟨⟨((r, i, ω), true), .inl rfl⟩, rfl⟩ hu
    all_goals simp [filtrationTensorPresentation, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile]
  on_goal 2 => rintro ⟨⟨⟨r, i, ω⟩, _ | _⟩, _⟩ ⟨⟨⟨r', i', ω'⟩, _ | _⟩, _⟩ ((_ | _) | a) <;>
      simp [filtrationTensorPresentation, CombinedTransferPresentation.cat, filtrationTensorEntry,
        FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile]
  all_goals rintro ⟨⟨_, _ | _⟩, _⟩ <;> rfl

/-- This assigns grade one to the two cross-block endpoint labels used in the triangular comparison and zero elsewhere. -/
private def offDiagonalEntryGrade : BreakpointCoordinate E → FiltrationTensorLabel (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

/-- The weighted value of the block diagonal input is at most the value with the additional upper triangular block. -/
theorem filtration_join_val_le_triangular (s : FiltrationMatrixInput BinaryIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ')
    (hs : (s.joinVal s').v ≠ 0) (hj : #I ≤ j) :
    filtrationWeightedVal φ (s.joinVal s') I j ≤ filtrationWeightedVal φ (s.initialIndicatorProfile u s') I j := by
  refine weighted_val_minimal_grade_le φ offDiagonalEntryGrade 1 (fun x hx => ?_) (fun x => ?_) (encoded_input_ne_zero_of_matrix hs hj) _
  · obtain ⟨r | r, i | i, ω, rfl, h⟩ := exists_input_of_encoded_entry_ne_zero hx <;>
      simp_all [Fintype.sum_sum_type, offDiagonalEntryGrade, filtrationTensorEntry, FiltrationMatrixInput.initialIndicatorProfile]
  by_cases hx : ∃ r i ω, x = filtrationTensorEntry (s.joinVal s') I E j r i ω
  · obtain ⟨r | r, i | i, ω, rfl⟩ := hx <;> rw [encoded_input_apply_tensor_entry, show filtrationTensorEntry (s.joinVal s') I E j _ _ ω =
      filtrationTensorEntry (s.initialIndicatorProfile u s') I E j _ _ ω from rfl, encoded_input_apply_tensor_entry] <;>
      simp [Fintype.sum_sum_type, offDiagonalEntryGrade, filtrationTensorEntry, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile]
  rw [show encodedInput (s.initialIndicatorProfile u s') I E j x = 0 from ?_, show encodedInput (s.joinVal s') I E j x = 0 from ?_,
    ite_self]
    <;> by_contra h
    <;> obtain ⟨r, i, ω, e, -⟩ := exists_input_of_encoded_entry_ne_zero h
    <;> exact hx ⟨r, i, ω, e⟩

end Shukta.TensorValuations.FiltrationValuationLaws

-- @@R6
section
open Finset
namespace Shukta.TensorValuations.FiltrationValuationLaws
open FiltrationTensorPresentations
variable {ρ κ ρ' κ' : Type}

theorem joinVal_input_valid [DecidableEq ρ] [DecidableEq ρ'] {Q : IndexedPartitionFiltration BinaryIndex → Prop} {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) : (s.joinVal s').IsAdmissibleInput Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  exacts [(hs.2 j).imp' .inl fun _ hi => by rintro (_ | _) <;> simp [FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, hi],
    (hs'.2 j).imp' .inr fun _ hi => by rintro (_ | _) <;> simp [FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, hi]]

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ} (φ : FixedIndexTensorValuation (BreakpointCoordinate E))

open Classical in
/-- This gives the coordinatewise integer kernel implementing the row and column operations on filtration tensor labels. -/
private def filtrationMatrixChangeKernel (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    BreakpointCoordinate E → FiltrationTensorLabel ρ' κ' I j → FiltrationTensorLabel ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem prod_matrix_change_kernel_apply {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (p)
    q (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ r i ω m) x :
    ∏ v, filtrationMatrixChangeKernel p q v (x v) (filtrationTensorEntry s I E j r i ω v, if v ∈ baseTower E then m else m₀) =
      ∑ r', if x = filtrationTensorEntry s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : BreakpointCoordinate E))] <;> simp [filtrationMatrixChangeKernel, filtrationTensorEntry, baseTower, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = filtrationTensorEntry s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [filtrationMatrixChangeKernel, filtrationTensorEntry, baseTower, hx]
    · exact fun b _ hb => if_neg fun h => hb (FiltrationTensorCounts.filtration_tensor_entry_injective h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · simp_all
  by_contra hSideCondition
  have statusFlagWeight := fun v => prod_ne_zero_iff.1 hSideCondition v (mem_univ v)
  have ho := statusFlagWeight (.inl false)
  have ht := statusFlagWeight (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [filtrationMatrixChangeKernel, filtrationTensorEntry, baseTower, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · aesop
  · aesop
  · simpa [filtrationMatrixChangeKernel, filtrationTensorEntry, baseTower, hx] using statusFlagWeight (.inr e)

/-- A compatible matrix transformation raises the weighted filtration value by at most the off-target exponent times the log column count. -/
theorem filtration_val_matrix_change_le {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (statusFlagWeight : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    filtrationWeightedVal φ s' I j ≤ filtrationWeightedVal φ s I j + φ.g (baseTower E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  let k (u' : ρ' × κ' × BalancedWindowWord I j) (u : (ρ × κ × BalancedWindowWord I j) × κ') :=
    if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0
  refine ((presentation_val_eq_encoded_input_val φ s').symm.trans_le (presentation_val_le_of_factorized_map (N := (filtrationTensorPresentation s I E j).cat (fun _ => true) source_mem_off_target m₀) (N' := filtrationTensorPresentation s' I E j) (w := fun a => filtrationTensorWeights s I E j (.inl false) a.1) φ
    (.inl false) (filtrationMatrixChangeKernel p q) (fun u' u => k u' u.1) ?_ ?_ (exists_nonzero_filtration_coeff hs' hj) ?_)).trans_eq
    ((equality_extension_val_eq_add_log φ source_mem_off_target m₀ (exists_nonzero_filtration_coeff hs hj) _).trans
      (congrArg (· + φ.g (baseTower E) * Real.log (Fintype.card κ')) (presentation_val_eq_encoded_input_val φ s)))
  · rintro ⟨⟨⟨r, i, ω⟩, m⟩, _⟩ x
    refine (prod_matrix_change_kernel_apply p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × BalancedWindowWord I j, _
    simp [k, Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb
              simp [hb]
  · rintro ⟨r', m', ω'⟩
    let e : ((filtrationTensorPresentation s I E j).cat (fun _ => true) source_mem_off_target m₀).U ≃
        (ρ × κ × BalancedWindowWord I j) × κ' :=
      Equiv.subtypeUnivEquiv fun _ => .inl rfl
    refine Eq.trans ?_ (Equiv.sum_comp e.symm _)
    change (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × BalancedWindowWord I j) × κ',
      (k (r', m', ω') u : ℚ) * (s.v u.1.1 u.1.2.1 : ℚ)
    simp [k, statusFlagWeight, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    grind
  · rintro ⟨r', m', ω'⟩ ⟨⟨⟨r, i, ω⟩, m⟩, _⟩ hk
    simp only [k, ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [filtrationTensorPresentation, CombinedTransferPresentation.cat, filtrationTensorWeights, filtrationTensorEntry, hx] using hb

private theorem card_image_eq_of_relabel_fibers {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  rw [show #(univ.image f) = #(univ.image (f ∘ e)) by classical rw [← image_image, image_univ_equiv], key, key,
    show Setoid.ker (f ∘ e) = Setoid.ker g from Setoid.ext h]

theorem filtration_join_val_renaming (s : FiltrationMatrixInput BinaryIndex ρ κ) (s' : FiltrationMatrixInput BinaryIndex ρ' κ') {g : Equiv.Perm (ConfigSpace BinaryIndex)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    filtrationWeightedVal φ ((s.mapFiltrations (IndexedPartitionFiltration.move g)).joinVal s') I j = filtrationWeightedVal φ (s.joinVal s') I j := by
  have := BalancedWindowWord.nonempty_of_construction hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (filtrationTensorPresentation s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => exists_nonzero_filtration_coeff h hj
  obtain ⟨e, he⟩ := exists_balanced_renaming_equiv hg j
  unfold filtrationWeightedVal
  rw [join_weighted_val_eq_coupled_val φ (s.mapFiltrations (IndexedPartitionFiltration.move g)) s' hj h, join_weighted_val_eq_coupled_val φ s s' hj h]
  have key (Y : ConstraintTerm BinaryIndex) : partitionWordLogCount (Y.move g) I j = partitionWordLogCount Y I j := by
    unfold partitionWordLogCount
    rw [card_image_eq_of_relabel_fibers e (he Y)]
  simp [FiltrationMatrixInput.mapFiltrations, integratedWordEntropy, IndexedPartitionFiltration.move, key]
  refine (ExpansionParameters.coupled_val_eq_of_setoid_equiv _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  exacts [e.injective.eq_iff, he _ a b]

section scaleColAndShift
variable [DecidableEq κ] (s : FiltrationMatrixInput BinaryIndex ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem encoded_input_scale_col_apply (z) :
    encodedInput (s.scaleColAndShift i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * encodedInput s I E j z := by
  simp [encodedInput, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show filtrationTensorEntry (s.scaleColAndShift i a c) I E j r i' ω = filtrationTensorEntry s I E j r i' ω from rfl]
  by_cases hz : z = filtrationTensorEntry s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [FiltrationMatrixInput.scaleColAndShift, filtrationTensorEntry, hi]
  simp_all

private theorem filtration_layer_scale_col_eq (n τ) :
    filtrationTensorLayer (s.scaleColAndShift i a c) I E j n τ = (a : ℚ) ^ sourceColumnCount τ i • filtrationTensorLayer s I E j n τ := by
  funext z
  simp [selectedGradedLayers, Pi.smul_apply, smul_eq_mul]
  · simp only [approx_tensor_pow, encoded_input_scale_col_apply, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    grind

private theorem weighted_count_scale_col_shift (τ) :
    profileWeight (Λ := fun _ => κ ⊕ ρ) (filtrationLabelWeights (s.scaleColAndShift i a c) I E j) τ =
      profileWeight (Λ := fun _ => κ ⊕ ρ) (filtrationLabelWeights s I E j) τ + c * sourceColumnCount τ i := by
  have key i' : ((if i' = i then s.β i' + c else s.β i') - integratedWordEntropy (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - integratedWordEntropy (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    grind
  simp [profileWeight, filtrationLabelWeights, FiltrationMatrixInput.scaleColAndShift, key, sum_add_distrib]

theorem filtration_val_scale_col_shift_eq (ha : a ≠ 0)
    (h : ∀ {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.scaleColAndShift i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    filtrationWeightedVal φ (s.scaleColAndShift i a 1) I j = filtrationWeightedVal φ s I j := by
  have hSideCondition n τ :
      filtrationTensorLayer (s.scaleColAndShift i a 1) I E j n τ ≠ 0 ↔ filtrationTensorLayer s I E j n τ ≠ 0 := by
    rw [filtration_layer_scale_col_eq]
    simp_all
  have key n τ (hp : filtrationTensorLayer s I E j n τ ≠ 0) :
      φ.val (filtrationTensorLayer (s.scaleColAndShift i a 1) I E j n τ) +
        profileWeight (Λ := fun _ => κ ⊕ ρ) (filtrationLabelWeights (s.scaleColAndShift i a 1) I E j) τ =
      φ.val (filtrationTensorLayer s I E j n τ) + profileWeight (Λ := fun _ => κ ⊕ ρ) (filtrationLabelWeights s I E j) τ := by
    let T := filtrationTensorLayer s I E j n τ
    have hs (k : ℕ) : φ.val ((a : ℚ) ^ k • T) = φ.val T - k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 ha)) hp), ih]
        grind
    rw [filtration_layer_scale_col_eq, hs, weighted_count_scale_col_shift]
    ring
  rw [filtrationWeightedVal, filtrationWeightedVal, filtration_weights_eq_label_weights, filtration_weights_eq_label_weights]
  exact le_antisymm
    (weighted_val_le_of_all_layers_le φ _ _ _ _ (encoded_input_ne_zero_of_matrix hs' hj) fun n τ hp =>
      ⟨(hSideCondition n τ).1 hp, (key n τ ((hSideCondition n τ).1 hp)).le⟩)
    (weighted_val_le_of_all_layers_le φ _ _ _ _ (encoded_input_ne_zero_of_matrix hs hj) fun n τ hp =>
      ⟨(hSideCondition n τ).2 hp, (key n τ hp).ge⟩)

end scaleColAndShift
open Filter Topology

theorem tendsto_window_width_zero : Tendsto (fun p => windowLogWidth p.2) filtrationLimitFilter (𝓝 0) := by
  simpa [windowLogWidth, Function.comp_def] using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).sqrt.comp (tendsto_atTop.2 fun j => (eventually_height_pos_word_exponent_ge j).mono fun p hp => hp.2)

theorem tendsto_limit_height_atTop : Tendsto (fun p => (p.1 : ℝ)) filtrationLimitFilter atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

/-- An eventual comparison with width and inverse-height errors yields an inequality between the ultralimits. -/
theorem ultralimit_le_of_vanishing_errors {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f filtrationLimitUltrafilter (𝓝 a))
    (hg : Tendsto g filtrationLimitUltrafilter (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in filtrationLimitFilter, f p ≤ g p + K * windowLogWidth p.2 + K' / p.1) : a ≤ b := by
  have hle := Ultrafilter.of_le filtrationLimitFilter
  have h1 := (hg.add ((tendsto_window_width_zero.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop tendsto_limit_height_atTop |>.mono_left hle)
  exact le_of_tendsto_of_tendsto hf (by simp_all) (hle h)

/-- A two-block exponential bound yields a centered weighted sum estimate with explicit scale mismatch and inverse-height errors. -/
theorem scaled_logsumexp_join_error {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have hRequiredSideCondition : 0 < G := by linarith
  have key {b t : ℝ} (hb : 1 ≤ b) (ht : |t| ≤ K) : Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
    have hWitnessSecondCondition : 0 < b := by linarith
    set x := t / b / G with hx
    have h1 : |x| ≤ 1 := by
      rw [hx, abs_div, abs_div, abs_of_pos hWitnessSecondCondition, abs_of_pos hRequiredSideCondition, div_div, div_le_one (by positivity)]
      nlinarith
    have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
      rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
        (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left hRequiredSideCondition.le hb)) (mul_pos hWitnessSecondCondition hRequiredSideCondition).le)
        (by positivity) (sq_nonneg K)]
    rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
      ring, Real.exp_add, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul ((Real.le_log_iff_exp_le hWitnessSecondCondition).1 (by
          rw [div_le_iff₀ hRequiredSideCondition]
          nlinarith [Real.log_nonneg hb]))
          (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
          (Real.exp_pos _).le hWitnessSecondCondition.le
      _ = b + t / G + b * x ^ 2 := by grind
      _ ≤ _ := by linarith
  have hB : 0 < b + b' := by linarith
  let y := a / G - L * c / G - Real.log (b + b')
  have hy : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    simp [y, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h' := h.trans (add_le_add (key hb ht) (key hb' ht'))
  rw [hy, ← mul_add] at h'
  have h5 := (mul_le_mul_iff_of_pos_left (Real.exp_pos (L * c / G))).1 h'
  have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le
  have h7 : G * ((b + b') * (y + 1) - (b + b') - (t + t') / G - 2 * K ^ 2 / (G * L)) =
      (b + b') * (a - L * (Real.log (b + b') + c)) -
        (t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L) := by
    dsimp [y]
    field_simp
    <;> ring
  rw [← sub_nonpos, ← h7]
  refine mul_nonpos_of_nonneg_of_nonpos hRequiredSideCondition.le ?_
  simp only [add_div, mul_div_assoc]
  linarith [h6.trans h5]

end FiltrationValuationLaws
open Filter Topology FiltrationValuationLaws FiltrationTensorPresentations
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem weighted_val_eq_normalized_add_center [Nonempty ρ] (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) (j : ℕ) (L : ℝ) :
    filtrationWeightedVal φ s I j =
    normalizedFiltrationVal φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + filteredLattice I j) := by
  rw [normalizedFiltrationVal, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : FiltrationLimitFamily F I E)

private theorem FiltrationLimitFamily.limit_degree_eq_zero_of_empty_rows [IsEmpty ρ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    Φ.q s = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (Φ.tendsto_normalized_val_to_limit hs) tendsto_const_nhds (.of_forall fun _ => by simp [normalizedFiltrationVal])

private theorem FiltrationLimitFamily.q_le_of_val_le {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
    (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) (hc : Fintype.card ρ' = Fintype.card ρ) (K : ℝ)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 ∧ #I ≤ p.2 → Nonempty ρ → filtrationWeightedVal (Φ.Φ p) s' I p.2 ≤ filtrationWeightedVal (Φ.Φ p) s I p.2 + K * windowLogWidth p.2) :
    Φ.q s' ≤ Φ.q s := by
  refine ultralimit_le_of_vanishing_errors (Φ.tendsto_normalized_val_to_limit hs') (Φ.tendsto_normalized_val_to_limit hs) (Fintype.card ρ * K) 0 ?_
  filter_upwards [eventually_height_pos_word_exponent_ge #I] with p hp
  unfold normalizedFiltrationVal
  rw [hc, zero_div, add_zero, mul_assoc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h p hp hρ
    nlinarith

private theorem FiltrationLimitFamily.q_eq_of_val_eq {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
    (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 ∧ #I ≤ p.2 → Nonempty ρ → filtrationWeightedVal (Φ.Φ p) s' I p.2 = filtrationWeightedVal (Φ.Φ p) s I p.2) :
    Φ.q s' = Φ.q s := by
  refine le_antisymm (Φ.q_le_of_val_le hs hs' hc 0 fun p hp hn => ?_)
    (Φ.q_le_of_val_le hs' hs hc.symm 0 fun p hp hn => ?_)
  · simpa using (h p hp hn).le
  · have : Nonempty ρ := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos (α := ρ'))
    simpa using (h p hp this).ge

private theorem FiltrationLimitFamily.limit_join_add_of_empty_rows {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
    (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.joinVal s') = Φ.q s + Φ.q s' := by
  rcases h with hρ | hρ
  · rw [Φ.limit_degree_eq_zero_of_empty_rows hs, zero_add]
    exact Φ.q_eq_of_val_eq hs' (joinVal_input_valid hs hs') (by simp) fun p hp _ => by
      rw [← filtration_val_zero_left_block _ s (admissible_matrix_ne_zero hs') hp.2, ← Subsingleton.elim s.v 0]
      rfl
  · rw [Φ.limit_degree_eq_zero_of_empty_rows hs', add_zero]
    exact Φ.q_eq_of_val_eq hs (joinVal_input_valid hs hs') (by simp) fun p hp _ => by
      rw [← filtration_val_zero_right_block _ s' (admissible_matrix_ne_zero hs) hp.2, ← Subsingleton.elim s'.v 0]
      rfl

end aux

namespace FiltrationLimitFamily
variable (Φ : FiltrationLimitFamily F I E)

private theorem family_has_breakpoint_exponents (p : ℕ × ℕ) :
    HasBreakpointExponents (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  rw [Φ.local_size_eq, Flat.flat_growth_eq_perimeter]

theorem full_exponent_eq_scale {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  rw [family_has_breakpoint_exponents Φ p _ (mem_univ _), Φ.scale_eq_breakpoint_spread p hp,
    family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter]
  congr 1
  aesop

theorem exists_family_scale_width_bounds (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, (∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * windowLogWidth p.2) ∧
      ∀ p : ℕ × ℕ, (Φ.Φ p).g (baseTower E) ≤ K * windowLogWidth p.2 := by
  obtain ⟨n, e, he⟩ := exists_filtration_representation hE
  refine ⟨e (Fin.last n), fun p hp => ⟨?_, ?_⟩, fun p => (family_has_breakpoint_exponents Φ p).off_target_exponent_le he⟩
  · rw [Φ.scale_eq_breakpoint_spread p hp]
    exact breakpoint_height_le_spread E p.2 p.1.cast_nonneg
  · rw [← full_exponent_eq_scale Φ hp]
    exact (family_has_breakpoint_exponents Φ p).full_breakpoint_exponent_le he (Nat.cast_pos.2 hp)

theorem limit_degree_matrix_mono : IsDegreeMonotoneUnderMatrixChange I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' statusFlagWeight hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.limit_degree_eq_zero_of_empty_rows hs', Φ.limit_degree_eq_zero_of_empty_rows hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, -, hK₀⟩ := exists_family_scale_width_bounds Φ (hs.1 (hs.2 (Classical.arbitrary _)).choose).2.2.1
  exact Φ.q_le_of_val_le hs hs' hc (K₀ * Real.log (Fintype.card κ')) fun n hp _ =>
    (filtration_val_matrix_change_le (Φ.Φ n) p q statusFlagWeight hq (admissible_matrix_ne_zero hs) (admissible_matrix_ne_zero hs') hp.2).trans
      (by nlinarith [hK₀ n, Real.log_natCast_nonneg (Fintype.card κ')])

theorem limit_degree_triangular_bound : HasTriangularDegreeBound I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  exact Φ.q_le_of_val_le hb (joinVal_input_valid hs hs') rfl 0 fun p hp _ =>
    (filtration_join_val_le_triangular (Φ.Φ p) s u s' (admissible_matrix_ne_zero (joinVal_input_valid hs hs')) hp.2).trans (by simp)

theorem limit_degree_block_renaming : IsBlockRenamingInvariant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  refine Φ.q_eq_of_val_eq (joinVal_input_valid hs hs') (joinVal_input_valid ⟨fun i => prime_local_data_renaming (hs.1 i) hg, hs.2⟩ hs') rfl fun p hp hn => filtration_join_val_renaming _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (admissible_matrix_ne_zero hs), .inr (admissible_matrix_ne_zero hs')]

theorem limit_degree_join_subadditive : IsDegreeJoinSubadditive I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  cases isEmpty_or_nonempty ρ <;> cases isEmpty_or_nonempty ρ' <;> try exact (Φ.limit_join_add_of_empty_rows hs hs' (by tauto)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC, -⟩ := exists_family_scale_width_bounds Φ (hs.1 (hs.2 (Classical.arbitrary _)).choose).2.2.1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine ultralimit_le_of_vanishing_errors (Φ.tendsto_normalized_val_to_limit (joinVal_input_valid hs hs'))
    ((Φ.tendsto_normalized_val_to_limit hs).add (Φ.tendsto_normalized_val_to_limit hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_height_pos_word_exponent_ge #I, hK, hK', tendsto_limit_height_atTop.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hScaleLowerOrMembership, hScaleUpper⟩ := hC p hp.1
  have hPointwiseFormula :=
    exp_filtration_join_val_le_sum (Φ.Φ p) (admissible_matrix_ne_zero hs) (admissible_matrix_ne_zero hs') hp.2 (hL.trans_le hScaleLowerOrMembership)
  rw [weighted_val_eq_normalized_add_center _ s _ p.1, weighted_val_eq_normalized_add_center _ s' _ p.1] at hPointwiseFormula
  have key := scaled_logsumexp_join_error hL hScaleLowerOrMembership hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) hPointwiseFormula
  rw [normalizedFiltrationVal, Fintype.card_sum, Nat.cast_add]
  nlinarith

theorem limit_degree_self_join : IsDegreeSelfJoinHomogeneous I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.limit_degree_join_subadditive s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.limit_join_add_of_empty_rows hs hs (.inl hρ), two_mul]
  refine ultralimit_le_of_vanishing_errors ((Φ.tendsto_normalized_val_to_limit hs).const_mul 2) (Φ.tendsto_normalized_val_to_limit (joinVal_input_valid hs hs)) 0 0 ?_
  filter_upwards [eventually_height_pos_word_exponent_ge #I] with p hp
  have hd := filtration_val_self_join (Φ.Φ p) (admissible_matrix_ne_zero hs) hp.2
  rw [full_exponent_eq_scale Φ hp.1] at hd
  dsimp only [filtrationWeightedVal] at hd
  rw [normalizedFiltrationVal, normalizedFiltrationVal, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have hG : (p.1 : ℝ) ≤ (Φ.Φ p).G := by
    rw [Φ.scale_eq_breakpoint_spread p hp.1]
    exact breakpoint_height_le_spread E p.2 p.1.cast_nonneg
  nlinarith [hG,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem limit_degree_prime_scale_invariant {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : IsPrimeScaleShiftInvariant I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact Φ.q_eq_of_val_eq hs hs' rfl fun p hp _ => filtration_val_scale_col_shift_eq _ s i ℓ (by simpa)
    (fun T hT => by bound) (admissible_matrix_ne_zero hs) (admissible_matrix_ne_zero hs') hp.2

end FiltrationLimitFamily
end Shukta.TensorValuations
end
end
end
end
-- @@END
end

section
section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

open HasSpliceSupportBounds in
theorem FiltrationLimitFamily.limit_degree_disjoint_context (Φ : FiltrationLimitFamily F I E) : IsDisjointContextInvariant I E Φ.q := by
  intro ρ κ R Q _ _ _ _ _ _ s s' M N x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ N = I ∧ Disjoint K N ∧ M ⊆ K :=
    ⟨I \ N, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  refine sub_eq_zero.1 (tendsto_nhds_unique (Tendsto.sub (Φ.tendsto_normalized_val_to_limit (FiltrationValuationLaws.joinVal_input_valid
    ⟨fun i ↦ prime_local_data_add (hs.1 i) hx', hs.2⟩ hs')) (Φ.tendsto_normalized_val_to_limit
    (FiltrationValuationLaws.joinVal_input_valid hs hs'))) (Tendsto.mono_left ?_ (Ultrafilter.of_le filtrationLimitFilter)))
  open FiltrationTensorPresentations Fintype Nat in
  rcases isEmpty_or_nonempty (ρ ⊕ R) with hr | ⟨r | r⟩
  · exact tendsto_const_nhds.congr fun p ↦ by simp [normalizedFiltrationVal]
  all_goals
  have hSideCondition : ∀ j, #(K ∪ N) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (filtrationTensorPresentation s' (K ∪ N) E j).c u ≠ 0 := fun j hj ↦ by
    first
    | obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp_all⟩
    | obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr (FiltrationValuationLaws.exists_nonzero_filtration_coeff (fun h0 ↦ by simpa [h0] using hi r) hj)
  have key : ∀ {c a a' b b' m X e e' : ℝ}, 0 ≤ c → a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖c * (a - X) - c * (b - X)‖ ≤ c * (e + e') := by
    rintro c a _ b _ m X e e' hc rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hc, sub_sub_sub_cancel_right]
    gcongr
    grind
  have hB p : HasBreakpointExponents (Φ.Φ p) p.2 p.1 := fun S h ↦ have : Nonempty S := ⟨⟨_, h⟩⟩; (Φ.local_size_eq p S).trans (F.flat_growth_eq_perimeter _)
  have hI i := isSupportedFiltration_mono (h i) hK'
  obtain ⟨A, A', ha⟩ := coupled_val_add_disjoint_error (ρ := ρ) hK hs.1 hx' hI h'
  obtain ⟨B, B', hb⟩ := coupled_val_add_disjoint_error (ρ := ρ) hK hs.1
    ⟨(PartitionFiltrationRays.zero_filtration_supported_valid ∅).1, IndexedPartitionFiltration.isSupported_zeroFiltration,
      hx'.2.2.1, fun s t hs hst _ ↦ by grind [zeroFiltration_apply]⟩
    hI IndexedPartitionFiltration.isSupported_zeroFiltration
  simp only [(PartitionFiltrationRays.zero_filtration_add_identities _).1] at hb
  have hc := ((tendsto_filtration_context_error_zero A A').add (tendsto_filtration_context_error_zero B B')).const_mul
    (card (ρ ⊕ R) : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_height_pos_word_exponent_ge (#(K ∪ N) + 1)] with ⟨L, j⟩ ⟨hL, hj⟩
  have hj' := Nat.le_of_succ_le hj
  exact key (by positivity) (join_weighted_val_eq_coupled_val _ (s.mapFiltrations fun x ↦ x.add x') s' hj' (hSideCondition _ hj'))
    (join_weighted_val_eq_coupled_val _ s s' hj' (hSideCondition _ hj'))
    (ha j L _ s.β hj (cast_pos.2 hL) (hB _)) (hb j L _ s.β hj (cast_pos.2 hL) (hB _))

end Shukta.TensorValuations
namespace Shukta.TensorValuations.FiltrationTransportLimits
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}

theorem eventually_height_two_and_window_card : ∀ᶠ p in filtrationLimitFilter, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [filtrationLimitFilter, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  simp_all

theorem tendsto_limit_height_atTop : Tendsto (fun p ↦ (p.1 : ℝ)) filtrationLimitFilter atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem filtration_ultrafilter_le_filter : (filtrationLimitUltrafilter : Filter (ℕ × ℕ)) ≤ filtrationLimitFilter := Ultrafilter.of_le _

theorem tendsto_const_div_limit_height K :
    Tendsto (fun p : ℕ × ℕ ↦ K / (p.1 : ℝ)) filtrationLimitUltrafilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_limit_height_atTop.mono_left filtration_ultrafilter_le_filter)

omit [Fintype ρ] [Fintype κ] in
theorem admissible_input_with_shifts {s : FiltrationMatrixInput BinaryIndex ρ κ} {Q} (hs : s.IsAdmissibleInput Q) β :
    (s.withShifts β).IsAdmissibleInput Q := hs

theorem integral_selected_graded_layer {V} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T} (hT : Integral T) n τ : Integral (selectedGradedLayers c T n τ) := fun z ↦ by
  unfold selectedGradedLayers
  split_ifs
  exacts [hT.approx_tensor_pow n z, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem normalized_val_eq_zero_of_empty_rows [IsEmpty ρ] (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) j
    (L : ℝ) : normalizedFiltrationVal φ s I j L = 0 := by
  simp [normalizedFiltrationVal]

theorem normalized_val_mono_on_integral {φ ψ : FixedIndexTensorValuation (BreakpointCoordinate E)} {s : FiltrationMatrixInput BinaryIndex ρ κ} {Q : IndexedPartitionFiltration BinaryIndex → Prop}
    (hs : s.IsAdmissibleInput Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : normalizedFiltrationVal φ s I j L ≤ normalizedFiltrationVal ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [normalizedFiltrationVal]
  unfold normalizedFiltrationVal
  gcongr
  exact φ.weighted_val_mono_of_slice_comparison ψ (encoded_input_ne_zero_of_admissible hs hj) _ fun n τ hp ↦
    h _ (integral_selected_graded_layer _ (integral_filtration_encoded_input s j) n τ) hp

theorem filtration_label_weight_count_sum (s : FiltrationMatrixInput BinaryIndex ρ κ) j τ :
    profileWeight (Λ := fun _ ↦ κ ⊕ ρ) (filtrationLabelWeights s I E j) τ =
      ∑ i, sourceColumnCount τ i * s.β i - ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j := by
  simp [profileWeight, filtrationLabelWeights, mul_sub, mul_comm]

/-- This normalizes the layer value per tensor power after subtracting filtration entropy and the height-dependent baseline. -/
def normalizedLayerVal (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) I j L n
    τ :=
  (φ.val (filtrationTensorLayer s I E j n τ) - ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + filteredLattice I j)

/-- The normalized layer value plus its affine shift contribution is bounded by the normalized value of the shifted input. -/
theorem layer_affine_val_le_normalized_val φ (s : FiltrationMatrixInput BinaryIndex ρ κ) {j n} L
    {τ} (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    Fintype.card ρ * (normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * s.β i) ≤
      normalizedFiltrationVal φ s I j L := by
  have key := φ.graded_val_add_weight_le_mul_sup _ (filtrationLabelWeights s I E j) _ n τ h
  rw [filtration_label_weight_count_sum] at key
  unfold normalizedFiltrationVal normalizedLayerVal
  rw [filtration_weights_eq_label_weights]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by simp_all)]
  linarith

/-- A positive-power nonzero layer reaches the normalized filtration value up to the stated inverse-height error. -/
structure IsNearMaximalLayer (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : filtrationTensorLayer s I E j n τ ≠ 0
  top : normalizedFiltrationVal φ s I j L ≤
    Fintype.card ρ * (normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * s.β i + 1 / L)

open Real in
/-- A sufficiently large tensor power admits a near-maximal nonzero layer and makes the logarithmic count overhead small per power. -/
theorem exists_near_maximal_large_layer [Nonempty ρ] (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {Q : IndexedPartitionFiltration BinaryIndex → Prop} (hs : s.IsAdmissibleInput Q) {j} (hj : #I ≤ j) {L} (hL : 0 < L) C :
    ∃ n τ, IsNearMaximalLayer φ s I j L n τ ∧ C * log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := TensorPowerApproximations.exists_log_cost_lt_linear_budget
    (max C (φ.G * ∑ _v : BreakpointCoordinate E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, hSideCondition, ht⟩ := φ.exists_common_top_time (fun _ a ↦ a.1) (filtrationLabelWeights s I E j) (encoded_input_ne_zero_of_admissible hs hj) n
  rw [filtration_label_weight_count_sum] at ht
  refine ⟨n, τ, ⟨hn, hSideCondition, ?_⟩, ?_⟩
  · unfold normalizedFiltrationVal normalizedLayerVal
    rw [filtration_weights_eq_label_weights]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by simp_all)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) (by bound)).trans (hl n le_rfl)]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) (by bound)).trans (hl n le_rfl)]

/-- The count array is supported on nonzero matrix entries and has the row and column marginals of the grade profile. -/
structure IsSupportedCountCoupling (v : Matrix ρ κ ℤ) (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = matrixRowSupportCount τ r
  col : ∀ i, ∑ r, π r i = sourceColumnCount τ i

open FiltrationTensorCounts in
theorem exists_coupling_of_nonzero_layer {s : FiltrationMatrixInput BinaryIndex ρ κ} {j n : ℕ} {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ}
    (h : filtrationTensorLayer s I E j n τ ≠ 0) : ∃ π, IsSupportedCountCoupling s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := exists_supported_word_of_layer_ne_zero h
  exact ⟨indexedPairingMatrix r i, fun a c h0 ↦
    joint_count_eq_zero_iff.2 fun k ha hc ↦ ho.ne k (by simp_all),
    fun a ↦ (sum_joint_count_over_columns r i a).trans (congrFun ho.row a),
    fun c ↦ (sum_joint_count_over_rows r i c).trans (congrFun ho.localFiltrationBoxDefect c)⟩

/-- This divides the joint count array by the word length to form empirical real weights. -/
def normalizeJointCounts (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i ↦ π r i / n

variable {s : FiltrationMatrixInput BinaryIndex ρ κ} {j n : ℕ} {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

theorem IsSupportedCountCoupling.normalized_counts_is_distribution (h : IsSupportedCountCoupling s.v τ π) (hn : 0 < n)
    (h0 : filtrationTensorLayer s I E j n τ ≠ 0) : IsSupportedMatrixDistribution s.v (normalizeJointCounts π n) where
  nonneg r i := by unfold normalizeJointCounts
                   positivity
  supp r i h' := by simp [normalizeJointCounts, h.supp _ _ h']
  total := by
    classical
    simp only [normalizeJointCounts, h.row, ← sum_div, ← Nat.cast_sum, (layer_endpoint_counts_sum_eq h0).2]
    field_simp


theorem IsNearMaximalLayer.normalized_layer_val_lower [Nonempty ρ] {φ : FixedIndexTensorValuation (BreakpointCoordinate E)} {j n L K τ}
    (h : IsNearMaximalLayer φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ normalizedFiltrationVal φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ normalizedLayerVal φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_coupling_of_nonzero_layer h.ne
  have hβ := (hπ.normalized_counts_is_distribution h.pos h.ne).weighted_column_sum_le_sum_abs s.β
  simp [normalizeJointCounts, ← sum_div, ← Nat.cast_sum, hπ.col] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

open Fintype in
/-- A limit of near-maximal layers provides a supported transport weight whose column masses form a subgradient. -/
theorem exists_transport_subgradient [Nonempty ρ] (F : Flat) (hs : s.IsAdmissibleInput (PrimeLocalData I E))
    (Φ : ℕ × ℕ → FixedIndexTensorValuation (BreakpointCoordinate E))
    (hΦ : ∀ p {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (placeTensor T (breakpointPositions E p.2 p.1)))
    (J : FiltrationFunctional BinaryIndex)
    (shift_scale_tendsto_atTop : ∀ β, Tendsto (fun p ↦ normalizedFiltrationVal (Φ p) (s.withShifts β) I p.2 p.1) filtrationLimitUltrafilter (𝓝 (J (s.withShifts β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → BreakpointCoordinate E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in filtrationLimitUltrafilter, IsNearMaximalLayer (Φ p) s I p.2 p.1 (n p) (τ p) ∧ IsSupportedCountCoupling s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsTransportWeight s.v (fun i ↦ ∑ r, w r i) w ∧ IsSubgradientAt J s (fun i ↦ ∑ r, w r i) ∧
      Tendsto (fun p ↦ card ρ * (weightedLogEntropy s.v (normalizeJointCounts (π p) (n p)) -
        rowMarginalEntropy (normalizeJointCounts (π p) (n p)))) filtrationLimitUltrafilter
        (𝓝 (weightedLogEntropy s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := filtration_layer_val_le_entropy hs
  have hs0 : Tendsto (fun p ↦ normalizedFiltrationVal (Φ p) s I p.2 p.1) filtrationLimitUltrafilter (𝓝 (J s)) := by bound
  refine (exists_transport_limit_of_entropy_gap (π := fun p ↦ normalizeJointCounts (π p) (n p))
    (K := K + |1 - J s| + ∑ i, |s.β i| + 1) filtrationLimitUltrafilter (tendsto_limit_height_atTop.mono_left filtration_ultrafilter_le_filter) ?_).elim
    fun w ⟨hw, hcol, hA⟩ ↦ ⟨w, hw, fun β ↦ ?_, hA⟩
  · filter_upwards [h, filtration_ultrafilter_le_filter (eventually_height_two_and_window_card (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hPrimeIdealWitness
    have h1 := ht.normalized_layer_val_lower (K := 1 - J s) (by linarith) (by linarith)
    refine ⟨hπ.normalized_counts_is_distribution ht.pos ht.ne, le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 ht.pos)⟩
    rw [normalizedLayerVal, le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.2 ht.pos)] at h1
    simp only [rowMarginalEntropy, normalizeJointCounts, ← sum_div, ← Nat.cast_sum, hπ.row]
    linarith [hK F p.2 (n p) p.1 (τ p) hj (by linarith) ht.pos ht.ne, hΦ p _ (integral_selected_graded_layer _ (integral_filtration_encoded_input s p.2) _ _) ht.ne]
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ ↦ (hcol i).mul_const (β i - s.β i))).sub
    (tendsto_const_div_limit_height (card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (shift_scale_tendsto_atTop β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp [normalizeJointCounts, ← sum_div, ← Nat.cast_sum, hπ.col, mul_sub, mul_assoc, ← mul_sum]
  linarith [show _ * (normalizedLayerVal (Φ p) s I p.2 p.1 (n p) (τ p) + ∑ i, _ / _ * β i) ≤ _ from
    layer_affine_val_le_normalized_val (Φ p) (s.withShifts β) p.1 ht.pos ht.ne, ht.top, mul_one_div (card ρ : ℝ) p.1]

open Fintype in
/-- Near-maximal layers admit supported count couplings that control the centered prime gaps by conditional weighted entropy and inverse-height error. -/
theorem exists_layer_coupling_prime_gap_bound [Nonempty ρ] (C : MinimalFlatValuationData) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ normalizedFiltrationVal (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L →
      ∃ n τ π, IsNearMaximalLayer (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L n τ ∧ IsSupportedCountCoupling s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → FixedIndexTensorValuation (BreakpointCoordinate E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (BreakpointCoordinate E → Fin n → FiltrationTensorLabel ρ κ I j) → ℚ,
            (ψ ℓ).val T = stabilizedPadicTensorValue C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (breakpointPositions E j L)) T (breakpointPositions E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (normalizedFiltrationVal (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L -
            normalizedFiltrationVal (ψ ℓ) s I j L) ≤
            card ρ * (weightedLogEntropy s.v (normalizeJointCounts π n) - rowMarginalEntropy (normalizeJointCounts π n)) +
              card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := exists_layer_prime_defect_bound C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 ↦ ?_⟩
  obtain ⟨n, τ, ht, log_node_abs_le_sq⟩ := exists_near_maximal_large_layer (L := L) (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) hs hj
    (by linarith) K
  have hn := ht.pos
  have hD := ht.normalized_layer_val_lower (by linarith) h0
  rw [normalizedLayerVal, fixed_index_valuation_val, le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.2 hn)] at hD
  obtain ⟨π, h1, h2, h3, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  refine ⟨n, τ, π, ht, ⟨h1, h2, h3⟩, fun P ψ hP hψ ↦ ?_⟩
  simp only [rowMarginalEntropy, weightedLogEntropy, normalizeJointCounts, ← sum_div, ← Nat.cast_sum, h2]
  refine le_trans ?_ ((add_le_add_right (mul_le_mul_of_nonneg_left (hd P hP) (by positivity : (0 : ℝ) ≤ card ρ / n))
    (card ρ / L * ∑ ℓ ∈ P, Real.log ℓ)).trans ?_)
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ℓ hℓ ↦ (mul_le_mul_of_nonneg_left (sub_le_sub ht.top
      (layer_affine_val_le_normalized_val (ψ ℓ) s L ht.pos ht.ne)) (Real.log_natCast_nonneg ℓ)).trans_eq ?_
    simp [normalizedLayerVal, hψ ℓ hℓ]
    ring
  grw [log_node_abs_le_sq]
  exact le_of_eq (by field_simp; ring)

end Shukta.TensorValuations.FiltrationTransportLimits
end
end
end
end
