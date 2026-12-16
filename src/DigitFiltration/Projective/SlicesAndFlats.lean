module

public import DigitFiltration.Projective.StarNormBounds
public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.DivisorGeneration
public import PolynomialFiltration.GradedSaturation
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Equivariance.RayEquivalence
public import RankedSubspace.FilteredSymmetries
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Probability.FreshBlockSampling
public import ShuktaDegree.Nodes.GridMidpointEstimates

/-! Bounds ranks of polynomial preimages through common filtration slices and constructs flat cones from compatible opposite families. -/

section
@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta.PolynomialFiltrations
namespace FiltrationRankBounds
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_action_mem_const_product (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (coordinateProduct fun _ : ι ↦ S).1) :
    generated_subspace_action M.W t x ∈ (coordinateProduct fun _ : κ ↦ S).1 := by
  refine (mem_coordinate_product_iff _ _).2 fun j ↦ ?_
  rw [show (fun _ : Unit ↦ generated_subspace_action M.W t x j) = ∑ i, t j i • fun _ : Unit ↦ x i by
    funext; simp [generated_subspace_action_apply, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((mem_coordinate_product_iff _ _).1 hx i)


theorem subspace_rank_matrix_map_le (t : Matrix κ ι K) A : subspaceRank (M := M) (A.map t) ≤ subspaceRank A := by
  linarith [rank_eq_matrix_image_add_kernel t A, subspace_rank_nonneg (A ⊓ pullbackTensorValuation t ⊥)]

/-- Bounds the source rank when its matrix image is contained in the join of two target subspaces. -/
theorem rank_le_of_map_le_sup t {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    subspaceRank A ≤ subspaceRank (M := M) (A ⊓ Z.pullbackTensorValuation t) + subspaceRank B := by
  have h₂ := rank_eq_matrix_image_add_kernel t (A ⊓ Z.pullbackTensorValuation t)
  rw [subspace_inf_pullback_map, inf_assoc, inf_eq_right.2 (subspace_pullback_mono t bot_le)] at h₂
  linarith [rank_eq_matrix_image_add_kernel t A, subspace_rank_modular (A.map t) Z, subspace_rank_modular B Z, subspace_rank_nonneg (B ⊓ Z),
    subspace_rank_mono (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

open HasMatrixSplitGain in
theorem row_filtration_le_of_row_smul {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) e : coordinateProductFamily g A e ≤ coordinateProductFamily g' A e := by
  have hl : rowLinearPolynomial g 0 = C c * rowLinearPolynomial g' 0 := by
    simp only [rowLinearPolynomial, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := map_binary_basis_le_of_divisibility g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir ↦ hA hir) fun i hi ↦ ⟨C c ^ i * rowLinearPolynomial g 1 ^ (e - 1 - i), degree_lt_of_natDegree_lt ?_, ?_⟩
  · rwa [polynomial_linear_map_matrix_id, subspace_map_one] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact row_linear_polynomial_pow_degree_le g 1 _
  · rw [LinearMap.id_apply, binaryFormBasisPolynomial, hl, mul_pow, id]; ring

theorem rank_le_sum_evaluation_ranks {a : GradedSubspaceFamily M} {p} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e) ≤ a e) e :
    subspaceRank (a e) ≤ ∑ r ∈ Finset.range e, subspaceRank (M := M) ((a (r + 1)).map (homogeneousEvaluationMatrix p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, subspace_rank_bot]
  | succ e ih =>
    have hk : a (e + 1) ⊓ pullbackTensorValuation (homogeneousEvaluationMatrix p (e + 1)) ⊥ =
        (pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e) (a (e + 1))).map (linearPolynomialMulMatrix p.2 (-p.1) e) := by
      rw [pullback_bot_homogeneous_evaluation hp, inf_comm, ← subspace_inf_pullback_map, top_inf_eq]
    have h₁ := rank_eq_matrix_image_add_kernel (homogeneousEvaluationMatrix p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [subspace_rank_matrix_map_le (linearPolynomialMulMatrix p.2 (-p.1) e) (pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e) (a (e + 1))),
      subspace_rank_mono (h e)]

theorem evaluation_mul_polynomial_mul_matrix s {q : K[X]} {e e'} (h : e + q.natDegree ≤ e') :
    homogeneousEvaluationMatrix (s, 1) e' * polynomialMulMatrix q e e' = q.eval s • homogeneousEvaluationMatrix (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, homogeneousEvaluationMatrix, polynomialMulMatrix, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : DivisorFiltrationData M k)

/-- Multiplies the specified powers of the first row polynomials in the configuration. -/
def rowPolynomialProduct (i : ℕ) : K[X] := ∏ v, rowLinearPolynomial (D.g v) 0 ^ i

theorem nat_degree_prod_row_powers_le s i : (∏ v ∈ s, rowLinearPolynomial (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ HasMatrixSplitGain.row_linear_polynomial_pow_degree_le (D.g v) 0 i

theorem nat_degree_row_product_le (i : ℕ) : (rowPolynomialProduct D i).natDegree ≤ k * i := by
  simpa [rowPolynomialProduct] using nat_degree_prod_row_powers_le D Finset.univ i

/-- Forms a polynomial multiplication preimage of the common row constraint intersected with a constant subspace product. -/
def rowPolynomialPreimage (S : M.Sub Unit) (i : ℕ) : GradedSubspaceFamily M := fun e ↦
  (D.divisorConstrainedLevel (k * i + e) ⊓ coordinateProduct fun _ ↦ S).pullbackTensorValuation (polynomialMulMatrix (rowPolynomialProduct D i) e (k * i + e))

open HasMatrixSplitGain Finset in
/-- Membership in every shifted row constraint and the constant subspace product implies membership in the polynomial preimage. -/
theorem mem_row_preimage_of_mem_steps {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (coordinateProduct fun _ ↦ S).1)
    (hx : ∀ v, x ∈ (coordinateProductFamily (D.g v) (fun r ↦ (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (rowPolynomialPreimage D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, matrix_action_mem_const_product _ hS⟩
  rw [DivisorFiltrationData.divisorConstrainedLevel, ← inf_univ_eq_iInf, coe_subspace_finset_inf, inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := map_binary_basis_le_of_divisibility (D.g v) (D.det v)
    (A := fun r ↦ (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ ↦ (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (rowPolynomialProduct D i)) (e := e) (e' := k * i + e) (fun r ↦ i + r)
    (fun r j hj ↦ (D.z v).anti (by gcongr))
    fun r hr ↦ ⟨(∏ w ∈ univ.erase v, rowLinearPolynomial (D.g w) 0 ^ i) * rowLinearPolynomial (D.g v) 1 ^ (e - 1 - r),
      degree_lt_of_natDegree_lt ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (nat_degree_prod_row_powers_le D _ i)
      (row_linear_polynomial_pow_degree_le (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, rowPolynomialProduct, ← mul_prod_erase _ _ (mem_univ v), binaryFormBasisPolynomial,
      pow_add]; ring

open HasMatrixSplitGain in
private theorem polynomial_mul_matrix_mul_of_size_add_deg_le {u v : K[X]} {e e'} e'' (h : e + u.natDegree ≤ e') :
    polynomialMulMatrix v e' e'' * polynomialMulMatrix u e e' = polynomialMulMatrix (v * u) e e'' := by
  rw [polynomial_mul_matrix_eq_linear_map, polynomial_mul_matrix_eq_linear_map, polynomial_mul_matrix_eq_linear_map,
    polynomial_matrix_mul_eq_comp _ _ _ fun i hi ↦ polynomial_mul_degree_lt_of_bound le_rfl (polynomial_X_pow_degree_lt hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem exists_off_divisor_nonvanishing_form : ∃ s : K, ∀ v, (rowLinearPolynomial (D.g v) 0).eval s ≠ 0 := by
  have hSideCondition : ∏ v, rowLinearPolynomial (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ statusFlagWeight ↦ D.det v (by
    have h₀ := congrArg (coeff · 0) statusFlagWeight
    have h₁ := congrArg (coeff · 1) statusFlagWeight
    simp [rowLinearPolynomial] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact hSideCondition (funext fun s ↦ by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

open SaturatedGradedFamily Finset in
/-- Bounds the polynomial preimage rank by a sum of ranks associated with the specified nonzero direction. -/
theorem rank_row_preimage_le_sum_steps (S : M.Sub Unit) (i : ℕ) {p} (hp : p ≠ 0) e :
    subspaceRank (rowPolynomialPreimage D S i e) ≤ ∑ r ∈ range e, subspaceRank (M := M) (S ⊓ (D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_off_divisor_nonvanishing_form D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (rowPolynomialProduct D i).eval s ≠ 0 := by simp [rowPolynomialProduct, eval_prod, prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.IsOffDivisor (-s, -1) := ⟨by simp,
    fun v statusFlagWeight ↦ hs v (by
      simp only [DivisorFiltrationData.windowLogLinearForm] at statusFlagWeight
      simp [rowLinearPolynomial]
      linear_combination -statusFlagWeight)⟩
  have hContractionStep : ∀ e, (rowPolynomialPreimage D S i (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix 1 (-s) e) ≤ rowPolynomialPreimage D S i e := fun e ↦ by
    have hc : polynomialMulMatrix (rowPolynomialProduct D i) (e + 1) (k * i + e + 1) * linearPolynomialMulMatrix 1 (-s) e =
        linearPolynomialMulMatrix 1 (-s) (k * i + e) * polynomialMulMatrix (rowPolynomialProduct D i) e (k * i + e) := by
      rw [linear_mul_matrix_eq_polynomial_mul, linear_mul_matrix_eq_polynomial_mul,
        polynomial_mul_matrix_mul_of_size_add_deg_le _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        polynomial_mul_matrix_mul_of_size_add_deg_le _ (by linarith [nat_degree_row_product_le D i]), mul_comm (rowPolynomialProduct D i)]
    rw [rowPolynomialPreimage, rowPolynomialPreimage, ← add_assoc, subspace_pullback_pullback_eq_mul, hc, ← subspace_pullback_pullback_eq_mul, subspace_pullback_inf,
      D.divisor_level_comap_off_divisor hoff,
      GradedSubspaceFamily.const_graded_family_saturated S 1 (-s) (k * i + e) fun h ↦ one_ne_zero (congrArg Prod.fst h)]
  refine (rank_le_sum_evaluation_ranks hq hContractionStep e).trans (sum_le_sum fun r _ ↦ ?_)
  set n := k * i + (r + 1) with hn
  set b : SaturatedGradedFamily M := (D.saturatedDivisorFamily n).meet_closed (const S)
  have rayClassCharacterData : (rowPolynomialPreimage D S i (r + 1)).map (homogeneousEvaluationMatrix (s, 1) (r + 1)) ≤ b.evaluationFiber (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e ↦ (b.b e).map (homogeneousEvaluationMatrix (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (generated_subspace_action M.W (homogeneousEvaluationMatrix (s, 1) (r + 1)) f), ← generated_subspace_action_smul_apply,
      ← evaluation_mul_polynomial_mul_matrix s (by linarith [nat_degree_row_product_le D i] : r + 1 + _ ≤ n), ← generated_action_apply_apply_eq_mul]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.divisor_level_le_generated_of_le le_rfl) : D.divisorConstrainedLevel n ⊓ _ ≤ _) hf, rfl⟩
  have hFiberCardOrComparison : b.evaluationFiber p ≤ S ⊓ (D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - (k * i + r : ℕ)) := by
    have hidx : D.signedRelRank ((D.totalWindowRadius : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [DivisorFiltrationData.signedRelRank, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.generated_fiber_step_eq, hidx, inf_comm]
    exact le_inf (evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_left) p)
      ((evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right) p).trans (evaluation_fiber_const S p).le)
  calc _ ≤ subspaceRank (b.evaluationFiber (s, 1)) := subspace_rank_mono rayClassCharacterData
    _ = subspaceRank (b.evaluationFiber p) := by rw [rank_evaluation_fiber_eq_asymptotic b hq, rank_evaluation_fiber_eq_asymptotic b hp]
    _ ≤ _ := subspace_rank_mono hFiberCardOrComparison

end FiltrationRankBounds
end Shukta.PolynomialFiltrations
end
open scoped BigOperators NNReal
noncomputable section
namespace Shukta.PolynomialFiltrations
namespace FiltrationRankBounds
open SubspaceSystem.Sub RankedSubspaceSystem MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (c : IntegralOppositePair M)

/-- Intersects a filtration step at an integer level with the opposite filtration step at its negation. -/
def commonFiltrationSlice (m : ℤ) := c.z.step m ⊓ c.z'.step (-m)

/-- A slice projection fixes the common slice, annihilates the next step, and preserves subspaces compatible with both filtrations. -/
structure IsFiltrationSliceProjection (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ ↦ π w) ∈ (commonFiltrationSlice c m).1
  fix : ∀ w, (fun _ ↦ w) ∈ (commonFiltrationSlice c m).1 → π w = w
  sub : ∀ w, (fun _ ↦ w) ∈ (c.z.step m).1 → (fun _ ↦ w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ ↦ w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, ValuedFiltration.IsSplitElement c.z c.z' S → ∀ w, (fun _ ↦ w) ∈ S.1 → (fun _ ↦ π w) ∈ S.1

private theorem chosen_slice_projection_idempotent m w :
    (c.exists_idempotent_of_opposite_steps.choose m).1 ((c.exists_idempotent_of_opposite_steps.choose m).1 w) = (c.exists_idempotent_of_opposite_steps.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite_steps.choose_spec.1 m)) w

private theorem sum_chosen_slice_projections_apply w : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.exists_idempotent_of_opposite_steps.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.exists_idempotent_of_opposite_steps.choose_spec.2.2.1) w

private theorem polynomial_family_zero_eq_one {l m} (h : l ≠ m) w :
    (c.exists_idempotent_of_opposite_steps.choose l).1 ((c.exists_idempotent_of_opposite_steps.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite_steps.choose_spec.2.1 l m h)) w

private theorem projection_eq_zero_of_mem_other_slices {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w} (h : (fun _ ↦ w) ∈
    (⨆ i, ⨆ (_ : P i), endomorphismImage (c.exists_idempotent_of_opposite_steps.choose i) (⊤ : M.Sub Unit)).1) :
    (c.exists_idempotent_of_opposite_steps.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), endomorphismImage (c.exists_idempotent_of_opposite_steps.choose i) (⊤ : M.Sub Unit)) ≤
      endomorphismPreimage (c.exists_idempotent_of_opposite_steps.choose l) ⊥ := iSup₂_le fun i hi ↦ (endomorphism_image_preimage_gc _).le_iff_le.1 (by
    rw [← endomorphism_image_mul, c.exists_idempotent_of_opposite_steps.choose_spec.2.1 l i (fun e ↦ hl (e ▸ hi)), endomorphism_image_zero])
  exact congrFun (mem_subspace_bot_iff.1 (mem_endomorphism_preimage_iff.1 (hle h))) ()

private theorem mem_step_iff_projections_below_zero (m : ℤ) w :
    (fun _ ↦ w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.exists_idempotent_of_opposite_steps.choose l).1 w = 0 := by
  rw [c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl ↦ projection_eq_zero_of_mem_other_slices c (P := fun i ↦ i ≥ m) (not_le.2 hl) h, fun h ↦ ?_⟩
  rw [show (fun _ : Unit ↦ w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ ↦ (c.exists_idempotent_of_opposite_steps.choose l).1 w by
    funext; simp [Finset.sum_apply, sum_chosen_slice_projections_apply]]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) ↦ endomorphismImage (c.exists_idempotent_of_opposite_steps.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ ↦ w, trivial, rfl⟩

open Int in
private theorem mem_next_step_iff_projections_zero (m : ℤ) w :
    (fun _ ↦ w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.exists_idempotent_of_opposite_steps.choose l).1 w = 0 := by
  simpa only [cast_add, cast_one, lt_add_one_iff] using mem_step_iff_projections_below_zero c (m + 1) w

private theorem projection_eq_zero_of_mem_opposite_step {m : ℤ} {w} (h : (fun _ ↦ w) ∈ (c.z'.step (-m)).1) {l} (hl : m < l) :
    (c.exists_idempotent_of_opposite_steps.choose l).1 w = 0 :=
  projection_eq_zero_of_mem_other_slices c (P := fun i ↦ i ≤ m) (not_le.2 hl) (c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem common_slice_eq_projection_image (m : ℤ) : commonFiltrationSlice c m = endomorphismImage (c.exists_idempotent_of_opposite_steps.choose m) ⊤ :=
  (c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.1 m).symm

theorem exists_projection_pythagorean m : ∃ π, IsFiltrationSliceProjection c m π := by
  refine ⟨(c.exists_idempotent_of_opposite_steps.choose m).1, fun w ↦ common_slice_eq_projection_image c m ▸ ⟨fun _ ↦ w, trivial, rfl⟩, fun w hw ↦ ?_,
    fun w hw ↦ (mem_next_step_iff_projections_zero c m _).2 fun l hl ↦ ?_, fun w hw ↦ (mem_next_step_iff_projections_zero c m w).1 hw m le_rfl,
    fun S hS w hw ↦ (c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, statusFlagWeight⟩ := (common_slice_eq_projection_image c m ▸ hw : (fun _ ↦ w) ∈ (endomorphismImage _ ⊤).1)
    rw [← congrFun statusFlagWeight ()]
    exact chosen_slice_projection_idempotent c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (mem_step_iff_projections_below_zero c m w).1 hw l hl, polynomial_family_zero_eq_one c hl.ne, sub_zero]
    · rw [map_sub, chosen_slice_projection_idempotent, sub_self]

theorem next_step_inf_common_slice_eq_bot (m : ℤ) : c.z.step (m + 1) ⊓ commonFiltrationSlice c m = ⊥ := by
  refine eq_bot_iff.2 fun v statusFlagWeight ↦ (Submodule.mem_bot K).2 (funext fun u ↦ ?_)
  obtain ⟨h₁, -, h₂⟩ := statusFlagWeight
  rw [show v = fun _ ↦ v u from funext fun _ ↦ rfl] at h₁ h₂
  rw [← sum_chosen_slice_projections_apply c (v u)]
  exact Finset.sum_eq_zero fun l _ ↦ (le_or_gt l m).elim ((mem_next_step_iff_projections_zero c m _).1 h₁ l) (projection_eq_zero_of_mem_opposite_step c h₂)

open Finset in
theorem common_slice_eq_bot_below_radius {m : ℤ} (h : m < -c.R) : commonFiltrationSlice c m = ⊥ := by
  have h0 : c.exists_idempotent_of_opposite_steps.choose m = 0 := by
    calc c.exists_idempotent_of_opposite_steps.choose m = c.exists_idempotent_of_opposite_steps.choose m * ∑ l ∈ Icc (-(c.R : ℤ)) c.R,
        c.exists_idempotent_of_opposite_steps.choose l := by rw [c.exists_idempotent_of_opposite_steps.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [mul_sum]
        exact sum_eq_zero fun l hl ↦
          c.exists_idempotent_of_opposite_steps.choose_spec.2.1 m l (by have := (mem_Icc.1 hl).1; omega)
  rw [common_slice_eq_projection_image, h0, endomorphism_image_zero]

/-- Bounds the sum of ranks of subspaces lying in distinct common slices and in a fixed ambient subspace. -/
theorem sum_rank_le_of_le_common_slices {T} {Y : ℕ → M.Sub Unit} N (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ commonFiltrationSlice c (c.R - i)) : ∑ i ∈ Finset.range N, subspaceRank (Y i) ≤ subspaceRank T := by
  have hUpperBoundByIndex : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi ↦
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, subspaceRank ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, subspaceRank (Y i) := by
    intro n
    induction n with
    | zero => simp [subspace_rank_bot]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi ↦
          hUpperBoundByIndex n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (next_step_inf_common_slice_eq_bot c (c.R - n)).le
      have h := subspace_rank_modular (Y n) ((Finset.range n).sup Y)
      rw [hd, subspace_rank_bot] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact subspace_rank_mono (Finset.sup_le fun i hi ↦ hT i (Finset.mem_range.1 hi))

/-- The intersection of a common slice and a filtration step lies in the shifted convolution step with the opposite filtration. -/
theorem common_slice_inf_le_conv_step {x : M.F} {R q : ℕ} (hx : IsBoundedIntegralFiltration x R) (hq : q ≠ 0) (m a : ℤ) :
    commonFiltrationSlice c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [IsBoundedIntegralFiltration.filtration_box_step hx (c.second_filtration_is_integral.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [ValuedFiltration.smul_filtration_step hq']
  congr 1; push_cast; field_simp; ring

theorem matrix_action_trunc_eq_ite {q e} x i :
    generated_subspace_action M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [generated_subspace_action_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj ↦ ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e ↦ hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [trunc, show (i : ℕ) ≠ j by omega]

/-- A slice projection sends the selected coefficient of a transformed tuple to the corresponding line evaluation under the step conditions. -/
theorem IsFiltrationSliceProjection.project_slice_mem_line_evaluation {𝔟 : SaturatedGradedFamily M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : generated_subspace_action M.W (homogeneousSubstitutionMatrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ ↦ κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : IsFiltrationSliceProjection c (c.R - i) π) : (fun _ ↦ π (κ i)) ∈ (𝔟.gradedJetEvaluation g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have hCoordinateMemStep : (fun _ ↦ κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ ↦ κ i) ∈ ((𝔟.jetFiber g (2 * c.R + 1) ⊓ coordinateProduct fun i' : Fin (2 * c.R + 1) ↦
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (tensorFunctional K _ i)).1 := by
      refine ⟨generated_subspace_action M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' ↦ ((𝔟.b e').pullbackTensorValuation (homogeneousSubstitutionMatrix g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (mem_coordinate_product_iff _ _).2 fun i' ↦ ?_
        rw [matrix_action_trunc_eq_ite]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [generated_subspace_action_apply, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj ↦ ?_) (by simp)]
        · simp [tensorFunctional, matrix_action_trunc_eq_ite]
        · simp [tensorFunctional, show (j : ℕ) ≠ i from fun e ↦ hj (Fin.ext e)]
    have hcell : (fun _ ↦ π (κ i)) ∈ (𝔟.shiftedMeet g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit ↦ κ i) (fun _ ↦ π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) hCoordinateMemStep
    have hPreservedCondition : (fun _ ↦ π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) ↦ 𝔟.shiftedMeet g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, hPreservedCondition⟩)
  · have hm := hπ.mem (κ i)
    rw [common_slice_eq_bot_below_radius c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

open Finset in
theorem sum_triangular_eq_weighted_sum (f : ℕ → ℝ) N :
    ∑ d ∈ range N, ∑ i ∈ range (d + 1), f i = ∑ i ∈ range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    simp only [sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      sum_add_distrib]
    ring

open Finset in
private theorem sum_range_descending_eq_triangular k : ∑ i ∈ range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), sum_add_distrib, ih,
      sum_const, card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem step_eq_top_below_neg_radius (hx : IsBoundedIntegralFiltration x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

open Finset in
/-- Evaluates a weighted sum of filtration step ranks using the first two moments and the ambient rank. -/
private theorem weighted_sum_step_ranks_eq_moments (hx : IsBoundedIntegralFiltration x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ range N, (N - i : ℝ) * subspaceRank (x.step (R - i)) =
      (radialNorm x ^ 2 + (2 * (N - R) + 1) * x.slopeMoment + (N - R) * (N - R + 1) * M.totalValuation) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, subspaceRank (x.step (R - (2 * R + i : ℕ))) = M.totalValuation := fun i ↦ by
    rw [step_eq_top_below_neg_radius hx (by push_cast; linarith), rank_top_eq_card_mul_system_rank]; simp
  have hIntegratedFormula := hx.degree_realization_endpoint_identity
  have hNormPreservation := hx.radial_norm_sq_eq_weighted_rank_sum
  set A := ∑ i ∈ range (2 * R), subspaceRank (x.step (R - i))
  set B := ∑ i ∈ range (2 * R), (i : ℝ) * subspaceRank (x.step (R - i))
  have h1 : ∑ i ∈ range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * subspaceRank (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by push_cast; ring
  have h2 : ∑ i ∈ range (2 * R), (2 * ((R : ℝ) - i) - 1) * subspaceRank (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ i ∈ range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      subspaceRank (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.totalValuation := by
    simp only [htop]
    rw [← sum_mul, ← sum_range_descending_eq_triangular k]
    congr 1
    exact sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * hIntegratedFormula + (-1 / 2 : ℝ) * (hNormPreservation + h2)


open Finset DigitFiltrations in
/-- Bounds the triangular sum of filtration step ranks in terms of ambient rank and the first two filtration moments. -/
theorem sum_step_ranks_le_moment_bound (hx : IsBoundedIntegralFiltration x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n} (hn : 2 * R ≤ n) :
    ∑ d ∈ range (n + 1), ∑ i ∈ range (d + 1), subspaceRank (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.totalValuation - (n + 1) * totalRankDeficit x a + weightedRankDeficit x a := by
  obtain rfl : a = R - s := by linarith
  rw [sum_triangular_eq_weighted_sum (fun i ↦ subspaceRank (x.step (R - s - i))) (n + 1)]
  have hb := weighted_sum_step_ranks_eq_moments hx (N := s + (n + 1)) (by omega)
  rw [sum_range_add] at hb
  have ht : ∀ i ∈ range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * subspaceRank (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * subspaceRank (x.step (R - s - i)) := fun i _ ↦ by
    push_cast; ring_nf
  rw [sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ range s, (((s + (n + 1) : ℕ) : ℝ) - i) * subspaceRank (x.step (R - i)) := by
    refine sum_nonneg fun i hi ↦ mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, totalRankDeficit, weightedRankDeficit]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end FiltrationRankBounds
end Shukta.PolynomialFiltrations
end
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {S : Set (X × X)} {n n' x x' y z : X}

theorem compatible_of_opposite_nonneg (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ conePairing z n) (h₂ : 0 ≤ conePairing z n') : FlatLocus n n' z :=
  le_antisymm (pairing_sum_nonpos_of_box_eq_zero h z) (add_nonneg h₁ h₂)
theorem pairing_box_nonneg (h₁ : 0 ≤ conePairing z x) (h₂ : 0 ≤ conePairing z y) : 0 ≤ conePairing z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (pairing_sum_le_pairing_box z x y)
def IsParallelCompatible (S : Set (X × X)) z := ∀ q ∈ S, FlatLocus q.1 q.2 z
/-- This set consists of jointly compatible elements with an opposite that together form a pair compatible with every jointly compatible element. -/
def oppositeFamilyFlat (S : Set (X × X)) :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ IsParallelCompatible S x ∧ IsParallelCompatible S x' ∧ ∀ z, IsParallelCompatible S z → FlatLocus x x' z}
structure RelationProjectionData (S : Set (X × X)) : Prop where
  opposite_pairs : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  pairwise_split : ∀ q ∈ S, IsParallelCompatible S q.1 ∧ IsParallelCompatible S q.2

theorem oppositeFamilyFlat.pairCompatibility (hx : x ∈ oppositeFamilyFlat S) : IsParallelCompatible S x :=
  hx.choose_spec.2.1
theorem oppositeFamilyFlat.pairing_sum_le_pairing_box (hx : x ∈ oppositeFamilyFlat S) (hy : IsParallelCompatible S y) (hz : IsParallelCompatible S z) :
    conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  rw [cone_box_comm, FlatLocus.pairing_sum_le_pairing_box h (hp y hy) (hp z hz), add_comm]
theorem oppositeFamilyFlat.box_assoc_on_compatible_points (hx : x ∈ oppositeFamilyFlat S) (hy : IsParallelCompatible S y) (hz : IsParallelCompatible S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  simpa only [cone_box_comm] using (FlatLocus.box_assoc_on_compatible_points h (hp z hz) (hp y hy)).symm
namespace RelationProjectionData
variable (h : RelationProjectionData S)
include h
theorem stepBoxUnion_mem_sublattice (hn : (n, n') ∈ S) : n ∈ oppositeFamilyFlat S :=
  ⟨n', h.opposite_pairs _ hn, (h.pairwise_split _ hn).1, (h.pairwise_split _ hn).2, fun _ hz ↦ hz _ hn⟩
theorem joint_compatibility_box (hx : IsParallelCompatible S x) (hy : IsParallelCompatible S y) : IsParallelCompatible S (x ⊞₂ y) :=
  fun q hq ↦ FlatLocus.box (h.opposite_pairs q hq) (hx q hq) (hy q hq)
/-- The common flat generated by a mutually compatible family of opposite pairs is a flat cone. -/
theorem is_flat_cone_of_opposite_family : IsFlatSubcone (oppositeFamilyFlat S) :=
  ⟨⟨0, box_zero_right 0, fun _ _ ↦ zero_mem_flat_locus _ _, fun _ _ ↦ zero_mem_flat_locus _ _, fun _ _ ↦ by simp [FlatLocus]⟩,
    fun a x ⟨x', e, hk, hk', hp⟩ ↦ ⟨a • x', smul_box_eq_zero_of_box_eq_zero e a, fun q hq ↦ (hk q hq).smul a,
      fun q hq ↦ (hk' q hq).smul a, fun z hz ↦ (hp z hz).flat_locus_smul_directions a⟩,
    fun x ⟨x', e, hk, hk', hp⟩ y ⟨y', f, hl, hl', hq⟩ ↦
      let ⟨o, p⟩ := box_opposite_pairs_in_common_flat f e (hq x hk) (hq x' hk')
      ⟨x' ⊞₂ y', o, h.joint_compatibility_box hk hl, h.joint_compatibility_box hk' hl', fun z hz ↦ p z (hq z hz) (hp z hz)⟩,
    fun x hx y hy z hz ↦ oppositeFamilyFlat.pairing_sum_le_pairing_box hx (oppositeFamilyFlat.pairCompatibility hy) (oppositeFamilyFlat.pairCompatibility hz)⟩
/-- The zero set of pairing with a jointly compatible element is a cone inside the associated flat. -/
theorem is_cone_flat_pairing_eq_zero (hz : IsParallelCompatible S z) : DigitFiltrations.IsBoxCone {x | x ∈ oppositeFamilyFlat S ∧ conePairing z x = 0} :=
  ⟨⟨h.is_flat_cone_of_opposite_family.zero, cone_pairing_zero_right z⟩,
    fun a x ⟨hx, e⟩ ↦ ⟨h.is_flat_cone_of_opposite_family.smul a x hx, by simp [cone_pairing_smul_right, e]⟩,
    fun x ⟨hx, e⟩ y ⟨hy, f⟩ ↦ ⟨h.is_flat_cone_of_opposite_family.box x hx y hy, by
      simp [oppositeFamilyFlat.pairing_sum_le_pairing_box hx (oppositeFamilyFlat.pairCompatibility hy) hz, e, f]⟩⟩
end RelationProjectionData

end Shukta.MetricCone
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space

class FilteredSubspaceSystem.IsDense {K : Type} [Field K] (W : FilteredSubspaceSystem K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι = Set.univ
  has_nontrivial_field_element : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace DigitFiltrations
variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ Δ : Type}

theorem action_commutes_with_weight_smul : ∀ (g : DigitRenamingGroup) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y :=
  W.filtration_action_nnreal_smul
instance : SMulCommClass DigitRenamingGroup ℝ≥0 W.M.F := ⟨action_commutes_with_weight_smul W⟩

/-- This realizes the unit filtration of the kernel partition of a random variable. -/
def kernelPartitionFiltration (Z : DigitSampleSpace → Γ) := W.F (IndexedPartitionFiltration.F (Setoid.ker Z))
/-- This realizes the complement filtration associated with a finite set of digit coordinates. -/
def digitSupportComplement I := W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I)
def DigitBlock.top (B : DigitBlock) := W.F (IndexedPartitionFiltration.F B.quadraticEnergyBound)
def DigitBlock.negateInput (B : DigitBlock) := B.g • digitSupportComplement W B.I
/-- Every step lies in the closure of the system generated by the designated filtration steps. -/
def HasGeneratedFiltrationSteps (y : W.M.F) := ∀ t, y.step t ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps Unit
/-- This set contains generating subspaces coming from finite supports disjoint from the specified coordinates. -/
def generatorsAwayFrom I :=
  {U | ∃ I', Disjoint I I' ∧ U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I'}
/-- The subspace belongs to the closed system generated by subspaces supported away from the specified coordinates. -/
def IsGeneratedAwaySubspace (I : Finset RichIndex) {ι} [Fintype ι] S :=
  S ∈ W.M.generatedSubspaceClosure (generatorsAwayFrom W I) ι
/-- Each step belongs to the closed generated subspace system formed from generators supported away from the specified coordinates. -/
def IsGeneratedAwayFiltration (I : Finset RichIndex) (y : W.M.F) := ∀ t, IsGeneratedAwaySubspace W I (y.step t)
def DigitBlock.IsOffDivisor (B : DigitBlock) (y : W.M.F) := IsGeneratedAwayFiltration W B.I (B.g⁻¹ • y)
/-- All even moments are integrable and bounded by the corresponding centered Gaussian moments at the filtration's squared norm. -/
def HasGaussianEvenMomentBounds {L : Type} [NormalizedCompleteValuedLattice L] (x : ValuedFiltration L) :=
  ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ (2 * k)) x.slopeMeasure ∧
  ∫ t, t ^ (2 * k) ∂x.slopeMeasure ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm x ^ (2 * k)

end DigitFiltrations
end Shukta
end
open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space DigitFiltrations
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ τ : Type}

namespace MetricCone.IsFlatSubcone
variable {𝒦 : Set X} (h : IsFlatSubcone 𝒦)
include h
/-- Two finite convolutions in a flat coincide when their pairing sums agree against every element of that flat. -/
theorem flat_convolution_eq_of_pairing_sums {s} {t} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (statusFlagWeight : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, conePairing z (u i) = ∑ i ∈ t, conePairing z (v i)) :
    finsetBoxFold s u = finsetBoxFold t v :=
  h.ext (h.finset_box_fold_mem_cone hu) (h.finset_box_fold_mem_cone statusFlagWeight) fun z hz ↦ by
    rw [h.pairing_finset_box_fold hz hu, h.pairing_finset_box_fold hz statusFlagWeight, e z hz]
open Finset in
theorem flat_convolution_sums_comm {s} {t} {u : σ → τ → X}
    (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (finsetBoxFold s fun i ↦ finsetBoxFold t fun k ↦ u i k) = finsetBoxFold t fun k ↦ finsetBoxFold s fun i ↦ u i k := by
  refine h.flat_convolution_eq_of_pairing_sums (fun i hi ↦ h.finset_box_fold_mem_cone (hu i hi))
    (fun k hk ↦ h.finset_box_fold_mem_cone fun i hi ↦ hu i hi k hk) fun z hz ↦ ?_
  rw [sum_congr rfl fun i hi ↦ h.pairing_finset_box_fold hz (hu i hi),
    sum_congr rfl fun k hk ↦ h.pairing_finset_box_fold hz fun i hi ↦ hu i hi k hk, sum_comm]
open Finset in
theorem flat_convolution_disjoint_union [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X}
    (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : finsetBoxFold (s ∪ t) u = finsetBoxFold s u ⊞₂ finsetBoxFold t u := by
  have hs := fun i hi ↦ hu i (mem_union_left t hi)
  have ht := fun i hi ↦ hu i (mem_union_right s hi)
  refine h.ext (h.finset_box_fold_mem_cone hu) (h.box _ (h.finset_box_fold_mem_cone hs) _ (h.finset_box_fold_mem_cone ht)) fun z hz ↦ ?_
  rw [h.add _ (h.finset_box_fold_mem_cone hs) _ (h.finset_box_fold_mem_cone ht) z hz, h.pairing_finset_box_fold hz hu, h.pairing_finset_box_fold hz hs,
    h.pairing_finset_box_fold hz ht, sum_union hd]
theorem finset_box_map_embedding (f : τ ↪ σ) {t} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    finsetBoxFold (t.map f) u = finsetBoxFold t fun i ↦ u (f i) := by
  have hu' : ∀ i ∈ t.map f, u i ∈ 𝒦 := by
    simpa only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hu
  exact h.flat_convolution_eq_of_pairing_sums hu' hu fun z _ ↦ Finset.sum_map t f _
open Finset in
/-- Pairing two finite convolutions in a common flat gives the double sum of the individual pairings. -/
theorem flat_pairing_convolution_sums {s} {t} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (statusFlagWeight : ∀ i ∈ t, v i ∈ 𝒦) : conePairing (finsetBoxFold s u) (finsetBoxFold t v) = ∑ i ∈ s, ∑ k ∈ t, conePairing (u i) (v k) := by
  rw [h.pairing_finset_box_fold (h.finset_box_fold_mem_cone hu) statusFlagWeight, sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [cone_pairing_comm, h.pairing_finset_box_fold (statusFlagWeight k hk) hu]
  exact sum_congr rfl fun i _ ↦ cone_pairing_comm _ _
end MetricCone.IsFlatSubcone

namespace DigitFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
theorem finset_box_const_eq_card_smul (s : Finset σ) (x : M.F) : (finsetBoxFold s fun _ ↦ x) = (s.card : ℝ≥0) • x := by
  have hp := two_generator_cone_is_additive x x
  have mem : ∀ c : ℝ≥0, c • x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} :=
    fun c ↦ ⟨c, 0, by rw [zero_smul_cone_point, box_zero_right]⟩
  have hx : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := by simpa using mem 1
  refine hp.ext (hp.finset_box_fold_mem_cone fun _ _ ↦ hx) (mem _) fun z hz ↦ ?_
  rw [hp.pairing_finset_box_fold hz fun _ _ ↦ hx, cone_pairing_smul_right, Finset.sum_const, nsmul_eq_mul]
  rfl
theorem fin_two_filtration_convolution (u : Fin 2 → M.F) : finsetBoxFold Finset.univ u = u 0 ⊞₂ u 1 := by
  have hp := two_generator_cone_is_additive (u 0) (u 1)
  have h0 : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨1, 0, by rw [zero_smul_cone_point, box_zero_right, one_smul]⟩
  have h1 : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨0, 1, by rw [zero_smul_cone_point, box_zero_left, one_smul]⟩
  have hu : ∀ i, u i ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := fun i ↦ by
    fin_cases i
    exacts [h0, h1]
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    finset_box_fold_insert_of_mem_cone hp (by decide) fun i _ ↦ hu i, finset_box_fold_singleton]
end DigitFiltrations

end Shukta
end
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Shukta.PrimeLocalFiltrationGeometry

export Shukta.DigitFiltrations (DigitSampleSpace digitProductMeasure Loc uniformEventProb IsLocallyUniform Indep renameDigits)
abbrev finiteRenamingGroup := Shukta.finiteRenamingGroup RichIndex
/-- Takes the supremum of the absolute discrepancy between the real masses of an event under two measures. -/
noncomputable def measureTotalVariation {α} [MeasurableSpace α] (p q : Measure α) := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def degreeComparison z := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure ShiftScaleData where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  shift_scale_tendsto_atTop : Tendsto J atTop atTop
  n : ℕ

noncomputable def ShiftScaleData.P₀ (R : ShiftScaleData) i := ⌈R.J i ^ 10⌉₊
/-- Returns the square of the logarithm of the shift scale at the given index. -/
noncomputable def ShiftScaleData.squaredLogShiftScale (R : ShiftScaleData) i := Real.log (R.J i) ^ 2

/-- A sequence of integer-valued variables on the digit probability space. -/
abbrev IntegerRandomSequence := ℕ → DigitSampleSpace → ℤ
/-- A sequence of finite coordinate renamings acting pointwise on integer random variable sequences. -/
abbrev RenamingSequence := ℕ → finiteRenamingGroup
/-- An integer coefficient at each natural-number index for pointwise operations on random variable sequences. -/
abbrev IntegerCoefficientSequence := ℕ → ℤ

@[simp] theorem coeff_smul_random_sequence_apply (u : IntegerCoefficientSequence) (Z : IntegerRandomSequence) i ω : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction RenamingSequence IntegerRandomSequence where
  smul g Z i := renameDigits (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev constantLift (u : ℕ → ℕ) : IntegerCoefficientSequence := fun i ↦ (u i : ℤ)
instance instFactPrimeOfNatPrimes (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance instNeZeroNatPrimesPow (P : Nat.Primes) n : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace ShiftScaleData
variable (R : ShiftScaleData)

noncomputable def filtrationUltralimit (f : ℕ → ℝ) := limUnder (R.U : Filter ℕ) f
/-- Measures whether a real sequence is big-O of the reciprocal shift scale along the chosen ultrafilter. -/
def IsInverseScaleError (δ : ℕ → ℝ) := δ =O[(R.U : Filter ℕ)] fun i ↦ 1 / R.J i
/-- Bounds the probability of disagreement between two integer sequences at the reciprocal shift scale. -/
def AreInverseScaleClose (Z Z' : IntegerRandomSequence) := R.IsInverseScaleError fun i ↦ digitProductMeasure.real {ω | Z i ω ≠ Z' i ω}
noncomputable def expansionSizeBound (z : ℕ → ℝ) := R.filtrationUltralimit fun i ↦ z i / R.J i
/-- Requires a log radius eventually between the squared logarithmic scale and a multiple of the scale by a constant below two. -/
def IsAdmissibleLogRadius (z : ℕ → ℝ) :=
  (∀ᶠ i in (R.U : Filter ℕ), R.squaredLogShiftScale i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
/-- A family of local integer sequences has admissible scales and approaches the product of uniform interval laws at inverse-scale rate. -/
def HasJointShiftApproximation {σ : Type} [Fintype σ] (Z : σ → IntegerRandomSequence) (z : σ → ℕ → ℝ) :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.IsAdmissibleLogRadius (z α)) ∧
    R.IsInverseScaleError fun i ↦ measureTotalVariation (digitProductMeasure.map fun ω α ↦ Z α i ω) (Measure.pi fun α ↦ degreeComparison (z α i))
def modularShiftConstruction (Z : IntegerRandomSequence) (z : ℕ → ℝ) : Prop := R.HasJointShiftApproximation (fun _ : Unit ↦ Z) fun _ ↦ z
/-- Requires reductions modulo the prescribed moduli to approach a product of uniform residue laws at reciprocal-scale rate. -/
def HasModularUniformApproximation {σ : Type} [Fintype σ] (Z : σ → IntegerRandomSequence) (Q : σ → ℕ → ℕ) :=
  R.IsInverseScaleError fun i ↦ measureTotalVariation (digitProductMeasure.map fun ω α ↦ Z α i ω % Q α i)
    (Measure.pi fun α ↦ ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def HasPointwiseStatusDecomposition (u : IntegerCoefficientSequence) := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)

noncomputable def truncateAtLevel (i : ℕ) := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def roundedScaleBound (A : Set (ℕ × ℕ)) i :=
  (({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.truncateAtLevel i).card
theorem prime_exception_density_univ_tendsto : Tendsto (R.roundedScaleBound Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  have h0 : R.roundedScaleBound Set.univ = fun _ ↦ 0 := by
    funext i
    simp [roundedScaleBound]
  rw [h0]
  exact tendsto_const_nhds
theorem prime_exception_density_tendsto_of_subset {A B : Set (ℕ × ℕ)} (h : Tendsto (R.roundedScaleBound A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.roundedScaleBound B) (R.U : Filter ℕ) (𝓝 0) := by
  have hle : ∀ i, R.roundedScaleBound B i ≤ R.roundedScaleBound A i := by
    intro i
    have hfin : ({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} : Set ℕ).Finite :=
      (R.truncateAtLevel i).finite_toSet.subset fun P hP ↦ hP.1
    have hsub : ({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ B} : Set ℕ) ⊆ {P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} :=
      fun P hP ↦ ⟨hP.1, fun hA ↦ hP.2 (hAB hA)⟩
    unfold roundedScaleBound
    gcongr
  exact squeeze_zero (fun i ↦ by unfold roundedScaleBound; positivity) hle h
theorem prime_exception_density_inter_tendsto {A B} (h : Tendsto (R.roundedScaleBound A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.roundedScaleBound B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.roundedScaleBound (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  have hsum : Tendsto (fun i ↦ R.roundedScaleBound A i + R.roundedScaleBound B i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using h.add h'
  apply squeeze_zero (fun i ↦ by unfold roundedScaleBound; positivity) _ hsum
  intro i
  have hunion : ({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A ∩ B} : Set ℕ) ⊆
      {P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ B} := by
    rintro P ⟨hw, hAB⟩
    by_cases hA : (i, P) ∈ A
    · exact Or.inr ⟨hw, fun hB ↦ hAB ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hw, hA⟩
  have hfin : ({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ B} : Set ℕ).Finite :=
    (R.truncateAtLevel i).finite_toSet.subset fun P hP ↦ hP.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hcard : (({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A ∩ B} : Set ℕ).ncard : ℝ) ≤
      ({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} : Set ℕ).ncard + ({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ B} : Set ℕ).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hunion hfin).trans (Set.ncard_union_le _ _)
  unfold roundedScaleBound
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
/-- Filters index-prime pairs by requiring the exceptional prime proportion to tend to zero along the ultrafilter. -/
def primeDensityFilter : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.roundedScaleBound A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.prime_exception_density_univ_tendsto
  sets_of_superset := R.prime_exception_density_tendsto_of_subset
  inter_sets := R.prime_exception_density_inter_tendsto
/-- Requires prime-power reductions to approach independent uniform residues at inverse-scale rate along the prime density filter. -/
def HasPrimePowerUniformity {σ : Type} [Fintype σ] (Z : σ → IntegerRandomSequence) :=
  (fun p : ℕ × ℕ ↦ measureTotalVariation (digitProductMeasure.map fun ω α ↦ Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ ↦ ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.primeDensityFilter]
    fun p ↦ 1 / R.J p.1


/-- Describes stabilizers obtained by a common conjugation from pointwise stabilizers of pairwise disjoint supports. -/
def HasDisjointConjugateStabilizers {ι : Type} (H : ι → Set RenamingSequence) :=
  ∃ (g : RenamingSequence) (I : ι → ℕ → Finset RichIndex), (∀ i, Pairwise fun a b ↦ Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : finiteRenamingGroup).1 ω m = ω m}
end ShiftScaleData

inductive LiftedFiltration
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def LiftedFiltration.u : LiftedFiltration → ℕ → ℕ | .fin u => u | .inf u => u
def LiftedFiltration.invariantPart : LiftedFiltration → IntegerCoefficientSequence | .fin u => constantLift u | .inf _ => 1
def LiftedFiltration.constraintProjection : LiftedFiltration → IntegerRandomSequence → IntegerRandomSequence → IntegerRandomSequence
  | .fin u, X, Y => X + constantLift u • Y
  | .inf u, X, Y => constantLift u • X + Y
noncomputable def LiftedFiltration.depth (R : ShiftScaleData) (𝔭 : LiftedFiltration) := R.expansionSizeBound fun i ↦ Real.log (𝔭.u i)
def LiftedFiltration.HasBoundedValuationTable (R : ShiftScaleData) (𝔭 : LiftedFiltration) :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.HasPointwiseStatusDecomposition (constantLift 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
/-- Tests eventual coprimality for two finite places, allows mixed places, and excludes two infinite places. -/
def LiftedFiltration.AreCoprimePlaces (R : ShiftScaleData) : LiftedFiltration → LiftedFiltration → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def limitTowerPairing (σ : Type) [DecidableEq σ] n (κ : ℝ) (p q : σ × Fin n) :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def top n (t : ℝ≥0) (j : Fin n) := if (j : ℕ) + 1 = n then t else 0
def totalValuation n (κ : ℝ) (a : Fin n → ℝ≥0) := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def realizeFiltration {n : ℕ} (a : Fin n → ℝ≥0) l := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
/-- Requires the tail sums of two weight profiles to interlace with a difference bounded by one. -/
def HasInterlacedTailWeights {n : ℕ} (a a' : Fin n → ℝ≥0) :=
  ∀ l, realizeFiltration a' l ≤ realizeFiltration a l ∧ realizeFiltration a l ≤ realizeFiltration a' l + 1 ∧ realizeFiltration a (l + 1) ≤ realizeFiltration a' l

/-- A cone with a degree, digit combinations, and local slope maps satisfying invariance and comparison properties. -/
structure ModularShiftCone (R : ShiftScaleData) where
  X : Type
  [cone : BoxPairingCone X]
  [act : MulAction RenamingSequence X]
  smul_box_eq : ∀ (g : RenamingSequence) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  renaming_smul_comm : ∀ (g : RenamingSequence) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  pairing_smul_eq : ∀ (g : RenamingSequence) (x y : X), conePairing (g • x) (g • y) = conePairing x y
  D : X → ℝ
  filtration_degree_nonneg : ∀ x, 0 ≤ D x
  filtration_degree_bound : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  degree_renaming_invariant : ∀ (g : RenamingSequence) x, D (g • x) = D x
  degree_lower_semicontinuous : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  clip_mem_double_radius : ∀ A x, clip A x ∈ bdd (2 * A)
  degree_clip_le : ∀ A x, D (clip A x) ≤ D x
  radial_norm_clip_le : ∀ A x, radialNorm (clip A x) ≤ radialNorm x
  clip_tendsto_self : ∀ x, Tendsto (fun A ↦ clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  digit_pairing_scale_pos : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → IntegerRandomSequence) → (σ × Fin R.n → ℝ≥0) → X
  exists_digit_cone_combination : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerRandomSequence), (∀ α, ∃ z, R.modularShiftConstruction (Z α) z) → R.HasPrimePowerUniformity Z →
    ∃ c : ConeCombinationModel X (σ × Fin R.n) (limitTowerPairing σ R.n κ), c.comb = K Z
  comb_restrict_of_supported : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IntegerRandomSequence) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.modularShiftConstruction (Z α) z) → R.HasPrimePowerUniformity Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p ↦ a (e p.1, p.2)
  comb_renaming_equivariant : ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerRandomSequence) (g : RenamingSequence) a, (∀ α, ∃ z, R.modularShiftConstruction (Z α) z) →
    g • K Z a = K (fun α ↦ g • Z α) a
  comb_eq_of_inverse_scale_close : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerRandomSequence) a, (∀ α, ∃ z, R.modularShiftConstruction (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.AreInverseScaleClose (Z α) (Z' α)) → K Z a = K Z' a
  comb_eq_of_dominated_shear : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerRandomSequence) (α γ : σ) (β χ : IntegerCoefficientSequence) a, α ≠ γ →
    (∀ α, ∃ z, R.modularShiftConstruction (Z α) z) → R.HasPrimePowerUniformity Z → R.HasPointwiseStatusDecomposition β → R.HasPointwiseStatusDecomposition χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.modularShiftConstruction (β • Z α + χ • Z γ) z) → (∀ l, realizeFiltration (fun j ↦ a (α, j)) l ≤ realizeFiltration (fun j ↦ a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  degree_comb_le_log_radius : ∀ (Z : IntegerRandomSequence) z (a : Fin R.n → ℝ≥0), R.modularShiftConstruction Z z →
    D (K (fun _ : Unit ↦ Z) fun p ↦ a p.2) ≤ totalValuation R.n κ a * R.expansionSizeBound z
  B : LiftedFiltration → Type
  [localMetricSpace : ∀ 𝔭, MetricSpace (B 𝔭)]
  [localCompleteCAT0Space : ∀ 𝔭, CompleteCAT0Space (B 𝔭)]
  [localRenamingAction : ∀ 𝔭, MulAction RenamingSequence (B 𝔭)]
  [local_renaming_isometric : ∀ 𝔭, IsIsometricSMul RenamingSequence (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  busemannSlope : ∀ 𝔭, X → B 𝔭 → ℝ
  local_map_equivariant : ∀ 𝔭 (g : RenamingSequence) x, 𝔭.HasBoundedValuationTable R → ν 𝔭 (g • x) = g • ν 𝔭 x
  local_map_dist_le : ∀ 𝔭 x y, 𝔭.HasBoundedValuationTable R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  local_dist_origin_eq_radial_norm : ∀ 𝔭 x, 𝔭.HasBoundedValuationTable R → dist (ν 𝔭 x) (ν 𝔭 0) = radialNorm x
  filtration_busemann_slope_geodesic_concave : ∀ 𝔭 x, 𝔭.HasBoundedValuationTable R → CompleteCAT0Space.IsGeodesicConcave (busemannSlope 𝔭 x)
  slope_at_local_origin : ∀ 𝔭 x, 𝔭.HasBoundedValuationTable R → busemannSlope 𝔭 x (ν 𝔭 0) = 0
  busemann_scale_translate : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.HasBoundedValuationTable R → busemannSlope 𝔭 (t • x) p = t * busemannSlope 𝔭 x p
  slope_renaming_invariant : ∀ 𝔭 (g : RenamingSequence) x p, 𝔭.HasBoundedValuationTable R → busemannSlope 𝔭 (g • x) (g • p) = busemannSlope 𝔭 x p
  slope_mixed_difference_le : ∀ 𝔭 x y p q, 𝔭.HasBoundedValuationTable R → (busemannSlope 𝔭 x p - busemannSlope 𝔭 y p) - (busemannSlope 𝔭 x q - busemannSlope 𝔭 y q) ≤ dist x y * dist p q
  cone_pairing_le_local_slope : ∀ 𝔭 x z, 𝔭.HasBoundedValuationTable R → conePairing x z ≤ busemannSlope 𝔭 x (ν 𝔭 z)
  local_dist_sq_le_slope_bound : ∀ 𝔭 x p, 𝔭.HasBoundedValuationTable R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + radialNorm x ^ 2 - 2 * busemannSlope 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → LiftedFiltration) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).HasBoundedValuationTable R) →
    Pairwise (fun a a' ↦ (𝔭 a).AreCoprimePlaces R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * busemannSlope _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * busemannSlope _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * busemannSlope _ (x ⊞ z) (p a)
  dist_at_prime_product_le : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (LiftedFiltration.fin fun i ↦ ∏ P ∈ Ps i, P).HasBoundedValuationTable R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i ↦ ∏ P ∈ Ps i, P) x) (ν (.fin fun i ↦ ∏ P ∈ Ps i, P) y) ≤ e

open ModularShiftCone in
attribute [instance] cone act localMetricSpace localCompleteCAT0Space localRenamingAction local_renaming_isometric

namespace ModularShiftCone
variable {R} (W : ModularShiftCone R)

def ζ (t : ℝ≥0) (Z : IntegerRandomSequence) : W.X := W.K (fun _ : Unit ↦ Z) fun p ↦ top R.n t p.2
def tagLexKey (𝔭 : LiftedFiltration) (z x : W.X) : ℝ := W.busemannSlope 𝔭 z (W.ν 𝔭 x) - conePairing x z
/-- Requires the local slope at the image of each point in the set to agree with the cone pairing. -/
def HasExactLocalSlopePairing (𝔭 : LiftedFiltration) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.tagLexKey 𝔭 z x = 0
/-- Requires exact local slope pairings on the combination cone for every jointly approximated family with scales in the given set. -/
def HasExactCombLocalPairing (𝔭 : LiftedFiltration) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerRandomSequence) z, R.HasJointShiftApproximation Z z → (∀ α, z α ∈ 𝔖) → W.HasExactLocalSlopePairing 𝔭 (Set.range (W.K Z))
def IsGridStep (𝔭 : LiftedFiltration) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerRandomSequence) z (α γ : σ) a, α ≠ γ → R.HasJointShiftApproximation Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → HasInterlacedTailWeights (fun j ↦ a (α, j)) (fun j ↦ a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.invariantPart • Z γ)) a) = W.ν 𝔭 (W.K Z a)

open Real in
def IsDiscriminantCoprimePrime (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.HasExactCombLocalPairing (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → IntegerRandomSequence) z, R.HasJointShiftApproximation Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * exp (z 1 i) ≤ exp (z 0 i)) →
    W.HasExactLocalSlopePairing (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * exp (w' i) ≤ exp (w i)) → W.IsGridStep (.fin P) 𝔖 w w'

open LiftedFiltration in
structure PrimeLocalPointFamily where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (fin (u a)).HasBoundedValuationTable R
  disjoint_base_supports : Pairwise fun a a' ↦ (fin (u a)).AreCoprimePlaces R (.fin (u a'))
  prime_support_squarefree : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set RenamingSequence, ShiftScaleData.HasDisjointConjugateStabilizers H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  weighted_point_bound : ∀ a, (fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def PrimeLocalPointFamily.valuationFiltrationPairingSum {W : ModularShiftCone R} (τ : W.PrimeLocalPointFamily) (x : W.X) :=
  ∑ a, (LiftedFiltration.fin (τ.u a)).depth R * W.busemannSlope _ x (τ.pt a)
noncomputable def PrimeLocalPointFamily.bound {W : ModularShiftCone R} (τ : W.PrimeLocalPointFamily) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end ModularShiftCone

open LiftedFiltration Real in
/-- Extends a shift cone with translation pairing estimates, good prime windows, and quantitative control of local corrections. -/
structure TranslationPairingCone (R : ShiftScaleData) (a b c : ℕ → ℕ) extends ModularShiftCone R where
  processClassAtIndex : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerRandomSequence) z (α γ : σ) w (𝔭 : LiftedFiltration), α ≠ γ →
    R.HasJointShiftApproximation Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * log (R.J i) ≤ z α i) → 𝔭.HasBoundedValuationTable R →
    HasInterlacedTailWeights (fun j ↦ w (α, j)) (fun j ↦ w (γ, j)) →
    (∃ submoduleFiltrationLimit, R.modularShiftConstruction (𝔭.constraintProjection (Z α) (Z γ)) submoduleFiltrationLimit) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.constraintProjection (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (radialNorm (K Z w) ^ 2 - (totalValuation R.n κ (fun j ↦ w (α, j)) - totalValuation R.n κ fun j ↦ w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toModularShiftCone.busemannSlope 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.truncateAtLevel i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toModularShiftCone.IsDiscriminantCoprimePrime 𝔖 P
  adjusted_degree_dual_bound : ∀ (τ : toModularShiftCone.PrimeLocalPointFamily) x, -D x + τ.valuationFiltrationPairingSum x ≤ τ.bound * radialNorm x
  S : X → X → X → ℝ
  star_norm_le_add_midpoint_dist : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  finitePlacePairing : (ℕ → ℕ) → X → X → ℝ
  infinitePlacePairing : X → X → ℝ
  finite_place_pairing_prime_power : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (fin u).HasBoundedValuationTable R →
    (fin v').depth R = 0 → R.HasPointwiseStatusDecomposition (constantLift v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    finitePlacePairing v y z = (fin u).depth R * toModularShiftCone.busemannSlope _ y (ν (.fin u) ((r : ℝ≥0) • z))
  finite_place_pairing_zero_of_depth_zero : ∀ v y z, (fin v).depth R = 0 → R.HasPointwiseStatusDecomposition (constantLift v) → finitePlacePairing v y z = 0
  infinite_place_pairing_eq_slope : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (inf u).HasBoundedValuationTable R →
    R.expansionSizeBound (fun i ↦ log (c i / a i)) = ξ * (inf u).depth R →
    infinitePlacePairing y z = (inf u).depth R * toModularShiftCone.busemannSlope _ y (ν (.inf u) (ξ • z))
  finite_place_pairing_sub_le : ∀ v y z y' z', R.HasPointwiseStatusDecomposition (constantLift v) → finitePlacePairing v y z - finitePlacePairing v y' z' ≤
    (fin v).depth R * (dist y y' * radialNorm z + radialNorm y' * dist z z')
  TranslationCodeSlot : ∀ (τ : toModularShiftCone.PrimeLocalPointFamily) (A₀ A₁ : ℝ≥0) (z₀ z₁ thirdReferencePoint y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → thirdReferencePoint ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.valuationFiltrationPairingSum y + finitePlacePairing a y z₀ + finitePlacePairing b y z₁ + finitePlacePairing c y thirdReferencePoint + infinitePlacePairing y z₀ ≤
      (fin c).depth R * (radialNorm y * (S z₀ z₁ thirdReferencePoint + radialNorm y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.valuationFiltrationPairingSum z₀) + (D z₁ - τ.valuationFiltrationPairingSum z₁) + (D thirdReferencePoint - τ.valuationFiltrationPairingSum thirdReferencePoint)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  three_point_translation_bound : ∀ (Z : Fin 2 → IntegerRandomSequence) z, R.HasJointShiftApproximation Z z → (∀ α, 0 < R.expansionSizeBound (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(log 2) + 2 * √(5 * (R.n * κ) -
      S (toModularShiftCone.ζ 1 (Z 0)) (toModularShiftCone.ζ 1 (Z 0 + Z 1)) (toModularShiftCone.ζ 1 (Z 1)) ^ 2))

namespace TranslationPairingCone
variable {R : ShiftScaleData} {a b c : ℕ → ℕ} (W : TranslationPairingCone R a b c)

/-- Records grouped integer variables with positive scales, small fibers, and joint uniformity for moduli below their group thresholds. -/
structure GroupwiseUniformShiftData (R : ShiftScaleData) where
  σ : Type
  [variableIndexFintype : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [groupIndexDecidableEq : DecidableEq ι]
  unitPaddedProduct : σ → ι
  Z : σ → IntegerRandomSequence
  z : σ → ℕ → ℝ
  t : ι → ℝ
  interval_scale_pos : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α ↦ unitPaddedProduct α = k).card ≤ 2
  fiber_has_joint_shift_approximation : ∀ k, R.HasJointShiftApproximation (fun α : {α // unitPaddedProduct α = k} ↦ Z α) fun α ↦ z α
  normalized_log_radius_pos : ∀ α, 0 < R.expansionSizeBound (z α)
  unitIntervalMeasure : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.HasPointwiseStatusDecomposition (constantLift (Q k)) ∧ (LiftedFiltration.fin (Q k)).depth R < t k) →
    R.HasModularUniformApproximation Z fun α ↦ Q (unitPaddedProduct α)
open GroupwiseUniformShiftData in
attribute [instance] variableIndexFintype fι groupIndexDecidableEq

end TranslationPairingCone


end Shukta.PrimeLocalFiltrationGeometry
end
end
