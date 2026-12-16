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
    linarith [subspace_rank_matrix_map_le (linearPolynomialMulMatrix p.2 (-p.1) e) ((a (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e)),
      subspace_rank_mono (h e)]

variable {k : ℕ} (D : DivisorFiltrationData M k)

/-- Multiplies the specified powers of the first row polynomials in the configuration. -/
def rowPolynomialProduct (i : ℕ) : K[X] := ∏ v, rowLinearPolynomial (D.g v) 0 ^ i

theorem nat_degree_prod_row_powers_le s i : (∏ v ∈ s, rowLinearPolynomial (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ HasMatrixSplitGain.row_linear_polynomial_pow_degree_le (D.g v) 0 i

/-- Forms a polynomial multiplication preimage of the common row constraint intersected with a constant subspace product. -/
def rowPolynomialPreimage (S : M.Sub Unit) (i : ℕ) : GradedSubspaceFamily M := fun e ↦
  (D.divisorConstrainedLevel (k * i + e) ⊓ coordinateProduct fun _ ↦ S).pullbackTensorValuation (polynomialMulMatrix (rowPolynomialProduct D i) e (k * i + e))

open HasMatrixSplitGain Finset in
/-- Membership in every shifted row constraint and the constant subspace product implies membership in the polynomial preimage. -/
theorem mem_row_preimage_of_mem_steps {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (coordinateProduct fun _ ↦ S).1)
    (hx : ∀ v, x ∈ (coordinateProductFamily (D.g v) (fun r ↦ (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (rowPolynomialPreimage D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, by
    rw [GradedSaturation.coordinate_product_const_eq_pow] at hS ⊢
    exact matrix_map_pow_le _ _ ⟨x, hS, rfl⟩⟩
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

variable [Infinite K]

open SaturatedGradedFamily Finset in
/-- Bounds the polynomial preimage rank by a sum of ranks associated with the specified nonzero direction. -/
theorem rank_row_preimage_le_sum_steps (S : M.Sub Unit) (i : ℕ) {p} (hp : p ≠ 0) e :
    subspaceRank (rowPolynomialPreimage D S i e) ≤ ∑ r ∈ range e, subspaceRank (M := M) (S ⊓ (D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ : ∃ s : K, ∀ v, (rowLinearPolynomial (D.g v) 0).eval s ≠ 0 := by
    have hprod : ∏ v, rowLinearPolynomial (D.g v) 0 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ ↦ HomogeneousPolynomialMatrices.first_row_polynomial_ne_zero (D.det v)
    by_contra! h
    exact hprod (funext fun s ↦ by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  let P := rowPolynomialProduct D i
  have hd : P.natDegree ≤ k * i := by
    simpa [P, rowPolynomialProduct] using nat_degree_prod_row_powers_le D Finset.univ i
  have hP : HomogeneousPolynomialMatrices.val (s, 1) (k * i) P ≠ 0 := by
    have he : P.eval s ≠ 0 := by simp [P, rowPolynomialProduct, eval_prod, prod_eq_zero_iff, hs, pow_eq_zero_iff']
    rw [eval_eq_sum_range' (n := k * i + 1) (by omega)] at he
    simp only [HomogeneousPolynomialMatrices.homogeneous_eval_eq_coeff_sum, Prod.fst, Prod.snd, one_pow, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ s ^ j * P.coeff j)]
    simpa [mul_comm] using he
  have hoff : D.IsOffDivisor (-s, -1) := ⟨by simp,
    fun v statusFlagWeight ↦ hs v (by
      simp only [DivisorFiltrationData.windowLogLinearForm] at statusFlagWeight
      simp [rowLinearPolynomial]
      linear_combination -statusFlagWeight)⟩
  have hstep : ∀ e, (rowPolynomialPreimage D S i (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix 1 (-s) e) ≤ rowPolynomialPreimage D S i e := fun e ↦ by
    have hc : polynomialMulMatrix P (e + 1) (k * i + e + 1) * linearPolynomialMulMatrix 1 (-s) e =
        linearPolynomialMulMatrix 1 (-s) (k * i + e) * polynomialMulMatrix P e (k * i + e) := by
      rw [linear_mul_matrix_eq_polynomial_mul, linear_mul_matrix_eq_polynomial_mul,
        GradedMatrixCalculus.polynomial_mul_matrix_mul _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]) _,
        GradedMatrixCalculus.polynomial_mul_matrix_mul _ (by omega) _, mul_comm P]
    rw [rowPolynomialPreimage, rowPolynomialPreimage, ← add_assoc, subspace_pullback_pullback_eq_mul, hc, ← subspace_pullback_pullback_eq_mul, subspace_pullback_inf,
      D.divisor_level_comap_off_divisor hoff,
      GradedSubspaceFamily.const_graded_family_saturated S 1 (-s) (k * i + e) fun h ↦ one_ne_zero (congrArg Prod.fst h)]
  refine (rank_le_sum_evaluation_ranks hq hstep e).trans (sum_le_sum fun r _ ↦ ?_)
  set n := k * i + (r + 1) with hn
  set b : SaturatedGradedFamily M := (D.saturatedDivisorFamily n).meet_closed (const S)
  have himage : (rowPolynomialPreimage D S i (r + 1)).map (homogeneousEvaluationMatrix (s, 1) (r + 1)) ≤ b.evaluationFiber (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e ↦ (b.b e).map (homogeneousEvaluationMatrix (s, 1) e)) n)
    rw [← matrix_map_unit_smul hP.isUnit _ _,
      ← PolynomialFamilyGeneration.evaluation_mul_polynomial_mul_matrix (s, 1) (e := r + 1) (e' := n) hd (by omega),
      ← subspace_map_map_eq_mul]
    exact subspace_map_mono _ ((matrix_map_comap_le _ _).trans
      (inf_le_inf_right _ (D.divisor_level_le_generated_of_le le_rfl)))
  have hfiber : b.evaluationFiber p ≤ S ⊓ (D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - (k * i + r : ℕ)) := by
    have hidx : D.signedRelRank ((D.totalWindowRadius : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [DivisorFiltrationData.signedRelRank, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.generated_fiber_step_eq, hidx, inf_comm]
    exact le_inf (evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_left) p)
      ((evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right) p).trans (evaluation_fiber_const S p).le)
  calc _ ≤ subspaceRank (b.evaluationFiber (s, 1)) := subspace_rank_mono himage
    _ = subspaceRank (b.evaluationFiber p) := by rw [rank_evaluation_fiber_eq_asymptotic b hq, rank_evaluation_fiber_eq_asymptotic b hp]
    _ ≤ _ := subspace_rank_mono hfiber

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

open GradedLeadingTerms in
theorem exists_projection_pythagorean m : ∃ π, IsFiltrationSliceProjection c m π := by
  refine ⟨uniformEventProb c m, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [commonFiltrationSlice, ← c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.1 m]
    exact ⟨fun _ ↦ w, trivial, rfl⟩
  · intro w hw
    obtain ⟨h, h'⟩ := Submodule.mem_inf.1 hw
    refine grade_component_eq_self_of_mem (c := c) (m := m) h ?_
    rw [integerStep, Int.cast_neg]
    exact h'
  · intro w hw
    have h := sub_component_mem_next_step (c := c) (m := m) hw
    rw [integerStep, Int.cast_add, Int.cast_one] at h
    exact h
  · intro w hw
    apply (mem_step_iff_lower_components_zero (c := c) (m := m + 1)).1 _ m (by omega)
    rw [integerStep, Int.cast_add, Int.cast_one]
    exact hw
  · exact fun S hS w hw ↦ (c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩

theorem next_step_inf_common_slice_eq_bot (m : ℤ) : c.z.step (m + 1) ⊓ commonFiltrationSlice c m = ⊥ := by
  obtain ⟨π, hπ⟩ := exists_projection_pythagorean c m
  refine eq_bot_iff.2 (le_of_unit_submodule_le fun w hw ↦ mem_unit_bot_iff.2 ?_)
  obtain ⟨hn, hs⟩ := mem_unit_inf_iff.1 hw
  exact (hπ.fix w hs).symm.trans (hπ.zero w hn)

open GradedLeadingTerms in
theorem common_slice_eq_bot_below_radius {m : ℤ} (h : m < -c.R) : commonFiltrationSlice c m = ⊥ := by
  refine eq_bot_iff.2 (inf_le_right.trans_eq ?_)
  simpa only [integerStep, Int.cast_neg] using
    integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral (m := -m) (by omega)

/-- Bounds the sum of ranks of subspaces lying in distinct common slices and in a fixed ambient subspace. -/
theorem sum_rank_le_of_le_common_slices {T} {Y : ℕ → M.Sub Unit} N (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ commonFiltrationSlice c (c.R - i)) : ∑ i ∈ Finset.range N, subspaceRank (Y i) ≤ subspaceRank T := by
  have hsum : ∀ n, subspaceRank ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, subspaceRank (Y i) := by
    intro n
    induction n with
    | zero => simp [subspace_rank_bot]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        rw [inf_comm]
        refine eq_bot_iff.2 ((inf_le_inf (Finset.sup_le fun i hi ↦ ?_) (hY n)).trans
          (next_step_inf_common_slice_eq_bot c (c.R - n)).le)
        refine (hY i).trans (inf_le_left.trans (c.z.anti ?_))
        exact_mod_cast Int.add_one_le_iff.2 (by have := Finset.mem_range.1 hi; omega : (c.R : ℤ) - n < c.R - i)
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

/-- A slice projection sends the selected coefficient of a transformed tuple to the corresponding line evaluation under the step conditions. -/
theorem IsFiltrationSliceProjection.project_slice_mem_line_evaluation {𝔟 : SaturatedGradedFamily M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : generated_subspace_action M.W (homogeneousSubstitutionMatrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ ↦ κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : IsFiltrationSliceProjection c (c.R - i) π) : (fun _ ↦ π (κ i)) ∈ (𝔟.gradedJetEvaluation g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · let q := 2 * c.R + 1
    let j : Fin q := ⟨i, by dsimp [q]; omega⟩
    have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    refine (le_iSup (fun l : Fin q ↦ 𝔟.shiftedMeet g c.z c.R l ⊓ c.z'.step (l - c.R)) j)
      (Submodule.mem_inf.2 ⟨?_, ?_⟩)
    · rw [SaturatedGradedFamily.shiftedMeet]
      refine mem_unit_sup_iff_exists_sub.2 ⟨κ i, mem_unit_matrix_image_iff.2 ?_, ?_⟩
      · refine ⟨generated_subspace_action M.W (trunc K q e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
        · exact (le_iSup (fun d ↦ ((𝔟.b d).pullbackTensorValuation (homogeneousSubstitutionMatrix g d)).map (trunc K q d)) e)
            ⟨κ, hκ, rfl⟩
        · refine (mem_coordinate_product_iff _ _).2 fun l ↦ ?_
          rw [matrix_action_trunc_eq_ite _ _]
          by_cases hl : (l : ℕ) < e <;> simp only [hl, ↓reduceDIte]
          exacts [h ⟨l, hl⟩, Submodule.zero_mem _]
        · rw [GradedLeadingTerms.matrix_action_pi_component j, matrix_action_trunc_eq_ite _ _, dif_pos i.isLt]
      · have hs := hπ.sub (κ i) (by rw [hc]; simpa using h i)
        change π (κ i) - κ i ∈ (c.z.step ((c.R : ℝ) - (i : ℕ) + 1)).unitSubmodule
        rw [← neg_sub (κ i) (π (κ i)), ← hc]
        exact neg_mem hs
    · change (fun _ : Unit ↦ π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
  · have hm := hπ.mem (κ i)
    rw [common_slice_eq_bot_below_radius c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

open Finset in
private theorem sum_range_descending_eq_triangular k : ∑ i ∈ range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), sum_add_distrib, ih,
      sum_const, card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

open Finset in
/-- Evaluates a weighted sum of filtration step ranks using the first two moments and the ambient rank. -/
private theorem weighted_sum_step_ranks_eq_moments (hx : IsBoundedIntegralFiltration x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ range N, (N - i : ℝ) * subspaceRank (x.step (R - i)) =
      (radialNorm x ^ 2 + (2 * (N - R) + 1) * x.slopeMoment + (N - R) * (N - R + 1) * M.totalValuation) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop (i : ℕ) : subspaceRank (x.step (R - (2 * R + i : ℕ))) = M.totalValuation := by
    have h : (R : ℝ) - (2 * R + i : ℕ) ≤ -R := by push_cast; linarith
    have ht := x.anti h
    rw [hx.2.1] at ht
    rw [top_unique ht, rank_top_eq_card_mul_system_rank]
    simp
  have hm := hx.radial_norm_sq_eq_weighted_rank_sum
  simp_rw [mul_sub, sub_right_comm (2 * (R : ℝ)) _ 1, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at hm
  rw [sum_range_add]
  simp_rw [htop, Nat.cast_add, add_sub_add_left_eq_sub, ← sum_mul, sum_range_descending_eq_triangular,
    sub_mul, sum_sub_distrib, ← mul_sum]
  push_cast
  linear_combination -hm / 2 - (R + k + 1 / 2 : ℝ) * hx.degree_realization_endpoint_identity

open Finset DigitFiltrations in
/-- Bounds the triangular sum of filtration step ranks in terms of ambient rank and the first two filtration moments. -/
theorem sum_step_ranks_le_moment_bound (hx : IsBoundedIntegralFiltration x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n} (hn : 2 * R ≤ n) :
    ∑ d ∈ range (n + 1), ∑ i ∈ range (d + 1), subspaceRank (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.totalValuation - (n + 1) * totalRankDeficit x a + weightedRankDeficit x a := by
  obtain rfl : a = R - s := by linarith
  rw [PolynomialBundleEstimates.sum_range_sum_range_succ_eq_weighted]
  have hb := weighted_sum_step_ranks_eq_moments hx (N := s + (n + 1)) (by omega)
  rw [sum_range_add] at hb
  simp_rw [Nat.cast_add, add_sub_add_left_eq_sub, ← sub_sub] at hb
  have hnn : 0 ≤ ∑ i ∈ range s, (((s : ℝ) + ((n : ℝ) + 1)) - i) * subspaceRank (x.step (R - i)) :=
    sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.2 (by
      have h : (i : ℝ) < s := by exact_mod_cast mem_range.1 hi
      linarith [Nat.cast_nonneg (α := ℝ) n])) (subspace_rank_nonneg _)
  rw [Nat.cast_choose_two, totalRankDeficit, weightedRankDeficit]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end FiltrationRankBounds
end Shukta.PolynomialFiltrations
end
noncomputable section
namespace Shukta.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {S : Set (X × X)} {n n' x y z : X}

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
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space

class FilteredSubspaceSystem.IsDense {K : Type} [Field K] (W : FilteredSubspaceSystem K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι = Set.univ
  has_nontrivial_field_element : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace DigitFiltrations
variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type}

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
  rw [finsetBoxFold, ← Finset.length_toList]
  induction s.toList with
  | nil => simp [zero_smul_cone_point]
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, ih, List.length_cons, Nat.cast_succ]
    rw [← smul_box_smul_same, one_smul, cone_box_comm]

theorem fin_two_filtration_convolution (u : Fin 2 → M.F) : finsetBoxFold Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    finset_box_fold_insert_of_mem_cone (two_generator_cone_is_additive (u 0) (u 1)) (by decide),
    finset_box_fold_singleton]
  exact Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨1, 0, by simp⟩, fun _ ↦ ⟨0, 1, by simp⟩⟩
end DigitFiltrations

end Shukta
end

namespace Shukta.PrimeLocalFiltrationGeometry

export Shukta.DigitFiltrations (DigitSampleSpace digitProductMeasure Loc uniformEventProb IsLocallyUniform Indep renameDigits)
abbrev finiteRenamingGroup := Shukta.finiteRenamingGroup RichIndex

structure ShiftScaleData where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  shift_scale_tendsto_atTop : Tendsto J atTop atTop
  n : ℕ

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
instance instFactPrimeOfNatPrimes (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance instNeZeroNatPrimesPow (P : Nat.Primes) n : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

inductive LiftedFiltration
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)

/-- A cone with a renaming action and local CAT(0) spaces. -/
structure ModularShiftCone (R : ShiftScaleData) where
  X : Type
  [cone : BoxPairingCone X]
  [act : MulAction RenamingSequence X]
  B : LiftedFiltration → Type
  [localMetricSpace : ∀ 𝔭, MetricSpace (B 𝔭)]
  [localCompleteCAT0Space : ∀ 𝔭, CompleteCAT0Space (B 𝔭)]
  [localRenamingAction : ∀ 𝔭, MulAction RenamingSequence (B 𝔭)]
  [local_renaming_isometric : ∀ 𝔭, IsIsometricSMul RenamingSequence (B 𝔭)]

open ModularShiftCone in
attribute [instance] cone act localMetricSpace localCompleteCAT0Space localRenamingAction local_renaming_isometric

namespace TranslationPairingCone

/-- Finite index types for variables and groups. -/
structure GroupwiseUniformShiftData (R : ShiftScaleData) where
  σ : Type
  [variableIndexFintype : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [groupIndexDecidableEq : DecidableEq ι]

open GroupwiseUniformShiftData in
attribute [instance] variableIndexFintype fι groupIndexDecidableEq

end TranslationPairingCone

end Shukta.PrimeLocalFiltrationGeometry
end
end
