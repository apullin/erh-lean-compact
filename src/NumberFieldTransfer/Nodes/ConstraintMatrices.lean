module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import PolynomialFiltration.DivisorGeneration
public import Mathlib.NumberTheory.NumberField.House

/-! Represents node constraints by truncated integral symmetric-power matrices and bounds their entries at every archimedean embedding. -/

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta PolynomialFiltrations IntegralNodeDegreeEstimates

variable {O : Type} [CommRing O] {k : ℕ}

/-- Stacks truncated symmetric power matrices of the adjugates of the integral node matrices. -/
def integralNodeConstraintMatrix (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (NodeStepIndices R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * homogeneousSubstitutionMatrix (integralNodeMatrices i.1).adjugate e) i.2 j

theorem trunc_mul_apply {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem map_trunc_matrix {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem map_trunc_mul_apply {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← map_trunc_matrix φ, ← Matrix.map_mul]
  rfl

theorem norm_coeff_mul_linear_le {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

/-- Multiplying by a power of a bounded linear polynomial increases a uniform coefficient norm bound by at most the corresponding power of twice its height. -/
theorem norm_coeff_mul_linear_pow_le {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact norm_coeff_mul_linear_le ih ha hb m

/-- A symmetric power matrix entry is bounded by twice the original entry bound raised to the symmetric power degree. -/
theorem norm_symm_power_matrix_entry_le {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖homogeneousSubstitutionMatrix g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := norm_coeff_mul_linear_pow_le (norm_coeff_mul_linear_pow_le h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

/-- Mapping the integral node matrix into a field gives the node blocks defined using the determinant-one coordinate changes. -/
theorem map_integral_node_matrix_eq_blocks {K : Type} [Field K] (φ : O →+* K) (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (integralNodeMatrices v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (integralNodeConstraintMatrix integralNodeMatrices R e).map φ = Matrix.of fun i j => jetExtractionMatrix ((integralNodeMatrices i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((integralNodeMatrices i.1).map φ).det = 1 := by
    rw [show ((integralNodeMatrices i.1).map φ).det = φ (integralNodeMatrices i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (integralNodeMatrices i.1).adjugate.map φ = ((integralNodeMatrices i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : homogeneousSubstitutionMatrix ((integralNodeMatrices i.1).map φ).adjugate e = (homogeneousSubstitutionMatrix ((integralNodeMatrices i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← homogeneous_substitution_matrix_mul, Matrix.mul_adjugate, hK, one_smul, homogeneous_substitution_matrix_one]
  simp only [Matrix.map_apply, Matrix.of_apply, integralNodeConstraintMatrix, jetExtractionMatrix]
  rw [map_trunc_mul_apply, homogeneous_substitution_matrix_map, hadj, hinv]

/-- The node coefficient subspace is the pullback of the node step box along the integral constraint matrix after mapping to the field. -/
theorem node_subspace_eq_integral_pullback {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (φ : O →+* K) (D : DivisorFiltrationData M k)
    (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (integralNodeMatrices v).map φ) (one : ∀ v, (integralNodeMatrices v).det = 1)
    (e : ℕ) : D.divisorConstrainedLevel e = (lam D.z D.R).pullbackTensorValuation ((integralNodeConstraintMatrix integralNodeMatrices D.R e).map φ) := by
  have hCoordinateFormula : (integralNodeConstraintMatrix integralNodeMatrices D.R e).map φ = Matrix.of fun i j => jetExtractionMatrix (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [map_integral_node_matrix_eq_blocks φ integralNodeMatrices one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [hCoordinateFormula, D.divisor_level_eq_iInf_jet_comap]
  simp only [integralStepWindow, lam, PolynomialFiltrations.coordinateProduct, RankedSubspaceSystem.matrix_comap_iInf, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul _ _ _).trans ((congrArg (fun t => SubspaceSystem.Sub.pullbackTensorValuation t _) ?_).trans
    (SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : NodeStepIndices D.R) (fun b hb => by simp [hb])]
  simp

/-- The complex image of each integral node matrix entry is bounded by twice the node height raised to the coefficient degree. -/
theorem norm_integral_node_matrix_entry_le (σ : O →+* ℂ) (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (integralNodeMatrices v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : NodeStepIndices R) (j : Fin e) :
    ‖σ (integralNodeConstraintMatrix integralNodeMatrices R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [integralNodeConstraintMatrix]
  rw [map_trunc_mul_apply, homogeneous_substitution_matrix_map, trunc_mul_apply]
  split_ifs with hi
  · refine norm_symm_power_matrix_entry_le (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

/-- The house of each integral node matrix entry is bounded by twice the node height raised to the coefficient degree. -/
theorem house_integral_node_matrix_entry_le {L : Type} [Field L] [NumberField L] (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : NodeStepIndices R)
    (j : Fin e) : NumberField.house ((integralNodeConstraintMatrix integralNodeMatrices R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact norm_integral_node_matrix_entry_le (τ.comp (algebraMap (𝓞 L) L)) integralNodeMatrices
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end ShuktaAnalysis.Field
