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
def integralNodeConstraintMatrix (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) e : Matrix (NodeStepIndices R) (Fin e) O :=
  fun i j ↦ (trunc O (2 * R i.1) e * homogeneousSubstitutionMatrix (integralNodeMatrices i.1).adjugate e) i.2 j

/-- The node coefficient subspace is the pullback of the node step box along the integral constraint matrix after mapping to the field. -/
theorem node_subspace_eq_integral_pullback {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (φ : O →+* K) (D : DivisorFiltrationData M k)
    (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (integralNodeMatrices v).map φ) (one : ∀ v, (integralNodeMatrices v).det = 1)
    (e : ℕ) : D.divisorConstrainedLevel e = (lam D.z D.R).pullbackTensorValuation ((integralNodeConstraintMatrix integralNodeMatrices D.R e).map φ) := by
  have hinv v : (homogeneousSubstitutionMatrix (D.g v) e)⁻¹ =
      Matrix.map (homogeneousSubstitutionMatrix (integralNodeMatrices v).adjugate e) φ := by
    apply Matrix.inv_eq_right_inv
    simp [hg, ← homogeneous_substitution_matrix_map, ← Matrix.map_mul,
      ← homogeneous_substitution_matrix_mul, Matrix.adjugate_mul, one, homogeneous_substitution_matrix_one]
  ext x
  simp [D.divisor_level_eq_iInf_jet_comap, RankedSubspaceSystem.mem_subspace_iInf_of_finite, lam, Sigma.forall,
    integralStepWindow, mem_coordinate_product_iff, generated_subspace_action_apply, jetExtractionMatrix, hinv,
    integralNodeConstraintMatrix, Matrix.mul_apply, trunc, apply_ite φ]

/-- Multiplying by a power of a bounded linear polynomial increases a uniform coefficient norm bound by at most the corresponding power of twice its height. -/
theorem norm_coeff_mul_linear_pow_le {A : Type*} [NormedCommRing A] {p} {B H} {a b : A} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) n m : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    simp only [pow_succ, ← mul_assoc]
    set q := p * (C a * X + C b) ^ n
    have h i {c : A} (hc : ‖c‖ ≤ H) := norm_mul_le_of_le (ih i) hc
    cases m <;> simp [mul_add, ← mul_assoc]
    · exact (h 0 hb).trans (by nlinarith [(norm_nonneg _).trans (h 0 ha)])
    · rename_i m
      exact (norm_add_le ..).trans (by nlinarith [h m ha, h (m + 1) hb])

/-- The house of each integral node matrix entry is bounded by twice the node height raised to the coefficient degree. -/
theorem house_integral_node_matrix_entry_le {L : Type} [Field L] [NumberField L] (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H}
    (hg : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ H) R e i
    (j : Fin e) : NumberField.house ((integralNodeConstraintMatrix integralNodeMatrices R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  let σ := (NumberField.canonicalEmbedding L).comp (algebraMap (𝓞 L) L)
  let g := (integralNodeMatrices i.1).adjugate.map σ
  have hg' (a b : Fin 2) : ‖g a b‖ ≤ H := by
    fin_cases a <;> fin_cases b <;> simp [g, Matrix.adjugate_fin_two, σ] <;> exact hg ..
  have hH := (norm_nonneg _).trans (hg' 0 0)
  change ‖σ _‖ ≤ _
  simp [integralNodeConstraintMatrix, Matrix.mul_apply, trunc, ite_mul, apply_ite σ,
    homogeneousSubstitutionMatrix, rowLinearPolynomial, ← coeff_map]
  erw [Fin.sum_univ_eq_sum_range (fun r ↦ if (i.2 : ℕ) = r then coeff _ r else 0), Finset.sum_ite_eq]
  split
  · have h := norm_coeff_mul_linear_pow_le
        (norm_coeff_mul_linear_pow_le (p := 1) (B := 1) (by intro; aesop) (hg' 0 0) (hg' 0 1) j)
        (hg' 1 0) (hg' 1 1) (e - 1 - j) i.2
    rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h
  · simp
    positivity

end ShuktaAnalysis.Field
