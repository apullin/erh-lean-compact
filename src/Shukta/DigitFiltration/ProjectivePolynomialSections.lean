module

public import Shukta.DigitFiltration.ProjectiveCoordinateGradings
public import Shukta.DigitFiltration.ProjectiveRealizationClosure
public import Shukta.PolynomialFiltration.DivisorFiberConvolution

/-! Develops graded root operators and regular specialization for polynomial special linear representations, and characterizes optimal projective directions through section determinants, degrees, and node multiplicities. -/

section
section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations

section ProjectiveNodeBounds
variable {k : Type} [Field k] {ι : Type}
/-- The maximum of the natural degrees of the two polynomials. -/
def polynomialPairNatDegree (f g : k[X]) := max f.natDegree g.natDegree
/-- Forms the fiber equation of a polynomial pair at the chosen projective value. -/
def fiberEquationPolynomial (l : OnePoint k) f g := l.elim f fun v ↦ g - C v * f
/-- Uses root multiplicity at a finite point and degree deficit relative to the degree bound at infinity. -/
def projectiveVanishingOrder (b : OnePoint k) (D : ℕ) (q : k[X]) :=
  b.elim (D - q.natDegree) fun v ↦ rootMultiplicity v q
open Classical in
def valuation_node_pairing_bound (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if fiberEquationPolynomial l f g = 0 then a else min (a : ℤ) (2 * projectiveVanishingOrder b (polynomialPairNatDegree f g) (fiberEquationPolynomial l f g) - a)
/-- Adds the pairing bounds over the indexed nodes and subtracts twice the maximum polynomial degree. -/
def nodePairingScore (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :=
  ∑ v ∈ N, valuation_node_pairing_bound (a v) (b v) (l v) f g - 2 * polynomialPairNatDegree f g
/-- Evaluates the node pairing score when each projective node is paired with itself. -/
def projectiveDiagonalNodeScore (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := nodePairingScore a N id id f g
open Classical in
/-- Returns the projective point represented by the ratio of the second coordinate to the first, using infinity for a zero first coordinate. -/
def projectiveRatio x y := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
/-- Evaluates a polynomial pair as a projective ratio using leading coefficients at infinity. -/
def evalProjectivePolynomialPair (f g : k[X]) (s : OnePoint k) :=
  s.elim (projectiveRatio (f.coeff (polynomialPairNatDegree f g)) (g.coeff (polynomialPairNatDegree f g))) fun v ↦ projectiveRatio (f.eval v) (g.eval v)
/-- A coprime polynomial pair maximizes the diagonal node score over all coprime polynomial pairs. -/
def IsOptimalProjectivePolynomialPair (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → projectiveDiagonalNodeScore a N f' g' ≤ projectiveDiagonalNodeScore a N f g
end ProjectiveNodeBounds

section Split
variable {k : Type} [Field k] {ι : Type}
/-- Both polynomials have bounded degree and their fiber equations satisfy the required vanishing multiplicities at the selected nodes. -/
def SatisfiesNodeMultiplicityBounds (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) D x y :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧
    ∀ v ∈ N, fiberEquationPolynomial (l v) x y = 0 ∨ 2 * n v ≤ projectiveVanishingOrder (b v) D (fiberEquationPolynomial (l v) x y)
/-- Multiplies the powers of the linear factors at the finite nodes, using twice the specified multiplicities. -/
def finiteNodeMultiplicityProduct (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :=
  ∏ v ∈ N, (b v).elim 1 fun c ↦ (X - C c) ^ (2 * n v)
end Split
def wt p (ω : OnePoint (ZMod p) → ℝ≥0) e v :=
  2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
/-- The finite set of projective points given by the images of zero, two, and three in the prime field. -/
def projectiveTestNodes (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
open MetricCone CompleteCAT0Space PolynomialFiltrations Matrix
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- An integer projection grading with upper and lower root actions, graded polynomial coefficients, and the specified relation between the transformed grade cuts. -/
structure GradedRootOperators (M : RankedSubspaceSystem.{0} K) extends IntegerProjectionGrading M where
  U : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra
  V : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra
  u : K → M.toSubspaceSystem.admissibleEndomorphismAlgebra
  v : K → M.toSubspaceSystem.admissibleEndomorphismAlgebra
  U_zero : U 0 = 1
  upper_coeff_zero_eq_one : V 0 = 1
  lower_coeff_shifts_projection : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  upper_coeff_shifts_projection : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  lower_root_block_eq_power_smul : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  lower_root_block_eq_zero_of_lt : ∀ α i j, j < i → π i * u α * π j = 0
  upper_root_block_eq_power_smul : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  upper_root_block_eq_zero_of_lt : ∀ β i j, i < j → π i * v β * π j = 0
  lower_root_add : ∀ α β, u (α + β) = u α * u β
  upper_root_add : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toIntegerProjectionGrading.upperGradeSubspace i).endomorphismImage (u 1) = (toIntegerProjectionGrading.lowerGradeSubspace (-i)).endomorphismImage (v 1)

def GradedRootOperators.IsEndomorphismStable (S : GradedRootOperators M) T :=
  (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T

structure SpecialLinearFiltrationAction (M : RankedSubspaceSystem.{0} K) extends GradedRootOperators M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ
  rep_lower_unipotent_eq : ∀ α, (ρ (sl2LowerUnipotent α)).1 = u α
  rep_upper_unipotent_eq : ∀ β, (ρ (sl2UpperUnipotent β)).1 = v β
  rep_diagonal_torus_eq : ∀ t : Kˣ, (ρ (sl2DiagonalTorus t)).1 = toIntegerProjectionGrading.gradeScalarEndomorphism fun i ↦ (t : K) ^ (-2 * i - 1)

/-- Chooses a lower unipotent matrix at finite projective points and the Weyl matrix at infinity. -/
def sl2ProjectiveSection (s : OnePoint K) :=
  s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ sl2LowerUnipotent

/-- Acts on the grading filtration by the special linear matrix associated with a projective point. -/
def SpecialLinearFiltrationAction.projectiveOrbitFiltration (S : SpecialLinearFiltrationAction M) s := unitFiltrationAction (S.ρ (sl2ProjectiveSection s)) S.toIntegerProjectionGrading.gradingFiltration

/-- Evaluates the generalized binomial coefficient of an affine integer function and casts it to the field. -/
def affineBinomialSequence (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K :=
  fun i ↦ ((Ring.choose (a * i + b) n : ℤ) : K)
end Shukta.DigitFiltrations
end
noncomputable section
namespace Shukta.DigitFiltrations
open SubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}


open Stab in
/-- The subalgebra of endomorphisms preserving the specified subspace. -/
def subspaceStabilizerSubalgebra (S : M.Sub Unit) : Subalgebra K M.admissibleEndomorphismAlgebra where
  carrier := {f | Stab f S}
  mul_mem' := mul
  add_mem' := add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (trivialObject S).smul c

namespace IntegerProjectionGrading
variable (G : IntegerProjectionGrading M) {f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra}

theorem endomorphism_ext_grade_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.endomorphism_ext_mul_grade_left fun a ↦ G.endomorphism_ext_mul_grade_right fun b ↦ h a b

open Finset RankedSubspaceSystem in
/-- A product of two endomorphisms is the sum of the contributions from the middle grades supporting both factors. -/
theorem mul_eq_sum_grade_blocks s (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm ↦
    (h m hm).elim (fun h ↦ by simp [h]) fun h ↦ by simp [mul_assoc, h]
  rw [← sub_eq_zero]
  refine endomorphism_eq_zero_of_rank_tendsto G.tendsto_rank_one_sub_sum_projections ((eventually_ge_atTop s).mono fun t ht ↦ ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [sum_subset ht fun m _ hm ↦ zero m hm, mul_sub, sub_mul, mul_one, mul_sum, sum_mul]
  exact this ▸ (endomorphism_rank_mul_le_factors _ _).1.trans (endomorphism_rank_mul_le_factors _ _).2

/-- If nonzero blocks follow an injective index map, multiplying by the input projection equals projecting the output to its image grade. -/
theorem mul_projection_eq_of_block_support {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    b : f * G.π b = G.π (σ b) * f := G.endomorphism_ext_mul_grade_left fun a ↦ by
  rw [← mul_assoc, ← mul_assoc, G.grade_projection_mul_eq_if]
  split_ifs with ha
  · subst ha
    refine G.endomorphism_ext_mul_grade_right fun c ↦ ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.mul_eq_zero_of_ne b c (Ne.symm hc), mul_zero, h (σ b) c fun e ↦ hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def shiftedMeet (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, endomorphismImageTop (G.π l)
theorem image_grade_span_eq_iSup f s : (G.shiftedMeet s).endomorphismImage f = ⨆ l ∈ s, endomorphismImageTop (f * G.π l) := by
  rw [shiftedMeet, ← G.grade_set_projection_image_eq_iSup, G.image_grade_set_projection_eq_iSup]

theorem end_image_le_grade_span_iff {s : Set ℤ} : endomorphismImageTop f ≤ G.shiftedMeet s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  rw [shiftedMeet, ← G.grade_set_projection_image_eq_iSup, end_image_le_idem_image_iff (G.grade_set_projection_idempotent s)]
  refine ⟨fun h a ha ↦ ?_, fun h ↦ G.endomorphism_ext_mul_grade_left fun a ↦ ?_⟩
  · rw [← h, ← mul_assoc, uniformEventProb, grade_projection_mul_scalar_end, Set.indicator_of_notMem ha, zero_smul, zero_mul]
  · rw [← mul_assoc, uniformEventProb, grade_projection_mul_scalar_end]
    by_cases ha : a ∈ s <;> simp [ha, h]

/-- The image of a grade span is contained in a target grade span exactly when all blocks from its grades to outside the target vanish. -/
theorem image_grade_span_le_iff_blocks_zero {s t : Set ℤ} :
    (G.shiftedMeet s).endomorphismImage f ≤ G.shiftedMeet t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.image_grade_span_eq_iSup, iSup₂_le_iff]
  simp only [G.end_image_le_grade_span_iff, ← mul_assoc]
  exact ⟨fun h a ha b hb ↦ h b hb a ha, fun h b hb a ha ↦ h a ha b hb⟩


theorem grade_scalar_stabilizes_grade_span φ s : Stab (G.gradeScalarEndomorphism φ) (G.shiftedMeet s) :=
  G.image_grade_span_le_iff_blocks_zero.2 fun a ha b hb ↦ by rw [G.grade_projection_mul_scalar_end, smul_mul_assoc, G.mul_eq_zero_of_ne a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]

/-- The endomorphism agrees with the identity on blocks whose output grade is at most their input grade. -/
def HasIdentityOnUpperGradeBlocks (g : M.admissibleEndomorphismAlgebra) := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}



open Finset in
theorem HasIdentityOnUpperGradeBlocks.mul (hf : G.HasIdentityOnUpperGradeBlocks f) (hg : G.HasIdentityOnUpperGradeBlocks g) : G.HasIdentityOnUpperGradeBlocks (f * g) := fun a b hab ↦ by
  rw [← mul_assoc, mul_assoc _ g, G.mul_eq_sum_grade_blocks {a}, sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a b hab]
  intro m hm
  rcases lt_or_gt_of_ne (mt mem_singleton.2 hm) with h | h
  · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.mul_eq_zero_of_ne m b (by omega)])
  · exact .inl (by rw [hf a m h.le, G.mul_eq_zero_of_ne a m h.ne])

theorem HasIdentityOnUpperGradeBlocks.projector_eq_one_of_le_lower (h : G.HasIdentityOnUpperGradeBlocks g) (h' : ∀ i, Stab g (G.lowerGradeSubspace i)) : g = 1 := G.endomorphism_ext_grade_blocks fun a b ↦ by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [(G.image_grade_span_le_iff_blocks_zero (s := .Iio a) (t := .Iio a)).1 (h' a) a (lt_irrefl a) b hab, G.mul_eq_zero_of_ne a b hab.ne']
end IntegerProjectionGrading
open Finset in
/-- A finite polynomial with module-valued coefficients over an infinite field has zero coefficients if all its evaluations vanish. -/
theorem coeff_eq_zero_of_eval_sum_eq_zero [Infinite K] {V} [AddCommGroup V] [Module K V] {n} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ range n, α ^ l • c l = 0) {l} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ ↦ ?_
  have hp : ∑ k ∈ range n, C (φ (c k)) * X ^ k = 0 := funext fun α ↦ by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero, ← this]
    exact sum_congr rfl fun k _ ↦ mul_comm _ _
  have := congrArg (coeff · l) hp
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, hl] using this

/-- A root action has graded polynomial blocks with a fixed shift sign, normalized constant coefficient, and additive parameter law. -/
structure HasSignedRootExpansion (G : IntegerProjectionGrading M) (ε : ℤ) (U : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) (u : K → M.toSubspaceSystem.admissibleEndomorphismAlgebra) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  unitPaddedProduct : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem GradedRootOperators.lower_root_has_signed_expansion (S : GradedRootOperators M) : HasSignedRootExpansion S.toIntegerProjectionGrading 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by simpa using S.lower_coeff_shifts_projection i l
  unitPaddedProduct α i l := by simpa using S.lower_root_block_eq_power_smul α i l
  off α i j hij := S.lower_root_block_eq_zero_of_lt α i j (by omega)
  add := S.lower_root_add

theorem GradedRootOperators.upper_root_has_signed_expansion (S : GradedRootOperators M) : HasSignedRootExpansion S.toIntegerProjectionGrading (-1) S.V S.v where
  sign := .inr rfl
  zero := S.upper_coeff_zero_eq_one
  deg i l := by simpa [← sub_eq_add_neg] using S.upper_coeff_shifts_projection (i - l) l
  unitPaddedProduct α i l := by simpa [← sub_eq_add_neg] using S.upper_root_block_eq_power_smul α (i - l) l
  off α i j hij := S.upper_root_block_eq_zero_of_lt α i j (by omega)
  add := S.upper_root_add

namespace HasSignedRootExpansion
variable {G : IntegerProjectionGrading M} {ε : ℤ} {U : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra} {u : K → M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : HasSignedRootExpansion G ε U u)
include h

theorem cases i j : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases h.sign with rfl | rfl
  · exact if hj : j < i then .inl (by omega) else .inr ⟨(j - i).toNat, by omega⟩
  · exact if hj : i < j then .inl (by omega) else .inr ⟨(i - j).toNat, by omega⟩

theorem diagonalEmbedding α i : G.π i * u α * G.π i = G.π i := by simpa [h.zero, G.idem] using h.unitPaddedProduct α i 0

theorem lower_root_zero_eq_one : u 0 = 1 := G.endomorphism_ext_grade_blocks fun a b ↦ by
  rw [mul_one, G.grade_projection_mul_eq_if]
  rcases h.cases a b with hab | ⟨_ | l, rfl⟩
  · rw [h.off 0 a b hab, if_neg (by rintro rfl; simp at hab)]
  · simpa using h.diagonalEmbedding 0 a
  · rw [h.unitPaddedProduct, zero_pow (by omega), zero_smul, if_neg (by rcases h.sign with rfl | rfl <;> omega)]

def toActionUnit (α : K) : M.admissibleEndomorphismAlgebraˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.lower_root_zero_eq_one]
  inv_val := by rw [← h.add, neg_add_cancel, h.lower_root_zero_eq_one]

theorem action_unit_neg_eq_inv α : h.toActionUnit (-α) = (h.toActionUnit α)⁻¹ := Units.ext rfl

/-- A diagonal scalar sequence with the specified progression conjugates parameter scaling of the root action through the corresponding endomorphism identity. -/
theorem grade_scalar_mul_root_scaled {τ : ℤ → K} {t} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) α :
    G.gradeScalarEndomorphism τ * u (α * t) = u α * G.gradeScalarEndomorphism τ := G.endomorphism_ext_grade_blocks fun a b ↦ by
  simp only [← mul_assoc, G.grade_projection_mul_scalar_end, smul_mul_assoc]
  rw [mul_assoc _ (G.gradeScalarEndomorphism τ), G.grade_scalar_end_mul_projection, mul_smul_comm]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · simp [h.off _ a b hab]
  · rw [h.unitPaddedProduct, h.unitPaddedProduct, hτ, smul_smul, smul_smul]
    congr 1
    ring

theorem partitionStabilizer {T} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) α : Stab (u α) T :=
  G.stabilizes_of_all_grade_blocks fun i j ↦ by
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · exact h.off α i j hij ▸ Stab.inducedConstruction T
    · exact h.unitPaddedProduct α i l ▸ ((hU l).mul (hπ _)).smul _

open Finset in
/-- The block of a product of root actions expands into the sum over all pairs of coefficient degrees with the prescribed total shift. -/
theorem root_mul_block_eq_coeff_sum α β i (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Set.InjOn (fun l : ℕ ↦ i + ε * l) (range (n + 1)) := fun a _ b _ e ↦ by
    rcases h.sign with rfl | rfl <;> simp at e <;> omega
  have side : ∀ m ∉ (range (n + 1)).image (fun l : ℕ ↦ i + ε * l),
      G.π i * u α * G.π m = 0 ∨ G.π m * (u β * G.π (i + ε * n)) = 0 := fun m hm ↦ by
    rcases h.cases i m with hm' | ⟨l, rfl⟩
    · exact .inl (h.off α i _ hm')
    · have hl : n < l := by
        by_contra hl
        exact hm (mem_image.2 ⟨l, mem_range.2 (by omega), rfl⟩)
      exact .inr (by rw [← mul_assoc]; exact h.off β _ _ (by rcases h.sign with rfl | rfl <;> omega))
  rw [← mul_assoc, mul_assoc _ (u β), G.mul_eq_sum_grade_blocks _ side, sum_image inj]
  refine sum_congr rfl fun l hl ↦ ?_
  have e : i + ε * n = i + ε * l + ε * ↑(n - l) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hl))]
    ring
  rw [h.unitPaddedProduct, smul_mul_assoc, mul_assoc (U l), ← mul_assoc (G.π _), e, h.unitPaddedProduct, ← e, mul_smul_comm, smul_smul, ← mul_assoc]

open Finset in
theorem mul [Infinite K] l m : U l * U m = ((l + m).choose m : K) • U (l + m) := G.endomorphism_ext_mul_grade_right fun b ↦ by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + ε * ↑(l + m) := ⟨b - ε * ↑(l + m), by ring⟩
  have hsum : ∀ α : K, ∑ k ∈ range (l + m + 1),
      α ^ k • (U k * U (l + m - k) * G.π (i + ε * ↑(l + m)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * ↑(l + m)))) = 0 := fun α ↦ by
    have e1 := h.root_mul_block_eq_coeff_sum α 1 i (l + m)
    rw [← h.add, h.unitPaddedProduct, add_pow] at e1
    simp only [one_pow, mul_one, sum_smul, smul_sub, sum_sub_distrib, smul_smul] at e1 ⊢
    rw [← e1, sub_self]
  have := coeff_eq_zero_of_eval_sum_eq_zero hsum (l := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add, sub_eq_zero] at this
  rw [this, smul_mul_assoc]

/-- The span of the projected blocks of the root image equals the span of all coefficient images from the selected grades. -/
theorem iSup_root_image_grade_blocks s :
    ⨆ i, ((G.shiftedMeet s).endomorphismImage (u 1)).endomorphismImage (G.π i) = ⨆ l ∈ s, ⨆ m, endomorphismImageTop (U m * G.π l) := by
  simp only [G.image_grade_span_eq_iSup, RankedSubspaceSystem.endomorphism_image_iSup, ← endomorphism_image_mul_eq, ← mul_assoc]
  refine le_antisymm (iSup_le fun i ↦ iSup₂_le fun l hl ↦ ?_)
    (iSup₂_le fun l hl ↦ iSup_le fun k ↦ ?_)
  · rcases h.cases i l with hGradeOrdering | ⟨k, rfl⟩
    · simp [h.off 1 i _ hGradeOrdering, endomorphism_image_eq_bot_iff.2 rfl]
    · rw [h.unitPaddedProduct, one_pow, one_smul]
      exact le_iSup₂_of_le _ hl (le_iSup_of_le k le_rfl)
  · have := h.unitPaddedProduct 1 (l - ε * k) k
    rw [sub_add_cancel, one_pow, one_smul] at this
    exact le_iSup_of_le (l - ε * k) (le_iSup₂_of_le l hl (congrArg endomorphismImageTop this).ge)

/-- The span of all coefficient images from the selected grades is stable under both grade projections and the root coefficients. -/
theorem root_generated_span_stable [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, endomorphismImageTop (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, endomorphismImageTop (U m * G.π l)) := by
  simp only [Stab, RankedSubspaceSystem.endomorphism_image_iSup, ← endomorphism_image_mul_eq]
  refine ⟨fun i ↦ iSup₂_le fun l hl ↦ iSup_le fun m ↦ ?_,
    fun k ↦ iSup₂_le fun l hl ↦ iSup_le fun m ↦ ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.grade_projection_mul_eq_if]
    split_ifs with e
    · rw [e]
      exact le_iSup₂_of_le l hl (le_iSup_of_le m le_rfl)
    · rw [mul_zero, endomorphism_image_eq_bot_iff.2 rfl]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (Sub.endomorphism_image_smul_le _ _ ⊤).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end HasSignedRootExpansion
open Matrix

/-- An integer-indexed family of subspaces with the pointwise action of invertible endomorphisms. -/
def IntSubspaceFamily (M : RankedSubspaceSystem.{0} K) := ℤ → M.Sub Unit

instance instMulActionUnitsSubtypeEndWMemSubalgebraAdmissibleEndomorphismAlgebraIntSubspaceFamily : MulAction M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ (IntSubspaceFamily M) where
  smul g w i := (w i).endomorphismImage g.1
  one_smul w := funext fun i ↦ Sub.endomorphism_image_one (w i)
  mul_smul g g' w := funext fun i ↦ Sub.endomorphism_image_mul g.1 g'.1 (w i)


theorem IntSubspaceFamily.smul_eq_self_of_stab {g : M.admissibleEndomorphismAlgebraˣ} {w : IntSubspaceFamily M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i ↦ RankedSubspaceSystem.eq_of_le_of_rank_ge (h i) (rank_unit_subspace_image g (w i)).ge

namespace IntegerProjectionGrading
variable (G : IntegerProjectionGrading M)

def w₀ : IntSubspaceFamily M := G.upperGradeSubspace
/-- The opposite integer flag obtained by reversing the indices of the lower grading tails. -/
def oppositeFlag : IntSubspaceFamily M := fun i ↦ G.lowerGradeSubspace (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.admissibleEndomorphismAlgebraˣ where
  val := G.gradeScalarEndomorphism fun i ↦ (t : K) ^ c i
  inv := G.gradeScalarEndomorphism fun i ↦ (t : K) ^ (-c i)
  val_inv := by
    rw [← G.grade_scalar_endomorphism_mul, ← G.grade_scalar_endomorphism_one]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.grade_scalar_endomorphism_mul, ← G.grade_scalar_endomorphism_one]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem tor_mul_parameters c s t : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [tor, ← grade_scalar_endomorphism_mul, mul_zpow, Pi.mul_def]

theorem tor_add_weights c d t : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [tor, ← grade_scalar_endomorphism_mul, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem tor_smul_base_flag c t : G.tor c t • G.w₀ = G.w₀ :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ G.grade_scalar_stabilizes_grade_span _ (.Ici i)

theorem tor_smul_opposite_flag c t : G.tor c t • G.oppositeFlag = G.oppositeFlag :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ G.grade_scalar_stabilizes_grade_span _ (.Iio (-i))

variable {G} {n : M.admissibleEndomorphismAlgebraˣ}

open Set in
/-- An automorphism exchanging both flags carries grade b to grade negative b minus one. -/
theorem swap_mul_proj_eq_reflected_proj_mul (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) b :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mul_projection_eq_of_block_support (σ := fun b ↦ -b - 1) (fun a c hac ↦ ?_) (fun x y h ↦ by simp only at h; omega) b
  rcases lt_or_ge a (-c) with h | h
  · exact (G.image_grade_span_le_iff_blocks_zero (s := Iio (-(-c - 1))) (t := Ici (-c - 1))).1 (congrFun h₁ (-c - 1)).le a (by simp; omega) c (by simp only [mem_Iio]; omega)
  · exact (G.image_grade_span_le_iff_blocks_zero (s := Ici c) (t := Iio (-c))).1 (congrFun h₀ c).le a (by simp; omega) c (by simp)

/-- Exchanging the flags intertwines torus actions with reflected integer weights. -/
theorem swap_mul_tor_eq_reflected_tor_mul (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) c t :
    n * G.tor c t = G.tor (fun i ↦ c (-i - 1)) t * n := by
  refine Units.ext (G.endomorphism_ext_mul_grade_right fun j ↦ ?_)
  simp only [Units.val_mul, tor, mul_assoc, grade_scalar_end_mul_projection, mul_smul_comm, swap_mul_proj_eq_reflected_proj_mul h₀ h₁]
  rw [← mul_assoc, grade_scalar_end_mul_projection, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end IntegerProjectionGrading

namespace GradedRootOperators
variable (S : GradedRootOperators M)
open IntegerProjectionGrading

/-- The invertible endomorphism associated with the first unipotent family. -/
def uUnit α := S.lower_root_has_signed_expansion.toActionUnit α
/-- The invertible endomorphism associated with the second unipotent family. -/
def vUnit β := S.upper_root_has_signed_expansion.toActionUnit β

theorem u_unit_add α β : S.uUnit (α + β) = S.uUnit α * S.uUnit β := Units.ext (S.lower_root_add α β)
theorem v_unit_add α β : S.vUnit (α + β) = S.vUnit α * S.vUnit β := Units.ext (S.upper_root_add α β)

/-- The torus conjugates the first unipotent subgroup by scalar multiplication. -/
theorem u_unit_mul_eq_tor_conj α (t : Kˣ) : S.uUnit (α * t) = (S.tor id t)⁻¹ * S.uUnit α * S.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.lower_root_has_signed_expansion.grade_scalar_mul_root_scaled (fun i l ↦ by simp [zpow_add₀ t.ne_zero]) α)

/-- The torus conjugates the second unipotent subgroup by inverse scalar multiplication. -/
theorem v_unit_mul_inv_eq_tor_conj β (t : Kˣ) : S.vUnit (β * (t : K)⁻¹) = (S.tor id t)⁻¹ * S.vUnit β * S.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.upper_root_has_signed_expansion.grade_scalar_mul_root_scaled (fun i l ↦ by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem v_is_unitriangular β : S.HasIdentityOnUpperGradeBlocks (S.v β) := fun a b hab ↦ by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.upper_root_block_eq_zero_of_lt β a b h, S.mul_eq_zero_of_ne a b h.ne]
  · rw [S.upper_root_has_signed_expansion.diagonalEmbedding, S.idem]

theorem u_unit_smul_opposite_flag α : S.uUnit α • S.oppositeFlag = S.oppositeFlag :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ (S.image_grade_span_le_iff_blocks_zero (s := .Iio (-i)) (t := .Iio (-i))).2 fun a ha b hb ↦ S.lower_root_block_eq_zero_of_lt α a b (by simp at ha hb; omega)

theorem v_unit_smul_base_flag β : S.vUnit β • S.w₀ = S.w₀ :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ (S.image_grade_span_le_iff_blocks_zero (s := .Ici i) (t := .Ici i)).2 fun a ha b hb ↦ S.upper_root_block_eq_zero_of_lt β a b (by simp at ha hb; omega)

open Units in
/-- The two unipotent parametrizations agree at reciprocal nonzero parameters. -/
theorem u_smul_base_eq_v_inv_smul_opposite {s} (hs : s ≠ 0) : S.uUnit s • S.w₀ = S.vUnit s⁻¹ • S.oppositeFlag := by
  have hu := S.u_unit_mul_eq_tor_conj 1 (mk0 s hs)
  have hv := S.v_unit_mul_inv_eq_tor_conj 1 (mk0 s hs)
  rw [one_mul, val_mk0] at hu hv
  simp only [hu, hv, mul_smul, tor_smul_base_flag, tor_smul_opposite_flag]
  rw [show S.uUnit 1 • S.w₀ = S.vUnit 1 • S.oppositeFlag from funext S.join]

theorem v_smul_opposite_eq_u_inv_smul_base {s} (hs : s ≠ 0) : S.vUnit s • S.oppositeFlag = S.uUnit s⁻¹ • S.w₀ := by
  rw [S.u_smul_base_eq_v_inv_smul_opposite (inv_ne_zero hs), inv_inv]

theorem u_unit_smul_smul α β (w : IntSubspaceFamily M) : S.uUnit α • S.uUnit β • w = S.uUnit (α + β) • w := by
  rw [S.u_unit_add, mul_smul]

theorem v_unit_smul_smul α β (w : IntSubspaceFamily M) : S.vUnit α • S.vUnit β • w = S.vUnit (α + β) • w := by
  rw [S.v_unit_add, mul_smul]

theorem u_unit_zero_smul (w : IntSubspaceFamily M) : S.uUnit 0 • w = w := by
  rw [show S.uUnit 0 = 1 from Units.ext S.lower_root_has_signed_expansion.lower_root_zero_eq_one, one_smul]

theorem v_unit_zero_smul (w : IntSubspaceFamily M) : S.vUnit 0 • w = w := by
  rw [show S.vUnit 0 = 1 from Units.ext S.upper_root_has_signed_expansion.lower_root_zero_eq_one, one_smul]

theorem weyl_smul_base_flag {t} (ht : t ≠ 0) :
    let w := rootDatumWeylElement S.uUnit S.vUnit t
    w • S.w₀ = S.oppositeFlag ∧ w • S.oppositeFlag = S.w₀ := by
  dsimp only
  constructor <;> simp only [rootDatumWeylElement, mul_smul]
  · rw [S.u_smul_base_eq_v_inv_smul_opposite ht, S.v_unit_smul_smul, neg_add_cancel, S.v_unit_zero_smul, S.u_unit_smul_opposite_flag]
  · rw [S.u_unit_smul_opposite_flag, S.v_smul_opposite_eq_u_inv_smul_base (neg_ne_zero.2 (inv_ne_zero ht)),
      inv_neg, inv_inv, S.u_unit_smul_smul, add_neg_cancel, S.u_unit_zero_smul]

/-- The Weyl element transforms the first unipotent parameter by negative division by its squared parameter. -/
theorem weyl_smul_u_smul_base_flag {t} (ht : t ≠ 0) a :
    rootDatumWeylElement S.uUnit S.vUnit t • S.uUnit a • S.w₀ = S.vUnit (-a / t ^ 2) • S.oppositeFlag := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.u_unit_zero_smul, (S.weyl_smul_base_flag ht).1, neg_zero, zero_div, S.v_unit_zero_smul]
  rw [rootDatumWeylElement, mul_smul, mul_smul, S.u_unit_smul_smul]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.u_unit_zero_smul, S.v_unit_smul_base_flag, S.u_smul_base_eq_v_inv_smul_opposite ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.u_smul_base_eq_v_inv_smul_opposite h, S.v_unit_smul_smul, hc, S.v_smul_opposite_eq_u_inv_smul_base (by simp [*]), S.u_unit_smul_smul, hx,
    S.u_smul_base_eq_v_inv_smul_opposite (by simp [*]), inv_inv]

theorem weyl_element_mul_weyl_one_inv (t : Kˣ) :
    rootDatumWeylElement S.uUnit S.vUnit t * (rootDatumWeylElement S.uUnit S.vUnit 1)⁻¹ = S.tor (fun i ↦ -2 * i - 1) t := by
  have hu := S.u_unit_mul_eq_tor_conj 1 t
  have hv := S.v_unit_mul_inv_eq_tor_conj (-1) t
  simp only [one_mul, neg_one_mul] at hu hv
  have hs := swap_mul_tor_eq_reflected_tor_mul (S.weyl_smul_base_flag one_ne_zero).1 (S.weyl_smul_base_flag one_ne_zero).2 id t
  calc _ = (S.tor id t)⁻¹ * (rootDatumWeylElement S.uUnit S.vUnit 1 * S.tor id t) * (rootDatumWeylElement S.uUnit S.vUnit 1)⁻¹ := by
        simp only [rootDatumWeylElement, inv_one, hu, hv]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← tor_add_weights]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

/-- An element exchanging the two flags conjugates the first unipotent subgroup into the opposite unitriangular subgroup. -/
theorem conj_u_unitriangular_of_swap {n} (h₀ : n • S.w₀ = S.oppositeFlag) (h₁ : n • S.oppositeFlag = S.w₀)
    a : S.HasIdentityOnUpperGradeBlocks (n * S.uUnit a * n⁻¹).1 := fun i j hij ↦ by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [swap_mul_proj_eq_reflected_proj_mul h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := swap_mul_proj_eq_reflected_proj_mul (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.uUnit a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.lower_root_block_eq_zero_of_lt a _ _ (by omega), mul_zero, zero_mul, S.mul_eq_zero_of_ne i j h.ne]
  · rw [e, S.lower_root_has_signed_expansion.diagonalEmbedding, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

/-- The Weyl element intertwines the first unipotent subgroup with the second by negative inverse quadratic scaling. -/
theorem weyl_mul_u_unit {t} (ht : t ≠ 0) a :
    rootDatumWeylElement S.uUnit S.vUnit t * S.uUnit a = S.vUnit (-a / t ^ 2) * rootDatumWeylElement S.uUnit S.vUnit t := by
  have h₀ := (S.weyl_smul_base_flag ht).1
  have fix : ((S.vUnit (-a / t ^ 2))⁻¹ * (rootDatumWeylElement S.uUnit S.vUnit t * S.uUnit a * (rootDatumWeylElement S.uUnit S.vUnit t)⁻¹)) • S.oppositeFlag =
      S.oppositeFlag := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.weyl_smul_u_smul_base_flag ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| HasIdentityOnUpperGradeBlocks.projector_eq_one_of_le_lower ((S.v_is_unitriangular (-(-a / t ^ 2))).mul (S.conj_u_unitriangular_of_swap h₀ (S.weyl_smul_base_flag ht).2 a))
    fun k ↦ ?_
  have e := congrFun fix (-k)
  change (S.lowerGradeSubspace (-(-k))).endomorphismImage _ = S.lowerGradeSubspace (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

/-- The Weyl element intertwines the second unipotent subgroup with the first by negative quadratic scaling. -/
theorem weyl_mul_v_unit {t} (ht : t ≠ 0) b :
    rootDatumWeylElement S.uUnit S.vUnit t * S.vUnit b = S.uUnit (-(t ^ 2 * b)) * rootDatumWeylElement S.uUnit S.vUnit t := by
  have hn : rootDatumWeylElement S.uUnit S.vUnit (-t) = (rootDatumWeylElement S.uUnit S.vUnit t)⁻¹ := by
    simp only [rootDatumWeylElement, uUnit, vUnit, inv_neg, neg_neg, S.lower_root_has_signed_expansion.action_unit_neg_eq_inv, S.upper_root_has_signed_expansion.action_unit_neg_eq_inv]
    group
  have h := S.weyl_mul_u_unit (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

end GradedRootOperators
open Filter Topology

open RankedSubspaceSystem in
private theorem rank_finset_sup_le_sum {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c}
    (h : ∀ j, subspaceRank (A j) ≤ c) : subspaceRank (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subspace_rank_bot]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [subspace_rank_sup_le_add (A j) (s.sup A), h j]

namespace GradedRootOperators
variable (S : GradedRootOperators M) (N : ℕ)

/-- The graded span of the unipotent translate of an upper filtration tail. -/
def tailEnvelope : M.Sub Unit := ⨆ i, ((S.upperGradeSubspace N).endomorphismImage (S.u 1)).endomorphismImage (S.π i)

/-- The tail envelope is generated by the first unipotent coefficients applied to the upper grading tail. -/
theorem tail_envelope_eq_iSup_U : S.tailEnvelope N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, endomorphismImageTop (S.U m * S.π l) :=
  S.lower_root_has_signed_expansion.iSup_root_image_grade_blocks _

/-- The tail envelope is generated by the second unipotent coefficients applied to the negative grading tail. -/
theorem tail_envelope_eq_iSup_V : S.tailEnvelope N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, endomorphismImageTop (S.V m * S.π l) := by
  rw [tailEnvelope, S.join]; exact S.upper_root_has_signed_expansion.iSup_root_image_grade_blocks _

open RankedSubspaceSystem in
theorem rank_lower_tail_neg_eq_upper_tail i : subspaceRank (S.lowerGradeSubspace (-i)) = subspaceRank (S.upperGradeSubspace i) := by
  rw [← rank_unit_subspace_image (S.vUnit 1), ← rank_unit_subspace_image (S.uUnit 1) (S.upperGradeSubspace i)]
  exact congrArg subspaceRank (S.join i).symm

open RankedSubspaceSystem Finset in
/-- The tail envelope rank is bounded by twice the successor of the cutoff times the upper tail rank. -/
theorem tail_envelope_rank_le : subspaceRank (S.tailEnvelope N) ≤ (2 * N + 2) * subspaceRank (S.upperGradeSubspace N) := by
  set P := (S.upperGradeSubspace N).endomorphismImage (S.u 1)
  have le : S.tailEnvelope N ≤ S.upperGradeSubspace N ⊔ S.lowerGradeSubspace (-N) ⊔ (Ico (-N : ℤ) N).sup fun i ↦ P.endomorphismImage (S.π i) :=
    iSup_le fun i ↦ if h₁ : (N : ℤ) ≤ i then le_sup_of_le_left (le_sup_of_le_left ((subspace_image_le_endomorphism_image _ _).trans (S.projection_image_le_upper_grade h₁)))
      else if h₂ : i < -N then le_sup_of_le_left (le_sup_of_le_right ((subspace_image_le_endomorphism_image _ _).trans (S.projection_image_le_lower_grade h₂)))
      else le_sup_of_le_right (le_sup (f := fun i ↦ P.endomorphismImage (S.π i)) (mem_Ico.2 ⟨by omega, by omega⟩))
  refine (subspace_rank_mono le).trans <| ((subspace_rank_sup_le_add _ _).trans (add_le_add (subspace_rank_sup_le_add _ _) (rank_finset_sup_le_sum _ _ fun i ↦ (rank_endomorphism_image_le _ _).trans (rank_endomorphism_image_le _ _)))).trans_eq ?_
  rw [Int.card_Ico, S.rank_lower_tail_neg_eq_upper_tail, show ((N : ℤ) - -N).toNat = 2 * N by omega]; push_cast; ring

end GradedRootOperators
open PolynomialFiltrations
variable (O : M.Sub Unit)

def inducedValuation : M.W →ₗ[K] (PolynomialFiltrations.subquotientSystem ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ ↦ w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjective_quotient_projection : Function.Surjective (inducedValuation O) := fun q ↦ by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨v (), rfl⟩

variable {O}

theorem quotient_projection_eq_zero_iff {w} : inducedValuation O w = 0 ↔ (fun _ ↦ w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _


/-- Membership in a quotient subspace is equivalent to having a representative in the original subspace. -/
theorem mem_quotient_subspace_iff {ι} [Fintype ι] {S} {y} :
    y ∈ (transportData ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i ↦ inducedValuation O (x i)) = y := by
  have spec := (exists_interval_subspace_order_map ⊤ O le_top).choose_spec ι S
  simp only [coordinate_product_top, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i ↦ surjective_quotient_projection O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p ↦ x p.1).1
      ⟨fun _ ↦ trivial, funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i ↦ ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      quotient_projection_eq_zero_iff.2 ((mem_coordinate_product_iff _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p ↦ x p.1).2 (Submodule.mem_sup_left hx)).2

theorem quotient_subspace_top : transportData ⊤ O le_top Unit ⊤ = ⊤ := by
  rw [interval_order_map_eq_system_map]; exact RankedSubspaceSystem.unit_subquotient_projection_top _ _

open Sub in
/-- The images of two subspaces are ordered precisely when the first lies in the join of the second and the kernel. -/
theorem quotient_subspace_le_iff {S T} : transportData ⊤ O le_top Unit S ≤ transportData ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  rw [interval_order_map_eq_system_map]
  exact (RankedSubspaceSystem.unit_projection_le_iff_inf_le_sup le_top).trans (by simp [subspace_pow_unit_eq])

/-- The quotient subspace map preserves arbitrary suprema. -/
theorem quotient_subspace_iSup {J} (A : J → M.Sub Unit) :
    transportData ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, transportData ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (transportData ⊤ O le_top Unit)
      (fun X ↦ (interval_subspace_order_map_surjective ⊤ O le_top Unit X).choose ⊔ O) := fun S X ↦ by
    have h := quotient_subspace_le_iff (O := O) (S := S) (T := (interval_subspace_order_map_surjective ⊤ O le_top Unit X).choose)
    rwa [(interval_subspace_order_map_surjective ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

open RankedSubspaceSystem in
theorem rank_quotient_subspace_le S : subspaceRank (transportData ⊤ O le_top Unit S) ≤ subspaceRank S := by
  obtain ⟨π, hπ⟩ := exists_rank_map_to_quotient O
  simpa [← hπ, π.subspace_hom_app_bot, subspace_rank_bot] using π.nonexpansive (bot_le (a := S))

theorem exists_rank_preserving_extension {f} (hf : Stab f O) :
    ∃ g : (PolynomialFiltrations.subquotientSystem ⊤ O le_top).toSubspaceSystem.admissibleEndomorphismAlgebra, ∀ w, g.1 (inducedValuation O w) = inducedValuation O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ ↦ trivial
  let φ : Module.End K (PolynomialFiltrations.subquotientSystem ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx ↦ Sub.subspace_le_iff_coe_le.1 hf (Sub.mem_endomorphism_image_iff.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (inducedValuation O w) = inducedValuation O (f.1 w) := fun _ ↦ rfl
  refine ⟨⟨φ, (transportData ⊤ O le_top (Unit ⊕ Unit) (chosenEndomorphismGraph f)).1, (transportData ⊤ O le_top (Unit ⊕ Unit) (chosenEndomorphismGraph f)).2,
    fun y ↦ mem_quotient_subspace_iff.trans ⟨?_, fun hy ↦ ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    exact (congrArg (inducedValuation O) (mem_linear_graph_iff.1 hx)).trans (hφ _).symm
  · obtain ⟨a, ha⟩ := surjective_quotient_projection O (y (.inl ()))
    refine ⟨Sum.elim (fun _ ↦ a) (fun _ ↦ f.1 a), mem_linear_graph_iff.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    exacts [ha, (hφ a).symm.trans (ha ▸ hy).symm]

private theorem quotient_end_ext_on_classes {g g' : (PolynomialFiltrations.subquotientSystem ⊤ O le_top).toSubspaceSystem.admissibleEndomorphismAlgebra} (h : ∀ w, g.1 (inducedValuation O w) = g'.1 (inducedValuation O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q ↦ by obtain ⟨w, rfl⟩ := surjective_quotient_projection O q; exact h w)

variable (O) in
/-- The stabilizer algebra acts on the quotient through an algebra homomorphism compatible with the quotient projection. -/
theorem exists_quotient_end_alg_hom : ∃ Φ : subspaceStabilizerSubalgebra O →ₐ[K] (PolynomialFiltrations.subquotientSystem ⊤ O le_top).toSubspaceSystem.admissibleEndomorphismAlgebra,
    ∀ f w, (Φ f).1 (inducedValuation O w) = inducedValuation O (f.1.1 w) := by
  choose g hg using fun f : subspaceStabilizerSubalgebra O ↦ exists_rank_preserving_extension (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := quotient_end_ext_on_classes (hg 1)
            map_mul' := fun a b ↦ quotient_end_ext_on_classes fun w ↦ (hg _ w).trans ((hg a _).symm.trans (congrArg _ (hg b w).symm))
            map_zero' := quotient_end_ext_on_classes fun w ↦ (hg 0 w).trans (map_zero _)
            map_add' := fun a b ↦ quotient_end_ext_on_classes fun w ↦ (hg _ w).trans ((map_add _ _ _).trans (congrArg₂ _ (hg a w).symm (hg b w).symm))
            commutes' := fun c ↦ quotient_end_ext_on_classes fun w ↦ (hg _ w).trans (map_smul _ c w) }, hg⟩

variable (O) in
/-- The algebra homomorphism sending an endomorphism stabilizing the kernel to its induced quotient endomorphism. -/
def quotientEndHom : subspaceStabilizerSubalgebra O →ₐ[K] (PolynomialFiltrations.subquotientSystem ⊤ O le_top).toSubspaceSystem.admissibleEndomorphismAlgebra := (exists_quotient_end_alg_hom O).choose

theorem quotient_end_apply_class f w : (quotientEndHom O f).1 (inducedValuation O w) = inducedValuation O (f.1.1 w) :=
  (exists_quotient_end_alg_hom O).choose_spec f w

theorem quotient_end_hom_congr_val {a b : subspaceStabilizerSubalgebra O} (e : a.1 = b.1) : quotientEndHom O a = quotientEndHom O b := congrArg _ (Subtype.ext e)

open Sub in
theorem quotient_subspace_map_end f S :
    (transportData ⊤ O le_top Unit S).endomorphismImage (quotientEndHom O f) = transportData ⊤ O le_top Unit (S.endomorphismImage f.1) := by
  refine ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_endomorphism_image_iff.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_quotient_subspace_iff.1 hz
    exact mem_quotient_subspace_iff.2 ⟨_, SubspaceSystem.Sub.mem_endomorphism_image_iff.2 ⟨x, hx, rfl⟩, funext fun i ↦ (quotient_end_apply_class f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := mem_quotient_subspace_iff.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_endomorphism_image_iff.1 hx'
    exact SubspaceSystem.Sub.mem_endomorphism_image_iff.2 ⟨_, mem_quotient_subspace_iff.2 ⟨x, hx, rfl⟩, funext fun i ↦ quotient_end_apply_class f (x i)⟩

theorem range_quotient_end f : endomorphismImageTop (quotientEndHom O f) = transportData ⊤ O le_top Unit (endomorphismImageTop f.1) := by
  unfold endomorphismImageTop
  rw [← quotient_subspace_map_end, quotient_subspace_top]

theorem Stab.localSubspaceOrderHom {f} {T} (h : Stab f.1 T) : Stab (quotientEndHom O f) (transportData ⊤ O le_top Unit T) :=
  (quotient_subspace_map_end f T).trans_le ((transportData ⊤ O le_top Unit).monotone h)

namespace IntegerProjectionGrading
variable (G : IntegerProjectionGrading M) (h : ∀ i, Stab (G.π i) O)

/-- The grading or filtration action induced on the quotient by a stable subspace. -/
def descendToQuotient : IntegerProjectionGrading (PolynomialFiltrations.subquotientSystem ⊤ O le_top) where
  π i := quotientEndHom O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact quotient_end_hom_congr_val (G.idem i)
  mul_eq_zero_of_ne i j hij := by rw [← map_mul, ← map_zero (quotientEndHom O)]; exact quotient_end_hom_congr_val (G.mul_eq_zero_of_ne i j hij)
  total := by simp only [range_quotient_end, ← quotient_subspace_iSup, G.total, quotient_subspace_top]
  sq := G.sq.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (RankedSubspaceSystem.subspace_rank_nonneg _)) fun i ↦
    mul_le_mul_of_nonneg_left (by rw [range_quotient_end]; exact rank_quotient_subspace_le _) (sq_nonneg _)

theorem quotient_grade_proj i : (G.descendToQuotient h).π i = quotientEndHom O ⟨G.π i, h i⟩ := rfl

theorem quotient_upper_tail i : (G.descendToQuotient h).upperGradeSubspace i = transportData ⊤ O le_top Unit (G.upperGradeSubspace i) := by
  simp only [upperGradeSubspace, quotient_grade_proj, range_quotient_end, quotient_subspace_iSup]

theorem quotient_lower_tail i : (G.descendToQuotient h).lowerGradeSubspace i = transportData ⊤ O le_top Unit (G.lowerGradeSubspace i) := by
  simp only [lowerGradeSubspace, quotient_grade_proj, range_quotient_end, quotient_subspace_iSup]

/-- Forming diagonal endomorphisms commutes with descent of the grading to a stable quotient. -/
theorem quotient_end_diagonal φ (hφ : Stab (G.gradeScalarEndomorphism φ) O) : quotientEndHom O ⟨G.gradeScalarEndomorphism φ, hφ⟩ = (G.descendToQuotient h).gradeScalarEndomorphism φ :=
  (G.descendToQuotient h).endomorphism_ext_mul_grade_right fun i ↦ by
    rw [grade_scalar_end_mul_projection, quotient_grade_proj, ← map_mul, ← map_smul]
    exact quotient_end_hom_congr_val (G.grade_scalar_end_mul_projection φ i)

/-- The quotient grading has bounded support when both exterior grading tails lie in the kernel. -/
theorem quotient_bounded_of_tails_le {n : ℕ} (h₁ : G.upperGradeSubspace n ≤ O) (h₂ : G.lowerGradeSubspace (-n) ≤ O) : (G.descendToQuotient h).HasBoundedGradeSupport n := fun i hi ↦ quotient_end_ext_on_classes fun w ↦ by
  rw [quotient_grade_proj, quotient_end_apply_class]
  exact quotient_projection_eq_zero_iff.2 (Sub.subspace_le_iff_coe_le.1 (hi.elim (fun hl ↦ (G.projection_image_le_lower_grade hl).trans h₂) fun hg ↦ (G.projection_image_le_upper_grade hg).trans h₁) (Sub.mem_endomorphism_image_iff.2 ⟨fun _ ↦ w, trivial, rfl⟩))
end IntegerProjectionGrading

namespace GradedRootOperators
variable {S : GradedRootOperators M} {T : M.Sub Unit}

theorem IsEndomorphismStable.stab_u_of_stable (h : S.IsEndomorphismStable T) α : Stab (S.u α) T :=
  S.lower_root_has_signed_expansion.partitionStabilizer h.1 (fun l ↦ (h.2 l).1) α

theorem IsEndomorphismStable.stab_v_of_stable (h : S.IsEndomorphismStable T) β : Stab (S.v β) T :=
  S.upper_root_has_signed_expansion.partitionStabilizer h.1 (fun l ↦ (h.2 l).2) β

open IntegerProjectionGrading in
def descendToQuotient (S : GradedRootOperators M) (h : S.IsEndomorphismStable O) : GradedRootOperators (PolynomialFiltrations.subquotientSystem ⊤ O le_top) where
  toIntegerProjectionGrading := S.toIntegerProjectionGrading.descendToQuotient h.1
  U l := quotientEndHom O ⟨S.U l, (h.2 l).1⟩
  V l := quotientEndHom O ⟨S.V l, (h.2 l).2⟩
  u α := quotientEndHom O ⟨S.u α, h.stab_u_of_stable α⟩
  v β := quotientEndHom O ⟨S.v β, h.stab_v_of_stable β⟩
  U_zero := (quotient_end_hom_congr_val S.U_zero).trans (map_one _)
  upper_coeff_zero_eq_one := (quotient_end_hom_congr_val S.upper_coeff_zero_eq_one).trans (map_one _)
  lower_coeff_shifts_projection i l := by
    simp only [quotient_grade_proj, ← map_mul]
    exact quotient_end_hom_congr_val (S.lower_coeff_shifts_projection i l)
  upper_coeff_shifts_projection i l := by
    simp only [quotient_grade_proj, ← map_mul]
    exact quotient_end_hom_congr_val (S.upper_coeff_shifts_projection i l)
  lower_root_block_eq_power_smul α i l := by
    simp only [quotient_grade_proj, ← map_mul, ← map_smul]
    exact quotient_end_hom_congr_val (S.lower_root_block_eq_power_smul α i l)
  lower_root_block_eq_zero_of_lt α i j hij := by
    simp only [quotient_grade_proj, ← map_mul]
    exact (quotient_end_hom_congr_val (S.lower_root_block_eq_zero_of_lt α i j hij)).trans (map_zero _)
  upper_root_block_eq_power_smul β i l := by
    simp only [quotient_grade_proj, ← map_mul, ← map_smul]
    exact quotient_end_hom_congr_val (S.upper_root_block_eq_power_smul β i l)
  upper_root_block_eq_zero_of_lt β i j hij := by
    simp only [quotient_grade_proj, ← map_mul]
    exact (quotient_end_hom_congr_val (S.upper_root_block_eq_zero_of_lt β i j hij)).trans (map_zero _)
  lower_root_add α β := (quotient_end_hom_congr_val (S.lower_root_add α β)).trans (map_mul _ _ _)
  upper_root_add α β := (quotient_end_hom_congr_val (S.upper_root_add α β)).trans (map_mul _ _ _)
  join i := by
    rw [quotient_upper_tail, quotient_lower_tail, quotient_subspace_map_end, quotient_subspace_map_end]
    exact congrArg _ (S.join i)

open Stab in
theorem IsEndomorphismStable.descendToQuotient (h : S.IsEndomorphismStable O) (hT : S.IsEndomorphismStable T) : (S.descendToQuotient h).IsEndomorphismStable (transportData ⊤ O le_top Unit T) :=
  ⟨fun i ↦ localSubspaceOrderHom (hT.1 i), fun l ↦ ⟨localSubspaceOrderHom (hT.2 l).1, localSubspaceOrderHom (hT.2 l).2⟩⟩
end GradedRootOperators

namespace SpecialLinearFiltrationAction
variable (S : SpecialLinearFiltrationAction M) (h : S.IsEndomorphismStable O) (hρ : ∀ g, Stab (S.ρ g).1 O)

/-- The special linear representation with codomain restricted to endomorphisms stabilizing the quotient kernel. -/
def stabilizerRepresentation : SpecialLinearGroup (Fin 2) K →* subspaceStabilizerSubalgebra O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (subspaceStabilizerSubalgebra O) hρ

def descendToQuotient : SpecialLinearFiltrationAction (PolynomialFiltrations.subquotientSystem ⊤ O le_top) where
  toGradedRootOperators := S.toGradedRootOperators.descendToQuotient h
  ρ := ((quotientEndHom O).toRingHom.toMonoidHom.comp (S.stabilizerRepresentation hρ)).toHomUnits
  rep_lower_unipotent_eq α := quotient_end_hom_congr_val (S.rep_lower_unipotent_eq α)
  rep_upper_unipotent_eq β := quotient_end_hom_congr_val (S.rep_upper_unipotent_eq β)
  rep_diagonal_torus_eq t := (quotient_end_hom_congr_val (S.rep_diagonal_torus_eq t)).trans
    (S.quotient_end_diagonal h.1 _ (S.rep_diagonal_torus_eq t ▸ hρ (sl2DiagonalTorus t)))

open IntegerProjectionGrading in
/-- The projective sections of the quotient action are the restrictions of the original sections. -/
theorem quotient_section_eq_restrict (s : OnePoint K) : (S.descendToQuotient h hρ).projectiveOrbitFiltration s = restrictFiltrationToInterval ⊤ O le_top (S.projectiveOrbitFiltration s) := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  show (unitFiltrationAction _ _).step a = transportData ⊤ O le_top Unit ((unitFiltrationAction _ _).step a)
  rw [unit_filtration_action_step, unit_filtration_action_step, grading_filtration_step, grading_filtration_step]
  erw [quotient_upper_tail, quotient_subspace_map_end]
  rfl
end SpecialLinearFiltrationAction
open MetricCone

theorem point_rep_infty_val : (sl2ProjectiveSection (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem point_rep_coe_val (a : K) : (sl2ProjectiveSection (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem point_rep_zero : sl2ProjectiveSection (K := K) OnePoint.infty = rootDatumWeylElement sl2LowerUnipotent sl2UpperUnipotent 1 := by
  apply Subtype.ext
  rw [point_rep_infty_val]
  change _ = (sl2LowerUnipotent (1 : K)).1 * (sl2UpperUnipotent (-1⁻¹ : K)).1 * (sl2LowerUnipotent (1 : K)).1
  simp [sl2LowerUnipotent, sl2UpperUnipotent]

/-- Removing the representative of the first column makes a special linear matrix upper triangular. -/
theorem point_rep_inv_mul_lower_left_zero (g : SpecialLinearGroup (Fin 2) K) : ((sl2ProjectiveSection (projectiveRatio (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0 <;> simp [projectiveRatio, h, point_rep_infty_val, point_rep_coe_val, adjugate_fin_two, mul_apply]




end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations Matrix
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K}

omit [Infinite K] in
theorem GradedRootOperators.exists_approx_section_system (S : GradedRootOperators M) : ∃ S' : SpecialLinearFiltrationAction M, S'.toGradedRootOperators = S := by
  have e := fun x (hx : x ≠ 0) ↦ S.weyl_element_mul_weyl_one_inv (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := exists_sl2_hom_of_root_relations S.uUnit S.vUnit S.u_unit_add S.v_unit_add (fun _ ↦ S.weyl_mul_u_unit) (fun _ ↦ S.weyl_mul_v_unit) fun s hs t ht ↦ by
    rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← IntegerProjectionGrading.tor_mul_parameters]
    congr 1; ext; simp
  refine ⟨⟨S, ρ, fun α ↦ congrArg Units.val (hl α), fun β ↦ congrArg Units.val (hu β), fun t ↦ congrArg Units.val (?_ : _ = S.tor (fun i ↦ -2 * i - 1) t)⟩, rfl⟩
  rw [← S.weyl_element_mul_weyl_one_inv t, ← _root_.Shukta.DigitFiltrations.weyl_element_mul_weyl_one_inv t, map_mul, map_inv]
  simp only [rootDatumWeylElement, map_mul, hl, hu]

theorem GradedRootOperators.exists_measure_of_left_cont_tail (S : GradedRootOperators M) {ε} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.IsEndomorphismStable O ∧ RankedSubspaceSystem.subspaceRank O ≤ ε ∧ S.toIntegerProjectionGrading.upperGradeSubspace n ≤ O ∧ S.toIntegerProjectionGrading.lowerGradeSubspace (-n) ≤ O := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and ((S.tendsto_index_mul_upper_grade_rank.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  have hU := S.lower_root_has_signed_expansion.root_generated_span_stable (Set.Ici (N : ℤ))
  have hV := (S.upper_root_has_signed_expansion.root_generated_span_stable (Set.Iio (-N : ℤ))).2
  refine ⟨S.tailEnvelope N, N, ⟨fun i ↦ S.tail_envelope_eq_iSup_U N ▸ hU.1 i, fun l ↦ ⟨S.tail_envelope_eq_iSup_U N ▸ hU.2 l, S.tail_envelope_eq_iSup_V N ▸ hV l⟩⟩, (S.tail_envelope_rank_le N).trans (le_trans ?_ h₂), by rw [S.tail_envelope_eq_iSup_U]; exact iSup₂_le fun l hl ↦ le_iSup₂_of_le l hl (le_iSup_of_le 0 (by rw [S.U_zero, one_mul])),
    by rw [S.tail_envelope_eq_iSup_V]; exact iSup₂_le fun l hl ↦ le_iSup₂_of_le l hl (le_iSup_of_le 0 (by rw [S.upper_coeff_zero_eq_one, one_mul]))⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (RankedSubspaceSystem.subspace_rank_nonneg (S.upperGradeSubspace N))]

open LocalBaseChange Subgroup in
/-- A multiplicatively closed property holding for both root groups holds for every special linear matrix over a local ring. -/
private theorem sl2_induction_on_root_groups {A} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (sl2LowerUnipotent a)) (hu : ∀ a, p (sl2UpperUnipotent a))
    (hm : ∀ g h, p g → p h → p (g * h)) g : p g := by
  have h0 : sl2LowerUnipotent (0 : A) = 1 := by simpa using sl2_lower_unipotent_add (0 : A) 0
  have hu0 : sl2UpperUnipotent (0 : A) = 1 := by simpa using sl2_upper_unipotent_add (0 : A) 0
  induction sl2_root_groups_generate_of_local_ring (A := A) ▸ mem_top g using closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right (by rw [← sl2_lower_unipotent_add, add_neg_cancel, h0])]; exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right (by rw [← sl2_upper_unipotent_add, add_neg_cancel, hu0])]; exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
namespace SpecialLinearFiltrationAction
variable (S : SpecialLinearFiltrationAction M)
omit [Infinite K]

private theorem rho_lower_eq_u_unit α : S.ρ (sl2LowerUnipotent α) = S.uUnit α := Units.ext (S.rep_lower_unipotent_eq α)
private theorem rho_upper_eq_v_unit β : S.ρ (sl2UpperUnipotent β) = S.vUnit β := Units.ext (S.rep_upper_unipotent_eq β)
private theorem unit_act_base_of_fix_flag {u : M.admissibleEndomorphismAlgebraˣ} (h : u • S.w₀ = S.w₀) :
    unitFiltrationAction u S.gradingFiltration = S.gradingFiltration := unit_filtration_action_eq_self fun a ↦ (congrFun h ⌈a - 1 / 2⌉).le

/-- Every stable subspace is invariant under the full special linear representation. -/
theorem stab_rho_of_stable {T} (h : S.IsEndomorphismStable T) g :
    Stab (S.ρ g).1 T := by
  induction g using sl2_induction_on_root_groups with
  | hl a => exact S.rep_lower_unipotent_eq a ▸ h.stab_u_of_stable a
  | hu a => exact S.rep_upper_unipotent_eq a ▸ h.stab_v_of_stable a
  | hm g g' hg hg' => rw [map_mul]; exact hg.mul hg'

theorem section_zero_eq_base : S.projectiveOrbitFiltration (0 : K) = S.toIntegerProjectionGrading.gradingFiltration :=
  (congrArg (unitFiltrationAction · _) (S.rho_lower_eq_u_unit 0)).trans (S.unit_act_base_of_fix_flag (S.u_unit_zero_smul _))

theorem section_infty_eq_opposite : S.projectiveOrbitFiltration OnePoint.infty = S.toIntegerProjectionGrading.w' := ValuedFiltration.ext (funext fun a ↦ by
  rw [projectiveOrbitFiltration, unit_filtration_action_step, point_rep_zero]
  simp only [rootDatumWeylElement, map_mul, rho_lower_eq_u_unit, rho_upper_eq_v_unit]
  exact congrFun (S.weyl_smul_base_flag one_ne_zero).1 _)

theorem section_one_step (a : ℝ) : (S.projectiveOrbitFiltration (1 : K)).step a = (S.toIntegerProjectionGrading.upperGradeSubspace ⌈a - 1 / 2⌉).endomorphismImage (S.u 1) := by
  rw [projectiveOrbitFiltration, unit_filtration_action_step]; exact congrArg (SubspaceSystem.Sub.endomorphismImage · _) (S.rep_lower_unipotent_eq 1)

/-- The action of a special linear matrix on the base filtration gives the section indexed by its first column. -/
theorem unit_act_base_eq_column_section g :
    unitFiltrationAction (S.ρ g) S.toIntegerProjectionGrading.gradingFiltration = S.projectiveOrbitFiltration (projectiveRatio (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := exists_torus_mul_upper_of_triangular _ (point_rep_inv_mul_lower_left_zero g)
  have hd : S.ρ (sl2DiagonalTorus t) = S.tor (fun i ↦ -2 * i - 1) t := Units.ext (S.rep_diagonal_torus_eq t)
  conv_lhs => rw [← mul_inv_cancel_left (sl2ProjectiveSection (projectiveRatio (g 0 0) (g 1 0))) g, map_mul, unit_filtration_action_mul]
  rw [S.unit_act_base_of_fix_flag (by rw [hb, map_mul, mul_smul, rho_upper_eq_v_unit, S.v_unit_smul_base_flag, hd, IntegerProjectionGrading.tor_smul_base_flag]), projectiveOrbitFiltration]




/-- A stable kernel containing both exterior tails yields a bounded quotient action preserving sections and stable subspaces. -/
theorem exists_bounded_quotient_action {O : M.Sub Unit} (hO : S.IsEndomorphismStable O) {n : ℕ} (h₁ : S.toIntegerProjectionGrading.upperGradeSubspace n ≤ O)
    (h₂ : S.toIntegerProjectionGrading.lowerGradeSubspace (-n) ≤ O) :
    ∃ S' : SpecialLinearFiltrationAction (subquotientSystem ⊤ O le_top), S'.toIntegerProjectionGrading.HasBoundedGradeSupport n ∧ (∀ s, S'.projectiveOrbitFiltration s = restrictFiltrationToInterval ⊤ O le_top (S.projectiveOrbitFiltration s)) ∧
      ∀ T, S.IsEndomorphismStable T → S'.IsEndomorphismStable (transportData ⊤ O le_top Unit T) :=
  ⟨S.descendToQuotient hO (S.stab_rho_of_stable hO), S.quotient_bounded_of_tails_le hO.1 h₁ h₂, S.quotient_section_eq_restrict hO (S.stab_rho_of_stable hO),
    fun _ ↦ hO.descendToQuotient⟩

end SpecialLinearFiltrationAction
end Shukta.DigitFiltrations
open Polynomial
namespace Shukta.DigitFiltrations.PolynomialSplitting

variable {k : Type} [Field k] {ι : Type}

/-- The polynomial in a local projective coordinate, using reflection at infinity and translation at finite points. -/
def localExpansion (b : OnePoint k) (D : ℕ) q := b.elim (reflect D q) fun c ↦ q.comp (X + C c)
def windowLogLinearForm (b : OnePoint k) := b.elim 1 fun c ↦ X - C c
/-- A polynomial of bounded degree whose local expansion at the chosen projective point is one. -/
def localUnitPoly (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ ↦ 1
/-- The local polynomial expansion is divisible by the coordinate variable raised to the prescribed order. -/
def VanishesToOrder (b : OnePoint k) (D m : ℕ) q := X ^ m ∣ localExpansion b D q


theorem local_expansion_sub (b : OnePoint k) D p q : localExpansion b D (p - q) = localExpansion b D p - localExpansion b D q := by
  induction b using OnePoint.rec <;> simp [localExpansion]

theorem local_expansion_C_mul (b : OnePoint k) D a q : localExpansion b D (C a * q) = C a * localExpansion b D q := by
  induction b using OnePoint.rec <;> simp [localExpansion]

/-- Local polynomial expansion preserves multiplication with compatible degree bounds. -/
theorem local_expansion_mul (b : OnePoint k) {D E} {p q} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    localExpansion b (D + E) (p * q) = localExpansion b D p * localExpansion b E q := by
  induction b using OnePoint.rec <;> simp [localExpansion, reflect_mul p q hp hq]

theorem local_expansion_linear_pow b {p : k[X]} (hp : p.natDegree ≤ 1) m :
    localExpansion b m (p ^ m) = localExpansion b 1 p ^ m := by
  induction m with
  | zero => induction b using OnePoint.rec <;> simp [localExpansion]
  | succ m ih =>
    rw [pow_succ, pow_succ, local_expansion_mul b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem point_factor_monic (b : OnePoint k) : (windowLogLinearForm b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem natDegree_point_factor_le_one (b : OnePoint k) : (windowLogLinearForm b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;> simp [windowLogLinearForm]

theorem natDegree_point_factor_pow_le (b : OnePoint k) m : (windowLogLinearForm b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (natDegree_point_factor_le_one b)

theorem natDegree_local_unit_poly_le (b : OnePoint k) e : (localUnitPoly b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;> simp [localUnitPoly]

theorem local_expansion_unit_poly (b : OnePoint k) e : localExpansion b e (localUnitPoly b e) = 1 := by
  induction b using OnePoint.rec <;> simp [localExpansion, localUnitPoly]

/-- The local expansion of a different point factor is coprime to the coordinate variable. -/
theorem coprime_X_local_factor_of_ne {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (localExpansion b' 1 (windowLogLinearForm b)) := by
  rw [prime_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec <;> induction b' using OnePoint.rec <;> simp_all [localExpansion, windowLogLinearForm, sub_eq_zero, eq_comm]

theorem vanishes_order_zero (b : OnePoint k) D q : VanishesToOrder b D 0 q := by
  simp [VanishesToOrder]

theorem vanishes_zero_poly (b : OnePoint k) D m : VanishesToOrder b D m (0 : k[X]) := by
  induction b using OnePoint.rec <;> simp [VanishesToOrder, localExpansion]

theorem VanishesToOrder.mono {b D m m'} {q : k[X]} (h : VanishesToOrder b D m q) (hm : m' ≤ m) :
    VanishesToOrder b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem VanishesToOrder.subtractProfiles {b D m} {p q : k[X]} (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b D m q) :
    VanishesToOrder b D m (p - q) := by
  rw [VanishesToOrder, local_expansion_sub]; exact dvd_sub hp hq


theorem VanishesToOrder.mul {b : OnePoint k} {D E m m'} {p q} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b E m' q) : VanishesToOrder b (D + E) (m + m') (p * q) := by
  rw [VanishesToOrder, local_expansion_mul b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem vanishes_point_factor_pow (b : OnePoint k) m : VanishesToOrder b m m (windowLogLinearForm b ^ m) := by
  rw [VanishesToOrder, local_expansion_linear_pow b (natDegree_point_factor_le_one b)]
  induction b using OnePoint.rec <;> simp [localExpansion, windowLogLinearForm]


/-- For a nonzero polynomial within the degree bound, local divisibility is equivalent to the projective order inequality. -/
theorem vanishes_iff_le_order_of_ne_zero {b : OnePoint k} {D m} {q} (hq : q.natDegree ≤ D) :
    VanishesToOrder b D m q ↔ q = 0 ∨ m ≤ projectiveVanishingOrder b D q := by
  rcases eq_or_ne q 0 with rfl | h0
  · simp [vanishes_zero_poly]
  rw [or_iff_right h0]
  induction b using OnePoint.rec with
  | infty =>
    simp only [VanishesToOrder, localExpansion, projectiveVanishingOrder, OnePoint.elim_infty, X_pow_dvd_iff, coeff_reflect]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [dvd_comp_X_add_C_iff, X_pow_comp, le_rootMultiplicity_iff h0]

/-- Projective vanishing orders add under multiplication when the degree bounds are added. -/
theorem projective_order_mul (b : OnePoint k) {D E} {p q} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : projectiveVanishingOrder b (D + E) (p * q) = projectiveVanishingOrder b D p + projectiveVanishingOrder b E q := by
  induction b using OnePoint.rec <;>
    simp only [projectiveVanishingOrder, OnePoint.elim_infty, OnePoint.elim_some, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

/-- A scalar multiple of a polynomial of exact order m cancels the order m term of another polynomial. -/
theorem VanishesToOrder.exists_sub_scalar_raise_order {b : OnePoint k} {D m} {p q} (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b D m q)
    (hp' : ¬ VanishesToOrder b D (m + 1) p) : ∃ a : k, VanishesToOrder b D (m + 1) (q - C a * p) := by
  obtain ⟨p', hpEq⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 := fun h ↦ hp' (by rw [VanishesToOrder, hpEq, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  rw [VanishesToOrder, local_expansion_sub, local_expansion_C_mul, hpEq, eq, pow_succ, mul_left_comm, ← mul_sub]
  exact mul_dvd_mul_left _ (X_dvd_iff.2 (by simp [div_mul_cancel₀ _ h0]))

/-- A nonzero polynomial vanishing to order m factors by the corresponding point factor with the remaining degree budget. -/
theorem VanishesToOrder.exists_point_factor_pow_mul {b D m} {q : k[X]} (h : VanishesToOrder b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = windowLogLinearForm b ^ m * r := by
  have hm := ((vanishes_iff_le_order_of_ne_zero hq).1 h).resolve_left h0
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at hm
    exact ⟨D - m, q, by omega, by omega, by simp [windowLogLinearForm]⟩
  | coe c =>
    rw [projectiveVanishingOrder, OnePoint.elim_some, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) (right_ne_zero_of_mul h0)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, rfl⟩

/-- Vanishing at one point survives cancellation of powers of a factor belonging to a distinct point. -/
theorem VanishesToOrder.cancel_other_point_factor {b b'} (hb : b ≠ b') {m e m'} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : VanishesToOrder b' (m + e) m' (windowLogLinearForm b ^ m * r)) : VanishesToOrder b' e m' r := by
  rw [VanishesToOrder, local_expansion_mul b' (natDegree_point_factor_pow_le b m) hr, local_expansion_linear_pow b' (natDegree_point_factor_le_one b)] at h
  exact ((coprime_X_local_factor_of_ne hb).pow).dvd_of_dvd_mul_left h

/-- The product of projective point factors raised to the prescribed node multiplicities. -/
def nodeFactorProduct (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) := ∏ v ∈ N, windowLogLinearForm (b v) ^ m v

theorem node_factor_product_ne_zero m N (b : ι → OnePoint k) : nodeFactorProduct m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ (point_factor_monic (b v)).ne_zero

theorem natDegree_node_factor_product_le m N (b : ι → OnePoint k) :
    (nodeFactorProduct m N b).natDegree ≤ ∑ v ∈ N, m v := le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ ↦ natDegree_point_factor_pow_le (b v) (m v))

theorem node_factor_product_double n N (b : ι → OnePoint k) :
    nodeFactorProduct (fun v ↦ 2 * n v) N b = finiteNodeMultiplicityProduct n N b := by
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

/-- The node factor product vanishes to at least the prescribed multiplicity at every included node. -/
theorem node_factor_product_vanishes m {N} (b : ι → OnePoint k) {v} (statusFlagWeight : v ∈ N) :
    VanishesToOrder (b v) (∑ w ∈ N, m w) (m v) (nodeFactorProduct m N b) := by
  classical
  have h := VanishesToOrder.mul (natDegree_point_factor_pow_le (b v) (m v)) (natDegree_node_factor_product_le m (N.erase v) b) (vanishes_point_factor_pow (b v) (m v))
    (vanishes_order_zero (b v) _ (nodeFactorProduct m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m statusFlagWeight, nodeFactorProduct, Finset.mul_prod_erase N (fun w ↦ windowLogLinearForm (b w) ^ m w) statusFlagWeight] at h

/-- Simultaneous prescribed vanishing at distinct nodes gives a common product factor and a complementary degree bound. -/
theorem exists_node_factor_product_mul m (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, VanishesToOrder (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = nodeFactorProduct m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [nodeFactorProduct]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, rfl, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).exists_point_factor_pow_mul h0 hq
    obtain ⟨e, r, rfl, hr, rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr1 fun w hw ↦
      VanishesToOrder.cancel_other_point_factor (fun e ↦ ha (by rw [hb (by simp) (by simp [hw]) e]; exact hw)) hr1 (h w (Finset.mem_insert_of_mem hw))
    exact ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, by simp only [nodeFactorProduct, Finset.prod_insert ha, mul_assoc]⟩

end Shukta.DigitFiltrations.PolynomialSplitting
end
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
open Module Finset in
/-- A special linear representation with finite polynomial root expansions and a specified diagonal weight expansion. -/
structure PolynomialSL2Representation (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → End K W
  U : ℕ → End K W
  V : ℕ → End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (End K W)ˣ
  rep_lower_unipotent_eq : ∀ α, (ρ (sl2LowerUnipotent α)).1 = ∑ l ∈ range (2 * n + 1), α ^ l • U l
  rep_upper_unipotent_eq : ∀ β, (ρ (sl2UpperUnipotent β)).1 = ∑ l ∈ range (2 * n + 1), β ^ l • V l
  rep_diagonal_torus_eq : ∀ t : Kˣ, (ρ (sl2DiagonalTorus t)).1 = ∑ i ∈ Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
/-- A rational function is regular at a finite point when its denominator is nonzero there and at infinity when its degree is nonpositive. -/
def IsRegularAtProjectivePoint (s : OnePoint K) (r : RatFunc K) :=
  s.elim (r.intDegree ≤ 0) fun c ↦ r.denom.eval c ≠ 0
/-- Spans the pure tensors with rational-function coefficients regular at the given point and vectors from the specified subspace. -/
def regularTensorSubspace (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, IsRegularAtProjectivePoint s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
/-- A rational-function tensor specializes to a vector when their difference is the local uniformizer times a regular tensor. -/
def HasRegularSpecialization (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ regularTensorSubspace (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
open LocalBaseChange Module
private theorem contract_regular_tensor_mem_valuation {s S} (f : Dual K W)
    {w} (hw : w ∈ regularTensorSubspace s S) :
    contractTensorWithCovector (RatFunc K) f w ∈ restrictScalarsMatrix s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    simpa using smul_mem_projective_valuation_ring (f x) (mem_projective_valuation_ring_iff.2 hr)
  | zero => simp
  | add _ _ _ _ h h' => simpa using add_mem h h'
  | smul a _ _ h => simpa using smul_mem_projective_valuation_ring a h
open LocalBaseChange in
theorem HasRegularSpecialization.eq_of_same_limit_data {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : HasRegularSpecialization c w x)
    (h' : HasRegularSpecialization c w x') : x = x' := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff K _).1 fun f ↦ const_eq_uniformizer_mul_imp_zero
    (sub_mem (contract_regular_tensor_mem_valuation f hv') (contract_regular_tensor_mem_valuation f hv)) ?_)
  have := congrArg (contractTensorWithCovector (RatFunc K) f) e
  simp [RatFunc.smul_eq_C_mul] at this ⊢
  linear_combination this
def PolynomialSL2Representation.IsEndomorphismStable {n : ℕ} (R : PolynomialSL2Representation K W n) (S : Submodule K W) :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
open Submodule in
private theorem base_change_smul_mem_regular_subspace {s S S' r}
    (hr : r ∈ restrictScalarsMatrix s) {T : End K W} (hT : ∀ x ∈ S, T x ∈ S')
    {w} (hw : w ∈ regularTensorSubspace s S) : r • T.baseChange (RatFunc K) w ∈ regularTensorSubspace s S'  := by
  refine (span_le (p := (regularTensorSubspace s S').comap
    ((r • T.baseChange (RatFunc K)).restrictScalars K))).2 ?_ hw
  rintro _ ⟨r', x, hr', hx, rfl⟩
  change r • T.baseChange (RatFunc K) (r' ⊗ₜ x) ∈ regularTensorSubspace s S'
  rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
  exact subset_span ⟨_, _, mem_projective_valuation_ring_iff.1 (mul_mem hr (mem_projective_valuation_ring_iff.2 hr')), hT x hx, rfl⟩
open Submodule in
private theorem HasRegularSpecialization.hasSum_dirichlet_expansion {c : K} (a : restrictScalarsMatrix (c : OnePoint K)) s (T : ℕ → End K W) {w x}
    (h : HasRegularSpecialization c w x) :
    HasRegularSpecialization c (∑ l ∈ s, a.1 ^ l • (T l).baseChange (RatFunc K) w) (∑ l ∈ s, ev c a ^ l • T l x) := by
  obtain ⟨v, hv, rfl⟩ := h
  choose r' hr' e using fun l ↦ exists_eval_add_uniformizer_mul (a ^ l)
  refine ⟨∑ l ∈ s, (r' l ⊗ₜ T l x + a.1 ^ l • (T l).baseChange _ v), sum_mem fun l _ ↦ add_mem
    (subset_span ⟨_, _, mem_projective_valuation_ring_iff.1 (hr' l), mem_top, rfl⟩)
    (base_change_smul_mem_regular_subspace (pow_mem a.2 l) (fun _ _ ↦ mem_top) hv), ?_⟩
  rw [tmul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have key : (a.1 ^ l) ⊗ₜ[K] T l x = 1 ⊗ₜ (ev c a ^ l • T l x) + (RatFunc.X - RatFunc.C c) • (r' l ⊗ₜ T l x) := by
    rw [tmul_smul, smul_tmul', RatFunc.smul_eq_C_mul, mul_one, smul_tmul', smul_eq_mul, ← add_tmul, ← map_pow,
      ← SubmonoidClass.coe_pow, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm (a.1 ^ l), smul_add, add_assoc]
private theorem nonempty_integral_realization {s} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, IsRegularAtProjectivePoint s (g i j)) :
    ∃ g', SpecialLinearGroup.map (restrictScalarsMatrix s).subtype g' = g :=
  let M : Matrix _ _ (restrictScalarsMatrix s) := fun i j ↦ ⟨g i j, mem_projective_valuation_ring_iff.2 (hg i j)⟩
  ⟨⟨M, Subtype.ext ((RingHom.map_det (restrictScalarsMatrix s).subtype M).trans g.2)⟩, rfl⟩
/-- Acts on the scalar-extended module by extending each endomorphism and scaling by its tensor coefficient. -/
private def tensorEndBaseChange : RatFunc K ⊗[K] End K W →ₐ[RatFunc K] End (RatFunc K) (RatFunc K ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (End.baseChangeHom K _ W) fun _ _ ↦ Algebra.commute_algebraMap_left _ _
private theorem tensor_end_base_change_tmul a (T : End K W) :
    tensorEndBaseChange (a ⊗ₜ T) = a • T.baseChange (RatFunc K) := by simp only [tensorEndBaseChange, Algebra.smul_def]; rfl
open LocalBaseChange Module in
theorem PolynomialSL2Representation.exists_sl2_rep_base_change [Infinite K] {n : ℕ} (R : PolynomialSL2Representation K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →*
        (End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 =
          (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (sl2UpperUnipotent β)).1 =
        ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (sl2DiagonalTorus t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
          (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, IsRegularAtProjectivePoint s (g i j)) →
        ∀ S, R.IsEndomorphismStable S →
        ∀ w ∈ regularTensorSubspace s S, (ϱ g).1 w ∈ regularTensorSubspace s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
        (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, IsRegularAtProjectivePoint (c : OnePoint K) (g i j) ∧
          g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, HasRegularSpecialization c w x → HasRegularSpecialization c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  let r : LocalBaseChange.IsDegreeRealization K (End K W) :=
    ⟨R.ρ, ⟨_, R.U, _, fun a b ↦ by simp [sl2_lower_unipotent_add], R.rep_lower_unipotent_eq⟩,
      ⟨_, R.V, _, fun a b ↦ by simp [sl2_upper_unipotent_add], R.rep_upper_unipotent_eq⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := r.exists_sl2_rep_base_change (RatFunc K)
  have H (p : PolynomialUnitFamily K (End K W)) a :
      (Units.map tensorEndBaseChange.toMonoidHom (p.toActionUnit a)).1 = ∑ l ∈ Finset.range p.N, a ^ l • (p.U l).baseChange (RatFunc K) := by
    simp [PolynomialUnitFamily.evalUnitFamilyPolynomial, tensor_end_base_change_tmul]
  refine ⟨(Units.map tensorEndBaseChange.toMonoidHom).comp ϱ, fun g ↦ by rw [MonoidHom.comp_apply, hc]; simp [tensor_end_base_change_tmul]; rfl,
    fun β ↦ by rw [MonoidHom.comp_apply, hu, H], fun t ↦ by simp [hd, r.torus_family_eq_weight_sum _ _ _ R.rep_diagonal_torus_eq t,
      tensor_end_base_change_tmul, Units.val_zpow_eq_zpow_val], fun s g hg S hS ↦ ?_, fun c g g₀ hg ↦ ?_⟩
  · obtain ⟨g', rfl⟩ := nonempty_integral_realization g hg
    clear hg
    induction g' using sl2_induction_on_root_groups with
    | hm g h hg hh => simpa using fun w hw ↦ hg _ (hh w hw)
    | _ a =>
      intro w hw
      simp only [MonoidHom.comp_apply, sl2_map_lower_unipotent, sl2_map_upper_unipotent, hl, hu, H, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun l _ ↦ base_change_smul_mem_regular_subspace (pow_mem a.2 l) (by cases hS l; assumption) hw
  · obtain ⟨g', rfl⟩ := nonempty_integral_realization g fun i j ↦ (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (ev c) g' :=
      sl2_ext_of_matrix_eq (ext fun i j ↦ (hg i j).2)
    clear hg
    induction g' using sl2_induction_on_root_groups with
    | hm g h hg hh => simpa using fun w x hw ↦ hg _ _ (hh _ _ hw)
    | _ a =>
      intro w x h
      simp only [MonoidHom.comp_apply, sl2_map_lower_unipotent, sl2_map_upper_unipotent, hl, hu, H,
        R.rep_lower_unipotent_eq, R.rep_upper_unipotent_eq, LinearMap.sum_apply]
      exact h.hasSum_dirichlet_expansion a _ _
end Shukta.DigitFiltrations
end
end
end

section
section
@[expose] public section
noncomputable section
open Polynomial Finset
namespace Shukta.DigitFiltrations.PolynomialSplitting
section

variable {k : Type} [Field k] {ι : Type}

/-- The local vanishing and degree conditions defining sections for the prescribed filtration or divisor data. -/
structure SectionConstraints (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  first_degree_le : x.natDegree ≤ D
  second_degree_le : y.natDegree ≤ D
  vanishes_at_nodes : ∀ v ∈ N, VanishesToOrder (b v) D (m v) (fiberEquationPolynomial (l v) x y)

/-- The coordinate complementary to the selected projective line form in a determinant-preserving change of coordinates. -/
def complementaryForm (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ ↦ x


theorem line_form_mul_left (l : OnePoint k) (c x y : k[X]) : fiberEquationPolynomial l (c * x) (c * y) = c * fiberEquationPolynomial l x y := by
  cases l <;> simp [fiberEquationPolynomial]
  ring

theorem line_form_sub (l : OnePoint k) (x y x' y' : k[X]) :
    fiberEquationPolynomial l (x - x') (y - y') = fiberEquationPolynomial l x y - fiberEquationPolynomial l x' y' := by
  cases l <;> simp [fiberEquationPolynomial]
  ring

theorem natDegree_line_form_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (fiberEquationPolynomial l x y).natDegree ≤ D ∧ (complementaryForm l x y).natDegree ≤ D := by
  cases l
  · exact ⟨hx, by simpa [complementaryForm]⟩
  · exact ⟨(natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx)), hx⟩

/-- The determinant of two polynomial pairs can be expressed using a line form and its complementary coordinate. -/
theorem det_eq_complement_mul_line_form (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = complementaryForm l x y * fiberEquationPolynomial l x' y' - fiberEquationPolynomial l x y * complementaryForm l x' y' := by
  cases l <;> simp [fiberEquationPolynomial, complementaryForm] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem even_section_iff_double_orders {n : ι → ℕ} : SatisfiesNodeMultiplicityBounds n N b l D x y ↔ SectionConstraints (fun v ↦ 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun v statusFlagWeight ↦ (vanishes_iff_le_order_of_ne_zero (natDegree_line_form_le _ hx hy).1).2 (h v statusFlagWeight)⟩,
    fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun v statusFlagWeight ↦ (vanishes_iff_le_order_of_ne_zero (natDegree_line_form_le _ hx hy).1).1 (h v statusFlagWeight)⟩⟩

/-- The degree bound for a section also bounds each of its associated line forms. -/
theorem SectionConstraints.line_form_degree_bound (h : SectionConstraints m N b l D x y) (v : ι) : (fiberEquationPolynomial (l v) x y).natDegree ≤ D :=
  (natDegree_line_form_le _ h.first_degree_le h.second_degree_le).1

theorem SectionConstraints.mul {m' : ι → ℕ} (h : SectionConstraints m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, VanishesToOrder (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    SectionConstraints m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.first_degree_le, natDegree_mul_le_of_le hc h.second_degree_le, fun v statusFlagWeight ↦ by
    rw [line_form_mul_left]
    exact ((he v statusFlagWeight).mul hc (h.line_form_degree_bound v) (h.vanishes_at_nodes v statusFlagWeight)).mono (hm v statusFlagWeight)⟩

theorem SectionConstraints.const_mul_closed (h : SectionConstraints m N b l D x y) (a : k) : SectionConstraints m N b l D (C a * x) (C a * y) := by
  simpa using h.mul (natDegree_C a).le (fun _ _ ↦ vanishes_order_zero _ _ _) fun _ _ ↦ (zero_add _).ge

theorem SectionConstraints.subtractProfiles (h : SectionConstraints m N b l D x y) (h' : SectionConstraints m N b l D x' y') : SectionConstraints m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.first_degree_le h'.first_degree_le), (natDegree_sub_le _ _).trans (max_le h.second_degree_le h'.second_degree_le),
    fun v statusFlagWeight ↦ by rw [line_form_sub]
                                exact (h.vanishes_at_nodes v statusFlagWeight).subtractProfiles (h'.vanishes_at_nodes v statusFlagWeight)⟩

/-- The nonzero determinant of two sections factors through the prescribed node product with a complementary degree bound. -/
theorem SectionConstraints.exists_det_factorization (hb : Set.InjOn b N) (h : SectionConstraints m N b l D x y) (h' : SectionConstraints m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = nodeFactorProduct m N b * r := by
  refine exists_node_factor_product_mul m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.first_degree_le h'.second_degree_le) (natDegree_mul_le_of_le h.second_degree_le h'.first_degree_le))) fun v statusFlagWeight ↦ ?_
  rw [det_eq_complement_mul_line_form (l v)]
  exact ((VanishesToOrder.mul ((natDegree_line_form_le _ h.first_degree_le h.second_degree_le).2) (h'.line_form_degree_bound v) (vanishes_order_zero _ _ _) (h'.vanishes_at_nodes v statusFlagWeight)).mono (by omega)).subtractProfiles
    (((h.vanishes_at_nodes v statusFlagWeight).mul (h.line_form_degree_bound v) ((natDegree_line_form_le _ h'.first_degree_le h'.second_degree_le).2) (vanishes_order_zero _ _ _)).mono (by omega))

section Step
variable [DecidableEq ι] {v : ι}

/-- An additional order of vanishing upgrades the section multiplicity at a single node. -/
theorem SectionConstraints.raise_order_at_node (h : SectionConstraints m N b l D x y) (statusFlagWeight : VanishesToOrder (b v) D (m v + 1) (fiberEquationPolynomial (l v) x y)) :
    SectionConstraints (m + Pi.single v 1) N b l D x y :=
  ⟨h.first_degree_le, h.second_degree_le, fun w hw ↦ by
    rcases eq_or_ne w v with rfl | hSideCondition
    · simp_all
    · simpa [hSideCondition] using h.vanishes_at_nodes w hw⟩

/-- Multiplying both coordinates by the node factor raises the degree and the corresponding multiplicity by one. -/
theorem SectionConstraints.mul_point_factor_raise_order (h : SectionConstraints m N b l D x y) (v : ι) :
    SectionConstraints (m + Pi.single v 1) N b l (1 + D) (windowLogLinearForm (b v) * x) (windowLogLinearForm (b v) * y) :=
  h.mul (natDegree_point_factor_le_one _) (e := Pi.single v 1) (fun w _ ↦ by
    rcases eq_or_ne w v with rfl | hSideCondition
    · simpa using vanishes_point_factor_pow (b w) 1
    simp_all [VanishesToOrder]) fun w _ ↦ (add_comm (m w) _).le

/-- A single step raises the combined degree bound while preserving the required section conditions. -/
theorem SectionConstraints.add_degree_step (h : SectionConstraints m N b l D x y) (h' : SectionConstraints m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (statusFlagWeight : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ SectionConstraints (m + Pi.single v 1) N b l E z w ∧
      SectionConstraints (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : windowLogLinearForm (b v) ≠ 0 := (point_factor_monic _).ne_zero
  by_cases hp : VanishesToOrder (b v) D (m v + 1) (fiberEquationPolynomial (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.raise_order_at_node hp, h'.mul_point_factor_raise_order v,
      fun h0 ↦ mul_ne_zero hl hd (by grind)⟩
  have hu := h.mul (natDegree_local_unit_poly_le (b v) e) (fun _ _ ↦ vanishes_order_zero _ _ _) fun _ _ ↦ (zero_add _).ge
  obtain ⟨a, ha⟩ := (hu.vanishes_at_nodes v statusFlagWeight).exists_sub_scalar_raise_order (h'.vanishes_at_nodes v statusFlagWeight) (by
    rwa [VanishesToOrder, line_form_mul_left, local_expansion_mul _ (natDegree_local_unit_poly_le _ _) (h.line_form_degree_bound v), local_expansion_unit_poly, one_mul])
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.mul_point_factor_raise_order v, (h'.subtractProfiles (hu.const_mul_closed a)).raise_order_at_node ?_,
    fun h0 ↦ mul_ne_zero hl hd (by grind)⟩
  rwa [line_form_sub, line_form_mul_left]

end Step

theorem exists_common_covering_system (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ SectionConstraints m N b l D x y ∧ SectionConstraints m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := by simp
  induction s generalizing m with
  | zero =>
    have h0 (x y : k) : SectionConstraints m N b l 0 (C x) (C y) :=
      ⟨(natDegree_C x).le, (natDegree_C y).le, fun v hv ↦ by simp_all [VanishesToOrder]⟩
    exact ⟨0, 0, _, _, _, _, le_rfl, hs.symm, h0 1 0, h0 0 1, by simp⟩
  | succ s ih =>
    obtain ⟨v, statusFlagWeight, hm⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne s.succ_ne_zero)
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w ↦ by by_cases hw : w = v <;> simp [hw] <;> omega⟩
    simp [sum_add_distrib, statusFlagWeight] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', hzd⟩ := h.add_degree_step h' hD hd statusFlagWeight
    grind

end

section

variable {k : Type} [Field k] {ι : Type}

open Classical in
/-- The missing vanishing order of the selected line form, with zero deficit when that form vanishes identically. -/
def orderDeficit (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if fiberEquationPolynomial l f g = 0 then 0 else a - projectiveVanishingOrder b (polynomialPairNatDegree f g) (fiberEquationPolynomial l f g)

/-- The degree of a polynomial pair plus the sum of its local vanishing deficits. -/
def adjustedDegree (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, orderDeficit (a v) (b v) (l v) f g + polynomialPairNatDegree f g

theorem node_score_eq_sub_twice_deficit (a : ℕ) (b l : OnePoint k) (f g : k[X]) : valuation_node_pairing_bound a b l f g = a - 2 * orderDeficit a b l f g := by
  unfold valuation_node_pairing_bound orderDeficit
  grind

/-- The weighted score equals total multiplicity minus twice the adjusted degree. -/
theorem score_eq_sum_sub_twice_adjusted_degree (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    nodePairingScore a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * adjustedDegree a N b l f g := by
  simp [nodePairingScore, adjustedDegree, node_score_eq_sub_twice_deficit, ← mul_sum]
  omega

theorem line_form_degree_le_pair_degree (l : OnePoint k) (f g : k[X]) : (fiberEquationPolynomial l f g).natDegree ≤ polynomialPairNatDegree f g :=
  (natDegree_line_form_le l (le_max_left _ _) (le_max_right _ _)).1

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

/-- A nonzero common polynomial multiplier produces a section at the adjusted degree. -/
theorem exists_mul_section_adjusted_degree (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ SectionConstraints a N b l (adjustedDegree a N b l f g) (c * f) (c * g) := by
  set m : ι → ℕ := fun v ↦ orderDeficit (a v) (b v) (l v) f g
  have hc := natDegree_node_factor_product_le m N b
  refine ⟨nodeFactorProduct m N b, node_factor_product_ne_zero m N b, natDegree_mul_le.trans (add_le_add hc (le_max_left _ _)),
    natDegree_mul_le.trans (add_le_add hc (le_max_right _ _)), fun v statusFlagWeight ↦ ?_⟩
  rw [line_form_mul_left]
  by_cases h0 : fiberEquationPolynomial (l v) f g = 0
  · simpa [h0] using vanishes_zero_poly _ _ _
  have hq := line_form_degree_le_pair_degree (l v) f g
  refine ((node_factor_product_vanishes m b statusFlagWeight).mul hc hq ((vanishes_iff_le_order_of_ne_zero hq).2 (Or.inr le_rfl))).mono ?_
  simp [m, orderDeficit, h0]
  omega

/-- The total prescribed multiplicity is bounded by the adjusted degree and the degree of any independent section. -/
theorem sum_orders_le_adjusted_degree_add (hb : Set.InjOn b N) (h : SectionConstraints a N b l D x y) (hSideCondition : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ adjustedDegree a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_mul_section_adjusted_degree a N b l f g
  obtain ⟨e, _, he, -⟩ := hs.exists_det_factorization hb h fun h0 ↦ mul_ne_zero hc (sub_ne_zero.2 hSideCondition) (by grind)
  omega

/-- A polynomial pair proportional to a coprime pair is a common polynomial multiple of that pair. -/
theorem exists_common_mul_of_cross_eq (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by grind, by grind⟩

/-- Multiplication of a coprime pair by a nonzero polynomial adds its degree to the pair degree. -/
theorem pair_degree_mul_common {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    polynomialPairNatDegree (c * f) (c * g) = c.natDegree + polynomialPairNatDegree f g := by
  unfold polynomialPairNatDegree
  have := hfg.ne_zero_or_ne_zero
  by_cases f = 0 <;> by_cases g = 0 <;> simp_all [natDegree_mul hc] <;> omega

/-- The adjusted degree of a coprime pair is bounded by the degree of any nonzero multiple satisfying the section constraints. -/
theorem adjusted_degree_le_of_mul_section (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : SectionConstraints a N b l D (c * f) (c * g)) : adjustedDegree a N b l f g ≤ D := by
  have hl := (pair_degree_mul_common hc hfg).symm.trans_le (max_le h.1 h.2)
  obtain ⟨E, rfl⟩ : ∃ E, D = E + polynomialPairNatDegree f g := ⟨D - polynomialPairNatDegree f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  obtain ⟨e, -, he, -, -⟩ := exists_node_factor_product_mul (fun v ↦ orderDeficit (a v) (b v) (l v) f g) b N hb hc hE fun v hv ↦ by
    by_cases h0 : fiberEquationPolynomial (l v) f g = 0
    · simpa [orderDeficit, h0] using vanishes_order_zero (b v) E c
    have hq := line_form_degree_le_pair_degree (l v) f g
    have h1 := h.vanishes_at_nodes v hv
    rw [line_form_mul_left, vanishes_iff_le_order_of_ne_zero (natDegree_mul_le.trans (add_le_add hE hq)),
      or_iff_right (mul_ne_zero hc h0), projective_order_mul _ hE hq hc h0] at h1
    exact (vanishes_iff_le_order_of_ne_zero hE).2 (.inr (by grind [orderDeficit]))
  grind [adjustedDegree]

theorem projective_ratio_mul_cancel {u : k} (hu : u ≠ 0) (s t : k) : projectiveRatio (u * s) (u * t) = projectiveRatio s t := by
  unfold projectiveRatio
  grind

end

end Shukta.DigitFiltrations.PolynomialSplitting
namespace Shukta.DigitFiltrations
section Split
variable {k : Type} [Field k] {ι : Type}
open PolynomialSplitting
open PolynomialSplitting in
/-- Even multiplicities at distinct nodes admit two sections with complementary degree deviations and prescribed determinant. -/
theorem exists_even_section_splitting (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ SatisfiesNodeMultiplicityBounds n N b l (∑ v ∈ N, n v - G) x y ∧
      SatisfiesNodeMultiplicityBounds n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = finiteNodeMultiplicityProduct n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := exists_common_covering_system (fun v ↦ 2 * n v) N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.exists_det_factorization hb h' hd
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 (by omega : r.natDegree = 0)
  have hC : C a⁻¹ * C a = 1 := by aesop
  rw [← mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, C a⁻¹ * x, C a⁻¹ * y, x', y', by omega, even_section_iff_double_orders.2 (by convert h.const_mul_closed a⁻¹ using 1
                                                                                                        omega),
    even_section_iff_double_orders.2 (by grind), node_factor_product_double n N b ▸ by grind⟩
open PolynomialSplitting in
/-- The splitting determines the positive score of its distinguished direction and an opposite upper bound for every other direction. -/
theorem score_dichotomy_of_split {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : SatisfiesNodeMultiplicityBounds n N b l (∑ v ∈ N, n v - G) x y)
    (h' : SatisfiesNodeMultiplicityBounds n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = finiteNodeMultiplicityProduct n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → nodePairingScore (fun v ↦ 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → nodePairingScore (fun v ↦ 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (mul_sum ..).symm
  have h0 := hd ▸ node_factor_product_double n N b ▸ node_factor_product_ne_zero _ N b
  rw [score_eq_sum_sub_twice_adjusted_degree]
  rw [even_section_iff_double_orders] at *
  exact ⟨fun e ↦ by
    obtain ⟨c, rfl, rfl⟩ := exists_common_mul_of_cross_eq hfg e
    have := sum_orders_le_adjusted_degree_add hb h' fun e' : f * y' = g * x' ↦ h0 (by grind)
    have := adjusted_degree_le_of_mul_section hb hfg (by aesop) h
    omega, fun e ↦ by have := sum_orders_le_adjusted_degree_add hb h e
                      omega⟩
/-- Even node weights determine a nonzero polynomial direction separating the maximal score from all other directions. -/
private theorem exists_dominant_pair_even_weights {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → projectiveDiagonalNodeScore a N f g = 2 * G) ∧ (f * y ≠ g * x → projectiveDiagonalNodeScore a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    exists_even_section_splitting (fun v ↦ a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg ↦ (funext fun v ↦ Nat.two_mul_div_two_of_even (ha v)) ▸ score_dichotomy_of_split (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact node_factor_product_ne_zero (fun v ↦ 2 * (a v / 2)) N id
    (by rw [node_factor_product_double, ← hd, hxy.1, hxy.2]
        ring)
/-- Even weights admit a coprime maximizing pair with nonnegative score. -/
theorem exists_maximizer_nonneg_of_even (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsOptimalProjectivePolynomialPair a N f g ∧ 0 ≤ projectiveDiagonalNodeScore a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := exists_dominant_pair_even_weights ha N
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  have hfg := (gcd_isUnit_iff f g).1 hu
  have hG := (hax f g hfg).1 (by linear_combination f * hy - g * hx)
  refine ⟨f, g, ⟨hfg, fun f' g' h' ↦ ?_⟩, by omega⟩
  by_cases f' * y = g' * x <;> grind
/-- Two coprime pairs with positive scores for the same even weights are proportional. -/
theorem cross_mul_eq_of_positive_scores {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < projectiveDiagonalNodeScore a N f g)
    (hp' : 0 < projectiveDiagonalNodeScore a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := exists_dominant_pair_even_weights ha N
  have e : f * y = g * x := by grind
  have e' : f' * y = g' * x := by grind
  rcases hxy with h | h <;> exact mul_right_cancel₀ h (by grind)
/-- Proportional coprime polynomial pairs induce the same projective map. -/
theorem pair_map_eq_of_cross_mul_eq {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : evalProjectivePolynomialPair f g = evalProjectivePolynomialPair f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    exists_common_mul_of_cross_eq h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  funext s
  simp [evalProjectivePolynomialPair, polynomialPairNatDegree, natDegree_C_mul hu.ne_zero, coeff_C_mul, eval_mul, projective_ratio_mul_cancel hu.ne_zero]
/-- The difference of two scores is bounded by the sum of the absolute weight differences. -/
theorem abs_score_sub_le_sum (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |projectiveDiagonalNodeScore a N f g - projectiveDiagonalNodeScore a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp [projectiveDiagonalNodeScore, nodePairingScore, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ ?_)
  unfold valuation_node_pairing_bound
  grind
end Split

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.RationalSectionTransfer
section
variable {K : Type} [Field K]

/-- The canonical ring homomorphism from polynomials into the rational function field. -/
abbrev polyToRatFunc : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
/-- The rational function obtained by subtracting the chosen affine coordinate from the variable. -/
abbrev localParameter (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem poly_to_rat_X_sub_C (c : K) : polyToRatFunc (X - C c) = localParameter c := by simp
theorem local_parameter_ne_zero (c : K) : localParameter c ≠ 0 := poly_to_rat_X_sub_C c ▸ RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)
theorem denom_mul_eq_num_rat (r : RatFunc K) : polyToRatFunc r.denom * r = polyToRatFunc r.num := by
  rw [mul_comm, ← (div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

open LocalBaseChange in
def shiftedReference (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | IsRegularAtProjectivePoint s r}
  mul_mem' h h' := mem_projective_valuation_ring_iff.1 (mul_mem (mem_projective_valuation_ring_iff.2 h) (mem_projective_valuation_ring_iff.2 h'))
  add_mem' h h' := mem_projective_valuation_ring_iff.1 (add_mem (mem_projective_valuation_ring_iff.2 h) (mem_projective_valuation_ring_iff.2 h'))
  algebraMap_mem' _ := mem_projective_valuation_ring_iff.1 (ratFunc_C_mem_projective_valuation _ _)

theorem poly_mem_regular_at_coe (c : K) (p : K[X]) : polyToRatFunc p ∈ shiftedReference (c : OnePoint K) :=
  show (polyToRatFunc p).denom.eval c ≠ 0 by simp
theorem local_parameter_mem_regular (c c' : K) : localParameter c' ∈ shiftedReference (c : OnePoint K) := poly_to_rat_X_sub_C c' ▸ poly_mem_regular_at_coe c _
theorem inv_poly_mem_regular_of_eval_ne {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (polyToRatFunc q)⁻¹ ∈ shiftedReference (c : OnePoint K) := show ((polyToRatFunc q)⁻¹).denom.eval c ≠ 0 by
  simpa using LocalBaseChange.denom_div_eval_ne_zero 1 hq
theorem local_param_zpow_mem_regular (c : K) {a : ℤ} (ha : 0 ≤ a) : localParameter c ^ a ∈ shiftedReference (c : OnePoint K) := by
  lift a to ℕ using ha
  exact pow_mem (local_parameter_mem_regular c c) a

theorem intDegree_X_zpow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp_all
  simp_all

/-- Regularity at infinity of a shifted nonzero polynomial quotient is equivalent to a degree inequality. -/
theorem zpow_mul_div_mem_infty_iff (a : ℤ) {p q : K[X]} (hq : q ≠ 0) :
    RatFunc.X ^ a * (polyToRatFunc p / polyToRatFunc q) ∈ shiftedReference (OnePoint.infty : OnePoint K) ↔
      p = 0 ∨ a + p.natDegree ≤ q.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  change (RatFunc.X ^ a * (polyToRatFunc p / polyToRatFunc q)).intDegree ≤ 0 ↔ _
  rw [or_iff_right hp]
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)),
    intDegree_X_zpow, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
/-- A local parameter power dividing a polynomial with regular rational cofactor also divides it in the polynomial ring. -/
theorem pow_dvd_of_local_parameter_factor {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ shiftedReference (c : OnePoint K))
    (h : polyToRatFunc p = localParameter c ^ j * r) : (X - C c) ^ j ∣ p := by
  refine ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left.dvd_of_dvd_mul_right ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) ?_⟩
  simp [map_mul, poly_to_rat_X_sub_C, h, ← denom_mul_eq_num_rat]
  ring

/-- Divisibility of a translated power expansion by the next power forces the indicated coefficient to vanish. -/
theorem coeff_eq_zero_of_local_pow_dvd {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q ↦ q.comp (X + C c)) hg
  simp at hc
  simpa [Fin.val_inj] using X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)

section NodeProfiles
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
/-- The monic product of affine node factors with their prescribed exponents. -/
def nodeDenominator : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem node_denominator_ne_zero : nodeDenominator b n ≠ 0 := (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _).ne_zero
theorem natDegree_node_denominator : (nodeDenominator b n).natDegree = ∑ v, n v := by
  rw [nodeDenominator, natDegree_prod_of_monic (h := fun _ _ ↦ (monic_X_sub_C _).pow _)]
  simp
variable {b}
theorem node_denominator_eval_ne_of_off {s : K} (hs : ∀ v, s ≠ b v) : (nodeDenominator b n).eval s ≠ 0 := by
  rw [nodeDenominator, eval_prod, prod_ne_zero_iff]
  exact fun v _ ↦ by simpa using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
/-- At each distinct node the denominator splits into the prescribed power and a cofactor nonvanishing there. -/
theorem exists_node_denominator_cofactor (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ nodeDenominator b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ univ.erase v, (X - C (b w)) ^ n w, ?_,
    (mul_prod_erase _ _ (mem_univ v)).symm⟩
  rw [eval_prod, prod_ne_zero_iff]
  exact fun w hw ↦ by simpa using pow_ne_zero (n w) (sub_ne_zero.2 fun e ↦ ne_of_mem_erase hw (hb e).symm)
end NodeProfiles

end

section
open TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tmul_mem_regular_tensor_subspace {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ shiftedReference s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ regularTensorSubspace s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem regular_smul_mem_regular_tensors {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ shiftedReference s) {w}
    (hw : w ∈ regularTensorSubspace s S) : r • w ∈ regularTensorSubspace s S := by
  simpa using base_change_smul_mem_regular_subspace (T := LinearMap.id)
    (LocalBaseChange.mem_projective_valuation_ring_iff.2 hr) (fun _ ↦ id) hw

theorem coord_sum_poly_tmul {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    LocalBaseChange.contractTensorWithCovector (RatFunc K) φ (∑ j, polyToRatFunc (f j) ⊗ₜ x j) = polyToRatFunc (∑ j, φ (x j) • f j) := by
  simp
  exact sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def]

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem has_value_tensor_add (h : HasRegularSpecialization c w x) (h' : HasRegularSpecialization c w' x') : HasRegularSpecialization c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]
                                    abel⟩
theorem has_value_finset_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, HasRegularSpecialization c (w j) (x j)) : HasRegularSpecialization c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  simpa [Prod.fst_sum, Prod.snd_sum] using sum_induction (fun j ↦ (w j, x j)) (fun q ↦ HasRegularSpecialization c q.1 q.2)
    (fun _ _ ↦ has_value_tensor_add) ⟨0, zero_mem _, by simp⟩ h
theorem mem_regular_of_has_value (h : HasRegularSpecialization c w x) : w ∈ regularTensorSubspace (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tmul_mem_regular_tensor_subspace (one_mem _) Submodule.mem_top) (regular_smul_mem_regular_tensors (local_parameter_mem_regular c c) hu)
theorem has_value_poly_tmul (c : K) (p : K[X]) (x : W) : HasRegularSpecialization c (polyToRatFunc p ⊗ₜ[K] x) (p.eval c • x) := by
  refine ⟨polyToRatFunc (p /ₘ (X - C c)) ⊗ₜ x, tmul_mem_regular_tensor_subspace (poly_mem_regular_at_coe c _) Submodule.mem_top, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  rw [map_add, map_mul, poly_to_rat_X_sub_C, add_tmul, smul_tmul', smul_eq_mul, tmul_smul,
    smul_tmul', Algebra.smul_def, mul_one]
  simp
theorem has_value_parameter_smul_zero (hw : w ∈ regularTensorSubspace (c : OnePoint K) (⊤ : Submodule K W)) : HasRegularSpecialization c (localParameter c • w) 0 :=
    ⟨w, hw, by simp⟩
theorem has_value_poly_smul (p : K[X]) (h : HasRegularSpecialization c w x) : HasRegularSpecialization c (polyToRatFunc p • w) (p.eval c • x) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h₁ := has_value_tensor_add (has_value_poly_tmul c p x) (has_value_parameter_smul_zero (regular_smul_mem_regular_tensors (poly_mem_regular_at_coe c p) hu))
  rw [add_zero] at h₁
  rwa [smul_add, smul_tmul', smul_eq_mul, mul_one, smul_comm]
theorem has_value_base_change (f : Module.End K W) (h : HasRegularSpecialization c w x) : HasRegularSpecialization c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨f.baseChange (RatFunc K) u, by simpa using base_change_smul_mem_regular_subspace (T := f) (one_mem _) (fun _ _ ↦ Submodule.mem_top) hu,
    by simp⟩
end Val

/-- The local lattice spanned by regular tensors weighted by inverse parameter powers according to their filtration steps. -/
def filteredLattice (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ shiftedReference (c : OnePoint K), ∃ x ∈ z a, w = localParameter c ^ (-a) • r ⊗ₜ x}

section filteredLattice
variable {c : K} {z z' : ℤ → Submodule K W}
theorem weighted_tmul_mem_lattice (a : ℤ) {r : RatFunc K} (hr : r ∈ shiftedReference (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    localParameter c ^ (-a) • r ⊗ₜ x ∈ filteredLattice c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem local_zpow_smul_mem_lattice (a : ℤ) {u} (hu : u ∈ regularTensorSubspace (c : OnePoint K) (z a)) : localParameter c ^ (-a) • u ∈ filteredLattice c z := by
  refine (Submodule.span_le (p := (filteredLattice c z).comap
    ((localParameter c ^ (-a) • (LinearMap.id : Module.End (RatFunc K) _)).restrictScalars K))).2 ?_ hu
  rintro _ ⟨r, x, hr, hx, rfl⟩
  exact weighted_tmul_mem_lattice a hr hx
/-- A linear map respects the filtered lattice whenever its values on the weighted generators lie in the target submodule. -/
theorem map_mem_of_lattice_generators {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ shiftedReference (c : OnePoint K), ∀ x ∈ z a, localParameter c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ filteredLattice c z) :
    f w ∈ N :=
  (Submodule.span_le (p := N.comap (f.restrictScalars K))).2 (by rintro _ ⟨a, r, hr, x, hx, rfl⟩
                                                                 simp_all) hw
/-- A uniform upper filtration cutoff clears the poles of every element of the filtered lattice. -/
theorem param_pow_smul_mem_regular {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ filteredLattice c z) :
    localParameter c ^ R • w ∈ regularTensorSubspace (c : OnePoint K) (⊤ : Submodule K W) :=
  map_mem_of_lattice_generators (localParameter c ^ R • LinearMap.id) (regularTensorSubspace (c : OnePoint K) ⊤) (fun a r hr x hx ↦ by
    rcases le_or_gt a R with ha | ha
    · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (local_parameter_ne_zero c)]
      exact regular_smul_mem_regular_tensors (local_param_zpow_mem_regular c (by omega)) (tmul_mem_regular_tensor_subspace hr Submodule.mem_top)
    simp_all) hw
open Subalgebra in
/-- A functional annihilating a filtration step satisfies the corresponding local pole bound on lattice elements. -/
theorem param_zpow_mul_coord_mem_regular (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ filteredLattice c z) : localParameter c ^ (a - 1) * LocalBaseChange.contractTensorWithCovector (RatFunc K) φ w ∈ shiftedReference (c : OnePoint K) :=
  map_mem_of_lattice_generators (localParameter c ^ (a - 1) • LocalBaseChange.contractTensorWithCovector (RatFunc K) φ) (toSubmodule (shiftedReference (c : OnePoint K))) (fun b r hr x hx ↦ by
    rw [LinearMap.smul_apply, LocalBaseChange.contract_tensor_with_covector_tmul, smul_smul, mem_toSubmodule, smul_eq_mul]
    rcases le_or_gt a b with hb | hb
    · simp [hφ x (anti hb hx)]
    · rw [← zpow_add₀ (local_parameter_ne_zero c)]
      exact mul_mem (local_param_zpow_mem_regular c (by omega)) (smul_mem _ hr _)) hw
end filteredLattice

structure SectionConstraints {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ filteredLattice (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ regularTensorSubspace (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ regularTensorSubspace OnePoint.infty (⊤ : Submodule K W)

namespace SectionConstraints
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem complement_le_of_element_le (h : SectionConstraints b z c w) (hc : c' ≤ c) : SectionConstraints b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have h₁ := regular_smul_mem_regular_tensors (show RatFunc.X ^ (c' - c) ∈ shiftedReference (OnePoint.infty : OnePoint K) from (intDegree_X_zpow _).trans_le (by omega)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at h₁
/-- Base change of an endomorphism preserving every local filtration step preserves the section constraints. -/
theorem base_change_preserves_sections (h : SectionConstraints b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    SectionConstraints b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v ↦ map_mem_of_lattice_generators _ _ (fun a r hr x hx ↦ by
    simpa using weighted_tmul_mem_lattice a hr (hf v a x hx)) (h.node v),
    fun s hs ↦ by simpa using base_change_smul_mem_regular_subspace (T := f) (one_mem _) (fun _ _ ↦ Submodule.mem_top) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact by simpa using base_change_smul_mem_regular_subspace (T := f) (one_mem _) (fun _ _ ↦ Submodule.mem_top) h.infty
end SectionConstraints
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | SectionConstraints b z c w}

end

section
open TensorProduct Matrix
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

/-- Every entry of the rational special linear matrix is regular at the given projective point. -/
def IsRegularSL2At (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, IsRegularAtProjectivePoint s (g i j)
/-- The scalar extension of a constant special linear matrix to the rational function field. -/
abbrev constantLift (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
/-- The prescribed natural power of an affine local parameter as a rational function unit. -/
def localParamPowUnit (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (localParameter c ^ n) (pow_ne_zero n (local_parameter_ne_zero c))
/-- The natural power of the rational function variable regarded as a unit. -/
def ratXPowUnit (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure RelatesRealizations {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, IsRegularSL2At (b v : OnePoint K) r ∧ g = constantLift (κ v) * sl2DiagonalTorus (localParamPowUnit (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → IsRegularSL2At (s : OnePoint K) g
  infty : ∃ r, IsRegularSL2At OnePoint.infty r ∧ g = r * sl2DiagonalTorus (ratXPowUnit K G)

structure IsDegreeRealization (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends PolynomialSL2Representation K W m where
  idem : ∀ i, π i * π i = π i
  mul_eq_zero_of_ne : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Ico (-(m : ℤ)) m, π i = 0
  upper_coeff_shifts_projection : ∀ i (l : ℕ), π (i + l) * V l = V l * π i

namespace IsDegreeRealization
variable [Infinite K] (R : IsDegreeRealization K W m)
abbrev ϱ := R.exists_sl2_rep_base_change.choose
/-- The scalar extension of an integer weight projection to the rational function field. -/
abbrev ratWeightProj (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem rat_action_mul_apply (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  simp
theorem bounded_action_stable_top : R.toPolynomialSL2Representation.IsEndomorphismStable ⊤ := by simp [PolynomialSL2Representation.IsEndomorphismStable]
theorem rat_proj_apply_proj (i j : ℤ) (w) : R.ratWeightProj i (R.ratWeightProj j w) = if i = j then R.ratWeightProj j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.mul_eq_zero_of_ne i j h, LinearMap.baseChange_zero]
    rfl

/-- The diagonal subgroup acts on a pure weight vector by its corresponding integer power character. -/
theorem diagonal_action_of_proj_eq_self (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.ratWeightProj i w = w) :
    (R.ϱ (sl2DiagonalTorus t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  simp only [R.exists_sl2_rep_base_change.choose_spec.2.2.1, LinearMap.sum_apply, LinearMap.smul_apply, (fun i' ↦ by simpa [h] using R.rat_proj_apply_proj i' i w), smul_ite, smul_zero, sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [← h]
    simp [ratWeightProj, R.out i hi]

variable {R}
variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

/-- The rational special linear action carries a pure weight section to a section with the prescribed shifted degree. -/
theorem action_section_shift_of_weight (hg : RelatesRealizations b κ n G g) (hs : ∀ v a, R.toPolynomialSL2Representation.IsEndomorphismStable (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : SectionConstraints b z c w) (hi : R.ratWeightProj i w = w) : SectionConstraints b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) where
  node v := by
    obtain ⟨hc, -, hd, hl, -⟩ := R.exists_sl2_rep_base_change.choose_spec
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.rat_action_mul_apply]
    refine map_mem_of_lattice_generators _ _ (fun a r hr x hx ↦ ?_) (map_mem_of_lattice_generators (R.ϱ _).1 (filteredLattice _ _) (fun a _ hr' _ hx ↦
      local_zpow_smul_mem_lattice a (hl _ _ hr _ (hs v a) _ (tmul_mem_regular_tensor_subspace hr' hx))) (hw.node v))
    simp only [R.rat_action_mul_apply, hd, hc, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_sum, smul_smul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [localParamPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (local_parameter_ne_zero _),
      show -a + n v * (-2 * i - 1) = -(a + n v * (2 * i + 1)) by ring]
    exact weighted_tmul_mem_lattice _ hr (hz v a i x hx)
  off s hb := R.exists_sl2_rep_base_change.choose_spec.2.2.2.1 _ g (hg.off s hb) ⊤ R.bounded_action_stable_top _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    rw [e, R.rat_action_mul_apply, R.diagonal_action_of_proj_eq_self _ hi, map_smul, smul_smul, ratXPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ RatFunc.X_ne_zero, show c + G * (2 * i + 1) + G * (-2 * i - 1) = c by ring]
    simpa only [map_smul] using R.exists_sl2_rep_base_change.choose_spec.2.2.2.1 _ r hr ⊤ R.bounded_action_stable_top _ hw.infty

variable (R b z) in
/-- The rational span of pure weight sections whose degree bounds are shifted by their weights. -/
def weightedSectionSpan (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, SectionConstraints b z (c - G * (2 * i + 1)) w ∧ R.ratWeightProj i w = w}

/-- Weight projection takes the ordinary section span into the appropriately shifted weighted section span. -/
theorem proj_mem_weighted_section_span (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) :
    gen b z c ≤ (R.weightedSectionSpan b z G (c + G * (2 * i + 1))).comap (R.ratWeightProj i) := by
  refine Submodule.span_le.2 fun u (hu : SectionConstraints b z c u) ↦ Submodule.mem_comap.2 (Submodule.subset_span ⟨i, ?_, by rw [R.rat_proj_apply_proj]
                                                                                                                               simp⟩)
  rw [add_sub_cancel_right]
  exact hu.base_change_preserves_sections _ fun v a x hx ↦ hπ v a i x hx

/-- The diagonal and upper unipotent actions preserve the span of sections with shifted weight bounds. -/
theorem diag_upper_preserves_weighted_span (hs : ∀ v a, R.toPolynomialSL2Representation.IsEndomorphismStable (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} :
    R.weightedSectionSpan b z G c ≤ (R.weightedSectionSpan b z G c).comap (R.ϱ (sl2DiagonalTorus t * sl2UpperUnipotent β)).1 := by
  refine Submodule.span_le.2 ?_
  rintro u ⟨i, hu, hui⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, R.rat_action_mul_apply, R.exists_sl2_rep_base_change.choose_spec.2.1]
  simp 
  refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
  have hc : R.ratWeightProj (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
    simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, hui] using congrArg (·.baseChange (RatFunc K) u) (R.upper_coeff_shifts_projection i l)
  rw [R.diagonal_action_of_proj_eq_self t hc, weightedSectionSpan]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.base_change_preserves_sections _ fun v a x hx ↦
    (hs v a l).2 x hx).complement_le_of_element_le ?_, hc⟩)
  nlinarith

/-- The factored rational action sends projected generators into the section span with the corresponding weight shift. -/
theorem action_proj_mem_shifted_gen (hg : RelatesRealizations b κ n G g) (hs : ∀ v a, R.toPolynomialSL2Representation.IsEndomorphismStable (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (sl2DiagonalTorus t * sl2UpperUnipotent β))).1 (R.ratWeightProj i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.rat_action_mul_apply]
  refine (Submodule.span_le.2 ?_ : R.weightedSectionSpan b z G _ ≤ (gen b z' _).comap (R.ϱ g).1) (diag_upper_preserves_weighted_span hs t β (proj_mem_weighted_section_span hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := action_section_shift_of_weight hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end IsDegreeRealization

end

section
open TensorProduct
open PolynomialFiltrations
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]

private theorem smul_poly_to_rat (c : K) (p : K[X]) : c • polyToRatFunc p = polyToRatFunc (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
variable (K) in
def pairCopyEmbed (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, mk K (RatFunc K) W (polyToRatFunc (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem coeff_tensor_apply (e : ℕ) (x : Fin e → W) : pairCopyEmbed K e x = ∑ i : Fin e, polyToRatFunc (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [pairCopyEmbed]

/-- The coefficient tensor of a matrix action is the sum of the polynomial tensors specified by its columns. -/
theorem coeff_tensor_matrix_eq_sum {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    pairCopyEmbed K e (generated_subspace_action W t x) = ∑ j, polyToRatFunc (f j) ⊗ₜ x j := by
  simp only [coeff_tensor_apply, generated_subspace_action_apply, tmul_sum, tmul_smul, ht]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul]
    rw [sum_fin (fun i a ↦ a • polyToRatFunc (X ^ i)) (by simp) hd, sum]
    simp only [smul_poly_to_rat, smul_X_eq_monomial, ← map_sum]
    exact congrArg (polyToRatFunc · ⊗ₜ x j) (sum_monomial_eq _)
  simp_all

/-- The coefficient matrix for polynomial multiplication acts on coefficient tensors by scalar multiplication. -/
theorem coeff_tensor_mul_matrix {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    pairCopyEmbed K e' (generated_subspace_action W (polynomialMulMatrix q e e') x) = polyToRatFunc q • pairCopyEmbed K e x := by
  rw [coeff_tensor_matrix_eq_sum (fun j : Fin e ↦ q * X ^ (j : ℕ)) (polynomialMulMatrix q e e') (fun _ _ ↦ rfl) x
    fun j ↦ Or.inl (HasMatrixSplitGain.polynomial_mul_degree_lt_of_bound le_rfl (HasMatrixSplitGain.polynomial_X_pow_degree_lt j.2) h), coeff_tensor_apply, smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

/-- The coefficient tensor after translation is the expansion in powers of the local parameter. -/
theorem coeff_tensor_change_origin (c : K) (e : ℕ) (u : Fin e → W) :
    pairCopyEmbed K e (generated_subspace_action W (homogeneousSubstitutionMatrix (projectiveChartMatrix (c : OnePoint K)) e) u) = ∑ j : Fin e, polyToRatFunc ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  coeff_tensor_matrix_eq_sum _ _ (fun r j ↦ by simp [homogeneousSubstitutionMatrix, projectiveChartMatrix, rowLinearPolynomial, sub_eq_add_neg]) u
    fun j ↦ Or.inl (HasMatrixSplitGain.degree_lt_of_natDegree_lt (by simp))

theorem has_value_coeff_tensor (c : K) (e : ℕ) (x : Fin e → W) : HasRegularSpecialization c (pairCopyEmbed K e x) (generated_subspace_action W (homogeneousEvaluationMatrix (c, 1) e) x ()) := by
  rw [coeff_tensor_apply, generated_subspace_action_apply]
  exact has_value_finset_sum _ fun i _ ↦ by simpa [homogeneousEvaluationMatrix] using has_value_poly_tmul c (X ^ (i : ℕ)) (x i)

end Module

variable {M : RankedSubspaceSystem.{0} K} {a : GradedSubspaceFamily M}

/-- The tensor has a finite polynomial coefficient representation belonging to the specified subspace family. -/
def IsPolynomialSection (a : GradedSubspaceFamily M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = pairCopyEmbed K e y

/-- Polynomial sections are closed under sums of polynomial multiples. -/
theorem IsPolynomialSection.poly_smul_add_closed (h : a.IsLinearMulStable) {w w'} (hw : IsPolynomialSection a w) (hw' : IsPolynomialSection a w') (q q' : K[X]) :
    IsPolynomialSection a (polyToRatFunc q • w + polyToRatFunc q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 := Nat.le_add_right (e + q.natDegree) (e' + q'.natDegree)
  have h2 := Nat.le_add_left (e' + q'.natDegree) (e + q.natDegree)
  refine ⟨_, _, add_mem (HasMatrixSplitGain.map_polynomial_mul_le_of_degree h h1 (Submodule.mem_map_of_mem hy))
    (HasMatrixSplitGain.map_polynomial_mul_le_of_degree h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, coeff_tensor_mul_matrix h1, coeff_tensor_mul_matrix h2]

/-- A regular tensor belongs to the polynomial section space when its local parameter multiple does and the space is saturated. -/
theorem IsPolynomialSection.cancel_local_parameter_of_regular (h : a.IsSaturated) {c : K} {w} (hw : w ∈ regularTensorSubspace c ⊤)
    (h' : IsPolynomialSection a (localParameter c • w)) : IsPolynomialSection a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : generated_subspace_action M.W (homogeneousEvaluationMatrix (c, 1) e) y = 0 := by
    funext u
    exact ((he ▸ has_value_parameter_smul_zero hw).eq_of_same_limit_data (has_value_coeff_tensor c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (local_parameter_ne_zero c) ?_⟩
    simpa
  | succ e =>
    have hk : y ∈ (SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) (homogeneousEvaluationMatrix (c, 1) (e + 1)) ⊥).1 :=
      by simp_all
    rw [pullback_bot_homogeneous_evaluation (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by aesop
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      simp_all
    · refine smul_right_injective _ (local_parameter_ne_zero c) ?_
      dsimp only
      rw [he, ← hz, linear_mul_matrix_eq_polynomial_mul, coeff_tensor_mul_matrix (by simp_all), hl,
        poly_to_rat_X_sub_C]

/-- Over an algebraically closed field, regularity at every root allows cancellation of a nonzero polynomial multiplier. -/
theorem IsPolynomialSection.cancel_poly_of_regular_at_roots [IsAlgClosed K] (h : a.IsSaturated) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ regularTensorSubspace c ⊤) (h' : IsPolynomialSection a (polyToRatFunc q • w)) :
    IsPolynomialSection a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← smul_poly_to_rat, map_one, smul_assoc, one_smul, inv_smul_smul₀ (by simp_all)]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]
                                                    positivity)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' ↦ hw c' (by simp_all))
      (IsPolynomialSection.cancel_local_parameter_of_regular h (regular_smul_mem_regular_tensors (poly_mem_regular_at_coe c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← poly_to_rat_X_sub_C, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
      omega

def clear (h : a.IsLinearMulStable) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ IsPolynomialSection a (polyToRatFunc q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by norm_num⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.poly_smul_add_closed h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.poly_smul_add_closed h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denom_mul_eq_num_rat r]
    field_simp


/-- The submodule of ambient vectors corresponding to a subspace indexed by the singleton type. -/
def unitSubmodule (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ ↦ LinearMap.id)
theorem mem_unit_submodule_iff {A : M.Sub Unit} {x : M.W} : x ∈ unitSubmodule A ↔ (fun _ ↦ x) ∈ A.1 := Iff.rfl
theorem unit_submodule_mono {A B : M.Sub Unit} (h : A ≤ B) : unitSubmodule A ≤ unitSubmodule B := fun _ hx ↦ (h) hx
/-- Evaluating a regular element of the denominator-cleared section space gives an element of the corresponding fiber. -/
theorem value_mem_fiber_of_mem_clear [IsAlgClosed K] (𝔟 : SaturatedGradedFamily M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : HasRegularSpecialization s w x) :
    x ∈ unitSubmodule (𝔟.evaluationFiber (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs := fun h0 ↦ hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := IsPolynomialSection.cancel_poly_of_regular_at_roots 𝔟.sat (pow_ne_zero (q.rootMultiplicity s) (X_sub_C_ne_zero s)) (fun c hc ↦ by
    simp [sub_eq_zero] at hc
    exact hc.1 ▸ regular_smul_mem_regular_tensors (poly_mem_regular_at_coe s q₀) (mem_regular_of_has_value hx)) (by rwa [smul_smul, ← map_mul, ← hq₀])
  have statusFlagWeight := (he ▸ has_value_poly_smul q₀ hx).eq_of_same_limit_data (has_value_coeff_tensor s e y)
  refine unit_submodule_mono (le_iSup _ e)
    (mem_unit_submodule_iff.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  ext ⟨⟩
  rw [map_smul, Pi.smul_apply, ← statusFlagWeight, smul_smul, inv_mul_cancel₀ hs, one_smul]

end

section
open Matrix
open scoped NNReal
open PolynomialFiltrations MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {m : ℕ}

theorem stab_iff_unit_submodule_invariant {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ unitSubmodule T, f.1 x ∈ unitSubmodule T := by
  simp [Stab, SubspaceSystem.Sub.endomorphism_image_le_iff]
  exact ⟨fun h x hx ↦ h _ hx, fun h x hx ↦ h (x ()) hx⟩
theorem mem_unit_submodule_end_image_iff {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {T : M.Sub Unit} {y : M.W} :
    y ∈ unitSubmodule (T.endomorphismImage f) ↔ ∃ x ∈ unitSubmodule T, f.1 x = y := ⟨fun ⟨x, hx, e⟩ ↦ ⟨x (), mem_unit_submodule_iff.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ ↦ ⟨_, mem_unit_submodule_iff.1 hx, funext fun _ ↦ e⟩⟩


section Cells
variable {G : IntegerProjectionGrading M}
theorem proj_eq_zero_of_outside_bounds (hG : G.HasBoundedGradeSupport m) {i : ℤ} (hi : i ∉ Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by grind)
/-- A bounded grading expresses each diagonal operator as a finite weighted sum of grade projections. -/
theorem diagonal_eq_sum_of_bounded (hG : G.HasBoundedGradeSupport m) (f : ℤ → K) : G.gradeScalarEndomorphism f = ∑ i ∈ Ico (-(m : ℤ)) m, f i • G.π i :=
  G.endomorphism_ext_mul_grade_right fun j ↦ by
    simp only [IntegerProjectionGrading.grade_scalar_end_mul_projection, sum_mul, smul_mul_assoc, IntegerProjectionGrading.grade_projection_mul_eq_if, smul_ite, _root_.smul_zero,
      sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [proj_eq_zero_of_outside_bounds hG h, _root_.smul_zero]
/-- The projections in the bounded grading interval sum to the identity on ambient vectors. -/
theorem sum_proj_apply_of_bounded (hG : G.HasBoundedGradeSupport m) (x : M.W) : ∑ i ∈ Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f ↦ f.1 x) ((diagonal_eq_sum_of_bounded hG 1).symm.trans G.grade_scalar_endomorphism_one)
/-- The steps of a nonzero even multiple of the base filtration are explicit integer grading tails. -/
theorem even_smul_base_step {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.gradingFiltration).step a = G.upperGradeSubspace ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [ValuedFiltration.smul_filtration_step (by simp_all), IntegerProjectionGrading.grading_filtration_step]
  simp
private theorem zero_even_smul_base : (((2 * 0 : ℕ) : ℝ≥0) • G.gradingFiltration) = 0 := by simp
open IntegerProjectionGrading in
/-- A nonzero grade component of a vector in a scaled filtration step bounds the step index by its weight. -/
theorem step_le_weight_of_proj_ne_zero {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ unitSubmodule ((((2 * n : ℕ) : ℝ≥0) • G.gradingFiltration).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_even_smul_base, ValuedFiltration.zero_filtration_step] at hx
    split_ifs at hx with h
    · simp_all
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (mem_unit_submodule_iff.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [even_smul_base_step hn] at hx
    have hc := not_lt.1 fun h ↦ hi (by
      rw [upper_grade_subspace_eq_proj_image, mem_unit_submodule_iff] at hx
      obtain ⟨y, -, hy⟩ := hx
      have e : G.π i * G.uniformEventProb (Set.Ici ⌈a / (2 * n) - 1 / 2⌉) = 0 := by
        rw [uniformEventProb, grade_projection_mul_scalar_end, Set.indicator_of_notMem (fun h' ↦ absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
      rw [← congrFun hy ()]
      simpa using congrArg (fun z ↦ z.1 (y ())) e)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at hc
    linarith
theorem signed_root_eq_sum_r2 {ε : ℤ} {U : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra} {u : K → M.toSubspaceSystem.admissibleEndomorphismAlgebra}
    (h : HasSignedRootExpansion G ε U u) (hG : G.HasBoundedGradeSupport m) (α : K) : u α = ∑ l ∈ range (2 * m + 1), α ^ l • U l :=
  G.endomorphism_ext_grade_blocks fun i j ↦ by
    rw [mul_sum, sum_mul]
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · rw [h.off α i j hij]
      refine (sum_eq_zero fun l _ ↦ ?_).symm
      rw [mul_smul_comm, smul_mul_assoc, h.deg, mul_assoc, G.mul_eq_zero_of_ne _ _ (by rcases h.sign with rfl | rfl <;> omega), mul_zero, _root_.smul_zero]
    · rw [h.unitPaddedProduct, sum_eq_single l (fun l' _ hl ↦ by
          rw [mul_smul_comm, smul_mul_assoc, h.deg, mul_assoc, G.mul_eq_zero_of_ne _ _ (by rcases h.sign with rfl | rfl <;> omega), mul_zero, _root_.smul_zero])
        (fun hl ↦ ?_), mul_smul_comm, smul_mul_assoc, h.deg, mul_assoc, G.idem]
      rw [mem_range] at hl
      by_cases hi : i < -m ∨ m ≤ i
      · rw [hG i hi, zero_mul, zero_mul]
      · rw [hG (i + ε * l) (by rcases h.sign with rfl | rfl <;> omega), mul_zero]
end Cells


variable (S : SpecialLinearFiltrationAction M)
/-- The finite weight representation data extracted from a bounded special linear filtration action. -/
def boundedActionData (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m) : PolynomialSL2Representation K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toSubspaceSystem.admissibleEndomorphismAlgebra.val.toRingHom.toMonoidHom).comp S.ρ
  rep_lower_unipotent_eq α := (congrArg Subtype.val ((S.rep_lower_unipotent_eq α).trans (signed_root_eq_sum_r2 S.lower_root_has_signed_expansion hS α))).trans (by simp)
  rep_upper_unipotent_eq β := (congrArg Subtype.val ((S.rep_upper_unipotent_eq β).trans (signed_root_eq_sum_r2 S.upper_root_has_signed_expansion hS β))).trans (by simp)
  rep_diagonal_torus_eq t := (congrArg Subtype.val ((S.rep_diagonal_torus_eq t).trans (diagonal_eq_sum_of_bounded hS _))).trans (by simp)

theorem scalar_extension_comparison (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m) : ∃ R : IsDegreeRealization K M.W m, R.toPolynomialSL2Representation = boundedActionData S hS :=
  ⟨{ boundedActionData S hS with
    idem i := congrArg Subtype.val (S.idem i)
    mul_eq_zero_of_ne i j h := congrArg Subtype.val (S.mul_eq_zero_of_ne i j h)
    out i hi := congrArg Subtype.val (proj_eq_zero_of_outside_bounds hS hi)
    upper_coeff_shifts_projection i l := congrArg Subtype.val (S.upper_coeff_shifts_projection i l) }, rfl⟩

/-- The transformed grade component of a stable filtration step belongs to the corresponding step of the box sum. -/
theorem action_proj_mem_box_step (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.IsEndomorphismStable (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ unitSubmodule (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      unitSubmodule ((((2 * n : ℕ) : ℝ≥0) • unitFiltrationAction (S.ρ g) S.toIntegerProjectionGrading.gradingFiltration ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine unit_submodule_mono (ValuedFiltration.step_inf_le_box_step_add _ _ _ _) (mem_unit_submodule_iff.2 ⟨?_, stab_iff_unit_submodule_invariant.1 (S.stab_rho_of_stable hy g) _ (stab_iff_unit_submodule_invariant.1 (hy.1 i) x hx)⟩)
  rw [← unit_filtration_action_smul, unit_filtration_action_step]
  refine mem_unit_submodule_end_image_iff.2 ⟨_, ?_, rfl⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_even_smul_base, ValuedFiltration.zero_filtration_step]
    split_ifs with h
    · exact mem_unit_submodule_iff.2 Submodule.mem_top
    simp_all
  · have hn' : (n : ℝ) ≠ 0 := by simp_all
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by grind
    rw [even_smul_base_step hn, e, Int.ceil_intCast]
    exact unit_submodule_mono (S.projection_image_le_upper_grade le_rfl) (mem_unit_submodule_iff.2 ⟨fun _ ↦ x, Submodule.mem_top, rfl⟩)

theorem degree_unit_act (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) (x : M.F) : (unitFiltrationAction u x).slopeMoment = x.slopeMoment := by
  unfold unitFiltrationAction RankedSubspaceSystem.mapFiltration
  exact ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ x
theorem degree_section_eq_zero (s : OnePoint K) : (S.projectiveOrbitFiltration s).slopeMoment = 0 := by
  have h := S.toIntegerProjectionGrading.grading_filtrations_are_opposite.slopeMoment
  rw [← S.section_infty_eq_opposite, SpecialLinearFiltrationAction.projectiveOrbitFiltration, degree_unit_act] at h
  rw [SpecialLinearFiltrationAction.projectiveOrbitFiltration, degree_unit_act]
  linarith

end

section
open TensorProduct
open PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

def indexedStep (D : DivisorFiltrationData M k) (v : Fin k) (a : ℤ) : Submodule K M.W := unitSubmodule ((D.z v).step a)

private theorem node_matrix_coe (a : K) : projectiveChartMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : DivisorFiltrationData M k} {b : Fin k → K}

variable (hg : ∀ v, D.g v = projectiveChartMatrix (b v : OnePoint K))
include hg
theorem node_coords_injective : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, node_matrix_coe, h] using D.pairwise_distinct_directions hvw
theorem clearing_poly_eq_double_node_denom : D.divisorVanishingPolynomial = nodeDenominator b fun v ↦ 2 * D.R v := by
  refine prod_congr rfl fun v _ ↦ ?_
  simp [hg v, node_matrix_coe, rowLinearPolynomial, sub_eq_add_neg]
theorem mem_generated_space_iff {e : ℕ} {x : Fin e → M.W} : x ∈ (D.divisorConstrainedLevel e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ indexedStep D v (D.R v - (j : ℕ))) ∧ generated_subspace_action M.W (homogeneousSubstitutionMatrix (projectiveChartMatrix (b v : OnePoint K)) e) u = x := by
  rw [DivisorFiltrationData.divisorConstrainedLevel, ← inf_univ_eq_iInf, SubspaceSystem.Sub.coe_subspace_finset_inf, inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v ↦ ?_
  rw [← hg v, SubspaceSystem.Sub.mem_subspace_map]
  simp [mem_coordinate_product_iff, indexedStep, mem_unit_submodule_iff]

open Submodule in
/-- Coefficient tensors of generated sections lie in the rational section span under the degree bound. -/
theorem coeff_tensor_mem_gen_of_span {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.monomialGeneratedLevel e e').1) {c : ℤ}
    (hc : c + e ≤ D.totalWindowRadius + 1) : pairCopyEmbed K e' x ∈ gen b (indexedStep D) c := by
  rw [DivisorFiltrationData.monomialGeneratedLevel, RankedSubspaceSystem.coe_subspace_iSup_of_finite] at hx
  refine iSup_induction _ (motive := fun x ↦ pairCopyEmbed K e' x ∈ gen b (indexedStep D) c) hx (fun i y hy ↦ ?_)
    (by simp) (fun _ _ hy hy' ↦ by aesop)
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [coeff_tensor_mul_matrix (by rw [natDegree_X_pow]
                                  omega)]
  refine smul_mem _ _ ((smul_mem_iff _ (inv_ne_zero (RatFunc.algebraMap_ne_zero (node_denominator_ne_zero _ _)))).1 (subset_span (s := {w | SectionConstraints b (indexedStep D) c w}) ⟨fun v ↦ ?_, fun s hs ↦ regular_smul_mem_regular_tensors (inv_poly_mem_regular_of_eval_ne (node_denominator_eval_ne_of_off D.R hs))
    (by rw [coeff_tensor_apply]
        exact sum_mem fun i _ ↦ tmul_mem_regular_tensor_subspace (poly_mem_regular_at_coe s _) trivial), ?_⟩))
  · obtain ⟨u, hu, rfl⟩ := (mem_generated_space_iff hg).1 hx v
    obtain ⟨q, hScalarSignOrAnnihilation, hDenomFactorization⟩ := exists_node_denominator_cofactor D.R (node_coords_injective hg) v
    rw [coeff_tensor_change_origin, smul_sum]
    refine sum_mem fun j _ ↦ ?_
    have e1 : (polyToRatFunc (nodeDenominator b D.R))⁻¹ * polyToRatFunc ((X - C (b v)) ^ (j : ℕ)) =
        localParameter (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (polyToRatFunc q)⁻¹ := by
      rw [hDenomFactorization, map_mul, map_pow, map_pow, poly_to_rat_X_sub_C, neg_sub, zpow_sub₀ (local_parameter_ne_zero _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact weighted_tmul_mem_lattice _ (inv_poly_mem_regular_of_eval_ne hScalarSignOrAnnihilation) (hu j)
  · rw [smul_smul, coeff_tensor_apply, smul_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine tmul_mem_regular_tensor_subspace ((zpow_mul_div_mem_infty_iff c (node_denominator_ne_zero b D.R)).2 (Or.inr ?_)) trivial
    rw [natDegree_X_pow, natDegree_node_denominator]
    simp only [DivisorFiltrationData.totalWindowRadius] at hc
    omega

/-- The local coefficients of a denominator-cleared lattice element lie in the prescribed filtration steps. -/
theorem local_coeff_mem_node_step {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ filteredLattice (b v) (indexedStep D v))
    (h : ∑ j : Fin e, polyToRatFunc ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = polyToRatFunc (nodeDenominator b D.R) • w) (j : Fin e) :
    u j ∈ indexedStep D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, hDualSeparatesCoeff, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have hFunctionalOnStep : ∀ y ∈ indexedStep D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy ↦ by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := param_zpow_mul_coord_mem_regular (fun _ _ h ↦ unit_submodule_mono ((D.z v).anti (Int.cast_le.2 h))) hFunctionalOnStep hw
  obtain ⟨q, -, hDenomFactorization⟩ := exists_node_denominator_cofactor D.R (node_coords_injective hg) v
  have hCoordIdentity := congrArg (LocalBaseChange.contractTensorWithCovector (RatFunc K) φ) h
  rw [coord_sum_poly_tmul, LinearMap.map_smul, hDenomFactorization, map_mul, map_pow, poly_to_rat_X_sub_C, smul_eq_mul] at hCoordIdentity
  have hR : localParameter (b v) ^ D.R v = localParameter (b v) ^ ((j : ℕ) + 1) * localParameter (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (local_parameter_ne_zero _)]
    simp
  refine hDualSeparatesCoeff (coeff_eq_zero_of_local_pow_dvd (fun i ↦ φ (u i)) j (pow_dvd_of_local_parameter_factor (mul_mem (poly_mem_regular_at_coe _ q) hO) ?_))
  grind

variable [IsAlgClosed K]
open SaturatedGradedFamily in
/-- Values of regular elements in the generated rational section space lie in the corresponding divisor fiber step. -/
theorem value_mem_divisor_fiber_step {c : ℤ} {w} (hw : w ∈ gen b (indexedStep D) c) {s : K} {x : M.W} (hx : HasRegularSpecialization s w x) :
    x ∈ unitSubmodule ((D.divisorFiltration.evaluationFiber (s, 1)).step c) := by
  refine value_mem_fiber_of_mem_clear (D.saturatedDivisorFamily (D.signedRelRank c)) (Submodule.span_le.2 (fun w (hw : SectionConstraints b (indexedStep D) c w) ↦ ?_) hw) hx
  have he : (D.totalWindowRadius : ℤ) < c + D.signedRelRank c := by simp [DivisorFiltrationData.signedRelRank]
                                                                    omega
  refine ⟨nodeDenominator b D.R, node_denominator_ne_zero _ _, D.signedRelRank c, ?_⟩
  generalize D.signedRelRank c = e at he ⊢
  have hc : ∀ u, u ∈ clear (const (⊤ : M.Sub Unit)).sat.mul := fun u ↦ by
    induction u with
    | tmul r x =>
      rw [← mul_one r, ← smul_eq_mul, ← smul_tmul']
      exact Submodule.smul_mem _ r ⟨1, one_ne_zero, 1, fun _ ↦ x, by rw [const_top_family_apply]
                                                                     simp, by simp [coeff_tensor_apply]⟩
    | add u v hu h' => aesop
  obtain ⟨q, hq, hI⟩ := hc (polyToRatFunc (nodeDenominator b D.R) • w)
  obtain ⟨e0, y, -, hy⟩ := IsPolynomialSection.cancel_poly_of_regular_at_roots (const (⊤ : M.Sub Unit)).sat hq (fun s _ ↦ by
    rcases em (∃ v, s = b v) with ⟨v, rfl⟩ | hs
    · obtain ⟨q, -, hDenomFactorization⟩ := exists_node_denominator_cofactor D.R (node_coords_injective hg) v
      rw [hDenomFactorization, map_mul, map_pow, poly_to_rat_X_sub_C, mul_comm, mul_smul]
      exact regular_smul_mem_regular_tensors (poly_mem_regular_at_coe _ _) (param_pow_smul_mem_regular (fun a ha ↦ by
        have hle := SubspaceSystem.Sub.subspace_le_iff_coe_le.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
        rw [(D.int v).2.2] at hle
        refine eq_bot_iff.2 fun x hx ↦ ?_
        simpa [funext_iff] using hle (mem_unit_submodule_iff.1 hx)) (hw.node v))
    · exact regular_smul_mem_regular_tensors (poly_mem_regular_at_coe _ _) (hw.off s (not_exists.1 hs))) hI
  have hinf := hw.infty
  rw [← inv_smul_smul₀ (RatFunc.algebraMap_ne_zero (node_denominator_ne_zero b D.R)) w, hy, ← mul_smul] at hinf
  have he' : ((nodeDenominator b D.R).natDegree : ℤ) < c + e := by rw [natDegree_node_denominator]
                                                                   bound
  have hy0 : ∀ i : Fin e0, e ≤ (i : ℕ) → y i = 0 := fun i hi ↦ by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ ↦ ?_
    have hc : (∑ j : Fin e0, φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [Fin.val_inj]
    have hm := LocalBaseChange.mem_projective_valuation_ring_iff.1 (contract_regular_tensor_mem_valuation φ hinf)
    change _ ∈ shiftedReference OnePoint.infty at hm
    rw [LinearMap.map_smul, coeff_tensor_apply, coord_sum_poly_tmul, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      zpow_mul_div_mem_infty_iff c (node_denominator_ne_zero b D.R)] at hm
    rcases hm with h0 | hdeg
    · simpa [h0] using hc.symm
    · exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨x, hx⟩ : ∃ x, pairCopyEmbed K e x = pairCopyEmbed K e0 y := ⟨_, by
    rw [coeff_tensor_matrix_eq_sum (fun j : Fin e0 ↦ X ^ (j : ℕ)) (trunc K e e0) (fun r j ↦ (coeff_X_pow _ _).symm) y
      fun j ↦ (lt_or_ge (j : ℕ) e).imp HasMatrixSplitGain.polynomial_X_pow_degree_lt (hy0 j), coeff_tensor_apply]⟩
  refine ⟨x, SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (D.divisor_level_le_generated_of_le le_rfl) ((mem_generated_space_iff hg).2 fun v ↦ ?_), hy.trans hx.symm⟩
  let A := projectiveChartMatrix (b v : OnePoint K)
  let B := projectiveChartMatrix ((-b v : K) : OnePoint K)
  have hBA : B * A = 1 := by simp [A, B, node_matrix_coe, Matrix.one_fin_two]
  have hAB := (generated_action_apply_apply_eq_mul (homogeneousSubstitutionMatrix A e)
    (homogeneousSubstitutionMatrix B e) x).trans (by
    rw [← homogeneous_substitution_matrix_mul, hBA, homogeneous_substitution_matrix_one, generated_subspace_action_one_apply])
  refine ⟨_, fun j ↦ local_coeff_mem_node_step hg v (hw.node v) ?_ j, hAB⟩
  rw [← coeff_tensor_change_origin, hAB, hx, hy]


open DivisorFiltrationData in
theorem action_commutes_with_map {c : ℤ} {s : K} {x : M.W} (hx : x ∈ unitSubmodule ((D.divisorFiltration.evaluationFiber (s, 1)).step c)) :
    ∃ w ∈ gen b (indexedStep D) c, HasRegularSpecialization s w x := by
  change x ∈ unitSubmodule ((D.saturatedDivisorFamily (D.signedRelRank c)).evaluationFiber (s, 1)) at hx
  rw [divisor_generated_eval_eq_diagonal _ _ (by simp : ((s, 1) : K × K) ≠ 0), mem_unit_submodule_iff, SubspaceSystem.Sub.mem_subspace_map] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨pairCopyEmbed K (D.signedRelRank c) y, ?_, ?_⟩
  · by_cases h : c + (D.signedRelRank c : ℤ) ≤ D.totalWindowRadius + 1
    · have h' := coeff_tensor_mem_gen_of_span hg ((min_le_left _ _).trans (Nat.le_add_right _ (2 * D.totalWindowRadius))) hy (c := c) (by omega)
      rw [coeff_tensor_mul_matrix (le_of_eq (by rw [clearing_poly_eq_double_node_denom hg, natDegree_node_denominator, totalWindowRadius, mul_sum]))] at h'
      exact (Submodule.smul_mem_iff _ (RatFunc.algebraMap_ne_zero (clearing_poly_eq_double_node_denom hg ▸ node_denominator_ne_zero _ _))).1 h'
    · have h0 : D.signedRelRank c = 0 := by simp [signedRelRank] at h ⊢
                                            omega
      rw [coeff_tensor_apply, sum_eq_zero  fun i _ ↦ absurd i.isLt (by omega)]
      simp
  · simpa only [hxy] using has_value_coeff_tensor s (D.signedRelRank c) y

end

section
open Matrix
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem sl2_mul_entry (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [mul_apply]
theorem sl2_inv_entries : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem diag_inv_mul_entries (j : Fin 2) :
    (((sl2DiagonalTorus t)⁻¹ * g) 0 j = t * g 0 j ∧ ((sl2DiagonalTorus t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j) ∧
    ((g * (sl2DiagonalTorus t)⁻¹) j 0 = t * g j 0 ∧ (g * (sl2DiagonalTorus t)⁻¹) j 1 = (t⁻¹ : Aˣ) * g j 1) := by
  obtain ⟨a, b, c, d⟩ := sl2_inv_entries (sl2DiagonalTorus t)
  simp only [sl2_mul_entry, a, b, c, d]
  simp [sl2DiagonalTorus, mul_comm]
end Entries

private theorem mem_regular_of_mul_poly_eq {c : K} {r : RatFunc K} p {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * polyToRatFunc q = polyToRatFunc p) : r ∈ shiftedReference (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (RatFunc.algebraMap_ne_zero fun e ↦ hq (by simp_all)) h]
  exact LocalBaseChange.denom_div_eval_ne_zero p hq

end

section
open Matrix
open scoped NNReal
open PolynomialFiltrations MetricCone
variable {K : Type} [Field K] [IsAlgClosed K] {M : RankedSubspaceSystem.{0} K} {m k : ℕ} {S : SpecialLinearFiltrationAction M} (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m)
  {D D' : DivisorFiltrationData M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = projectiveChartMatrix (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.IsEndomorphismStable ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.projectiveOrbitFiltration (l v) ⊞₂ D.z v)
  {G : ℕ}
include hS hg hg' hy hz

/-- A polynomial section splitting identifies the target fiber with the original fiber plus the weighted projective section. -/
theorem fiber_eq_box_of_section_split {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : SatisfiesNodeMultiplicityBounds n univ (fun v ↦ (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : SatisfiesNodeMultiplicityBounds n univ (fun v ↦ (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = finiteNodeMultiplicityProduct n univ fun v ↦ (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (embedTransportSlot : f * y = f' * x) (s : K) :
    D'.divisorFiltration.evaluationFiber (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.projectiveOrbitFiltration (evalProjectivePolynomialPair f f' s) ⊞₂ D.divisorFiltration.evaluationFiber (s, 1) := by
  simp only [finiteNodeMultiplicityProduct, OnePoint.elim_some, pow_mul', prod_pow] at hd
  let d := polyToRatFunc (nodeDenominator b n)
  have hP : d ≠ 0 := RatFunc.algebraMap_ne_zero (node_denominator_ne_zero b n)
  let P := ![x, x']
  let Q := ![y, y']
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨Matrix.of fun i j ↦ polyToRatFunc (![P, Q] i j) / d, by
      rw [det_fin_two]
      change polyToRatFunc x / d * (polyToRatFunc y' / d) - polyToRatFunc x' / d * (polyToRatFunc y / d) = 1
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_one_iff_eq (mul_ne_zero hP hP),
        show d * d = polyToRatFunc (nodeDenominator b n ^ 2) by simp [d, pow_two]]
      change x * y' - y * x' = nodeDenominator b n ^ 2 at hd
      rw [← hd]
      grind⟩
  have h₀ (j : Fin 2) : g 0 j = polyToRatFunc (P j) / d := rfl
  have h₁ (j : Fin 2) : g 1 j = polyToRatFunc (Q j) / d := rfl
  have hN := natDegree_node_denominator b n
  have hc : RelatesRealizations b (fun v ↦ sl2ProjectiveSection (l v)) n G g := by
    refine ⟨fun v ↦ ⟨_, ?_, (mul_inv_cancel_left _ _).symm⟩,
      fun s hs i j ↦ ?_, ⟨g * (sl2DiagonalTorus (ratXPowUnit K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩
    · have hj (j : Fin 2) : SatisfiesNodeMultiplicityBounds n univ (fun v ↦ (b v : OnePoint K)) l (![∑ v, n v - G, ∑ v, n v + G] j) (P j) (Q j) := by
        fin_cases j <;> assumption
      obtain ⟨q, hq, hP⟩ := exists_node_denominator_cofactor n (node_coords_injective hg) v
      have : polyToRatFunc q ≠ 0 := RatFunc.algebraMap_ne_zero fun e ↦ hq (by simp [e])
      have hP' : d = localParameter (b v) ^ n v * polyToRatFunc q := by
        simp [d, hP, poly_to_rat_X_sub_C]
      let L := (sl2ProjectiveSection (l v))⁻¹
      let A i j := C (L i 0) * P j + C (L i 1) * Q j
      have row i j : ((constantLift (sl2ProjectiveSection (l v)))⁻¹ * g) i j = polyToRatFunc (A i j) / d := by
        rw [sl2_mul_entry, h₀, h₁, ← map_inv]
        change algebraMap K _ (L i 0) * _ + algebraMap K _ (L i 1) * _ = _
        simp [A, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, mul_div_assoc', add_div]
      rw [IsRegularSL2At, _root_.mul_inv_rev, Fin.forall_fin_two]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · refine mem_regular_of_mul_poly_eq (A 0 j) hq ?_
        rw [mul_assoc, (diag_inv_mul_entries _ _ j).1.1, row, hP']
        simp [localParamPowUnit]
        field_simp [local_parameter_ne_zero]
      · obtain ⟨r, hr⟩ : (X - C (b v)) ^ (2 * n v) ∣ A 1 j := by
          have key : (X - C (b v)) ^ (2 * n v) ∣ fiberEquationPolynomial (l v) (P j) (Q j) := by
            rcases (hj j).2.2 v (mem_univ v) with h | h
            · simp [h]
            · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
          dsimp only [A, L]
          rw [(sl2_inv_entries _).2.2.1, (sl2_inv_entries _).2.2.2]
          generalize l v = s at key ⊢
          cases s with
          | infty => simpa [point_rep_infty_val, fiberEquationPolynomial] using key.neg_right
          | coe w => simpa [point_rep_coe_val, fiberEquationPolynomial, sub_eq_add_neg, add_comm] using key
        refine mem_regular_of_mul_poly_eq r hq ?_
        rw [mul_assoc, (diag_inv_mul_entries _ _ j).1.2, row, hP', hr, map_mul, map_pow, poly_to_rat_X_sub_C]
        simp [localParamPowUnit, Units.val_mk0]
        field_simp [local_parameter_ne_zero]
        ring
    · fin_cases i <;> fin_cases j <;> exact LocalBaseChange.denom_div_eval_ne_zero _ (node_denominator_eval_ne_of_off n hs)
    obtain ⟨hx, hy, -⟩ := h
    obtain ⟨hx', hy', -⟩ := h'
    simp only [IsRegularSL2At, Fin.forall_fin_two, diag_inv_mul_entries, h₀, h₁, ratXPowUnit, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact (zpow_mul_div_mem_infty_iff _ (node_denominator_ne_zero b n)).2 (.inr (by simp [P, Q]; omega))
  have hcol : polyToRatFunc f * g 1 0 = polyToRatFunc f' * g 0 0 := by
    simp only [h₀, h₁, P, Q, cons_val_zero, mul_div_assoc', ← map_mul, embedTransportSlot]
  obtain ⟨a, c, hac⟩ := hf
  have hRatBezout : polyToRatFunc a * polyToRatFunc f + polyToRatFunc c * polyToRatFunc f' = 1 := by simpa using congrArg polyToRatFunc hac
  have hdet := g.2
  rw [det_fin_two] at hdet
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = polyToRatFunc a * g 0 0 + polyToRatFunc c * g 1 0 := by simp
  have e₀ : g 0 0 = polyToRatFunc f * ℓ := by grind
  have e₁ : g 1 0 = polyToRatFunc f' * ℓ := by grind
  have hBasePos : ℓ ≠ 0 := by grind
  have hinv := inv_mul_cancel₀ hBasePos
  let β := -ℓ * (polyToRatFunc a * g 0 1 + polyToRatFunc c * g 1 1)
  have hM : ∀ i j, (g * (sl2DiagonalTorus (Units.mk0 ℓ hBasePos) * sl2UpperUnipotent β)) i j = polyToRatFunc (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, sl2_mul_entry]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [β, sl2DiagonalTorus, sl2UpperUnipotent] <;> grind
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  let g₀ : SpecialLinearGroup (Fin 2) K := ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by rw [det_fin_two_of]
                                                                                             linear_combination hs⟩
  have key : ∀ a a' : ℝ, (((2 * G : ℕ) : ℝ≥0) • unitFiltrationAction (S.ρ g₀) S.toIntegerProjectionGrading.gradingFiltration).step a ⊓ (D.divisorFiltration.evaluationFiber (s, 1)).step a' ≤
      (D'.divisorFiltration.evaluationFiber (s, 1)).step (a + a') := fun a a' ↦ by
    have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u ↦ by
      rw [map_inv]
      exact congrArg (fun f ↦ f.1 u) (Units.inv_mul (S.ρ g₀))
    refine SubspaceSystem.Sub.le_of_unit_submodule_le fun y hy' ↦ ?_
    have h₁ := unit_submodule_mono inf_le_left hy'
    rw [← unit_filtration_action_smul, unit_filtration_action_step] at h₁
    obtain ⟨u, hu, rfl⟩ := mem_unit_submodule_end_image_iff.1 h₁
    rw [← sum_proj_apply_of_bounded hS u, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases h0 : (S.π i).1 u = 0
    · simp [h0]
    obtain ⟨R, hR⟩ := scalar_extension_comparison S hS
    have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x ↦ hR ▸ rfl
    have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x ↦ hR ▸ rfl
    obtain ⟨w, hw, hwx⟩ := action_commutes_with_map hg (by
      have := unit_submodule_mono ((stabilizes_generated_spaces_and_fibers D (S.ρ g₀⁻¹).1 fun v a ↦ S.stab_rho_of_stable (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
        (mem_unit_submodule_end_image_iff.2 ⟨_, unit_submodule_mono inf_le_right hy', rfl⟩)
      rw [inv] at this
      simpa only [D.generated_fiber_step_eq, DivisorFiltrationData.signedRelRank, Int.ceil_intCast] using this)
    have statusFlagWeight := R.exists_sl2_rep_base_change.choose_spec.2.2.2.2 s _ g₀ (fun i j ↦ by
      rw [hM]
      refine ⟨poly_mem_regular_at_coe s _, ?_⟩
      rw [RatFunc.eval_algebraMap]
      fin_cases i <;> fin_cases j <;> simp [g₀]) _ _ (has_value_base_change (R.π i) hwx)
    rw [hρ, hπ] at statusFlagWeight
    refine unit_submodule_mono ((D'.divisorFiltration.evaluationFiber (s, 1)).anti ?_) (value_mem_divisor_fiber_step (hg' ▸ hg) (R.action_proj_mem_shifted_gen hc (fun v a ↦ ?_)
      (fun v a i x hx ↦ ?_) (fun v a i x hx ↦ ?_) (Units.mk0 ℓ hBasePos) β i hw) statusFlagWeight)
    · push_cast
      linarith [step_le_weight_of_proj_ne_zero hu h0, Int.le_ceil a']
    · rw [hR]
      exact fun l ↦ ⟨stab_iff_unit_submodule_invariant.1 ((hy v a).2 l).1, stab_iff_unit_submodule_invariant.1 ((hy v a).2 l).2⟩
    · exact (hπ i x).symm ▸ unit_submodule_mono ((hy v a).1 i) (mem_unit_submodule_end_image_iff.2 ⟨x, hx, rfl⟩)
    · rw [hρ, hπ, indexedStep, hz, SpecialLinearFiltrationAction.projectiveOrbitFiltration]
      convert action_proj_mem_box_step S (sl2ProjectiveSection (l v)) (n v) (hy v a) i hx using 3
      push_cast
      ring
  rw [← ValuedFiltration.box_eq_of_step_inf_le_of_moment_le key ?_, S.unit_act_base_eq_column_section]
  · rfl
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, degree_unit_act, ← S.section_zero_eq_base, D.generated_fiber_mean_eq_sum hp, D'.generated_fiber_mean_eq_sum hp, hz, degree_section_eq_zero]

end

end Shukta.DigitFiltrations.RationalSectionTransfer
namespace Shukta.DigitFiltrations
section
open scoped NNReal
open MetricCone CompleteCAT0Space PolynomialFiltrations Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : RankedSubspaceSystem.{0} K}

/-- A maximizing coprime polynomial pair determines the projective section and weight added to the divisor fiber. -/
theorem SpecialLinearFiltrationAction.fiber_eq_box_of_maximizer (S : SpecialLinearFiltrationAction M) {m : ℕ} (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m) {k : ℕ} (D D' : DivisorFiltrationData M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = projectiveChartMatrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.IsEndomorphismStable ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.projectiveOrbitFiltration (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (hScoreMaximal : ∀ f' g', IsCoprime f' g' →
      nodePairingScore (fun v ↦ 2 * n v) univ (fun v ↦ (b v : OnePoint K)) l f' g' ≤
      nodePairingScore (fun v ↦ 2 * n v) univ (fun v ↦ (b v : OnePoint K)) l f g) (s : K) :
    D'.divisorFiltration.evaluationFiber (s, 1) =
      ((nodePairingScore (fun v ↦ 2 * n v) univ (fun v ↦ (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.projectiveOrbitFiltration (evalProjectivePolynomialPair f g s) ⊞₂ D.divisorFiltration.evaluationFiber (s, 1) := by
  classical
  have hb : Set.InjOn (fun v ↦ (b v : OnePoint K)) (univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (RationalSectionTransfer.node_coords_injective hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_even_section_splitting n univ _ l hb
  have key {f g} := score_dichotomy_of_split (f := f) (g := g) hb hG h h' hd
  have fib {f g} := RationalSectionTransfer.fiber_eq_box_of_section_split (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases H : f * y = g * x
  · rw [(key hfg).1 H, fib hfg H s]
    norm_cast
  obtain ⟨f₀, g₀, hx, hy, hu⟩ := extract_gcd x y
  have h₀ := (gcd_isUnit_iff f₀ g₀).1 hu
  have e₀ : f₀ * y = g₀ * x := by linear_combination f₀ * hy - g₀ * hx
  have := (key h₀).1 e₀
  have := hScoreMaximal f₀ g₀ h₀
  have := (key hfg).2 H
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (by omega)]
  simp

end

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ScoreAsymptotics
section

section scoreMaxima
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem maximizer_of_nonneg_r3 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 ≤ projectiveDiagonalNodeScore a N f g) : IsOptimalProjectivePolynomialPair a N f g := by
  obtain ⟨G, x, y, -, H⟩ := exists_dominant_pair_even_weights ha N
  refine ⟨h, fun f' g' h' ↦ ?_⟩
  have := H f g h
  have := H f' g' h'
  by_cases f * y = g * x <;> by_cases f' * y = g' * x <;> grind


/-- A positive-score coprime pair induces the same projective map as every maximizing pair for even weights. -/
theorem maximizer_map_eq_of_positive (ha : ∀ v, Even (a v)) (h : IsOptimalProjectivePolynomialPair a N f g) (h' : IsCoprime f' g')
    (hp : 0 < projectiveDiagonalNodeScore a N f' g') : evalProjectivePolynomialPair f g = evalProjectivePolynomialPair f' g' :=
  pair_map_eq_of_cross_mul_eq h.1 h' (cross_mul_eq_of_positive_scores ha h.1 h' (hp.trans_le (h.2 f' g' h')) hp)

/-- For even weights, every coprime pair inducing a different map has score at most the negative maximum. -/
theorem map_eq_or_score_le_neg_max (ha : ∀ v, Even (a v)) (h : IsOptimalProjectivePolynomialPair a N f g) (h' : IsCoprime f' g')
    (hm : evalProjectivePolynomialPair f g ≠ evalProjectivePolynomialPair f' g') : projectiveDiagonalNodeScore a N f' g' ≤ -projectiveDiagonalNodeScore a N f g := by
  obtain ⟨G, x, y, -, H⟩ := exists_dominant_pair_even_weights ha N
  have := H f g h.1
  have := H f' g' h'
  have := mt (maximizer_map_eq_of_positive ha h h') hm
  by_cases f * y = g * x <;> by_cases f' * y = g' * x <;> grind

/-- The supremum of the integer scores of coprime polynomial pairs for the prescribed node weights. -/
def maxScore (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ projectiveDiagonalNodeScore a N f g = x}

theorem max_score_eq_of_maximizer (h : IsOptimalProjectivePolynomialPair a N f g) : maxScore a N = projectiveDiagonalNodeScore a N f g :=
  IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, by rintro _ ⟨f', g', h', rfl⟩
                                            exact h.2 f' g' h'⟩

end scoreMaxima

section Expand
variable {k : Type} [Field k]

theorem pair_degree_expand (q : ℕ) (f g : k[X]) : polynomialPairNatDegree (expand k q f) (expand k q g) = q * polynomialPairNatDegree f g := by
  simp [polynomialPairNatDegree, natDegree_expand, mul_comm _ q]

theorem line_form_expand {F : Type*} [FunLike F k[X] k[X]] [LinearMapClass F k k[X] k[X]]
    (T : F) (l : OnePoint k) (f g : k[X]) : fiberEquationPolynomial l (T f) (T g) = T (fiberEquationPolynomial l f g) := by
  cases l <;> simp [fiberEquationPolynomial, C_mul']

variable {p : ℕ} [Fact p.Prime]

private theorem expand_prime_pow (q : (ZMod p)[X]) (j : ℕ) : expand _ (p ^ j) q = q ^ p ^ j := by
  have h : iterateFrobenius (ZMod p) p j = RingHom.id _ := by
    ext x
    simp [iterateFrobenius_eq_pow]
  simpa [h] using map_iterateFrobenius_expand p q j

/-- Prime power expansion multiplies the projective vanishing order by the characteristic. -/
theorem projective_order_expand_prime (j : ℕ) (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    projectiveVanishingOrder b (p ^ j * D) (expand _ (p ^ j) q) = p ^ j * projectiveVanishingOrder b D q := by
  cases b <;> simp [projectiveVanishingOrder, expand_prime_pow, mul_tsub, ← count_roots]

end Expand

open Filter Topology
open scoped NNReal

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section iteratedExpansion
/-- Iterated prime expansion scales the score by the corresponding prime power. -/
theorem score_expand_prime_pow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : projectiveDiagonalNodeScore (fun v ↦ p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * projectiveDiagonalNodeScore a N f g := by
  simp only [projectiveDiagonalNodeScore, nodePairingScore, pair_degree_expand]
  rw [mul_sub, mul_sum]
  congr 1
  · refine sum_congr rfl fun v _ ↦ ?_
    unfold valuation_node_pairing_bound
    rw [line_form_expand (expand _ _), pair_degree_expand, projective_order_expand_prime]
    simp [expand_eq_zero (pow_pos (Fact.out : p.Prime).pos j)]
    rw [mul_min_of_nonneg _ _ (by positivity)]
    ring
  · push_cast; ring

theorem pair_map_expand_prime_pow (f g : (ZMod p)[X]) (j : ℕ) :
    evalProjectivePolynomialPair (expand _ (p ^ j) f) (expand _ (p ^ j) g) = evalProjectivePolynomialPair f g := by
  funext s
  simp [evalProjectivePolynomialPair, pair_degree_expand, coeff_expand_mul' (pow_pos (Fact.out : p.Prime).pos j), expand_eval]

end iteratedExpansion

section normalizedError
theorem prime_pow_real_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

/-- An integer error bound between two prime power levels induces the corresponding normalized real inequality. -/
theorem normalize_abs_sub_le_sum {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := prime_pow_real_pos (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := by grind
  simp_rw [key, abs_div, abs_of_pos hP, ← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

/-- The difference of normalized maximum scores is bounded by the total difference of normalized even weights. -/
theorem normalized_max_score_sub_le (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(maxScore a' N : ℝ) / p ^ (e + j) - maxScore a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  obtain ⟨f, g, h, hp⟩ := exists_maximizer_nonneg_of_even a ha N
  obtain ⟨f', g', h', -⟩ := exists_maximizer_nonneg_of_even a' ha' N
  let q := p ^ j
  have h₁ : IsOptimalProjectivePolynomialPair (q * a ·) N (expand _ q f) (expand _ q g) :=
    maximizer_of_nonneg_r3 (fun v ↦ (ha v).mul_left _) (h.1.map (expand _ _).toRingHom)
      (by dsimp only [q]; rw [score_expand_prime_pow]; positivity)
  apply normalize_abs_sub_le_sum
  rw [max_score_eq_of_maximizer h, max_score_eq_of_maximizer h', ← score_expand_prime_pow, abs_le]
  have := h'.2 _ _ h₁.1
  have := h₁.2 _ _ h'.1
  have H u v := abs_le.1 (abs_score_sub_le_sum a' (q * a ·) N u v)
  have := H (expand _ q f) (expand _ q g)
  have := H f' g'
  dsimp only [q] at *
  omega

end normalizedError

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem wt_even (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem wt_le_and_lt_add_two (e : ℕ) v :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt
  grind

theorem normalized_weight_le (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (prime_pow_real_pos e)]
  linarith [(wt_le_and_lt_add_two ω e v).1]

theorem weight_sub_error_le_normalized_wt (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (prime_pow_real_pos e), sub_mul, div_mul_cancel₀ _ (prime_pow_real_pos e).ne']
  linarith [(wt_le_and_lt_add_two ω e v).2]

theorem tendsto_const_div_prime_pow (c : ℝ) : Tendsto (fun e : ℕ ↦ c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- Dividing the even rounded weight by the corresponding prime power recovers the original weight in the limit. -/
theorem tendsto_normalized_wt (v : OnePoint (ZMod p)) : Tendsto (fun e ↦ (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (tendsto_const_div_prime_pow (p := p) 2))
    tendsto_const_nhds (weight_sub_error_le_normalized_wt ω · v) (normalized_weight_le ω · v)

omit [Fact p.Prime] in
theorem wt_prime_mul_eq_succ (e : ℕ) : wt p (fun v ↦ p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp [wt, pow_succ, mul_assoc]

end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

/-- The distance between normalized maxima at two levels is bounded by twice the node count divided by the smaller prime power. -/
private theorem dist_normalized_max_scores_le (e j : ℕ) :
    ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
  refine (sum_le_card_nsmul _ _ _ fun v _ ↦ abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [prime_pow_real_pos e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le, by omega]
  constructor <;> linarith [normalized_weight_le ω (e + j) v, weight_sub_error_le_normalized_wt ω (e + j) v, normalized_weight_le ω e v, weight_sub_error_le_normalized_wt ω e v]

/-- There is a sequence of coprime maximizing polynomial pairs for every level of the rounded weights. -/
theorem exists_maximizer_sequence (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsOptimalProjectivePolynomialPair (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m ↦ exists_maximizer_nonneg_of_even _ (wt_even ω m) N
  aesop
end Limit

end

end Shukta.DigitFiltrations.ScoreAsymptotics
namespace Shukta.DigitFiltrations
section
open Filter Topology
open scoped NNReal
section Real
open ScoreAsymptotics
variable {p : ℕ} [Fact p.Prime]
/-- A common nonnegative score limit exists for all maximizing sequences, with a common eventual projective map when the limit is positive. -/
theorem exists_score_limit_and_stable_map (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : _), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsOptimalProjectivePolynomialPair (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e ↦ (projectiveDiagonalNodeScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, evalProjectivePolynomialPair (f e) (g e) = φ) := by
  choose F G hb hnonneg using fun e ↦ exists_maximizer_nonneg_of_even _ (wt_even ω e) N
  have hc : CauchySeq fun e ↦ (maxScore (wt p ω e) N : ℝ) / p ^ e :=
    cauchySeq_of_le_tendsto_0' _ (fun e m hm ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [dist_comm, Real.dist_eq]
      exact (normalized_max_score_sub_le (wt_even ω e) (wt_even ω _) e j).trans (dist_normalized_max_scores_le ω e j))
      (by simpa using (tendsto_const_div_prime_pow (p := p) 2).const_mul (N.card : ℝ))
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  lift δ to ℝ≥0 using ge_of_tendsto' hδ fun e ↦ div_nonneg
    (by exact_mod_cast max_score_eq_of_maximizer (hb e) ▸ hnonneg e) (prime_pow_real_pos e).le
  have hlim (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsOptimalProjectivePolynomialPair (wt p ω e) N (f e) (g e)) :=
    hδ.congr fun e ↦ by rw [max_score_eq_of_maximizer (h e)]
  by_cases h0 : 0 < δ
  swap
  · exact ⟨δ, id, fun f g h ↦ ⟨hlim f g h, fun h' ↦ (h0 h').elim⟩⟩
  have hd := NNReal.coe_pos.2 h0
  obtain ⟨e, he1, he2⟩ := (((hlim F G hb).eventually (lt_mem_nhds (half_lt_self hd))).and
    ((tendsto_const_div_prime_pow (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos hd)))).exists
  rw [mul_div_assoc] at he2
  refine ⟨δ, evalProjectivePolynomialPair (F e) (G e), fun f g h ↦
    ⟨hlim f g h, fun _ ↦ eventually_atTop.2 ⟨e, fun m hm ↦ ?_⟩⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hd := abs_score_sub_le_sum (wt p ω (e + j)) (fun v ↦ p ^ j * wt p ω e v) N
    (expand _ (p ^ j) (F e)) (expand _ (p ^ j) (G e))
  rw [score_expand_prime_pow] at hd
  have hle := (abs_le.1 ((normalize_abs_sub_le_sum hd).trans (dist_normalized_max_scores_le ω e j))).1
  have hpos := (div_pos_iff_of_pos_right (prime_pow_real_pos (e + j))).1 (by linarith)
  rw [maximizer_map_eq_of_positive (wt_even ω _) (h _) ((hb e).1.map (expand _ _).toRingHom)
    (by exact_mod_cast hpos)]
  exact pair_map_expand_prime_pow (F e) (G e) j
/-- The nonnegative limit of normalized maximal scores for even approximations to the given real weights. -/
def limitScore (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (exists_score_limit_and_stable_map N ω).choose
/-- The projective map eventually induced by maximizing pairs whenever the normalized score limit is positive. -/
def limitPointMap (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exists_score_limit_and_stable_map N ω).choose_spec.choose
/-- The limiting normalized maximum score for a constant family of node weights. -/
abbrev uniformLimitScore (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := limitScore N fun _ ↦ ω
/-- The limiting projective map selected for a constant family of node weights. -/
abbrev uniformLimitMap (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  limitPointMap N fun _ ↦ ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
/-- Normalized maximizing scores converge to the limit score, and positive limit score forces eventual equality with the selected projective map. -/
theorem maximizer_limit_spec (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsOptimalProjectivePolynomialPair (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e ↦ (projectiveDiagonalNodeScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limitScore N ω)) ∧
      (0 < limitScore N ω → ∀ᶠ e in atTop, evalProjectivePolynomialPair (f e) (g e) = limitPointMap N ω) :=
  (exists_score_limit_and_stable_map N ω).choose_spec.choose_spec f g h
private theorem tendsto_max_score_div_prime_pow :
    Tendsto (fun e ↦ (maxScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (limitScore N ω)) := by
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  exact (maximizer_limit_spec N ω F G hb).1.congr fun e ↦ by rw [max_score_eq_of_maximizer (hb e)]
/-- A fixed coprime pair with positive normalized expansion limit determines both the limit score and the limiting projective map. -/
theorem limit_of_positive_expanded_score {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e ↦ (projectiveDiagonalNodeScore (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (limitScore N ω : ℝ) = δ ∧ limitPointMap N ω = evalProjectivePolynomialPair f g := by
  have hc e : IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := h.map (expand _ (p ^ e)).toRingHom
  have hpos :=
    (hl.eventually_const_lt hδ).mono fun e he ↦ by exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_real_pos e)).1 he
  have hd := tendsto_nhds_unique (tendsto_max_score_div_prime_pow N ω) (hl.congr' (hpos.mono fun e he ↦ by
    simp only [max_score_eq_of_maximizer (maximizer_of_nonneg_r3 (wt_even ω e) (hc e) he.le)]))
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  obtain ⟨e, he, hp⟩ := (((maximizer_limit_spec N ω F G hb).2 (by linarith)).and hpos).exists
  exact ⟨hd, by rw [← he, maximizer_map_eq_of_positive (wt_even ω e) (hb e) (hc e) hp, pair_map_expand_prime_pow]⟩
/-- The limit score is Lipschitz with respect to the sum of absolute differences of real node weights. -/
theorem abs_limit_score_sub_le : |(limitScore N ω : ℝ) - limitScore N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_max_score_div_prime_pow N ω).sub (tendsto_max_score_div_prime_pow N ω')).abs
    (tendsto_finsetSum N fun v _ ↦ ((tendsto_normalized_wt ω v).sub (tendsto_normalized_wt ω' v)).abs) fun e ↦
      add_zero e ▸ normalized_max_score_sub_le (N := N) (wt_even ω' e) (wt_even ω e) e 0
/-- Distinct limiting maps with positive limit scores force their sum to be bounded by the total absolute weight difference. -/
theorem limit_scores_sum_le_of_maps_ne (h : limitPointMap N ω ≠ limitPointMap N ω') :
    min (limitScore N ω) (limitScore N ω') = 0 ∨
      (limitScore N ω : ℝ) + limitScore N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 ↦ ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  obtain ⟨F', G', hb'⟩ := exists_maximizer_sequence ω' N
  have s := maximizer_limit_spec N ω F G hb
  have s' := maximizer_limit_spec N ω' F' G' hb'
  refine le_of_tendsto_of_tendsto (s.1.add s'.1) (tendsto_finsetSum N fun v _ ↦ ((tendsto_normalized_wt ω v).sub (tendsto_normalized_wt ω' v)).abs) (((s.2 h1).and (s'.2 h2)).mono fun e ⟨e1, e2⟩ ↦ ?_)
  have h3 := map_eq_or_score_le_neg_max (wt_even ω' e) (hb' e) (hb e).1 (by grind)
  have h4 := (abs_le.1 (abs_score_sub_le_sum (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  simp_rw [← sub_div, abs_div, abs_of_pos (prime_pow_real_pos e), ← sum_div, ← add_div]
  gcongr
  rify at h3 h4
  linarith
theorem limit_score_le_sum_weights : limitScore N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (maximizer_limit_spec N ω F G hb).1
    (tendsto_finsetSum N fun v _ ↦ tendsto_normalized_wt ω v) fun e ↦ ?_
  rw [← sum_div]
  gcongr
  norm_cast
  rw [Nat.cast_sum]
  unfold projectiveDiagonalNodeScore nodePairingScore
  refine (sub_le_self _ (by positivity)).trans (sum_le_sum fun v _ ↦ ?_)
  unfold valuation_node_pairing_bound
  split <;> omega
/-- Multiplying every weight by the prime scales the limit score and preserves the selected map whenever the score is positive. -/
theorem limit_score_and_map_prime_mul : limitScore N (fun v ↦ p * ω v) = p * limitScore N ω ∧
    (0 < limitScore N ω → limitPointMap N (fun v ↦ p * ω v) = limitPointMap N ω) := by
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  have hb' e : IsOptimalProjectivePolynomialPair (wt p (p * ω ·) e) N (F (e + 1)) (G (e + 1)) :=
    (wt_prime_mul_eq_succ ω e).symm ▸ hb (e + 1)
  have shift := tendsto_add_atTop_nat 1
  have h := maximizer_limit_spec N ω F G hb
  have h' := maximizer_limit_spec N _ _ _ hb'
  have eq := tendsto_nhds_unique h'.1 (((h.1.comp shift).const_mul (p : ℝ)).congr fun e ↦ by
    simp only [Function.comp_apply, wt_prime_mul_eq_succ, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)])
  have heq : limitScore N (p * ω ·) = p * limitScore N ω := by exact_mod_cast eq
  refine ⟨heq, fun h0 ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := ((h'.2 (heq ▸ mul_pos (by exact_mod_cast (Fact.out : p.Prime).pos) h0)).and
    (shift.eventually (h.2 h0))).exists
  exact he.symm.trans he'
end Real
end

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ProjectiveCoordinates
section

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def constraintProjection (D : ℕ) (x y : A) : k[X] →ₗ[k] A :=
  (MvPolynomial.aeval ![x, y]).toLinearMap.comp (homogenizeLM D)

/-- Homogeneous evaluation is the finite sum of the polynomial coefficients times the corresponding homogeneous monomials. -/
theorem hom_eval_eq_coeff_sum (D : ℕ) (q : k[X]) (x y : A) :
    constraintProjection D x y q = ∑ i ∈ range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  simp [constraintProjection, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_assoc]

/-- Homogeneous evaluation preserves products when the declared degrees bound the polynomial degrees. -/
theorem hom_eval_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    constraintProjection (D + E) x y (p * q) = constraintProjection D x y p * constraintProjection E x y q := by simp [constraintProjection, homogenize_mul _ _ hp hq]

theorem hom_eval_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    constraintProjection n x y (L ^ n) = constraintProjection 1 x y L ^ n := by
  induction n with
  | zero => simp [constraintProjection]
  | succ n ih => rw [pow_succ, hom_eval_mul ((natDegree_pow_le_of_le n hL).trans_eq (mul_one n)) hL, ih, pow_succ]

theorem hom_eval_mul_coords (D : ℕ) (q : k[X]) (c x y : A) : constraintProjection D (c * x) (c * y) q = c ^ D * constraintProjection D x y q := by
  rw [hom_eval_eq_coeff_sum, hom_eval_eq_coeff_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (mem_range_succ_iff.mp hi)]
  ring

def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := constraintProjection D (PolynomialFiltrations.toRealCoordinates s).1 (PolynomialFiltrations.toRealCoordinates s).2 q

theorem projective_val_infty (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := by
  show constraintProjection D (1 : k) 0 q = _
  rw [hom_eval_eq_coeff_sum, sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  omega

theorem projective_val_coe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := by
  change MvPolynomial.aeval ![v, (1 : k)] (q.homogenize D) = _
  rw [aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

/-- A linear polynomial vanishing at a projective point is a constant multiple of the point factor. -/
theorem exists_C_mul_point_factor {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * PolynomialSplitting.windowLogLinearForm s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [projective_val_infty, PolynomialSplitting.windowLogLinearForm]⟩
  | coe v =>
    rw [projective_val_coe hL] at h
    simp at h
    exact ⟨a, by rw [show b = -(a * v) by grind]
                 simp [PolynomialSplitting.windowLogLinearForm]
                 ring⟩

theorem coprime_point_factor_of_val_ne_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (PolynomialSplitting.windowLogLinearForm s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [projective_val_coe hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd ↦ h (dvd_iff_isRoot.mp hd)

theorem line_form_eq_hom_eval (l : OnePoint k) (f g : k[X]) : fiberEquationPolynomial l f g = constraintProjection 1 g f (PolynomialSplitting.windowLogLinearForm l) := by
  cases l <;> simp [fiberEquationPolynomial, PolynomialSplitting.windowLogLinearForm, constraintProjection]

/-- The map of a polynomial pair is the projective ratio of its homogeneous values at the common pair degree. -/
theorem pair_map_eq_ratio_vals (f g : k[X]) (s : OnePoint k) :
    evalProjectivePolynomialPair f g s = projectiveRatio (val (polynomialPairNatDegree f g) f s) (val (polynomialPairNatDegree f g) g s) := by
  cases s <;> simp [projective_val_infty, projective_val_coe, polynomialPairNatDegree,
    evalProjectivePolynomialPair]

/-- Coprime polynomial coordinates cannot vanish simultaneously at a projective point when evaluated at their common degree. -/
theorem coprime_pair_vals_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomialPairNatDegree f g) f s ≠ 0 ∨ val (polynomialPairNatDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    simp only [projective_val_infty, polynomialPairNatDegree]
    by_contra! ⟨hf, hg⟩
    rcases le_total f.natDegree g.natDegree with H | H
    · simp_all [max_eq_right H, coeff_natDegree, isCoprime_zero_right]
      apply h.ne_zero
      rwa [← H, coeff_natDegree, leadingCoeff_eq_zero] at hf
    · simp_all [max_eq_left H, coeff_natDegree, isCoprime_zero_left]
  | coe v =>
    unfold polynomialPairNatDegree
    rw [projective_val_coe (le_max_left f.natDegree g.natDegree), projective_val_coe (le_max_right f.natDegree g.natDegree)]
    by_contra! ⟨hf, hg⟩
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.2 hf) (dvd_iff_isRoot.2 hg))

/-- The common degree bound is attained if either homogeneous coordinate is nonzero at infinity. -/
theorem pair_degree_eq_of_val_infty_ne {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : polynomialPairNatDegree f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [projective_val_infty] at h <;> simp [polynomialPairNatDegree, le_natDegree_of_ne_zero h]

end

section

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def subtractProfiles (γ : GL (Fin 2) k) (D : ℕ) : k[X] →ₗ[k] k[X] :=
  constraintProjection D (PolynomialFiltrations.rowLinearPolynomial ↑γ 0) (PolynomialFiltrations.rowLinearPolynomial ↑γ 1)

variable (γ : GL (Fin 2) k)

theorem natDegree_mobius_subst_le (D : ℕ) (q : k[X]) : (subtractProfiles γ D q).natDegree ≤ D := by
  rw [subtractProfiles, hom_eval_eq_coeff_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  rw [algebraMap_eq, mul_assoc]
  open PolynomialFiltrations.HomogeneousPolynomialMatrices in
  grw [natDegree_C_mul_le, natDegree_mul_le, row_linear_polynomial_pow_degree_le,
    row_linear_polynomial_pow_degree_le]
  exact (Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)).le

/-- Homogeneous evaluation of a substituted polynomial agrees with evaluation at the matrix-transformed coordinates. -/
theorem hom_eval_mobius_subst (D : ℕ) (q : k[X]) (x y : A) : constraintProjection D x y (subtractProfiles γ D q) =
    constraintProjection D (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) q := by
  let g : Matrix (Fin 2) (Fin 2) k := γ
  let L := PolynomialFiltrations.rowLinearPolynomial g
  have hL (i : Fin 2) : (L i).natDegree ≤ 1 := natDegree_linear_le
  have hE (i : Fin 2) : constraintProjection 1 x y (L i) =
      algebraMap k A (γ i 0) * x + algebraMap k A (γ i 1) * y := by
    simp [L, g, PolynomialFiltrations.rowLinearPolynomial, constraintProjection]
  change constraintProjection D x y (constraintProjection D (L 0) (L 1) q) = _
  rw [hom_eval_eq_coeff_sum D q (L 0) (L 1), map_sum, hom_eval_eq_coeff_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  open PolynomialFiltrations.HomogeneousPolynomialMatrices in
  have hm := hom_eval_mul (row_linear_polynomial_pow_degree_le g 0 i)
    (row_linear_polynomial_pow_degree_le g 1 (D - i)) x y
  change constraintProjection _ x y (L 0 ^ i * L 1 ^ (D - i)) = _ at hm
  rw [Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)] at hm
  rw [algebraMap_eq, mul_assoc, C_mul', map_smul, hm, hom_eval_linear_pow (hL 0),
    hom_eval_linear_pow (hL 1), hE, hE, Algebra.smul_def, mul_assoc]

theorem mobius_subst_inv_subst {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : subtractProfiles γ⁻¹ D (subtractProfiles γ D q) = q := by
  rw [subtractProfiles, hom_eval_mobius_subst]
  simp only [algebraMap_eq, ← PolynomialFiltrations.HomogeneousPolynomialMatrices.row_linear_polynomial_mul,
    ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]
  simp [PolynomialFiltrations.rowLinearPolynomial, constraintProjection, hq]

theorem mobius_subst_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : subtractProfiles γ D q = 0 ↔ q = 0 := ⟨fun h ↦ by simpa [h] using (mobius_subst_inv_subst γ hq).symm, fun h ↦ h.symm ▸ map_zero _⟩

variable [DecidableEq k]

theorem smul_point_eq_ratio_coords {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • projectiveRatio x y = projectiveRatio (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  let E := OnePoint.equivProjectivization k
  have H (v : Fin 2 → k) (hv : v ≠ 0) : projectiveRatio (v 1) (v 0) = E.symm (Projectivization.mk k v hv) := by
    simp [E, projectiveRatio, div_eq_inv_mul]
  let v : Fin 2 → k := ![y, x]
  have hv : v ≠ 0 := fun e ↦ by
    have := congrFun e 0
    have := congrFun e 1
    simp_all [v]
  change γ • projectiveRatio (v 1) (v 0) = _
  rw [H _ hv, Equiv.smul_def, Equiv.apply_symm_apply, Projectivization.smul_mk, ← H]
  simp [v]

/-- At each point, homogeneous substitution scales evaluation at the transformed point by a fixed nonzero scalar raised to the degree. -/
theorem exists_scale_projective_val_subst (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (subtractProfiles γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, h⟩ := PolynomialFiltrations.exists_nonzero_smul_projective_action γ s
  refine ⟨c, hc, fun D q ↦ ?_⟩
  simp only [val, hom_eval_mobius_subst, ← hom_eval_mul_coords]
  exact congrArg₂ (fun x y ↦ constraintProjection D x y q) (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Pulling back the factor of a transformed point gives a nonzero constant multiple of the original point factor. -/
theorem subst_point_factor_of_smul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ subtractProfiles γ 1 (PolynomialSplitting.windowLogLinearForm (γ • b)) = C c * PolynomialSplitting.windowLogLinearForm b := by
  obtain ⟨c', -, hc'⟩ := exists_scale_projective_val_subst γ b
  obtain ⟨c, hc⟩ := exists_C_mul_point_factor (natDegree_mobius_subst_le γ 1 (PolynomialSplitting.windowLogLinearForm (γ • b))) (by
    rw [hc']
    cases γ • b <;> simp [projective_val_infty, projective_val_coe, PolynomialSplitting.windowLogLinearForm, coeff_one])
  refine ⟨c, fun h0 ↦ (PolynomialSplitting.point_factor_monic (γ • b)).ne_zero ?_, hc⟩
  rwa [h0, C_0, zero_mul, mobius_subst_eq_zero_iff γ (PolynomialSplitting.natDegree_point_factor_le_one _)] at hc

/-- The vanishing order of a substituted polynomial equals the original order at the transformed point. -/
theorem projective_order_mobius_subst (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder b D (subtractProfiles γ D q) = projectiveVanishingOrder (γ • b) D q := by
  have H (γ : GL (Fin 2) k) (b : OnePoint k) {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder (γ • b) D q ≤ projectiveVanishingOrder b D (subtractProfiles γ D q) := by
    have hv := (PolynomialSplitting.vanishes_iff_le_order_of_ne_zero (b := γ • b) hq).2 (.inr le_rfl)
    obtain ⟨E, r, hD, hr, hqr⟩ := hv.exists_point_factor_pow_mul h₀ hq
    generalize projectiveVanishingOrder (γ • b) D q = m at hD hqr ⊢
    have hn := mt (mobius_subst_eq_zero_iff γ hq).1 h₀
    obtain ⟨c, hc, h⟩ := subst_point_factor_of_smul γ b
    subst hD hqr
    unfold subtractProfiles at h hn ⊢
    rw [hom_eval_mul (PolynomialSplitting.natDegree_point_factor_pow_le _ m) hr,
      hom_eval_linear_pow (PolynomialSplitting.natDegree_point_factor_le_one _), h, mul_pow, ← C_pow] at hn ⊢
    cases b with
    | infty =>
      have := natDegree_mobius_subst_le γ E r
      unfold subtractProfiles at this
      simp only [projectiveVanishingOrder, OnePoint.elim_infty, PolynomialSplitting.windowLogLinearForm, one_pow, mul_one]
      rw [natDegree_C_mul (pow_ne_zero _ hc)]
      omega
    | coe v =>
      exact (le_rootMultiplicity_iff hn).2 ⟨C (c ^ m) * subtractProfiles γ E r, by simp [PolynomialSplitting.windowLogLinearForm, subtractProfiles]; ring⟩
  have := H γ⁻¹ (γ • b) (natDegree_mobius_subst_le γ D q) (mt (mobius_subst_eq_zero_iff γ hq).1 h₀)
  rw [inv_smul_smul, mobius_subst_inv_subst γ hq] at this
  exact le_antisymm this (H γ b hq h₀)

/-- The homogeneous coordinates of a substituted coprime polynomial pair have no common projective zero. -/
theorem subst_pair_vals_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomialPairNatDegree f g) (subtractProfiles γ (polynomialPairNatDegree f g) f) s ≠ 0 ∨ val (polynomialPairNatDegree f g) (subtractProfiles γ (polynomialPairNatDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, statusFlagWeight⟩ := exists_scale_projective_val_subst γ s
  simpa [statusFlagWeight, hc] using coprime_pair_vals_ne_zero h (γ • s)

private theorem coprime_of_coprime_linear_comb {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  subst w
  exact h.elim (fun h ↦ h.of_mul_add_right_left.of_mul_left_right.symm)
    (fun h ↦ h.of_add_mul_right_left.of_mul_left_right)

end

section

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem line_form_map (l : OnePoint k) (f g : k[X]) :
    fiberEquationPolynomial (l.map φ) (f.map φ) (g.map φ) = (fiberEquationPolynomial l f g).map φ := by
  cases l <;> simp [fiberEquationPolynomial]
/-- Vanishing order at a projective point is preserved by extension of the coefficient field. -/
theorem projective_order_map (b : OnePoint k) (D : ℕ) (q : k[X]) :
    projectiveVanishingOrder (b.map φ) D (q.map φ) = projectiveVanishingOrder b D q := by
  cases b <;> simp [projectiveVanishingOrder, ← eq_rootMultiplicity_map φ.injective]
end

end Shukta.DigitFiltrations.ProjectiveCoordinates
namespace Shukta.DigitFiltrations
section
open ProjectiveCoordinates

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
/-- The degree-bounded polynomial obtained by homogeneous substitution of a general linear matrix into the source coordinates. -/
def mobiusPullback (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] := subtractProfiles γ D q
open OnePoint in
/-- Changing source coordinates preserves coprimality and transports the weighted score and projective map by precomposition. -/
theorem score_and_map_source_transform (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (mobiusPullback γ (polynomialPairNatDegree f g) f) (mobiusPullback γ (polynomialPairNatDegree f g) g) ∧
      nodePairingScore a N b l (mobiusPullback γ (polynomialPairNatDegree f g) f) (mobiusPullback γ (polynomialPairNatDegree f g) g) =
        nodePairingScore a N (fun v ↦ γ • b v) l f g ∧
      ∀ s, evalProjectivePolynomialPair (mobiusPullback γ (polynomialPairNatDegree f g) f) (mobiusPullback γ (polynomialPairNatDegree f g) g) s =
        evalProjectivePolynomialPair f g (γ • s) := by
  unfold mobiusPullback
  have e := pair_degree_eq_of_val_infty_ne (natDegree_mobius_subst_le γ _ f) (natDegree_mobius_subst_le γ _ g) (subst_pair_vals_ne_zero γ h infty)
  refine ⟨?_, ?_, fun s ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := id h
    obtain ⟨c, hc0, hc⟩ := subst_point_factor_of_smul γ (γ⁻¹ • infty)
    rw [smul_inv_smul] at hc
    change subtractProfiles γ 1 1 = _ at hc
    unfold subtractProfiles at hc
    have h1 := hom_eval_linear_pow (k := k) (A := k[X]) (L := 1) (by simp) (max a.natDegree b.natDegree + polynomialPairNatDegree f g)
      (PolynomialFiltrations.rowLinearPolynomial (γ : Matrix (Fin 2) (Fin 2) k) 0) (PolynomialFiltrations.rowLinearPolynomial ↑γ 1)
    have hf : f.natDegree ≤ polynomialPairNatDegree f g := le_max_left _ _
    have hg : g.natDegree ≤ polynomialPairNatDegree f g := le_max_right _ _
    rw [one_pow, hc, ← hab, map_add, hom_eval_mul (le_max_left _ _) hf,
      hom_eval_mul (le_max_right _ _) hg] at h1
    refine coprime_of_coprime_linear_comb h1 ((subst_pair_vals_ne_zero γ h (γ⁻¹ • infty)).imp ?_ ?_) <;>
      exact fun hv ↦ ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
        (coprime_point_factor_of_val_ne_zero (natDegree_mobius_subst_le γ _ _) hv)).pow_left
  · simp only [nodePairingScore, e]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    have hq := PolynomialSplitting.line_form_degree_le_pair_degree (l v) f g
    simp [valuation_node_pairing_bound, e, ScoreAsymptotics.line_form_expand (subtractProfiles γ (polynomialPairNatDegree f g)), mobius_subst_eq_zero_iff γ hq]
    by_cases h0 : fiberEquationPolynomial (l v) f g = 0 <;> simp [h0, projective_order_mobius_subst γ (b v) hq]
  · obtain ⟨c, hc, H⟩ := exists_scale_projective_val_subst γ s
    rw [pair_map_eq_ratio_vals, pair_map_eq_ratio_vals, e, H, H, PolynomialSplitting.projective_ratio_mul_cancel (pow_ne_zero _ hc)]
/-- Changing target coordinates preserves coprimality and the weighted score while postcomposing the projective map. -/
theorem score_and_map_target_transform (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    let P (i : Fin 2) := C (γ i 0) * g + C (γ i 1) * f
    IsCoprime (P 1) (P 0) ∧
      nodePairingScore a N b (fun v ↦ γ • l v) (P 1) (P 0) = nodePairingScore a N b l f g ∧
      ∀ s, evalProjectivePolynomialPair (P 1) (P 0) s = γ • evalProjectivePolynomialPair f g s := by
  intro P
  let D := polynomialPairNatDegree f g
  have hv i s : ProjectiveCoordinates.val D (P i) s = γ i 0 * ProjectiveCoordinates.val D g s + γ i 1 * ProjectiveCoordinates.val D f s := by
    simp only [P, ProjectiveCoordinates.val, C_mul', map_add, map_smul, smul_eq_mul]
  have hP i : (P i).natDegree ≤ D := by
    dsimp [P, D, polynomialPairNatDegree]
    grw [natDegree_add_le, natDegree_C_mul_le, natDegree_C_mul_le]
    exact max_comm .. |>.le
  have hdet := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  have e := pair_degree_eq_of_val_infty_ne (hP 1) (hP 0) (by
    have := coprime_pair_vals_ne_zero h OnePoint.infty
    simp only [hv]
    dsimp [D] at *
    grind)
  refine ⟨?_, ?_, fun s ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := h
    obtain ⟨u, hu⟩ := (isUnit_C.2 hdet.isUnit).exists_left_inv
    exact ⟨u * (C (γ 0 0) * a - C (γ 0 1) * b), u * (C (γ 1 1) * b - C (γ 1 0) * a), by dsimp [P]; grind⟩
  · simp only [nodePairingScore, e]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    obtain ⟨c, hc, h'⟩ := subst_point_factor_of_smul γ (l v)
    have hl := hom_eval_mobius_subst γ 1 (PolynomialSplitting.windowLogLinearForm (γ • l v)) g f
    rw [h', C_mul', map_smul, Algebra.smul_def] at hl
    simp [← line_form_eq_hom_eval] at hl
    change C c * fiberEquationPolynomial (l v) f g = fiberEquationPolynomial (γ • l v) (P 1) (P 0) at hl
    by_cases h0 : fiberEquationPolynomial (l v) f g = 0
    · simp [valuation_node_pairing_bound, ← hl, h0]
    · cases b v <;> simp [valuation_node_pairing_bound, e, D, ← hl, projectiveVanishingOrder,
        hc, h0, natDegree_C_mul, rootMultiplicity_mul]
  · rw [pair_map_eq_ratio_vals, pair_map_eq_ratio_vals, e, hv, hv]
    exact (smul_point_eq_ratio_coords γ (coprime_pair_vals_ne_zero h s)).symm

omit [DecidableEq k] in
/-- Field extension preserves the weighted score and commutes with the associated projective map. -/
theorem score_and_map_field_extension {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : nodePairingScore a N (fun v ↦ (b v).map φ) (fun v ↦ (l v).map φ) (f.map φ) (g.map φ) =
      nodePairingScore a N b l f g ∧
      ∀ s, evalProjectivePolynomialPair (f.map φ) (g.map φ) (s.map φ) = (evalProjectivePolynomialPair f g s).map φ := by
  have hd : polynomialPairNatDegree (f.map φ) (g.map φ) = polynomialPairNatDegree f g := by simp [polynomialPairNatDegree]
  refine ⟨?_, fun s ↦ ?_⟩
  · simp only [nodePairingScore, hd]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    unfold valuation_node_pairing_bound
    rw [line_form_map, hd, projective_order_map]
    aesop
  · cases s <;> simp [evalProjectivePolynomialPair, hd, projectiveRatio] <;> split_ifs <;> simp_all
end

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.UniformWeightBounds
section

variable {k : Type} [Field k]

@[simp] theorem line_form_infty (f g : k[X]) : fiberEquationPolynomial OnePoint.infty f g = f := rfl
@[simp] theorem line_form_coe (v : k) (f g : k[X]) : fiberEquationPolynomial (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem projective_order_infty (D : ℕ) (q : k[X]) : projectiveVanishingOrder OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem projective_order_coe (v : k) (D : ℕ) (q : k[X]) :
    projectiveVanishingOrder (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem natDegree_left_le_pair_degree (f g : k[X]) : f.natDegree ≤ polynomialPairNatDegree f g := le_max_left _ _
theorem natDegree_right_le_pair_degree (f g : k[X]) : g.natDegree ≤ polynomialPairNatDegree f g := le_max_right _ _


open OnePoint in
/-- The sum of projective vanishing orders of a nonzero polynomial over a finite set is bounded by its declared degree. -/
theorem sum_projective_order_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), coe_injective⟩
  let S : Finset k := N.preimage (↑) coe_injective.injOn
  calc ∑ v ∈ N, projectiveVanishingOrder v D q ≤ ∑ v ∈ insert infty (S.map e), projectiveVanishingOrder v D q :=
        sum_le_sum_of_subset fun v hv ↦ by cases v <;> simp_all [S, e]
    _ = (D - q.natDegree) + ∑ x ∈ S, q.roots.count x := by
        aesop
    _ ≤ (D - q.natDegree) + Multiset.card q.roots := Nat.add_le_add_left ((sum_le_sum_of_subset subset_union_left).trans_eq (Multiset.sum_count_eq_card (s := S ∪ q.roots.toFinset) fun x hx ↦ by simp_all)) _
    _ ≤ D := by have := card_roots' q
                omega



theorem pair_degree_pow (f g : k[X]) (n : ℕ) : polynomialPairNatDegree (f ^ n) (g ^ n) = n * polynomialPairNatDegree f g := by simp [polynomialPairNatDegree]

/-- A coprime pair whose line form vanishes identically has degree zero. -/
theorem pair_degree_zero_of_line_form_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : fiberEquationPolynomial l f g = 0) :
    polynomialPairNatDegree f g = 0 := by
  cases l with
  | infty =>
    obtain rfl := hl
    simp [polynomialPairNatDegree, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)]
  | coe v =>
    obtain rfl := sub_eq_zero.mp hl
    have := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have := natDegree_C_mul_le v f
    unfold polynomialPairNatDegree
    omega

theorem node_score_eq_min_of_ne_zero (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : fiberEquationPolynomial l f g ≠ 0) :
    valuation_node_pairing_bound a b l f g = min (a : ℤ) (2 * projectiveVanishingOrder b (polynomialPairNatDegree f g) (fiberEquationPolynomial l f g) - a) := by simp [valuation_node_pairing_bound, hl]

theorem node_score_le_weight (a : ℕ) (b l : OnePoint k) (f g : k[X]) : valuation_node_pairing_bound a b l f g ≤ a := by
  unfold valuation_node_pairing_bound
  omega

/-- A constant coprime pair has uniform score at most twice the weight minus the total node weight. -/
theorem uniform_score_le_of_degree_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomialPairNatDegree f g = 0) : projectiveDiagonalNodeScore (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hPointwiseTermControl : ∀ v ∈ N,
      valuation_node_pairing_bound a v v f g ≤ -a + if fiberEquationPolynomial v f g = 0 then 2 * (a : ℤ) else 0 := fun v _ ↦ by
    split_ifs with h0
    · grind [valuation_node_pairing_bound]
    · have := sum_projective_order_le h0 ((PolynomialSplitting.line_form_degree_le_pair_degree v f g).trans hD.le) {v}
      simp_all [node_score_eq_min_of_ne_zero a v v h0]
  have hsum := sum_le_sum hPointwiseTermControl
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hc : (N.filter fun v ↦ fiberEquationPolynomial v f g = 0).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy ↦ by
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      by_contra
      cases x <;> cases y <;> simp_all [sub_eq_zero, isCoprime_zero_left]
  zify at hc
  simp only [projectiveDiagonalNodeScore, nodePairingScore, id_eq, hD, Nat.cast_zero, mul_zero, sub_zero]
  nlinarith

/-- A nonconstant coprime pair has uniform score given by the sum of truncated local orders minus twice its degree. -/
theorem uniform_score_eq_sum_min (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomialPairNatDegree f g ≠ 0) :
    projectiveDiagonalNodeScore (fun _ ↦ a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) - a) - 2 * polynomialPairNatDegree f g := by
  simp [projectiveDiagonalNodeScore, nodePairingScore,
    node_score_eq_min_of_ne_zero _ _ _ (fun h0 ↦ hD (pair_degree_zero_of_line_form_zero h h0))]

theorem line_order_le_pair_degree {f g : k[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) (v : OnePoint k) :
    projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) ≤ polynomialPairNatDegree f g :=
  by simpa using sum_projective_order_le (fun h0 ↦ hD (pair_degree_zero_of_line_form_zero h h0)) (PolynomialSplitting.line_form_degree_le_pair_degree v f g) {v}

/-- The uniform score of a nonconstant coprime pair is bounded using the node count and the common polynomial degree. -/
theorem uniform_score_le_card_mul_min (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomialPairNatDegree f g ≠ 0) :
    projectiveDiagonalNodeScore (fun _ ↦ a) N f g ≤ N.card * min (a : ℤ) (2 * polynomialPairNatDegree f g - a) - 2 * polynomialPairNatDegree f g := by
  rw [uniform_score_eq_sum_min a N h hD, ← nsmul_eq_mul, ← sum_const]
  exact sub_le_sub_right (sum_le_sum fun v _ ↦ min_le_min le_rfl (by have := line_order_le_pair_degree h hD v
                                                                     omega)) _


end

section

variable {k : Type} [Field k]

/-- A nonzero Wronskian has degree at most twice the degree of the polynomial pair minus two. -/
theorem wronskian_natDegree_add_two_le {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * polynomialPairNatDegree f g := by
  unfold polynomialPairNatDegree
  have h := natDegree_wronskian_lt_add hW
  by_cases hd : f.natDegree = g.natDegree
  swap
  · omega
  have hf : f.leadingCoeff ≠ 0 := fun e ↦ hW (by simp [leadingCoeff_eq_zero.1 e])
  have hw : wronskian f (f.cancelLeads g) = C f.leadingCoeff * wronskian f g := by
    simp [cancelLeads, hd, wronskian]
    ring
  have := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hd.le (by omega)
  have h' := natDegree_wronskian_lt_add (hw.symm ▸ mul_ne_zero (C_ne_zero.2 hf) hW)
  rw [hw, natDegree_C_mul hf] at h'
  omega

/-- The nonvanishing Wronskian bounds the total line form orders by twice the pair degree plus the node count minus two. -/
theorem sum_line_orders_le_of_wronskian_ne {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) + 2 ≤ 2 * polynomialPairNatDegree f g + N.card := by
  have := wronskian_natDegree_add_two_le hW
  have hsum := sum_projective_order_le hW (show (wronskian f g).natDegree ≤ 2 * polynomialPairNatDegree f g - 2 by omega) N
  have hle := sum_le_sum fun v (_ : v ∈ N) ↦ show projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) ≤ projectiveVanishingOrder v (2 * polynomialPairNatDegree f g - 2) (wronskian f g) + 1 by
    cases v with
    | infty =>
      simp 
      have h2 := natDegree_wronskian_lt_add hW
      grind [polynomialPairNatDegree]
    | coe c =>
      simp 
      have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
      have := (le_rootMultiplicity_iff hW).mpr (by
        rw [← show wronskian f (g - C c * f) = wronskian f g by simp [wronskian]; ring, wronskian]
        exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
          (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _))
      omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hle
  omega

end

section

variable {p : ℕ} [Fact p.Prime]

/-- Every nonconstant coprime pair over the prime field is a common Frobenius power of a coprime pair with nonzero Wronskian. -/
theorem exists_separable_frobenius_root {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  by_cases hW : wronskian f g = 0
  · have hp := (Fact.out : p.Prime)
    have E {q : (ZMod p)[X]} (hq : derivative q = 0) : q = contract p q ^ p := by
      rw [← ZMod.expand_card, expand_contract p hq hp.ne_zero]
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    rw [E hf, E hg] at h hD ⊢
    rw [pair_degree_pow] at hD
    have hn := right_ne_zero_of_mul hD
    obtain ⟨i, u, v, hu, hv, hc, hw⟩ := exists_separable_frobenius_root ((IsCoprime.pow_iff hp.pos hp.pos).1 h) hn
    exact ⟨i + 1, u, v, by rw [hu, ← pow_mul, pow_succ], by rw [hv, ← pow_mul, pow_succ], hc, hw⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩
termination_by polynomialPairNatDegree f g
decreasing_by
  conv_rhs => rw [E hf, E hg, pair_degree_pow]
  nlinarith [hp.two_le, Nat.pos_of_ne_zero hn]

/-- Frobenius powers scale the local line form order of a nonconstant coprime pair by the corresponding prime power. -/
theorem line_order_frobenius_pow {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : projectiveVanishingOrder v (polynomialPairNatDegree (f ^ p ^ i) (g ^ p ^ i)) (fiberEquationPolynomial v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) := by
  rw [← ScoreAsymptotics.expand_prime_pow f i, ← ScoreAsymptotics.expand_prime_pow g i,
    ScoreAsymptotics.pair_degree_expand, ScoreAsymptotics.line_form_expand (expand _ _), ScoreAsymptotics.projective_order_expand_prime]

theorem pair_degree_mul_X_pow_of_coprime {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    polynomialPairNatDegree f (f * X ^ n) = n := by
  have hu := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  simp [polynomialPairNatDegree, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu]


/-- A large uniform score on three nodes is bounded by a prime-power branch. -/
theorem three_score_bound_or_frobenius (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * projectiveDiagonalNodeScore (fun _ ↦ a) N f g ≤ 3 * a ∨ ∃ e, 2 * p ^ e < 3 * a ∧ projectiveDiagonalNodeScore (fun _ ↦ a) N f g ≤ 4 * p ^ e - 3 * a := by
  by_cases hD : polynomialPairNatDegree f g = 0
  · have := uniform_score_le_of_degree_zero a N h hD
    grind
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hBaseInfLeTarget⟩ := exists_separable_frobenius_root h hD
  have hReducedDegreeNeZero : polynomialPairNatDegree f₀ g₀ ≠ 0 := by
    simp_all [polynomialPairNatDegree]
  by_cases h1 : polynomialPairNatDegree f₀ g₀ = 1
  · have H := uniform_score_le_card_mul_min a N h hD
    rw [pair_degree_pow, h1, mul_one, h3] at H
    push_cast at H
    by_cases he : 2 * p ^ i < 3 * a
    · exact Or.inr ⟨i, he, by omega⟩
    · left
      zify at he
      omega
  have hb : (2 * polynomialPairNatDegree f₀ g₀ + 1) * projectiveDiagonalNodeScore (fun _ ↦ a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i) ≤ 3 * a := by
    have hA := sum_line_orders_le_of_wronskian_ne hBaseInfLeTarget N
    rw [uniform_score_eq_sum_min a N h hD]
    simp_rw [line_order_frobenius_pow h₀ hReducedDegreeNeZero i, pair_degree_pow]
    rw [h3] at hA
    set D := polynomialPairNatDegree f₀ g₀
    have key (y : ℤ) : (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * y - a) ≤ a + 2 * D * y := by
      rw [min_def]
      split <;> nlinarith [Nat.cast_nonneg (α := ℤ) D]
    have hsum := sum_le_sum fun x (_ : x ∈ N) ↦ key ((p ^ i * projectiveVanishingOrder x D (fiberEquationPolynomial x f₀ g₀) : ℕ) : ℤ)
    rw [← mul_sum, sum_add_distrib, sum_const, h3, ← mul_sum] at hsum
    have hS : ∑ x ∈ N, p ^ i * projectiveVanishingOrder x D (fiberEquationPolynomial x f₀ g₀) ≤ p ^ i * (2 * D + 1) := by
      rw [← mul_sum]
      bound
    zify at hS
    have hDerivedEstimate := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
    grind
  left
  have h2 : (2 : ℤ) ≤ polynomialPairNatDegree f₀ g₀ := by omega
  nlinarith

/-- The uniform score of a Frobenius monomial has an explicit formula in the weight, exponent and node count. -/
theorem uniform_score_one_X_prime_pow (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    projectiveDiagonalNodeScore (fun _ ↦ a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hD : polynomialPairNatDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [polynomialPairNatDegree]
  have ho (v : OnePoint (ZMod p)) : projectiveVanishingOrder v (p ^ e) (fiberEquationPolynomial v 1 (X ^ p ^ e)) = p ^ e := by
    have hb : projectiveVanishingOrder v 1 (fiberEquationPolynomial v (1 : (ZMod p)[X]) X) = 1 := by
      cases v <;> simp [rootMultiplicity_X_sub_C]
    simpa [polynomialPairNatDegree, hb] using
      line_order_frobenius_pow (f := 1) (g := X) isCoprime_one_left (by simp [polynomialPairNatDegree]) e v
  rw [uniform_score_eq_sum_min a N isCoprime_one_left (by simp [hD, (Fact.out : p.Prime).ne_zero]), hD]
  simp [ho]


end

section

section RenamingActionSection
variable {k : Type} [Field k] [DecidableEq k]


/-- The projective transformation exchanging zero and three and fixing two and six when the characteristic differs from two. -/
def tripleInvolution (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem triple_involution_val (h2 : (2 : k) ≠ 0) : (tripleInvolution h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

open OnePoint in
/-- The only projective fixed points of the chosen involution are six and two. -/
theorem triple_involution_fixed_points (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : tripleInvolution h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  cases s with
  | infty => simp [triple_involution_val, smul_infty_eq_ite] at hs
  | coe x =>
    have hx := Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.2 hs
    simp [Matrix.GeneralLinearGroup.fixpointPolynomial, triple_involution_val] at hx
    have : (x - 6) * (x - 2) = 0 := by grind
    rcases mul_eq_zero.1 this with h | h <;> simp [sub_eq_zero.1 h]

end RenamingActionSection

variable {p : ℕ} [Fact p.Prime]

/-- A positive-score map on the distinguished triple sends six to six or two for primes at least seven. -/
theorem positive_map_six_eq_six_or_two (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < projectiveDiagonalNodeScore (fun _ ↦ a) (projectiveTestNodes p) f g) :
    evalProjectivePolynomialPair f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      evalProjectivePolynomialPair f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h)
    omega
  let γ := tripleInvolution h2
  have E (s t : ZMod p) (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) : γ • (s : OnePoint (ZMod p)) = (t : OnePoint (ZMod p)) :=
    by
      have hs' : s + -4 ≠ 0 := by grind
      simp [γ, OnePoint.smul_some_eq_ite, triple_involution_val]
      grind
  have e0 := E 0 3 (fun h ↦ h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)
  have e2 := E 2 2 (fun h ↦ h2 (by linear_combination -h)) (by ring)
  have e3 := E 3 0 (fun h ↦ h2 (by linear_combination -2*h)) (by ring)
  have ep := E 6 6 (fun h ↦ h2 (by linear_combination h)) (by ring)
  have hN v (hv : v ∈ projectiveTestNodes p) : γ • v ∈ projectiveTestNodes p ∧ γ • γ • v = v := by
    simp [projectiveTestNodes] at hv
    rcases hv with rfl | rfl | rfl <;> simp [projectiveTestNodes, e0, e2, e3]
  obtain ⟨hB, h1, h1'⟩ := score_and_map_source_transform γ (fun _ ↦ a) (projectiveTestNodes p) id (γ • ·) h
  obtain ⟨hF, h3, h3'⟩ := score_and_map_target_transform γ⁻¹ (fun _ ↦ a) (projectiveTestNodes p) id (γ • ·) hB
  have back : nodePairingScore (fun _ ↦ a) (projectiveTestNodes p) (fun v ↦ γ • id v) (γ • ·) f g = projectiveDiagonalNodeScore (fun _ ↦ a) (projectiveTestNodes p) f g := by
    unfold projectiveDiagonalNodeScore nodePairingScore
    congr 1
    exact sum_nbij' (γ • ·) (γ • ·) (hN · · |>.1) (hN · · |>.1) (hN · · |>.2) (hN · · |>.2) fun _ _ ↦ rfl
  simp only [inv_smul_smul] at h3
  rw [h1, back] at h3
  have he := congrFun (pair_map_eq_of_cross_mul_eq h hF (cross_mul_eq_of_positive_scores (fun _ ↦ ha) h hF hpos
    (show 0 < nodePairingScore _ _ id _ _ _ from h3.symm ▸ hpos))) (6 : ZMod p)
  rw [h3', h1', ep] at he
  exact triple_involution_fixed_points h2 (eq_inv_smul_iff.1 he)

end

section
open Filter Topology
open scoped NNReal
open ScoreAsymptotics

def realizeFiltration (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊



theorem uniform_weight_le_prime_pow_mul (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (realizeFiltration p ω e : ℝ) ≤ p ^ e * ω :=
  (wt_le_and_lt_add_two (fun _ ↦ ω) e default).1


variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)



/-- A uniform affine bound on all finite scores yields an upper bound on their normalized limit. -/
theorem uniform_limit_le_of_score_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (projectiveDiagonalNodeScore (fun _ ↦ realizeFiltration p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (uniformLimitScore N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_maximizer_sequence (fun _ ↦ ω) N
  refine le_of_tendsto_of_tendsto' (maximizer_limit_spec _ _ f g hfg).1 (by simpa using tendsto_const_nhds.add (tendsto_const_div_prime_pow (p := p) c)) fun e ↦ ?_
  have hp := prime_pow_real_pos (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  exact h e _ _ (hfg e).1

/-- A positive normalized score for the identity direction determines the uniform limit score and makes the limiting map the identity. -/
theorem uniform_limit_eq_of_identity_pos (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (uniformLimitScore N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ uniformLimitMap N ω = id := by
  have hw := tendsto_normalized_wt (p := p) (fun _ ↦ ω) default
  obtain ⟨hs, hm⟩ := limit_of_positive_expanded_score N (fun _ ↦ ω) (f := 1) (g := X) isCoprime_one_left h <|
    (((hw.min (tendsto_const_nhds.sub hw)).const_mul (N.card : ℝ)).sub_const 2).congr fun e ↦ by
      symm
      have hp := prime_pow_real_pos (p := p) e
      erw [map_one, expand_X, uniform_score_one_X_prime_pow]
      push_cast
      rw [sub_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc,
        ← min_div_div_right hp.le, sub_div, mul_div_cancel_right₀ _ hp.ne']
      rfl
  exact ⟨hs, hm.trans (funext fun s ↦ by cases s <;> simp [evalProjectivePolynomialPair, polynomialPairNatDegree, projectiveRatio, coeff_one])⟩


open Set in
/-- The explicit positive uniform score formula extends to both endpoints of the interval by continuity. -/
theorem uniform_limit_eq_on_closed_interval {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Icc u v) :
    (uniformLimitScore N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      EqOn (fun x ↦ (uniformLimitScore N x : ℝ)) (fun x ↦ N.card * min (x : ℝ) (2 - x) - 2)
          (Ioo u v) :=
    fun x hx ↦ (uniform_limit_eq_of_identity_pos N x (h x hx)).1
  exact heq.closure (LipschitzWith.of_dist_le_mul (K := N.card) fun x y ↦ by
      rw [Real.dist_eq, NNReal.dist_eq]
      simpa using abs_limit_score_sub_le N (fun _ ↦ x) (fun _ ↦ y)).continuous
    (by fun_prop) (closure_Ioo huv.ne ▸ hω)


/-- The uniform limit score equals total weight minus two when the individual weight is at most one and total weight at least two. -/
theorem uniform_limit_score_lower_branch (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (uniformLimitScore N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have h2 : N.card = 2 := by
      have : 1 < N.card := by exact_mod_cast (show (1 : ℝ) < N.card by nlinarith)
      omega
    have H := uniform_limit_le_of_score_bound N ω (b := 0) (c := 0) fun e f g hfg ↦ by
      simp
      norm_cast
      rcases eq_or_ne (polynomialPairNatDegree f g) 0 with hD | hD
      · simpa [h2] using uniform_score_le_of_degree_zero (realizeFiltration p ω e) N hfg hD
      · have := uniform_score_le_card_mul_min (realizeFiltration p ω e) N hfg hD
        grind
    rw [le_antisymm H (NNReal.coe_nonneg _)]
    rw [h2] at h₁ ⊢
    grind
  · have hk : (3 : ℝ) ≤ N.card := by simp_all
    rw [uniform_limit_eq_on_closed_interval N ω (u := 2 / N.card)
      (by bound)
      (by
        rintro x ⟨hx1, hx2⟩
        rw [← NNReal.coe_lt_coe] at hx1 hx2
        push_cast at hx1 hx2
        rw [div_lt_iff₀ (by linarith)] at hx1
        grind)
      ⟨by rw [div_le_iff₀ (by linarith)]
          linarith, h₂⟩, min_eq_left (by linarith)]




end

end Shukta.DigitFiltrations.UniformWeightBounds
namespace Shukta.DigitFiltrations
section
open scoped NNReal

open UniformWeightBounds ScoreAsymptotics
variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
/-- The lower uniform weight branch has score equal to total weight minus two and identity map whenever positive. -/
theorem uniform_limit_lower_and_map (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (uniformLimitScore N ω : ℝ) = N.card * ω - 2 ∧ (0 < uniformLimitScore N ω → uniformLimitMap N ω = id) := by
  have hd := uniform_limit_score_lower_branch N ω h₁ h₂
  refine ⟨hd, fun h0 ↦ (uniform_limit_eq_of_identity_pos N ω ?_).2⟩
  rw [min_eq_left (by linarith)]
  linarith

/-- Outside the prime power intervals, five times the three-node limit score is bounded by three times the weight. -/
theorem five_mul_three_limit_le_three_mul (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * uniformLimitScore N ω ≤ 3 * ω := by
  suffices (uniformLimitScore N ω : ℝ) ≤ 3 * ω / 5 by linarith
  refine uniform_limit_le_of_score_bound N ω (c := 6) fun e f g hfg ↦ ?_
  have hL := uniform_weight_le_prime_pow_mul p ω e
  rcases three_score_bound_or_frobenius (realizeFiltration p ω e) h3 hfg with h5 | ⟨j, hj, hs⟩
  · rify at h5
    linarith
  · rify at hj hs
    have hpe := prime_pow_real_pos (p := p) e
    have h2 : (p : ℝ) ^ e * ω < realizeFiltration p ω e + 2 := (wt_le_and_lt_add_two (fun _ ↦ ω) e default).2
    by_contra hc
    refine h ((j : ℤ) - e) ?_
    rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
      ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
    grind

/-- When the distinguished triple has positive limit score, the limiting map sends six to six or two. -/
theorem uniform_limit_map_six_cases (hp : 7 ≤ p) (h : 0 < uniformLimitScore (projectiveTestNodes p) ω) :
    uniformLimitMap (projectiveTestNodes p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      uniformLimitMap (projectiveTestNodes p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨f, g, hfg⟩ := exists_maximizer_sequence (fun _ ↦ ω) (projectiveTestNodes p)
  obtain ⟨ht, hm⟩ := maximizer_limit_spec _ _ f g hfg
  obtain ⟨e, he, hM⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (hm h)).exists
  unfold uniformLimitMap
  rw [← hM]
  exact positive_map_six_eq_six_or_two hp (a := realizeFiltration p ω e) (even_two_mul _) (hfg e).1 (by exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_real_pos e)).1 he)


end

section
open Filter
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] (M : RankedSubspaceSystem.{0} K)
/-- The type of singleton-indexed subspaces of the ranked subspace system. -/
abbrev DigitSubspace := M.Sub Unit
/-- The type of real filtrations on the singleton subspace lattice of a ranked subspace system. -/
abbrev DigitFiltration := ValuedFiltration (DigitSubspace M)
variable {M}
theorem rows_ne_r6 {v w : OnePoint K} (h : v ≠ w) :
    projectiveChartMatrix v 0 0 * projectiveChartMatrix w 0 1 ≠ projectiveChartMatrix v 0 1 * projectiveChartMatrix w 0 0 := by
  cases v <;> cases w <;> simp_all [projectiveChartMatrix, eq_comm]
/-- Distinct projective nodes give nonproportional first rows in their coordinate matrices. -/
theorem node_first_rows_pairwise_independent (N : Finset (OnePoint K)) : Pairwise fun v w ↦
    projectiveChartMatrix (N.equivFin.symm v).1 0 0 * projectiveChartMatrix (N.equivFin.symm w).1 0 1 ≠
      projectiveChartMatrix (N.equivFin.symm v).1 0 1 * projectiveChartMatrix (N.equivFin.symm w).1 0 0 := fun _ _ h ↦ rows_ne_r6 (by simp_all)
/-- The divisor data assembled from a finite set of projective nodes and their uniformly rounded filtrations. -/
def nodeDivisorData (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (R : ℕ) : DivisorFiltrationData M N.card where
  g v := projectiveChartMatrix (N.equivFin.symm v).1
  det v := by rw [projective_chart_det_eq_one]
              simp
  pairwise_distinct_directions := node_first_rows_pairwise_independent N
  z v := truncateToIntegralFiltration R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := truncate_to_integral_is_bounded R _
variable [Infinite K]
/-- The fiber filtration obtained from divisor data with a common integral rounding radius. -/
def roundedConv (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (R : ℕ) (s : OnePoint K) : DigitFiltration M :=
  (nodeDivisorData N z R).divisorFiltration.evaluationFiber (toRealCoordinates s)
open Classical in
/-- The rounded divisor data obtained by transporting nodes and scaling their filtrations at a specified level. -/
def scaledDivisorData (Λ : IsAdmissibleReindexing K) (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (f : ℕ) : DivisorFiltrationData M (N.image (Λ.inverseIterate f)).card :=
  nodeDivisorData (N.image (Λ.inverseIterate f)) (fun v ↦ Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
/-- The normalized fiber evaluation of scaled divisor data at the transported projective point. -/
def convApprox (Λ : IsAdmissibleReindexing K) (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (s : OnePoint K) (f : ℕ) : DigitFiltration M :=
  (Λ.Q f)⁻¹ • (scaledDivisorData Λ N z f).divisorFiltration.evaluationFiber (toRealCoordinates (Λ.inverseIterate f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev inverseIterate (e : ℕ) : OnePoint K → OnePoint K := (IsAdmissibleReindexing.frobeniusAction K p).inverseIterate e
/-- The limiting projective convolution of a finite family of filtrations under normalized Frobenius approximation. -/
def projectiveConv (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (s : OnePoint K) : DigitFiltration M :=
  haveI : Nonempty (DigitFiltration M) := ⟨0⟩
  limUnder atTop (convApprox (IsAdmissibleReindexing.frobeniusAction K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem prime_point_map_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := Option.map_injective (algebraMap (ZMod p) K).injective
/-- The embedding of projective points over the prime field into projective points over the ambient field. -/
def primePointEmbedding [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), prime_point_map_injective p⟩

end

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.IndexedConvolution
section
open Filter
open scoped NNReal
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k k' : ℕ}

/-- The divisor data of injectively indexed projective points equipped with uniformly rounded filtrations. -/
def indexedDivisorData (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (R : ℕ) : DivisorFiltrationData M k where
  g v := projectiveChartMatrix (nd v)
  det v := by simp [projective_chart_det_eq_one]
  pairwise_distinct_directions _ _ h := rows_ne_r6 (nd.injective.ne h)
  z v := truncateToIntegralFiltration R (y v)
  R _ := R
  int _ := truncate_to_integral_is_bounded _ _

theorem indexed_divisor_factor_at_node (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (R : ℕ) (v : Fin k) :
    (indexedDivisorData nd y R).windowLogLinearForm v (toRealCoordinates (nd v)) = 0 := (chart_row_eval_eq_zero_iff _ _).2 rfl

/-- The distinct first-row condition makes any choice of corresponding projective zeros injective. -/
theorem node_injective_of_factor_zero (D : DivisorFiltrationData M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) :
    Function.Injective nd := FiltrationDegreeObjectives.node_injective_of_factor_zero D hg


variable [Infinite K]

/-- Extending divisor data by zero filtrations and scaling a nonzero evaluation representative leaves the fiber unchanged. -/
theorem fiber_eq_of_zero_extension (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) (hg' : ∀ v, D'.windowLogLinearForm (e v) (toRealCoordinates (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (s : OnePoint K) :
      D'.divisorFiltration.evaluationFiber (toRealCoordinates s) = D.divisorFiltration.evaluationFiber (toRealCoordinates s) := by
  simpa using generated_fiber_shift_of_embedding D D' e (fun _ ↦ 0) (fun v ↦ by
      obtain ⟨c, hc⟩ := FiltrationDegreeObjectives.exists_smul_first_row_of_point_root D (hg v)
      obtain ⟨d, hd⟩ := FiltrationDegreeObjectives.exists_smul_first_row_of_point_root D' (hg' v)
      have hne : c ≠ 0 := fun h ↦ D.det v (Matrix.det_eq_zero_of_row_eq_zero 0 (by simp [hc, h]))
      exact ⟨d / c, by rw [hc, hd, smul_smul, div_mul_cancel₀ _ hne]⟩)
    (fun v ↦ by simp [hz v]) h0 (toRealCoordinates s) 1 one_ne_zero

/-- The rounded divisor fiber for an injectively indexed family of projective nodes. -/
def indexedRoundConv (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (R : ℕ) (s : OnePoint K) : DigitFiltration M := (indexedDivisorData nd y R).divisorFiltration.evaluationFiber (toRealCoordinates s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → DigitFiltration M) (R R' : ℕ) (s : OnePoint K)

/-- Divisor data with the specified points and rounded filtrations give the canonical indexed rounded convolution. -/
theorem divisor_fiber_eq_indexed_round_conv (D : DivisorFiltrationData M k) (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) (hz : ∀ v, D.z v = truncateToIntegralFiltration R (y v)) :
    D.divisorFiltration.evaluationFiber (toRealCoordinates s) = indexedRoundConv nd y R s := fiber_eq_of_zero_extension _ D (.refl _) (indexed_divisor_factor_at_node nd y R) hg hz
    (fun w hw ↦ False.elim (hw ⟨w, rfl⟩)) s

/-- Reindexing by an embedding and adding zero inputs preserves the indexed rounded convolution. -/
theorem indexed_round_conv_zero_extension {targetNodes : Fin k' ↪ OnePoint K} {y' : Fin k' → DigitFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, targetNodes (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : indexedRoundConv targetNodes y' R s = indexedRoundConv nd y R s := fiber_eq_of_zero_extension _ _ e (indexed_divisor_factor_at_node nd y R)
    (fun v ↦ hn v ▸ indexed_divisor_factor_at_node targetNodes y' R (e v)) (fun v ↦ by simp [indexedDivisorData, hy v])
    (fun w hw ↦ by simp [indexedDivisorData, h0 w hw, (IsBoundedIntegralFiltration.inducedConstruction.mono R.zero_le).truncateToIntegralFiltration]) s

/-- The sum of the rounded input pairings with a fixed filtration is bounded by the convolution pairing. -/
theorem sum_pairing_le_indexed_round_conv (u : DigitFiltration M) : ∑ v, conePairing (truncateToIntegralFiltration R (y v)) u ≤ conePairing (indexedRoundConv nd y R s) u := sum_pairing_le_pairing (indexedDivisorData nd y R) (toRealCoordinates s) (projective_coordinates_ne_zero s) u

/-- The degree of the indexed rounded convolution is the sum of the rounded input degrees. -/
theorem degree_indexed_round_conv : (indexedRoundConv nd y R s).slopeMoment = ∑ v, (truncateToIntegralFiltration R (y v)).slopeMoment := (indexedDivisorData nd y R).generated_fiber_mean_eq_sum (projective_coordinates_ne_zero s)

/-- The step ranks of an indexed rounded convolution are independent of the evaluation point. -/
theorem indexed_round_conv_step_rank_eq (s' : OnePoint K) (a : ℝ) : val ((indexedRoundConv nd y R s).step a) = val ((indexedRoundConv nd y R s').step a) := (SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ (projective_coordinates_ne_zero s)).trans (SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ (projective_coordinates_ne_zero s')).symm

theorem indexed_round_conv_mono (h : ∀ v, y v ≤ y' v) : indexedRoundConv nd y R s ≤ indexedRoundConv nd y' R s := fun a ↦ SaturatedGradedFamily.evaluation_fiber_mono (generated_step_mono_inputs (indexedDivisorData nd y R) (indexedDivisorData nd y' R) rfl (fun v a ↦ ValuedFiltration.filtration_truncate_mono _ (h v) _) a) _

/-- Compatible integer shifts of the rounded inputs shift their convolution by the sum of those integers. -/
theorem indexed_round_conv_shift (q : Fin k → ℤ) (h : ∀ v, truncateToIntegralFiltration R' (y' v) = (truncateToIntegralFiltration R (y v)).translateLevels (q v)) :
    indexedRoundConv nd y' R' s = (indexedRoundConv nd y R s).translateLevels (∑ v, q v : ℤ) := by
  simpa [indexedRoundConv] using generated_fiber_shift_of_embedding (indexedDivisorData nd y R) (indexedDivisorData nd y' R') (.refl _) q (fun v ↦ ⟨1, (one_smul K _).symm⟩) h
    (fun w hw ↦ absurd ⟨w, rfl⟩ hw) (toRealCoordinates s) 1 one_ne_zero

open RankedSubspaceSystem in
/-- Rank-preserving subspace homomorphisms commute with the indexed rounded convolution. -/
theorem indexed_round_conv_map_hom {M' : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := M') (φ.app Unit A) = subspaceRank A) :
    indexedRoundConv nd (fun v ↦ mapFiltration φ hφ (y v)) R s = mapFiltration φ hφ (indexedRoundConv nd y R s) :=
  generated_fiber_map_eq φ hφ (indexedDivisorData nd y R) (indexedDivisorData nd (fun v ↦ mapFiltration φ hφ (y v)) R) rfl
    (fun v ↦ by simp [indexedDivisorData, truncateToIntegralFiltration, ← map_filtration_truncate]
                rfl) (toRealCoordinates s)

/-- The rounded convolution at two distinct nodes is the box sum of the two rounded inputs. -/
theorem indexed_round_conv_fin_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → DigitFiltration M) :
    indexedRoundConv nd y R s = truncateToIntegralFiltration R (y 0) ⊞₂ truncateToIntegralFiltration R (y 1) :=
  generated_fiber_two_eq_box (indexedDivisorData nd y R) (toRealCoordinates s) (projective_coordinates_ne_zero s)

theorem indexed_round_conv_fin_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → DigitFiltration M) : indexedRoundConv nd y R s = truncateToIntegralFiltration R (y 0) := generated_fiber_one_eq_input (indexedDivisorData nd y R) (toRealCoordinates s) (projective_coordinates_ne_zero s)

def move (D : DivisorFiltrationData M k) (γ : GL (Fin 2) K) : DivisorFiltrationData M k where
  g v := D.g v * γ
  det v := by simpa using mul_ne_zero (D.det v) γ.det_ne_zero
  pairwise_distinct_directions v w h e := D.pairwise_distinct_directions h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

/-- Simultaneously transforming the nodes and evaluation point by a projective coordinate change preserves the rounded convolution. -/
theorem indexed_round_conv_gl_action [DecidableEq K] (γ : GL (Fin 2) K) {targetNodes : Fin k ↪ OnePoint K} (h : ∀ v, targetNodes v = γ • nd v) :
    indexedRoundConv targetNodes y R (γ • s) = indexedRoundConv nd y R s := by
  have hE (v) : (move (indexedDivisorData targetNodes y R) γ).windowLogLinearForm v (toRealCoordinates (nd v)) = 0 := by
    obtain ⟨c, -, hc⟩ := exists_nonzero_smul_projective_action γ (nd v)
    simp [Prod.ext_iff] at hc
    have statusFlagWeight := (chart_row_eval_eq_zero_iff (targetNodes v) _).2 rfl
    simp [DivisorFiltrationData.windowLogLinearForm, move, indexedDivisorData, Matrix.mul_apply]
    grind
  obtain ⟨c, hc₀, hc⟩ := exists_nonzero_smul_projective_action γ s
  rw [← divisor_fiber_eq_indexed_round_conv nd y R s _ hE (fun _ ↦ rfl),
    generated_fiber_change_coordinates _ (move (indexedDivisorData targetNodes y R) γ) γ γ.det_ne_zero (fun _ ↦ rfl) rfl, hc]
  exact ValuedFiltration.ext (funext fun _ ↦ (SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ _ hc₀).symm)

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => IsAdmissibleReindexing.frobeniusAction K p

theorem projective_coordinates_up_one (e : ℕ) (s : OnePoint K) :
    ((toRealCoordinates s).1 ^ p ^ e, (toRealCoordinates s).2 ^ p ^ e) = toRealCoordinates ((Λ).up e s) ∧
      ∀ i, projectiveChartMatrix ((Λ).up e s) 0 i = projectiveChartMatrix s 0 i ^ p ^ e := by
  have h : (Λ).up e = OnePoint.map (iterateFrobenius K p e) :=
    congrArg OnePoint.map (funext (iterate_frobenius (R := K) p e))
  rw [h]
  have E (x : K) : x ^ p ^ e = iterateFrobenius K p e x := rfl
  simp only [E]
  cases s <;> refine ⟨by simp [toRealCoordinates], fun i ↦ ?_⟩ <;>
    fin_cases i <;> simp [projectiveChartMatrix]

/-- Frobenius transport of nodes and scaling of rounded inputs give the corresponding scaled rounded convolution. -/
theorem indexed_round_conv_frobenius (e : ℕ) {targetNodes : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (Λ).up e (targetNodes v))
    (hz : ∀ v, truncateToIntegralFiltration R' (y' v) = (p : ℝ≥0) ^ e • truncateToIntegralFiltration R (y v)) :
    indexedRoundConv targetNodes y' R' s = (p : ℝ≥0) ^ e • indexedRoundConv nd y R ((Λ).up e s) := by
  unfold indexedRoundConv
  rw [← (projective_coordinates_up_one p e s).1]
  exact frobeniusAction p e (indexedDivisorData nd y R) (indexedDivisorData targetNodes y' R') (toRealCoordinates s) (projective_coordinates_ne_zero s)
    (fun v i ↦ (congrArg (fun t ↦ projectiveChartMatrix t 0 i) (h v)).trans ((projective_coordinates_up_one p e (targetNodes v)).2 i)) hz

end

section
open Filter Topology
open scoped NNReal
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

section IsFrameOrthogonal
variable (Λ : IsAdmissibleReindexing K)

theorem level_scale_ne_zero (f : ℕ) : Λ.Q f ≠ 0 := (Λ.frobenius_Q_pos f).ne'
theorem level_scale_smul_inv_smul (f : ℕ) (x : DigitFiltration M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (level_scale_ne_zero Λ f) x
theorem level_scale_add (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  grind [IsAdmissibleReindexing.Q]

theorem down_add_levels (f e : ℕ) (s : OnePoint K) : Λ.inverseIterate (f + e) s = Λ.inverseIterate f (Λ.inverseIterate e s) := by
  simp [IsAdmissibleReindexing.inverseIterate, Function.iterate_add, OnePoint.map_comp]

/-- The embedding of projective points induced by the inverse level transport. -/
def downEmbedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.inverseIterate f, Function.LeftInverse.injective (Λ.up_apply_inverse_iterate
    f)⟩

def indexedStep (f : ℕ) (x : DigitFiltration M) : DigitFiltration M := (Λ.Q f)⁻¹ • truncateToIntegralFiltration (f * Λ.q ^ f) (Λ.Q f • x)

/-- Every indexed filtration becomes integral within the specified radius after multiplication by the level scale. -/
def IsScaledIntegral (f : ℕ) (w : Fin k → DigitFiltration M) (R : ℕ) : Prop := ∀ v, IsBoundedIntegralFiltration (Λ.Q f • w v) R

theorem scaled_round_is_integral (f : ℕ) (y : Fin k → DigitFiltration M) : IsScaledIntegral Λ f (fun v ↦ indexedStep Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [indexedStep, level_scale_smul_inv_smul] using truncate_to_integral_is_bounded _ (Λ.Q f • y v)

variable {Λ} in
theorem IsScaledIntegral.lift {f R : ℕ} {w : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (e : ℕ) : IsScaledIntegral Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [level_scale_add, mul_smul]
  exact (h v).smul (Λ.q ^ e)

/-- The scaled rounding error is bounded by a mesh contribution and the distance to truncation. -/
theorem dist_scaled_round_le (f : ℕ) (x : DigitFiltration M) : dist x (indexedStep Λ f x) ≤ √M.totalValuation / Λ.Q f + dist x (x.truncateRange f) := by
  have hQ := level_scale_ne_zero Λ f
  rw [add_comm, indexedStep, truncateToIntegralFiltration,
    show ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f by simp [IsAdmissibleReindexing.Q, mul_comm],
    ValuedFiltration.truncate_smul_mul_eq hQ]
  refine (dist_triangle x (x.truncateRange f) _).trans (add_le_add_right ?_ _)
  nth_rw 1 [← inv_smul_smul₀ hQ (x.truncateRange f)]
  rw [dist_smul_eq_mul_dist, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val one_pos _).trans_eq (one_mul _)

variable [Infinite K]

/-- The indexed rounded convolution after transporting the nodes and normalizing the scaled filtrations. -/
def scaledConv (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → DigitFiltration M) (R : ℕ) (s : OnePoint K) : DigitFiltration M :=
  (Λ.Q f)⁻¹ • indexedRoundConv (nd.trans (downEmbedding Λ f)) (fun v ↦ Λ.Q f • w v) R (Λ.inverseIterate f s)

/-- The normalized indexed convolution approximation with radius determined by the level and its scaling factor. -/
def indexedConvApprox (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (s : OnePoint K) (f : ℕ) : DigitFiltration M :=
  scaledConv Λ f nd y (f * Λ.q ^ f) s

theorem indexed_conv_approx_eq_scaled_conv (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (s : OnePoint K) (f : ℕ) :
    indexedConvApprox Λ nd y s f = scaledConv Λ f nd (fun v ↦ indexedStep Λ f (y v)) (f * Λ.q ^ f) s := by
  unfold indexedConvApprox scaledConv
  apply congrArg ((Λ.Q f)⁻¹ • ·)
  symm
  apply divisor_fiber_eq_indexed_round_conv
  · exact indexed_divisor_factor_at_node _ _ _
  · intro v
    simpa only [indexedDivisorData, indexedStep, level_scale_smul_inv_smul] using
      (truncate_to_integral_is_bounded _ (Λ.Q f • y v)).truncateToIntegralFiltration

end IsFrameOrthogonal

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => IsAdmissibleReindexing.frobeniusAction K p

omit [Infinite K] in
theorem frobenius_scale_eq_prime_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [IsAdmissibleReindexing.Q, IsAdmissibleReindexing.frobeniusAction]

omit [Infinite K] in
theorem tendsto_frobenius_scale_atTop : Tendsto (fun f ↦ ((Λ).Q f : ℝ)) atTop atTop := by
  simp [frobenius_scale_eq_prime_pow, NNReal.coe_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
/-- Normalized rounding at increasing prime power levels converges to the original filtration. -/
theorem tendsto_scaled_round (x : DigitFiltration M) : Tendsto (fun f ↦ indexedStep Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun f ↦ (dist_comm _ _).trans_le (dist_scaled_round_le _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.totalValuation)).div_atTop (tendsto_frobenius_scale_atTop (K := K) p)
    |>.add (ValuedFiltration.tendsto_dist_truncate_nat x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → DigitFiltration M) (s : OnePoint K)
variable {p}

/-- Increasing the approximation level and scaling the radius accordingly preserves the convolution of integral data. -/
theorem scaled_conv_lift_level {f R : ℕ} {w : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (e : ℕ) :
    scaledConv Λ (f + e) nd w (p ^ e * R) s = scaledConv Λ f nd w R s := by
  have hup x : (Λ).up e ((Λ).inverseIterate (f + e) x) = (Λ).inverseIterate f x := by
    rw [add_comm f e, down_add_levels, IsAdmissibleReindexing.up_apply_inverse_iterate]
  have hQ := frobenius_scale_eq_prime_pow (K := K) p e
  simp [scaledConv]
  rw [indexed_round_conv_frobenius (nd.trans (downEmbedding Λ f)) (fun v ↦ (Λ).Q f • w v) _ R _ _ p e
      (targetNodes := nd.trans (downEmbedding Λ (f + e))) fun v ↦ (hup (nd v)).symm,
    hup, level_scale_add, ← hQ, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (level_scale_ne_zero _ e)]
  intro v
  change truncateToIntegralFiltration ((Λ).q ^ e * R) _ = _
  rw [(h.lift e v).truncateToIntegralFiltration, (h v).truncateToIntegralFiltration, level_scale_add, hQ, mul_smul]

/-- The distance between scaled convolutions at arbitrary integral levels is bounded by the sum of their input distances. -/
theorem dist_scaled_conv_le {f f' R R' : ℕ} {w w' : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (h' : IsScaledIntegral Λ f' w' R') :
    dist (scaledConv Λ f nd w R s) (scaledConv Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← scaled_conv_lift_level nd s h f', ← scaled_conv_lift_level nd s h' f, add_comm f' f]
  have h₁ : IsScaledIntegral Λ (f + f') w (p ^ f' * R) := h.lift f'
  have h₂ : IsScaledIntegral Λ (f + f') w' (p ^ f * R') := add_comm f' f ▸ h'.lift f
  simp [scaledConv, indexedRoundConv]
  rw [dist_smul_eq_mul_dist, NNReal.coe_inv]
  grw [dist_generated_fibers_le_sum]
  all_goals first
    | rfl
    | exact projective_coordinates_ne_zero _
    | simp [indexedDivisorData, mul_sum, (h₁ _).truncateToIntegralFiltration, (h₂ _).truncateToIntegralFiltration,
        dist_smul_eq_mul_dist, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (level_scale_ne_zero _ (f + f')))]

/-- The distance between approximations at different levels is bounded by the sum of their input approximation distances. -/
theorem dist_indexed_conv_approx_le (f f' : ℕ) :
    dist (indexedConvApprox Λ nd y s f) (indexedConvApprox Λ nd y' s f') ≤ ∑ v, dist (indexedStep Λ f (y v)) (indexedStep Λ f' (y' v)) := by
  simp only [indexed_conv_approx_eq_scaled_conv]
  exact dist_scaled_conv_le nd s (scaled_round_is_integral _ f y) (scaled_round_is_integral _ f' y')

variable (p) in
/-- The limiting normalized convolution for an injectively indexed finite family of projective nodes. -/
def indexedConv : DigitFiltration M :=
  haveI : Nonempty (DigitFiltration M) := ⟨0⟩
  limUnder atTop (indexedConvApprox Λ nd y s)

variable (p) in
/-- The indexed Frobenius approximations converge to the indexed projective convolution. -/
theorem tendsto_indexed_conv_approx : Tendsto (indexedConvApprox Λ nd y s) atTop (𝓝 (indexedConv p nd y s)) := by
  refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
  rw [← prod_atTop_atTop_eq]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_indexed_conv_approx_le nd y y s n.1 n.2) ?_
  simpa using tendsto_finsetSum univ fun v _ ↦ ((tendsto_scaled_round p (y v)).comp tendsto_fst).dist
    ((tendsto_scaled_round p (y v)).comp tendsto_snd)

/-- The limiting indexed convolution equals its finite scaled evaluation whenever the inputs are integral at that level. -/
theorem indexed_conv_eq_scaled_of_integral {f R : ℕ} {w : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w
    R) : indexedConv p nd w s = scaledConv Λ f nd w R s :=
  dist_le_zero.1 ((le_of_tendsto_of_tendsto' ((tendsto_indexed_conv_approx p nd w s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ ↦ (tendsto_scaled_round p (w v)).dist (tendsto_const_nhds (x := w v))) fun g ↦ by
      rw [indexed_conv_approx_eq_scaled_conv]
      exact dist_scaled_conv_le nd s (scaled_round_is_integral _ g w) h).trans_eq (by simp))

variable (p)

/-- The indexed convolution is Lipschitz with respect to the sum of the input distances. -/
theorem dist_indexed_conv_le : dist (indexedConv p nd y s) (indexedConv p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_indexed_conv_approx p nd y s).dist (tendsto_indexed_conv_approx p nd y' s))
    (tendsto_finsetSum _ fun v _ ↦ (tendsto_scaled_round p (y v)).dist (tendsto_scaled_round p (y' v)))
    fun f ↦ dist_indexed_conv_approx_le nd y y' s f f

/-- Coordinatewise convergence of finitely many inputs implies convergence of their indexed convolution. -/
theorem tendsto_indexed_conv {α : Type*} {l : Filter α} {w : α → Fin k → DigitFiltration M} {y : Fin k → DigitFiltration M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n ↦ indexedConv p nd (w n) s) l (𝓝 (indexedConv p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_indexed_conv_le p nd (w n) y s) ?_
  simpa using tendsto_finsetSum univ fun v _ ↦ tendsto_iff_dist_tendsto_zero.1 (h v)

end

end Shukta.DigitFiltrations.IndexedConvolution
end
end
end
end
