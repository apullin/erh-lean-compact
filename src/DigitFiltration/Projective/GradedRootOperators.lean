module

public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems
public import Filtration.Partition.EntropyInputs
public import DigitFiltration.Projective.ProjectionGradings
public import DigitFiltration.Projective.RealizationOperations
public import RankedSubspace.Tensor.IntervalMaps

/-! Develops graded root expansions and special linear filtration orbits alongside projective polynomial scores and multiplicity bounds. -/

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

theorem zero_endomorphism_image : endomorphismImageTop (0 : M.admissibleEndomorphismAlgebra) = ⊥ := endomorphism_image_eq_bot_iff.2 rfl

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

open Finset in
/-- A product of two endomorphisms is the sum of the contributions from the middle grades supporting both factors. -/
theorem mul_eq_sum_grade_blocks s (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm ↦
    (h m hm).elim (fun h ↦ by rw [h, zero_mul]) fun h ↦ by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine endomorphism_eq_zero_of_rank_tendsto G.tendsto_rank_one_sub_sum_projections ((eventually_ge_atTop s).mono fun t ht ↦ ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [sum_subset ht fun m _ hm ↦ zero m hm, mul_sub, sub_mul, mul_one, mul_sum, sum_mul]
  exact this ▸ (RankedSubspaceSystem.endomorphism_rank_mul_le_factors _ _).1.trans (RankedSubspaceSystem.endomorphism_rank_mul_le_factors _ _).2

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
theorem image_grade_span_eq_iSup (f : M.admissibleEndomorphismAlgebra) (s : Set ℤ) : (G.shiftedMeet s).endomorphismImage f = ⨆ l ∈ s, endomorphismImageTop (f * G.π l) := by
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


theorem grade_scalar_stabilizes_grade_span (φ : ℤ → K) s : Stab (G.gradeScalarEndomorphism φ) (G.shiftedMeet s) :=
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
theorem coeff_eq_zero_of_eval_sum_eq_zero [Infinite K] {V} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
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
  deg i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.upper_coeff_shifts_projection (i - l) l
  unitPaddedProduct α i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.upper_root_block_eq_power_smul α (i - l) l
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
  have h2 := h.unitPaddedProduct β (i + ε * l) (n - l)
  rw [← e] at h2
  calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
      = (G.π i * u α * G.π (i + ε * l)) * (G.π (i + ε * l) * u β * G.π (i + ε * n)) := by
        conv_lhs => rw [← G.idem (i + ε * l)]
        simp only [mul_assoc]
    _ = _ := by
      rw [h.unitPaddedProduct, h2, smul_mul_smul_comm, mul_assoc (U l), ← mul_assoc (G.π _), h.deg, ← e,
        mul_assoc (U _), G.idem]
      simp only [mul_assoc]

open Finset in
theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := G.endomorphism_ext_mul_grade_right fun b ↦ by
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
theorem iSup_root_image_grade_blocks (s : Set ℤ) :
    ⨆ i, ((G.shiftedMeet s).endomorphismImage (u 1)).endomorphismImage (G.π i) = ⨆ l ∈ s, ⨆ m, endomorphismImageTop (U m * G.π l) := by
  simp only [G.image_grade_span_eq_iSup, RankedSubspaceSystem.endomorphism_image_iSup, ← endomorphism_image_mul_eq, ← mul_assoc]
  refine le_antisymm (iSup_le fun i ↦ iSup₂_le fun l hl ↦ ?_)
    (iSup₂_le fun l hl ↦ iSup_le fun k ↦ ?_)
  · rcases h.cases i l with hGradeOrdering | ⟨k, rfl⟩
    · simp [h.off 1 i _ hGradeOrdering, zero_endomorphism_image]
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
    · rw [mul_zero, zero_endomorphism_image]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (Sub.endomorphism_image_smul_le _ _ ⊤).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end HasSignedRootExpansion
open Matrix

/-- An integer-indexed family of subspaces with the pointwise action of invertible endomorphisms. -/
def IntSubspaceFamily (M : RankedSubspaceSystem.{0} K) := ℤ → M.Sub Unit

instance : MulAction M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ (IntSubspaceFamily M) where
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

theorem tor_val_eq_diagonal c t : (G.tor c t).1 = G.gradeScalarEndomorphism fun i ↦ (t : K) ^ c i := rfl

theorem tor_mul_parameters c s t : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [tor_val_eq_diagonal, ← grade_scalar_endomorphism_mul, mul_zpow, Pi.mul_def]

theorem tor_add_weights c d t : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [tor_val_eq_diagonal, ← grade_scalar_endomorphism_mul, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem tor_smul_base_flag (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ G.grade_scalar_stabilizes_grade_span _ (.Ici i)

theorem tor_smul_opposite_flag (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.oppositeFlag = G.oppositeFlag :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ G.grade_scalar_stabilizes_grade_span _ (.Iio (-i))

variable {G} {n : M.admissibleEndomorphismAlgebraˣ}

open Set in
/-- An automorphism exchanging both flags carries grade b to grade negative b minus one. -/
theorem swap_mul_proj_eq_reflected_proj_mul (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mul_projection_eq_of_block_support (σ := fun b ↦ -b - 1) (fun a c hac ↦ ?_) (fun x y h ↦ by simp only at h; omega) b
  rcases lt_or_ge a (-c) with h | h
  · exact (G.image_grade_span_le_iff_blocks_zero (s := Iio (-(-c - 1))) (t := Ici (-c - 1))).1 (congrFun h₁ (-c - 1)).le a (by simp only [mem_Ici, not_le]; omega) c (by simp only [mem_Iio]; omega)
  · exact (G.image_grade_span_le_iff_blocks_zero (s := Ici c) (t := Iio (-c))).1 (congrFun h₀ c).le a (by simp only [mem_Iio, not_lt]; omega) c (by simp)

/-- Exchanging the flags intertwines torus actions with reflected integer weights. -/
theorem swap_mul_tor_eq_reflected_tor_mul (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) c t :
    n * G.tor c t = G.tor (fun i ↦ c (-i - 1)) t * n := by
  refine Units.ext (G.endomorphism_ext_mul_grade_right fun j ↦ ?_)
  simp only [Units.val_mul, tor_val_eq_diagonal, mul_assoc, grade_scalar_end_mul_projection, mul_smul_comm, swap_mul_proj_eq_reflected_proj_mul h₀ h₁]
  rw [← mul_assoc, grade_scalar_end_mul_projection, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end IntegerProjectionGrading

namespace GradedRootOperators
variable (S : GradedRootOperators M)
open IntegerProjectionGrading

/-- The invertible endomorphism associated with the first unipotent family. -/
def uUnit (α : K) := S.lower_root_has_signed_expansion.toActionUnit α
/-- The invertible endomorphism associated with the second unipotent family. -/
def vUnit (β : K) := S.upper_root_has_signed_expansion.toActionUnit β

theorem u_unit_add (α β : K) : S.uUnit (α + β) = S.uUnit α * S.uUnit β := Units.ext (S.lower_root_add α β)
theorem v_unit_add (α β : K) : S.vUnit (α + β) = S.vUnit α * S.vUnit β := Units.ext (S.upper_root_add α β)

/-- The torus conjugates the first unipotent subgroup by scalar multiplication. -/
theorem u_unit_mul_eq_tor_conj α (t : Kˣ) : S.uUnit (α * t) = (S.tor id t)⁻¹ * S.uUnit α * S.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.lower_root_has_signed_expansion.grade_scalar_mul_root_scaled (fun i l ↦ by simp [zpow_add₀ t.ne_zero]) α)

/-- The torus conjugates the second unipotent subgroup by inverse scalar multiplication. -/
theorem v_unit_mul_inv_eq_tor_conj β (t : Kˣ) : S.vUnit (β * (t : K)⁻¹) = (S.tor id t)⁻¹ * S.vUnit β * S.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.upper_root_has_signed_expansion.grade_scalar_mul_root_scaled (fun i l ↦ by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem v_is_unitriangular (β : K) : S.HasIdentityOnUpperGradeBlocks (S.v β) := fun a b hab ↦ by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.upper_root_block_eq_zero_of_lt β a b h, S.mul_eq_zero_of_ne a b h.ne]
  · rw [S.upper_root_has_signed_expansion.diagonalEmbedding, S.idem]

theorem u_unit_smul_opposite_flag (α : K) : S.uUnit α • S.oppositeFlag = S.oppositeFlag :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ (S.image_grade_span_le_iff_blocks_zero (s := .Iio (-i)) (t := .Iio (-i))).2 fun a ha b hb ↦ S.lower_root_block_eq_zero_of_lt α a b (by simp at ha hb; omega)

theorem v_unit_smul_base_flag (β : K) : S.vUnit β • S.w₀ = S.w₀ :=
  IntSubspaceFamily.smul_eq_self_of_stab fun i ↦ (S.image_grade_span_le_iff_blocks_zero (s := .Ici i) (t := .Ici i)).2 fun a ha b hb ↦ S.upper_root_block_eq_zero_of_lt β a b (by simp at ha hb; omega)

open Units in
/-- The two unipotent parametrizations agree at reciprocal nonzero parameters. -/
theorem u_smul_base_eq_v_inv_smul_opposite {s : K} (hs : s ≠ 0) : S.uUnit s • S.w₀ = S.vUnit s⁻¹ • S.oppositeFlag := by
  have hu := S.u_unit_mul_eq_tor_conj 1 (mk0 s hs)
  have hv := S.v_unit_mul_inv_eq_tor_conj 1 (mk0 s hs)
  rw [one_mul, val_mk0] at hu hv
  simp only [hu, hv, mul_smul, tor_smul_base_flag, tor_smul_opposite_flag]
  rw [show S.uUnit 1 • S.w₀ = S.vUnit 1 • S.oppositeFlag from funext S.join]

theorem v_smul_opposite_eq_u_inv_smul_base {s : K} (hs : s ≠ 0) : S.vUnit s • S.oppositeFlag = S.uUnit s⁻¹ • S.w₀ := by
  rw [S.u_smul_base_eq_v_inv_smul_opposite (inv_ne_zero hs), inv_inv]

theorem u_unit_smul_smul (α β : K) (w : IntSubspaceFamily M) : S.uUnit α • S.uUnit β • w = S.uUnit (α + β) • w := by
  rw [← mul_smul, ← S.u_unit_add]

theorem v_unit_smul_smul (α β : K) (w : IntSubspaceFamily M) : S.vUnit α • S.vUnit β • w = S.vUnit (α + β) • w := by
  rw [← mul_smul, ← S.v_unit_add]

theorem u_unit_zero_smul (w : IntSubspaceFamily M) : S.uUnit 0 • w = w := by
  rw [show S.uUnit 0 = 1 from Units.ext S.lower_root_has_signed_expansion.lower_root_zero_eq_one, one_smul]

theorem v_unit_zero_smul (w : IntSubspaceFamily M) : S.vUnit 0 • w = w := by
  rw [show S.vUnit 0 = 1 from Units.ext S.upper_root_has_signed_expansion.lower_root_zero_eq_one, one_smul]

theorem weyl_smul_base_flag {t : K} (ht : t ≠ 0) : rootDatumWeylElement S.uUnit S.vUnit t • S.w₀ = S.oppositeFlag := by
  rw [rootDatumWeylElement, mul_smul, mul_smul, S.u_smul_base_eq_v_inv_smul_opposite ht, S.v_unit_smul_smul, neg_add_cancel, S.v_unit_zero_smul, S.u_unit_smul_opposite_flag]

theorem weyl_smul_opposite_flag {t : K} (ht : t ≠ 0) : rootDatumWeylElement S.uUnit S.vUnit t • S.oppositeFlag = S.w₀ := by
  rw [rootDatumWeylElement, mul_smul, mul_smul, S.u_unit_smul_opposite_flag, S.v_smul_opposite_eq_u_inv_smul_base (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.u_unit_smul_smul, add_neg_cancel, S.u_unit_zero_smul]

/-- The Weyl element transforms the first unipotent parameter by negative division by its squared parameter. -/
theorem weyl_smul_u_smul_base_flag {t : K} (ht : t ≠ 0) a :
    rootDatumWeylElement S.uUnit S.vUnit t • S.uUnit a • S.w₀ = S.vUnit (-a / t ^ 2) • S.oppositeFlag := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.u_unit_zero_smul, S.weyl_smul_base_flag ht, neg_zero, zero_div, S.v_unit_zero_smul]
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
  have hs := swap_mul_tor_eq_reflected_tor_mul (S.weyl_smul_base_flag one_ne_zero) (S.weyl_smul_opposite_flag one_ne_zero) id t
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
    (a : K) : S.HasIdentityOnUpperGradeBlocks (n * S.uUnit a * n⁻¹).1 := fun i j hij ↦ by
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
theorem weyl_mul_u_unit {t : K} (ht : t ≠ 0) a :
    rootDatumWeylElement S.uUnit S.vUnit t * S.uUnit a = S.vUnit (-a / t ^ 2) * rootDatumWeylElement S.uUnit S.vUnit t := by
  have h₀ := S.weyl_smul_base_flag ht
  have fix : ((S.vUnit (-a / t ^ 2))⁻¹ * (rootDatumWeylElement S.uUnit S.vUnit t * S.uUnit a * (rootDatumWeylElement S.uUnit S.vUnit t)⁻¹)) • S.oppositeFlag =
      S.oppositeFlag := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.weyl_smul_u_smul_base_flag ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| HasIdentityOnUpperGradeBlocks.projector_eq_one_of_le_lower ((S.v_is_unitriangular (-(-a / t ^ 2))).mul (S.conj_u_unitriangular_of_swap h₀ (S.weyl_smul_opposite_flag ht) a))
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
theorem rank_lower_tail_neg_eq_upper_tail (i : ℤ) : subspaceRank (S.lowerGradeSubspace (-i)) = subspaceRank (S.upperGradeSubspace i) := by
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
  calc subspaceRank (S.tailEnvelope N) ≤ _ := subspace_rank_mono le
    _ ≤ subspaceRank (S.upperGradeSubspace N) + subspaceRank (S.lowerGradeSubspace (-N)) + (Ico (-N : ℤ) N).card * subspaceRank (S.upperGradeSubspace N) :=
      (subspace_rank_sup_le_add _ _).trans (add_le_add (subspace_rank_sup_le_add _ _) (rank_finset_sup_le_sum _ _ fun i ↦ (rank_endomorphism_image_le _ _).trans (rank_endomorphism_image_le _ _)))
    _ = _ := by rw [Int.card_Ico, S.rank_lower_tail_neg_eq_upper_tail, show ((N : ℤ) - -N).toNat = 2 * N by omega]; push_cast; ring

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
  obtain ⟨S, hS⟩ := interval_subspace_order_map_surjective ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((transportData ⊤ O le_top Unit).monotone le_top))

open Sub in
/-- The images of two subspaces are ordered precisely when the first lies in the join of the second and the kernel. -/
theorem quotient_subspace_le_iff {S T} : transportData ⊤ O le_top Unit S ≤ transportData ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h ↦ subspace_le_iff_coe_le.2 fun x hx ↦ ?_, fun h ↦ subspace_le_iff_coe_le.2 fun y hy ↦ ?_⟩
  · obtain ⟨t, ht, e⟩ := mem_quotient_subspace_iff.1 (subspace_le_iff_coe_le.1 h (mem_quotient_subspace_iff.2 ⟨x, hx, rfl⟩))
    have hxt : inducedValuation O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, quotient_projection_eq_zero_iff.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := mem_quotient_subspace_iff.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (subspace_le_iff_coe_le.1 h hx)
    refine mem_quotient_subspace_iff.2 ⟨t, ht, funext fun i ↦ ?_⟩
    rw [Pi.add_apply, map_add, (quotient_projection_eq_zero_iff (w := o i)).2 ho, add_zero]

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
  have h₁ := subspace_rank_nonneg (S ⊓ coordinateProduct fun _ : Unit ↦ O)
  have h₂ := strictMono_subspace_rank.monotone (inf_le_left : (S ⊓ coordinateProduct fun _ : Unit ↦ (⊤ : M.Sub Unit)) ≤ S)
  rw [rank_interval_order_map_eq]
  linarith

theorem exists_rank_preserving_extension {f : M.admissibleEndomorphismAlgebra} (hf : Stab f O) :
    ∃ g : (PolynomialFiltrations.subquotientSystem ⊤ O le_top).toSubspaceSystem.admissibleEndomorphismAlgebra, ∀ w, g.1 (inducedValuation O w) = inducedValuation O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ ↦ trivial
  let φ : Module.End K (PolynomialFiltrations.subquotientSystem ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx ↦ SubspaceSystem.Sub.subspace_le_iff_coe_le.1 hf (Sub.mem_endomorphism_image_iff.2 ⟨x.1, hx, rfl⟩)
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

theorem quotient_upper_tail (i : ℤ) : (G.descendToQuotient h).upperGradeSubspace i = transportData ⊤ O le_top Unit (G.upperGradeSubspace i) := by
  simp only [upperGradeSubspace, quotient_grade_proj, range_quotient_end, quotient_subspace_iSup]

theorem quotient_lower_tail (i : ℤ) : (G.descendToQuotient h).lowerGradeSubspace i = transportData ⊤ O le_top Unit (G.lowerGradeSubspace i) := by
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

theorem IsEndomorphismStable.stab_u_of_stable (h : S.IsEndomorphismStable T) (α : K) : Stab (S.u α) T :=
  S.lower_root_has_signed_expansion.partitionStabilizer h.1 (fun l ↦ (h.2 l).1) α

theorem IsEndomorphismStable.stab_v_of_stable (h : S.IsEndomorphismStable T) (β : K) : Stab (S.v β) T :=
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
  show Sub.endomorphismImage (quotientEndHom O (S.stabilizerRepresentation hρ (sl2ProjectiveSection s))) ((S.toIntegerProjectionGrading.descendToQuotient h.1).upperGradeSubspace _) = _
  rw [quotient_upper_tail, quotient_subspace_map_end]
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
  by_cases h : g 0 0 = 0
  · rw [show projectiveRatio (g 0 0) (g 1 0) = OnePoint.infty by simp [projectiveRatio, h]]
    simp [point_rep_infty_val, adjugate_fin_two, mul_apply, h]
  · rw [show projectiveRatio (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [projectiveRatio, h]]
    simp [point_rep_coe_val, adjugate_fin_two, mul_apply]
    field_simp
    ring

/-- Any two distinct projective points occur as the column directions of a special linear matrix. -/
theorem exists_sl2_with_column_points {s s'} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, projectiveRatio (g 0 0) (g 1 0) = s ∧ projectiveRatio (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [projectiveRatio]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨sl2LowerUnipotent a, by simp [projectiveRatio, sl2LowerUnipotent]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e ↦ h (by rw [e])
      exact ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, by simp [projectiveRatio], by simp [projectiveRatio, hab]; field_simp⟩

open ValuedFiltration in
theorem unit_act_indicator_of_stab {u} {T : M.Sub Unit} (h : Stab u.1 T) : unitFiltrationAction u (unitStep T) = unitStep T :=
  unit_filtration_action_eq_self fun a ↦ by
    rw [step_unit_step]
    split_ifs
    exacts [le_top, h, (SubspaceSystem.Sub.endomorphism_image_bot _).le]

open ValuedFiltration in
/-- Invertible endomorphisms preserve opposition of filtrations. -/
theorem opposite_unit_act u {x x' : M.F} (h : IsOppositeFiltration x x') : IsOppositeFiltration (unitFiltrationAction u x) (unitFiltrationAction u x') := by
  unfold IsOppositeFiltration at h ⊢
  rw [← unit_filtration_action_box, h, unitFiltrationAction, RankedSubspaceSystem.map_filtration_zero]

open ValuedFiltration in
/-- A unit stabilizing a subspace preserves the balance condition for a pair of filtrations on that subspace. -/
theorem balanced_unit_act_of_stab {u} {x x' : M.F} {T} (hT : Stab u.1 T)
    (h : IsSplitElement x x' T) : IsSplitElement (unitFiltrationAction u x) (unitFiltrationAction u x') T := by
  unfold IsSplitElement at h ⊢
  rw [← unit_act_indicator_of_stab hT, unit_action_preserves_pairing, unit_action_preserves_pairing]
  exact h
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

namespace SpecialLinearFiltrationAction
variable (S : SpecialLinearFiltrationAction M)
omit [Infinite K]

private theorem rho_lower_eq_u_unit (α : K) : S.ρ (sl2LowerUnipotent α) = S.uUnit α := Units.ext (S.rep_lower_unipotent_eq α)
private theorem rho_upper_eq_v_unit (β : K) : S.ρ (sl2UpperUnipotent β) = S.vUnit β := Units.ext (S.rep_upper_unipotent_eq β)
private theorem unit_act_base_of_fix_flag {u : M.admissibleEndomorphismAlgebraˣ} (h : u • S.w₀ = S.w₀) :
    unitFiltrationAction u S.gradingFiltration = S.gradingFiltration := unit_filtration_action_eq_self fun a ↦ (congrFun h ⌈a - 1 / 2⌉).le

/-- Every stable subspace is invariant under the full special linear representation. -/
theorem stab_rho_of_stable {T} (h : S.IsEndomorphismStable T) g :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ ↦ Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.trivialObject]) (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_)
    (sl2_root_groups_generate_of_local_ring (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, rho_lower_eq_u_unit, rho_upper_eq_v_unit]
    exacts [⟨h.stab_u_of_stable α, h.stab_u_of_stable (-α)⟩, ⟨h.stab_v_of_stable α, h.stab_v_of_stable (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem section_zero_eq_base : S.projectiveOrbitFiltration (0 : K) = S.toIntegerProjectionGrading.gradingFiltration :=
  (congrArg (unitFiltrationAction · _) (S.rho_lower_eq_u_unit 0)).trans (S.unit_act_base_of_fix_flag (S.u_unit_zero_smul _))

theorem section_infty_eq_opposite : S.projectiveOrbitFiltration OnePoint.infty = S.toIntegerProjectionGrading.w' := ValuedFiltration.ext (funext fun a ↦ by
  rw [projectiveOrbitFiltration, unit_filtration_action_step, point_rep_zero]
  simp only [rootDatumWeylElement, map_mul, rho_lower_eq_u_unit, rho_upper_eq_v_unit]
  exact congrFun (S.weyl_smul_base_flag one_ne_zero) _)

theorem section_one_step (a : ℝ) : (S.projectiveOrbitFiltration (1 : K)).step a = (S.toIntegerProjectionGrading.upperGradeSubspace ⌈a - 1 / 2⌉).endomorphismImage (S.u 1) := by
  rw [projectiveOrbitFiltration, unit_filtration_action_step]; exact congrArg (SubspaceSystem.Sub.endomorphismImage · _) (S.rep_lower_unipotent_eq 1)

/-- The action of a special linear matrix on the base filtration gives the section indexed by its first column. -/
theorem unit_act_base_eq_column_section (g : SpecialLinearGroup (Fin 2) K) :
    unitFiltrationAction (S.ρ g) S.toIntegerProjectionGrading.gradingFiltration = S.projectiveOrbitFiltration (projectiveRatio (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := exists_torus_mul_upper_of_triangular _ (point_rep_inv_mul_lower_left_zero g)
  have hd : S.ρ (sl2DiagonalTorus t) = S.tor (fun i ↦ -2 * i - 1) t := Units.ext (S.rep_diagonal_torus_eq t)
  conv_lhs => rw [← mul_inv_cancel_left (sl2ProjectiveSection (projectiveRatio (g 0 0) (g 1 0))) g, map_mul, unit_filtration_action_mul]
  rw [S.unit_act_base_of_fix_flag (by rw [hb, map_mul, mul_smul, rho_upper_eq_v_unit, S.v_unit_smul_base_flag, hd, IntegerProjectionGrading.tor_smul_base_flag]), projectiveOrbitFiltration]

private theorem exists_common_covering_system {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.projectiveOrbitFiltration s = unitFiltrationAction (S.ρ g) S.gradingFiltration ∧ S.projectiveOrbitFiltration s' = unitFiltrationAction (S.ρ g) S.w' := by
  obtain ⟨g, hs, hs'⟩ := exists_sl2_with_column_points h
  refine ⟨g, by rw [unit_act_base_eq_column_section, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * sl2ProjectiveSection OnePoint.infty
  have e : projectiveRatio (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', point_rep_infty_val, mul_apply, Fin.sum_univ_two]
  rw [← e, ← unit_act_base_eq_column_section, map_mul, unit_filtration_action_mul]; exact congrArg _ S.section_infty_eq_opposite

/-- Sections at distinct projective points are opposite filtrations. -/
theorem sections_opposite_of_ne {s s' : OnePoint K} (h : s ≠ s') : ValuedFiltration.IsOppositeFiltration (S.projectiveOrbitFiltration s) (S.projectiveOrbitFiltration s') := by
  obtain ⟨g, hs, hs'⟩ := S.exists_common_covering_system h
  rw [hs, hs']; exact opposite_unit_act _ S.grading_filtrations_are_opposite

/-- Distinct projective sections are balanced on every stable subspace. -/
theorem sections_balanced_of_stable {T} (hT : S.IsEndomorphismStable T) {s s'} (h : s ≠ s') :
    ValuedFiltration.IsSplitElement (S.projectiveOrbitFiltration s) (S.projectiveOrbitFiltration s') T := by
  obtain ⟨g, hs, hs'⟩ := S.exists_common_covering_system h
  rw [hs, hs']; exact balanced_unit_act_of_stab (S.stab_rho_of_stable hT g) ((S.is_split_element_iff_step_decomposition T).2 hT.1)

/-- A stable kernel containing both exterior tails yields a bounded quotient action preserving sections and stable subspaces. -/
theorem exists_bounded_quotient_action {O : M.Sub Unit} (hO : S.IsEndomorphismStable O) {n : ℕ} (h₁ : S.toIntegerProjectionGrading.upperGradeSubspace n ≤ O)
    (h₂ : S.toIntegerProjectionGrading.lowerGradeSubspace (-n) ≤ O) :
    ∃ S' : SpecialLinearFiltrationAction (subquotientSystem ⊤ O le_top), S'.toIntegerProjectionGrading.HasBoundedGradeSupport n ∧ (∀ s, S'.projectiveOrbitFiltration s = restrictFiltrationToInterval ⊤ O le_top (S.projectiveOrbitFiltration s)) ∧
      ∀ T, S.IsEndomorphismStable T → S'.IsEndomorphismStable (transportData ⊤ O le_top Unit T) :=
  ⟨S.descendToQuotient hO (S.stab_rho_of_stable hO), S.quotient_bounded_of_tails_le hO.1 h₁ h₂, S.quotient_section_eq_restrict hO (S.stab_rho_of_stable hO),
    fun _ hT ↦ GradedRootOperators.IsEndomorphismStable.descendToQuotient hO hT⟩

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

theorem natDegree_local_unit_poly_le (b : OnePoint k) (e : ℕ) : (localUnitPoly b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;> simp [localUnitPoly]

theorem local_expansion_unit_poly (b : OnePoint k) (e : ℕ) : localExpansion b e (localUnitPoly b e) = 1 := by
  induction b using OnePoint.rec <;> simp [localExpansion, localUnitPoly]

/-- The local expansion of a different point factor is coprime to the coordinate variable. -/
theorem coprime_X_local_factor_of_ne {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (localExpansion b' 1 (windowLogLinearForm b)) := by
  rw [prime_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec <;> induction b' using OnePoint.rec <;> simp_all [localExpansion, windowLogLinearForm, sub_eq_zero, eq_comm]

theorem vanishes_order_zero (b : OnePoint k) D q : VanishesToOrder b D 0 q := by
  simp [VanishesToOrder]

theorem vanishes_zero_poly (b : OnePoint k) D m : VanishesToOrder b D m (0 : k[X]) := by
  induction b using OnePoint.rec <;> simp [VanishesToOrder, localExpansion]

theorem VanishesToOrder.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : VanishesToOrder b D m q) (hm : m' ≤ m) :
    VanishesToOrder b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem VanishesToOrder.subtractProfiles {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b D m q) :
    VanishesToOrder b D m (p - q) := by
  rw [VanishesToOrder, local_expansion_sub]; exact dvd_sub hp hq

theorem VanishesToOrder.const_mul_closed {b : OnePoint k} {D m : ℕ} {q : k[X]} a (hq : VanishesToOrder b D m q) : VanishesToOrder b D m (C a * q) := by
  rw [VanishesToOrder, local_expansion_C_mul]; exact hq.mul_left _

theorem VanishesToOrder.mul {b : OnePoint k} {D E m m' : ℕ} {p q} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b E m' q) : VanishesToOrder b (D + E) (m + m') (p * q) := by
  rw [VanishesToOrder, local_expansion_mul b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem vanishes_point_factor_pow (b : OnePoint k) m : VanishesToOrder b m m (windowLogLinearForm b ^ m) := by
  rw [VanishesToOrder, local_expansion_linear_pow b (natDegree_point_factor_le_one b)]
  induction b using OnePoint.rec <;> simp [localExpansion, windowLogLinearForm]


theorem local_expansion_coe (c : k) D q : localExpansion (c : OnePoint k) D q = q.comp (X + C c) := rfl
private theorem comp_dvd_comp_of_dvd {p q : k[X]} r (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩
/-- For a nonzero polynomial within the degree bound, local divisibility is equivalent to the projective order inequality. -/
theorem vanishes_iff_le_order_of_ne_zero {b : OnePoint k} {D m} {q} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    VanishesToOrder b D m q ↔ m ≤ projectiveVanishingOrder b D q := by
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
    rw [VanishesToOrder, local_expansion_coe, projectiveVanishingOrder, OnePoint.elim_some, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := comp_dvd_comp_of_dvd (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := comp_dvd_comp_of_dvd (X + C c) H
      simpa [pow_comp] using h1

/-- Local vanishing is equivalent to the polynomial being zero or having sufficiently large projective order. -/
theorem vanishes_iff_zero_or_le_order {b} {D m} {q : k[X]} (hq : q.natDegree ≤ D) :
    VanishesToOrder b D m q ↔ q = 0 ∨ m ≤ projectiveVanishingOrder b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact vanishes_zero_poly b D m
  · simp only [h0, false_or]; exact vanishes_iff_le_order_of_ne_zero h0 hq

/-- Projective vanishing orders add under multiplication when the degree bounds are added. -/
theorem projective_order_mul (b : OnePoint k) {D E} {p q} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : projectiveVanishingOrder b (D + E) (p * q) = projectiveVanishingOrder b D p + projectiveVanishingOrder b E q := by
  induction b using OnePoint.rec <;>
    simp only [projectiveVanishingOrder, OnePoint.elim_infty, OnePoint.elim_some, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

/-- A scalar multiple of a polynomial of exact order m cancels the order m term of another polynomial. -/
theorem VanishesToOrder.exists_sub_scalar_raise_order {b : OnePoint k} {D m : ℕ} {p q} (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b D m q)
    (hp' : ¬ VanishesToOrder b D (m + 1) p) : ∃ a : k, VanishesToOrder b D (m + 1) (q - C a * p) := by
  obtain ⟨p', hpEq⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 := fun h ↦ hp' (by rw [VanishesToOrder, hpEq, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  rw [VanishesToOrder, local_expansion_sub, local_expansion_C_mul, hpEq, eq, pow_succ, mul_left_comm, ← mul_sub]
  exact mul_dvd_mul_left _ (X_dvd_iff.2 (by simp [div_mul_cancel₀ _ h0]))

/-- A nonzero polynomial vanishing to order m factors by the corresponding point factor with the remaining degree budget. -/
theorem VanishesToOrder.exists_point_factor_pow_mul {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : VanishesToOrder b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = windowLogLinearForm b ^ m * r := by
  have hm := (vanishes_iff_le_order_of_ne_zero h0 hq).1 h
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
theorem VanishesToOrder.cancel_other_point_factor {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : VanishesToOrder b' (m + e) m' (windowLogLinearForm b ^ m * r)) : VanishesToOrder b' e m' r := by
  rw [VanishesToOrder, local_expansion_mul b' (natDegree_point_factor_pow_le b m) hr, local_expansion_linear_pow b' (natDegree_point_factor_le_one b)] at h
  exact ((coprime_X_local_factor_of_ne hb).pow).dvd_of_dvd_mul_left h

/-- The product of projective point factors raised to the prescribed node multiplicities. -/
def nodeFactorProduct (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) := ∏ v ∈ N, windowLogLinearForm (b v) ^ m v

theorem node_factor_product_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : nodeFactorProduct m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ (point_factor_monic (b v)).ne_zero

theorem natDegree_node_factor_product_le (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (nodeFactorProduct m N b).natDegree ≤ ∑ v ∈ N, m v := le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ ↦ natDegree_point_factor_pow_le (b v) (m v))

theorem node_factor_product_double (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    nodeFactorProduct (fun v ↦ 2 * n v) N b = finiteNodeMultiplicityProduct n N b := by
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

/-- The node factor product vanishes to at least the prescribed multiplicity at every included node. -/
theorem node_factor_product_vanishes (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v} (statusFlagWeight : v ∈ N) :
    VanishesToOrder (b v) (∑ w ∈ N, m w) (m v) (nodeFactorProduct m N b) := by
  classical
  have h := VanishesToOrder.mul (natDegree_point_factor_pow_le (b v) (m v)) (natDegree_node_factor_product_le m (N.erase v) b) (vanishes_point_factor_pow (b v) (m v))
    (vanishes_order_zero (b v) _ (nodeFactorProduct m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m statusFlagWeight, nodeFactorProduct, Finset.mul_prod_erase N (fun w ↦ windowLogLinearForm (b w) ^ m w) statusFlagWeight] at h

/-- Simultaneous prescribed vanishing at distinct nodes gives a common product factor and a complementary degree bound. -/
theorem exists_node_factor_product_mul (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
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
