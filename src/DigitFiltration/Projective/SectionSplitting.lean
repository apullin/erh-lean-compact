module

public import DigitFiltration.Projective.GradedRootOperators
public import DigitFiltration.Projective.PolynomialSL2
public import PolynomialFiltration.GradedSaturation
public import PolynomialFiltration.DivisorGeneration
import Filtration.Valued.ConvolutionMoments
import Filtration.Valued.OppositePairings
public import PolynomialFiltration.GeneratedPairings
import RankedSubspace.ConstraintRealization
public import RankedSubspace.Tensor.IntervalMaps

/-! Constructs polynomial sections with prescribed node multiplicities and uses their determinant and degree bounds to characterize optimal projective directions. -/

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
def complementaryForm (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x


theorem line_form_mul_left (l : OnePoint k) (c x y : k[X]) : fiberEquationPolynomial l (c * x) (c * y) = c * fiberEquationPolynomial l x y := by
  induction l using OnePoint.rec <;> simp [fiberEquationPolynomial]
  ring

theorem line_form_sub (l : OnePoint k) (x y x' y' : k[X]) :
    fiberEquationPolynomial l (x - x') (y - y') = fiberEquationPolynomial l x y - fiberEquationPolynomial l x' y' := by
  induction l using OnePoint.rec <;> simp [fiberEquationPolynomial]
  ring

theorem natDegree_line_form_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (fiberEquationPolynomial l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · exact hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem natDegree_complementary_form_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (complementaryForm l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [complementaryForm]

/-- The determinant of two polynomial pairs can be expressed using a line form and its complementary coordinate. -/
theorem det_eq_complement_mul_line_form (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = complementaryForm l x y * fiberEquationPolynomial l x' y' - fiberEquationPolynomial l x y * complementaryForm l x' y' := by
  induction l using OnePoint.rec <;> simp [fiberEquationPolynomial, complementaryForm] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem even_section_iff_double_orders {n : ι → ℕ} : SatisfiesNodeMultiplicityBounds n N b l D x y ↔ SectionConstraints (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun v statusFlagWeight ↦ (vanishes_iff_zero_or_le_order (natDegree_line_form_le _ hx hy)).2 (h v statusFlagWeight)⟩,
    fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun v statusFlagWeight ↦ (vanishes_iff_zero_or_le_order (natDegree_line_form_le _ hx hy)).1 (h v statusFlagWeight)⟩⟩

/-- The degree bound for a section also bounds each of its associated line forms. -/
theorem SectionConstraints.line_form_degree_bound (h : SectionConstraints m N b l D x y) (v : ι) : (fiberEquationPolynomial (l v) x y).natDegree ≤ D :=
  natDegree_line_form_le _ h.first_degree_le h.second_degree_le

theorem SectionConstraints.mul {m' : ι → ℕ} (h : SectionConstraints m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, VanishesToOrder (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    SectionConstraints m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.first_degree_le, natDegree_mul_le_of_le hc h.second_degree_le, fun v statusFlagWeight ↦ by
    rw [line_form_mul_left]
    exact ((he v statusFlagWeight).mul hc (h.line_form_degree_bound v) (h.vanishes_at_nodes v statusFlagWeight)).mono (hm v statusFlagWeight)⟩

theorem SectionConstraints.const_mul_closed (h : SectionConstraints m N b l D x y) (a : k) : SectionConstraints m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.first_degree_le, (natDegree_C_mul_le _ _).trans h.second_degree_le, fun v statusFlagWeight ↦ by
    rw [line_form_mul_left]
    exact (h.vanishes_at_nodes v statusFlagWeight).const_mul_closed a⟩

theorem SectionConstraints.subtractProfiles (h : SectionConstraints m N b l D x y) (h' : SectionConstraints m N b l D x' y') : SectionConstraints m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.first_degree_le h'.first_degree_le), (natDegree_sub_le _ _).trans (max_le h.second_degree_le h'.second_degree_le),
    fun v statusFlagWeight ↦ by rw [line_form_sub]; exact (h.vanishes_at_nodes v statusFlagWeight).subtractProfiles (h'.vanishes_at_nodes v statusFlagWeight)⟩

/-- The nonzero determinant of two sections factors through the prescribed node product with a complementary degree bound. -/
theorem SectionConstraints.exists_det_factorization (hb : Set.InjOn b N) (h : SectionConstraints m N b l D x y) (h' : SectionConstraints m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = nodeFactorProduct m N b * r := by
  refine exists_node_factor_product_mul m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.first_degree_le h'.second_degree_le) (natDegree_mul_le_of_le h.second_degree_le h'.first_degree_le))) fun v statusFlagWeight ↦ ?_
  rw [det_eq_complement_mul_line_form (l v)]
  exact ((VanishesToOrder.mul (natDegree_complementary_form_le _ h.first_degree_le h.second_degree_le) (h'.line_form_degree_bound v) (vanishes_order_zero _ _ _) (h'.vanishes_at_nodes v statusFlagWeight)).mono (by omega)).subtractProfiles
    (((h.vanishes_at_nodes v statusFlagWeight).mul (h.line_form_degree_bound v) (natDegree_complementary_form_le _ h'.first_degree_le h'.second_degree_le) (vanishes_order_zero _ _ _)).mono (by omega))

section Step
variable [DecidableEq ι] {v : ι}

/-- An additional order of vanishing upgrades the section multiplicity at a single node. -/
theorem SectionConstraints.raise_order_at_node (h : SectionConstraints m N b l D x y) (statusFlagWeight : VanishesToOrder (b v) D (m v + 1) (fiberEquationPolynomial (l v) x y)) :
    SectionConstraints (m + Pi.single v 1) N b l D x y :=
  ⟨h.first_degree_le, h.second_degree_le, fun w hw ↦ by
    rcases eq_or_ne w v with rfl | hSideCondition
    · simpa using statusFlagWeight
    · simpa [hSideCondition] using h.vanishes_at_nodes w hw⟩

/-- Multiplying both coordinates by the node factor raises the degree and the corresponding multiplicity by one. -/
theorem SectionConstraints.mul_point_factor_raise_order (h : SectionConstraints m N b l D x y) (v : ι) :
    SectionConstraints (m + Pi.single v 1) N b l (1 + D) (windowLogLinearForm (b v) * x) (windowLogLinearForm (b v) * y) :=
  h.mul (natDegree_point_factor_le_one _) (e := Pi.single v 1) (fun w _ ↦ by
    rcases eq_or_ne w v with rfl | hSideCondition
    · simpa using vanishes_point_factor_pow (b w) 1
    · simpa [hSideCondition] using vanishes_order_zero (b w) 1 (windowLogLinearForm (b v))) fun w _ ↦ (add_comm (m w) _).le

/-- A single step raises the combined degree bound while preserving the required section conditions. -/
theorem SectionConstraints.add_degree_step (h : SectionConstraints m N b l D x y) (h' : SectionConstraints m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (statusFlagWeight : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ SectionConstraints (m + Pi.single v 1) N b l E z w ∧
      SectionConstraints (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : windowLogLinearForm (b v) ≠ 0 := (point_factor_monic _).ne_zero
  by_cases hp : VanishesToOrder (b v) D (m v + 1) (fiberEquationPolynomial (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.raise_order_at_node hp, h'.mul_point_factor_raise_order v,
      fun h0 ↦ mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (natDegree_local_unit_poly_le (b v) e) (fun _ _ ↦ vanishes_order_zero _ _ _) fun _ _ ↦ (zero_add _).ge
  obtain ⟨a, ha⟩ := (hu.vanishes_at_nodes v statusFlagWeight).exists_sub_scalar_raise_order (h'.vanishes_at_nodes v statusFlagWeight) (by
    rwa [VanishesToOrder, line_form_mul_left, local_expansion_mul _ (natDegree_local_unit_poly_le _ _) (h.line_form_degree_bound v), local_expansion_unit_poly, one_mul])
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.mul_point_factor_raise_order v, (h'.subtractProfiles (hu.const_mul_closed a)).raise_order_at_node ?_,
    fun h0 ↦ mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [line_form_sub, line_form_mul_left]

end Step

theorem exists_common_covering_system (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ SectionConstraints m N b l D x y ∧ SectionConstraints m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k) : SectionConstraints m N b l 0 (C x) (C y) :=
      ⟨(natDegree_C x).le, (natDegree_C y).le, fun v hv ↦ by rw [sum_eq_zero_iff.1 hs v hv]; exact vanishes_order_zero _ _ _⟩
    exact ⟨0, 0, _, _, _, _, le_rfl, hs.symm, h0 1 0, h0 0 1, by simp⟩
  | succ s ih =>
    obtain ⟨v, statusFlagWeight, hm⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne s.succ_ne_zero)
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w ↦ by by_cases hw : w = v <;> simp [hw] <;> omega⟩
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', statusFlagWeight, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', hzd⟩ := h.add_degree_step h' hD hd statusFlagWeight
    rcases le_total E E' with hF | hF
    · exact ⟨E, E', z, w, z', w', hF, by omega, hz, hz', hzd⟩
    · exact ⟨E', E, z', w', z, w, hF, by omega, hz', hz, fun h0 ↦ hzd (by linear_combination -h0)⟩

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
  split_ifs <;> omega

/-- The weighted score equals total multiplicity minus twice the adjusted degree. -/
theorem score_eq_sum_sub_twice_adjusted_degree (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    nodePairingScore a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * adjustedDegree a N b l f g := by
  simp only [nodePairingScore, adjustedDegree, node_score_eq_sub_twice_deficit, sum_sub_distrib, ← mul_sum]
  push_cast; ring

theorem line_form_degree_le_pair_degree (l : OnePoint k) (f g : k[X]) : (fiberEquationPolynomial l f g).natDegree ≤ polynomialPairNatDegree f g :=
  natDegree_line_form_le l (le_max_left _ _) (le_max_right _ _)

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
  · rw [h0, mul_zero]; exact vanishes_zero_poly _ _ _
  have hq := line_form_degree_le_pair_degree (l v) f g
  refine ((node_factor_product_vanishes m b statusFlagWeight).mul hc hq ((vanishes_iff_zero_or_le_order hq).2 (Or.inr le_rfl))).mono ?_
  simp only [m, orderDeficit, h0, ↓reduceIte]; omega

/-- The total prescribed multiplicity is bounded by the adjusted degree and the degree of any independent section. -/
theorem sum_orders_le_adjusted_degree_add (hb : Set.InjOn b N) (h : SectionConstraints a N b l D x y) (hSideCondition : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ adjustedDegree a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_mul_section_adjusted_degree a N b l f g
  obtain ⟨e, _, he, -⟩ := hs.exists_det_factorization hb h fun h0 ↦ mul_ne_zero hc (sub_ne_zero.2 hSideCondition) (by linear_combination h0)
  omega

/-- A polynomial pair proportional to a coprime pair is a common polynomial multiple of that pair. -/
theorem exists_common_mul_of_cross_eq (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by linear_combination (-x) * huw - w * e, by linear_combination (-y) * huw + u * e⟩

/-- Multiplication of a coprime pair by a nonzero polynomial adds its degree to the pair degree. -/
theorem pair_degree_mul_common {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    polynomialPairNatDegree (c * f) (c * g) = c.natDegree + polynomialPairNatDegree f g := by
  unfold polynomialPairNatDegree
  by_cases hf : f = 0
  · subst hf; simp [natDegree_mul hc (show g ≠ 0 by rintro rfl; exact not_isCoprime_zero_zero hfg)]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]; omega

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
    rw [line_form_mul_left, vanishes_iff_le_order_of_ne_zero (mul_ne_zero hc h0) (natDegree_mul_le.trans (add_le_add hE hq)),
      projective_order_mul _ hE hq hc h0] at h1
    rw [vanishes_iff_le_order_of_ne_zero hc hE]; simp only [orderDeficit, h0, ↓reduceIte]; omega
  simp only [adjustedDegree]; omega

theorem projective_ratio_mul_cancel {u : k} (hu : u ≠ 0) (s t : k) : projectiveRatio (u * s) (u * t) = projectiveRatio s t := by
  unfold projectiveRatio
  rw [mul_div_mul_left _ _ hu]
  split_ifs <;> simp_all

end

end Shukta.DigitFiltrations.PolynomialSplitting
namespace Shukta.DigitFiltrations
section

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
  have hC : C a⁻¹ * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ fun h0 ↦ hd (by simp [hw, h0]), C_1]
  rw [← mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, C a⁻¹ * x, C a⁻¹ * y, x', y', by omega, even_section_iff_double_orders.2 (by convert h.const_mul_closed a⁻¹ using 1; omega),
    even_section_iff_double_orders.2 (by convert h' using 1; omega), node_factor_product_double n N b ▸ by linear_combination C a⁻¹ * hw + nodeFactorProduct (fun v ↦ 2 * n v) N b * hC⟩
open PolynomialSplitting in
/-- The splitting determines the positive score of its distinguished direction and an opposite upper bound for every other direction. -/
theorem score_dichotomy_of_split {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : SatisfiesNodeMultiplicityBounds n N b l (∑ v ∈ N, n v - G) x y)
    (h' : SatisfiesNodeMultiplicityBounds n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = finiteNodeMultiplicityProduct n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → nodePairingScore (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → nodePairingScore (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ node_factor_product_double n N b ▸ node_factor_product_ne_zero _ N b
  rw [score_eq_sum_sub_twice_adjusted_degree]
  rw [even_section_iff_double_orders] at h h'
  exact ⟨fun e ↦ by
    obtain ⟨c, rfl, rfl⟩ := exists_common_mul_of_cross_eq hfg e
    have := sum_orders_le_adjusted_degree_add hb h' fun e' : f * y' = g * x' ↦ h0 (by linear_combination c * e')
    have := adjusted_degree_le_of_mul_section hb hfg (by rintro rfl; simp at h0) h
    omega, fun e ↦ by have := sum_orders_le_adjusted_degree_add hb h e; omega⟩
/-- Even node weights determine a nonzero polynomial direction separating the maximal score from all other directions. -/
private theorem exists_dominant_pair_even_weights {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → projectiveDiagonalNodeScore a N f g = 2 * G) ∧ (f * y ≠ g * x → projectiveDiagonalNodeScore a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    exists_even_section_splitting (fun v ↦ a v / 2) N id id (Set.injOn_id _)
  have hExpLogEquality : (fun v ↦ 2 * (a v / 2)) = a := funext fun v ↦ Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg ↦ hExpLogEquality ▸ score_dichotomy_of_split (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact node_factor_product_ne_zero (fun v ↦ 2 * (a v / 2)) N id
    (by rw [node_factor_product_double, ← hd, hxy.1, hxy.2]; ring)
/-- Even weights admit a coprime maximizing pair with nonnegative score. -/
theorem exists_maximizer_nonneg_of_even (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsOptimalProjectivePolynomialPair a N f g ∧ 0 ≤ projectiveDiagonalNodeScore a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := exists_dominant_pair_even_weights ha N
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  have hfg := (gcd_isUnit_iff f g).1 hu
  have hG := (hax f g hfg).1 (by linear_combination f * hy - g * hx)
  refine ⟨f, g, ⟨hfg, fun f' g' h' ↦ ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
/-- Two coprime pairs with positive scores for the same even weights are proportional. -/
theorem cross_mul_eq_of_positive_scores {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < projectiveDiagonalNodeScore a N f g)
    (hp' : 0 < projectiveDiagonalNodeScore a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := exists_dominant_pair_even_weights ha N
  have e : f * y = g * x := by_contra fun e ↦ by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e ↦ by have := (hax _ _ h').2 e; omega
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
/-- Proportional coprime polynomial pairs induce the same projective map. -/
theorem pair_map_eq_of_cross_mul_eq {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : evalProjectivePolynomialPair f g = evalProjectivePolynomialPair f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    exists_common_mul_of_cross_eq h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  funext s
  simp only [evalProjectivePolynomialPair, polynomialPairNatDegree, natDegree_C_mul hu.ne_zero, coeff_C_mul, eval_mul, eval_C, projective_ratio_mul_cancel hu.ne_zero]
/-- The difference of two scores is bounded by the sum of the absolute weight differences. -/
theorem abs_score_sub_le_sum (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |projectiveDiagonalNodeScore a N f g - projectiveDiagonalNodeScore a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [projectiveDiagonalNodeScore, nodePairingScore, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ ?_)
  unfold valuation_node_pairing_bound
  split_ifs
  · rfl
  rw [abs_le, min_def, min_def]
  rcases abs_cases ((a v : ℤ) - a' v) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega
end Split

end

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.RationalSectionTransfer
section
variable {K : Type} [Field K]

/-- The canonical ring homomorphism from polynomials into the rational function field. -/
abbrev polyToRatFunc : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
/-- The rational function obtained by subtracting the chosen affine coordinate from the variable. -/
abbrev localParameter (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem poly_to_rat_X_sub_C (c : K) : polyToRatFunc (X - C c) = localParameter c := by simp [polyToRatFunc, localParameter]
theorem poly_to_rat_ne_zero {p : K[X]} (h : p ≠ 0) : polyToRatFunc p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem local_parameter_ne_zero (c : K) : localParameter c ≠ 0 := poly_to_rat_X_sub_C c ▸ poly_to_rat_ne_zero (X_sub_C_ne_zero c)
theorem denom_mul_eq_num_rat (r : RatFunc K) : polyToRatFunc r.denom * r = polyToRatFunc r.num := by
  rw [mul_comm, ← (div_eq_iff (poly_to_rat_ne_zero r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

open LocalBaseChange in
def shiftedReference (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | IsRegularAtProjectivePoint s r}
  mul_mem' h h' := mem_projective_valuation_ring_iff.1 (mul_mem (mem_projective_valuation_ring_iff.2 h) (mem_projective_valuation_ring_iff.2 h'))
  add_mem' h h' := mem_projective_valuation_ring_iff.1 (add_mem (mem_projective_valuation_ring_iff.2 h) (mem_projective_valuation_ring_iff.2 h'))
  algebraMap_mem' _ := mem_projective_valuation_ring_iff.1 (ratFunc_C_mem_projective_valuation _ _)

theorem mem_regular_algebra_iff {s : OnePoint K} {r : RatFunc K} : r ∈ shiftedReference s ↔ IsRegularAtProjectivePoint s r := Iff.rfl
theorem poly_mem_regular_at_coe (c : K) (p : K[X]) : polyToRatFunc p ∈ shiftedReference (c : OnePoint K) :=
  show (polyToRatFunc p).denom.eval c ≠ 0 by simp [RatFunc.denom_algebraMap]
theorem local_parameter_mem_regular (c c' : K) : localParameter c' ∈ shiftedReference (c : OnePoint K) := poly_to_rat_X_sub_C c' ▸ poly_mem_regular_at_coe c _
theorem div_poly_mem_regular_of_eval_ne {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : polyToRatFunc p / polyToRatFunc q ∈ shiftedReference (c : OnePoint K) := LocalBaseChange.denom_div_eval_ne_zero p hq
theorem inv_poly_mem_regular_of_eval_ne {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (polyToRatFunc q)⁻¹ ∈ shiftedReference (c : OnePoint K) := by simpa using div_poly_mem_regular_of_eval_ne 1 hq
theorem local_param_zpow_mem_regular (c : K) {a : ℤ} (ha : 0 ≤ a) : localParameter c ^ a ∈ shiftedReference (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (local_parameter_mem_regular c c) a

theorem intDegree_X_zpow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, h]

/-- Regularity at infinity of a shifted nonzero polynomial quotient is equivalent to a degree inequality. -/
theorem zpow_mul_div_mem_infty_iff (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (polyToRatFunc p / polyToRatFunc q) ∈ shiftedReference (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [mem_regular_algebra_iff]
  change _ ≤ 0 ↔ _
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (poly_to_rat_ne_zero hp) (poly_to_rat_ne_zero hq)),
    intDegree_X_zpow, RatFunc.intDegree_div (poly_to_rat_ne_zero hp) (poly_to_rat_ne_zero hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
/-- A degree inequality ensures regularity at infinity of a shifted polynomial quotient. -/
theorem zpow_mul_div_mem_infty (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (polyToRatFunc p / polyToRatFunc q) ∈ shiftedReference (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact (zpow_mul_div_mem_infty_iff a hp hq).2 h
/-- A local parameter power dividing a polynomial with regular rational cofactor also divides it in the polynomial ring. -/
theorem pow_dvd_of_local_parameter_factor {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ shiftedReference (c : OnePoint K))
    (h : polyToRatFunc p = localParameter c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hd : r.denom.eval c ≠ 0 := hr
  refine ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left.dvd_of_dvd_mul_right ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) ?_⟩
  simp only [map_mul, map_pow, poly_to_rat_X_sub_C, h, ← denom_mul_eq_num_rat]
  ring

/-- Divisibility of a translated power expansion by the next power forces the indicated coefficient to vanish. -/
theorem coeff_eq_zero_of_local_pow_dvd {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q ↦ q.comp (X + C c)) hg
  simp only [Polynomial.sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_comp,
    add_sub_cancel_right] at hc
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)

section NodeProfiles
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
/-- The monic product of affine node factors with their prescribed exponents. -/
def nodeDenominator : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem node_denominator_ne_zero : nodeDenominator b n ≠ 0 := (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _).ne_zero
theorem natDegree_node_denominator : (nodeDenominator b n).natDegree = ∑ v, n v := by
  rw [nodeDenominator, natDegree_prod_of_monic (h := fun _ _ ↦ (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
variable {b}
theorem node_denominator_eval_ne_of_off {s : K} (hs : ∀ v, s ≠ b v) : (nodeDenominator b n).eval s ≠ 0 := by
  rw [nodeDenominator, eval_prod, prod_ne_zero_iff]
  exact fun v _ ↦ by simpa [eval_pow] using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
/-- At each distinct node the denominator splits into the prescribed power and a cofactor nonvanishing there. -/
theorem exists_node_denominator_cofactor (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ nodeDenominator b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ univ.erase v, (X - C (b w)) ^ n w, ?_,
    (mul_prod_erase _ _ (mem_univ v)).symm⟩
  rw [eval_prod, prod_ne_zero_iff]
  exact fun w hw ↦ by simpa [eval_pow] using pow_ne_zero (n w) (sub_ne_zero.2 fun e ↦ ne_of_mem_erase hw (hb e).symm)
end NodeProfiles

end

section
open TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tmul_mem_regular_tensor_subspace {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ shiftedReference s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ regularTensorSubspace s S := Submodule.subset_span ⟨r, x, mem_regular_algebra_iff.1 hr, hx, rfl⟩

/-- A linear map lands in the target submodule on regular tensors if it does so on their pure tensor generators. -/
theorem map_mem_of_regular_tmul {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ shiftedReference s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ regularTensorSubspace s S) : f w ∈ N :=
  (Submodule.span_le (p := N.comap (f.restrictScalars K))).2 (by rintro _ ⟨r, x, hr, hx, rfl⟩; exact h r hr x hx) hw

theorem regular_smul_mem_regular_tensors {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ shiftedReference s) {w}
    (hw : w ∈ regularTensorSubspace s S) : r • w ∈ regularTensorSubspace s S :=
  map_mem_of_regular_tmul (r • LinearMap.id) (regularTensorSubspace s S) (fun r' hr' x hx ↦ by
    simpa [TensorProduct.smul_tmul'] using tmul_mem_regular_tensor_subspace (mul_mem hr hr') hx) hw

/-- Base change carries regular tensors into the target regular tensor space whenever the original map respects the coefficient subspaces. -/
theorem base_change_mem_regular_tensors {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ regularTensorSubspace s S) : f.baseChange (RatFunc K) w ∈ regularTensorSubspace s S' :=
  map_mem_of_regular_tmul _ _ (fun r hr x hx ↦ by
    simpa [LinearMap.baseChange_tmul] using tmul_mem_regular_tensor_subspace hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem coord_tmul (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, LinearMap.liftBaseChange_tmul, Algebra.smul_def, mul_comm]
theorem coord_mem_regular {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ regularTensorSubspace s S) :
    co φ w ∈ shiftedReference s :=
  map_mem_of_regular_tmul (co φ) (Subalgebra.toSubmodule (shiftedReference s)) (fun r hr x _ ↦ by
    rw [coord_tmul]; exact Subalgebra.smul_mem _ hr _) hw
theorem coord_sum_poly_tmul {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, polyToRatFunc (f j) ⊗ₜ x j) = polyToRatFunc (∑ j, φ (x j) • f j) := by
  simp only [map_sum, coord_tmul]
  exact sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def, RatFunc.algebraMap_C]

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem has_value_tensor_add (h : HasRegularSpecialization c w x) (h' : HasRegularSpecialization c w' x') : HasRegularSpecialization c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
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
  rw [map_add, map_mul, poly_to_rat_X_sub_C, add_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  simp [RatFunc.algebraMap_C]
theorem has_value_parameter_smul_zero (hw : w ∈ regularTensorSubspace (c : OnePoint K) (⊤ : Submodule K W)) : HasRegularSpecialization c (localParameter c • w) 0 :=
    ⟨w, hw, by simp⟩
theorem has_value_poly_smul (p : K[X]) (h : HasRegularSpecialization c w x) : HasRegularSpecialization c (polyToRatFunc p • w) (p.eval c • x) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h₁ := has_value_tensor_add (has_value_poly_tmul c p x) (has_value_parameter_smul_zero (regular_smul_mem_regular_tensors (poly_mem_regular_at_coe c p) hu))
  rw [add_zero] at h₁
  rwa [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_comm]
theorem has_value_base_change (f : Module.End K W) (h : HasRegularSpecialization c w x) : HasRegularSpecialization c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨f.baseChange (RatFunc K) u, base_change_mem_regular_tensors f (fun _ _ ↦ Submodule.mem_top) hu,
    by simp [LinearMap.baseChange_tmul]⟩
end Val

/-- The local lattice spanned by regular tensors weighted by inverse parameter powers according to their filtration steps. -/
def filteredLattice (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ shiftedReference (c : OnePoint K), ∃ x ∈ z a, w = localParameter c ^ (-a) • r ⊗ₜ x}

section filteredLattice
variable {c : K} {z z' : ℤ → Submodule K W}
theorem weighted_tmul_mem_lattice (a : ℤ) {r : RatFunc K} (hr : r ∈ shiftedReference (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    localParameter c ^ (-a) • r ⊗ₜ x ∈ filteredLattice c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
/-- Shifting a regular tensor in a filtration step by the corresponding inverse parameter power gives a local lattice element. -/
theorem local_zpow_smul_mem_lattice (a : ℤ) {u} (hu : u ∈ regularTensorSubspace (c : OnePoint K) (z a)) : localParameter c ^ (-a) • u ∈ filteredLattice c z :=
  map_mem_of_regular_tmul (localParameter c ^ (-a) • LinearMap.id) (filteredLattice c z) (fun r hr x hx ↦ by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using weighted_tmul_mem_lattice a hr hx) hu
/-- A linear map respects the filtered lattice whenever its values on the weighted generators lie in the target submodule. -/
theorem map_mem_of_lattice_generators {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ shiftedReference (c : OnePoint K), ∀ x ∈ z a, localParameter c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ filteredLattice c z) :
    f w ∈ N :=
  (Submodule.span_le (p := N.comap (f.restrictScalars K))).2 (by rintro _ ⟨a, r, hr, x, hx, rfl⟩; simpa using h a r hr x hx) hw
/-- A uniform upper filtration cutoff clears the poles of every element of the filtered lattice. -/
theorem param_pow_smul_mem_regular {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ filteredLattice c z) :
    localParameter c ^ R • w ∈ regularTensorSubspace (c : OnePoint K) (⊤ : Submodule K W) :=
  map_mem_of_lattice_generators (localParameter c ^ R • LinearMap.id) (regularTensorSubspace (c : OnePoint K) ⊤) (fun a r hr x hx ↦ by
    rcases le_or_gt a R with ha | ha
    · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (local_parameter_ne_zero c)]
      exact regular_smul_mem_regular_tensors (local_param_zpow_mem_regular c (by omega)) (tmul_mem_regular_tensor_subspace hr Submodule.mem_top)
    · rw [hz a ha, Submodule.mem_bot] at hx
      simp [hx]) hw
/-- A functional annihilating a filtration step satisfies the corresponding local pole bound on lattice elements. -/
theorem param_zpow_mul_coord_mem_regular (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ filteredLattice c z) : localParameter c ^ (a - 1) * co φ w ∈ shiftedReference (c : OnePoint K) :=
  map_mem_of_lattice_generators (localParameter c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (shiftedReference (c : OnePoint K))) (fun b r hr x hx ↦ by
    rw [LinearMap.smul_apply, coord_tmul, smul_smul, Subalgebra.mem_toSubmodule, smul_eq_mul]
    rcases le_or_gt a b with hb | hb
    · simp [hφ x (anti hb hx)]
    · rw [← zpow_add₀ (local_parameter_ne_zero c)]
      exact mul_mem (local_param_zpow_mem_regular c (by omega)) (Subalgebra.smul_mem _ hr _)) hw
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
    simpa [LinearMap.baseChange_tmul] using weighted_tmul_mem_lattice a hr (hf v a x hx)) (h.node v),
    fun s hs ↦ base_change_mem_regular_tensors f (fun _ _ ↦ Submodule.mem_top) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact base_change_mem_regular_tensors f (fun _ _ ↦ Submodule.mem_top) h.infty
end SectionConstraints
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | SectionConstraints b z c w}

end

section
open TensorProduct Matrix
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

/-- Every entry of the rational special linear matrix is regular at the given projective point. -/
def IsRegularSL2At (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ shiftedReference s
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
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  upper_coeff_shifts_projection : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  action_constant_lift : ∀ g, (ϱ (constantLift g)).1 = (ρ g).1.baseChange (RatFunc K)
  action_upper_expansion : ∀ β, (ϱ (sl2UpperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  action_diagonal_expansion : ∀ t : (RatFunc K)ˣ, (ϱ (sl2DiagonalTorus t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  action_preserves_regular_tensors : ∀ s g, IsRegularSL2At s g → ∀ S, toPolynomialSL2Representation.IsEndomorphismStable S → ∀ w ∈ regularTensorSubspace s S, (ϱ g).1 w ∈ regularTensorSubspace s S
  action_respects_evaluation : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, IsRegularAtProjectivePoint (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, HasRegularSpecialization c w x → HasRegularSpecialization c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace IsDegreeRealization
variable (R : IsDegreeRealization K W m)
/-- The scalar extension of an integer weight projection to the rational function field. -/
abbrev ratWeightProj (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem rat_action_mul_apply (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  rw [map_mul]; rfl
theorem bounded_action_stable_top : R.toPolynomialSL2Representation.IsEndomorphismStable ⊤ := fun _ ↦ ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
theorem rat_proj_apply_proj (i j : ℤ) (w) : R.ratWeightProj i (R.ratWeightProj j w) = if i = j then R.ratWeightProj j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.mul_eq_zero_of_ne i j h, LinearMap.baseChange_zero]; rfl

/-- The diagonal subgroup acts on a pure weight vector by its corresponding integer power character. -/
theorem diagonal_action_of_proj_eq_self (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.ratWeightProj i w = w) :
    (R.ϱ (sl2DiagonalTorus t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  have key : ∀ i', R.ratWeightProj i' w = if i' = i then w else 0 := fun i' ↦ by simpa [h] using R.rat_proj_apply_proj i' i w
  simp only [R.action_diagonal_expansion, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_ite, smul_zero, sum_ite_eq']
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
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.rat_action_mul_apply]
    refine map_mem_of_lattice_generators _ _ (fun a r hr x hx ↦ ?_) (map_mem_of_lattice_generators (R.ϱ _).1 (filteredLattice _ _) (fun a _ hr' _ hx ↦
      local_zpow_smul_mem_lattice a (R.action_preserves_regular_tensors _ _ hr _ (hs v a) _ (tmul_mem_regular_tensor_subspace hr' hx))) (hw.node v))
    simp only [R.rat_action_mul_apply, R.action_diagonal_expansion, R.action_constant_lift, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      smul_sum, smul_smul, LinearMap.baseChange_tmul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [localParamPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (local_parameter_ne_zero _),
      show -a + n v * (-2 * i - 1) = -(a + n v * (2 * i + 1)) by ring]
    exact weighted_tmul_mem_lattice _ hr (hz v a i x hx)
  off s hb := R.action_preserves_regular_tensors _ g (hg.off s hb) ⊤ R.bounded_action_stable_top _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    rw [e, R.rat_action_mul_apply, R.diagonal_action_of_proj_eq_self _ hi, map_smul, smul_smul, ratXPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ RatFunc.X_ne_zero, show c + G * (2 * i + 1) + G * (-2 * i - 1) = c by ring]
    simpa only [map_smul] using R.action_preserves_regular_tensors _ r hr ⊤ R.bounded_action_stable_top _ hw.infty

variable (R b z) in
/-- The rational span of pure weight sections whose degree bounds are shifted by their weights. -/
def weightedSectionSpan (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, SectionConstraints b z (c - G * (2 * i + 1)) w ∧ R.ratWeightProj i w = w}

/-- Weight projection takes the ordinary section span into the appropriately shifted weighted section span. -/
theorem proj_mem_weighted_section_span (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) :
    gen b z c ≤ (R.weightedSectionSpan b z G (c + G * (2 * i + 1))).comap (R.ratWeightProj i) := by
  refine Submodule.span_le.2 fun u (hu : SectionConstraints b z c u) ↦ Submodule.mem_comap.2 (Submodule.subset_span ⟨i, ?_, by rw [R.rat_proj_apply_proj]; simp⟩)
  rw [add_sub_cancel_right]
  exact hu.base_change_preserves_sections _ fun v a x hx ↦ hπ v a i x hx

/-- The diagonal and upper unipotent actions preserve the span of sections with shifted weight bounds. -/
theorem diag_upper_preserves_weighted_span (hs : ∀ v a, R.toPolynomialSL2Representation.IsEndomorphismStable (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} :
    R.weightedSectionSpan b z G c ≤ (R.weightedSectionSpan b z G c).comap (R.ϱ (sl2DiagonalTorus t * sl2UpperUnipotent β)).1 := by
  refine Submodule.span_le.2 ?_
  rintro u ⟨i, hu, hui⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, R.rat_action_mul_apply, R.action_upper_expansion]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
  have hc : R.ratWeightProj (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
    simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, hui] using congrArg (·.baseChange (RatFunc K) u) (R.upper_coeff_shifts_projection i l)
  rw [R.diagonal_action_of_proj_eq_self t hc, weightedSectionSpan]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.base_change_preserves_sections _ fun v a x hx ↦
    (hs v a l).2 x hx).complement_le_of_element_le ?_, hc⟩)
  have : (0 : ℤ) ≤ G * l := by positivity
  linarith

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
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (polyToRatFunc (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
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
    rw [sum_fin (fun i a ↦ a • polyToRatFunc (X ^ i)) (by simp) hd, Polynomial.sum]
    simp only [smul_poly_to_rat, smul_X_eq_monomial, ← map_sum]
    exact congrArg (polyToRatFunc · ⊗ₜ x j) (sum_monomial_eq _)
  · simp [h0]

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
    funext u; cases u
    exact ((he ▸ has_value_parameter_smul_zero hw).eq_of_same_limit_data (has_value_coeff_tensor c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (local_parameter_ne_zero c) ?_⟩
    simp [he, coeff_tensor_apply]
  | succ e =>
    have hk : y ∈ (SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) (homogeneousEvaluationMatrix (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [pullback_bot_homogeneous_evaluation (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (local_parameter_ne_zero c) ?_
      dsimp only
      rw [he, ← hz, linear_mul_matrix_eq_polynomial_mul, coeff_tensor_mul_matrix (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        poly_to_rat_X_sub_C]

/-- Over an algebraically closed field, regularity at every root allows cancellation of a nonzero polynomial multiplier. -/
theorem IsPolynomialSection.cancel_poly_of_regular_at_roots [IsAlgClosed K] (h : a.IsSaturated) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ regularTensorSubspace c ⊤) (h' : IsPolynomialSection a (polyToRatFunc q • w)) :
    IsPolynomialSection a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by simpa using hq
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← smul_poly_to_rat, map_one, smul_assoc, one_smul, inv_smul_smul₀ hd]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' ↦ hw c' (by simp [hc']))
      (IsPolynomialSection.cancel_local_parameter_of_regular h (regular_smul_mem_regular_tensors (poly_mem_regular_at_coe c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← poly_to_rat_X_sub_C, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

def clear (h : a.IsLinearMulStable) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ IsPolynomialSection a (polyToRatFunc q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [coeff_tensor_apply]⟩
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
    congr 1; ring


/-- The submodule of ambient vectors corresponding to a subspace indexed by the singleton type. -/
def unitSubmodule (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_unit_submodule_iff {A : M.Sub Unit} {x : M.W} : x ∈ unitSubmodule A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem unit_submodule_mono {A B : M.Sub Unit} (h : A ≤ B) : unitSubmodule A ≤ unitSubmodule B := fun _ hx ↦ (show A.1 ≤ B.1 from h) hx
theorem le_of_unit_submodule_le {A B : M.Sub Unit} (h : ∀ x ∈ unitSubmodule A, x ∈ unitSubmodule B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy ↦ h (y ()) hy

/-- Evaluating a regular element of the denominator-cleared section space gives an element of the corresponding fiber. -/
theorem value_mem_fiber_of_mem_clear [IsAlgClosed K] (𝔟 : SaturatedGradedFamily M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : HasRegularSpecialization s w x) :
    x ∈ unitSubmodule (𝔟.evaluationFiber (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 ↦ hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := IsPolynomialSection.cancel_poly_of_regular_at_roots 𝔟.sat (pow_ne_zero (q.rootMultiplicity s) (X_sub_C_ne_zero s)) (fun c hc ↦ by
    rw [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hc
    exact hc.1 ▸ regular_smul_mem_regular_tensors (poly_mem_regular_at_coe s q₀) (mem_regular_of_has_value hx)) (by rwa [smul_smul, ← map_mul, ← hq₀])
  have statusFlagWeight := (he ▸ has_value_poly_smul q₀ hx).eq_of_same_limit_data (has_value_coeff_tensor s e y)
  refine unit_submodule_mono (le_iSup _ e)
    (mem_unit_submodule_iff.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← statusFlagWeight, smul_smul, inv_mul_cancel₀ hs, one_smul]

end

section
open Matrix
open scoped NNReal
open PolynomialFiltrations MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {m : ℕ}

theorem stab_iff_unit_submodule_invariant {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ unitSubmodule T, f.1 x ∈ unitSubmodule T := by
  simp only [Stab, SubspaceSystem.Sub.endomorphism_image_le_iff, mem_unit_submodule_iff]
  exact ⟨fun h x hx ↦ h _ hx, fun h x hx ↦ h (x ()) hx⟩
theorem mem_unit_submodule_end_image_iff {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {T : M.Sub Unit} {y : M.W} :
    y ∈ unitSubmodule (T.endomorphismImage f) ↔ ∃ x ∈ unitSubmodule T, f.1 x = y := by
  rw [mem_unit_submodule_iff]
  exact ⟨fun ⟨x, hx, e⟩ ↦ ⟨x (), mem_unit_submodule_iff.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ ↦ ⟨_, mem_unit_submodule_iff.1 hx, funext fun _ ↦ e⟩⟩


section Cells
variable {G : IntegerProjectionGrading M}
theorem proj_eq_zero_of_outside_bounds (hG : G.HasBoundedGradeSupport m) {i : ℤ} (hi : i ∉ Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [mem_Ico] at hi; omega)
/-- A bounded grading expresses each diagonal operator as a finite weighted sum of grade projections. -/
theorem diagonal_eq_sum_of_bounded (hG : G.HasBoundedGradeSupport m) (f : ℤ → K) : G.gradeScalarEndomorphism f = ∑ i ∈ Ico (-(m : ℤ)) m, f i • G.π i :=
  G.endomorphism_ext_mul_grade_right fun j ↦ by
    simp only [IntegerProjectionGrading.grade_scalar_end_mul_projection, sum_mul, smul_mul_assoc, IntegerProjectionGrading.grade_projection_mul_eq_if, smul_ite, _root_.smul_zero,
      sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [proj_eq_zero_of_outside_bounds hG h, _root_.smul_zero]
/-- The projections in the bounded grading interval sum to the identity on ambient vectors. -/
theorem sum_proj_apply_of_bounded (hG : G.HasBoundedGradeSupport m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.toSubspaceSystem.admissibleEndomorphismAlgebra ↦ f.1 x) ((diagonal_eq_sum_of_bounded hG 1).symm.trans G.grade_scalar_endomorphism_one)
/-- The steps of a nonzero even multiple of the base filtration are explicit integer grading tails. -/
theorem even_smul_base_step {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.gradingFiltration).step a = G.upperGradeSubspace ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [ValuedFiltration.smul_filtration_step (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), IntegerProjectionGrading.grading_filtration_step]
  simp
private theorem zero_even_smul_base : (((2 * 0 : ℕ) : ℝ≥0) • G.gradingFiltration) = 0 := by simp
/-- A nonzero grade component of a vector in a scaled filtration step bounds the step index by its weight. -/
theorem step_le_weight_of_proj_ne_zero {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ unitSubmodule ((((2 * n : ℕ) : ℝ≥0) • G.gradingFiltration).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_even_smul_base, ValuedFiltration.zero_filtration_step] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (mem_unit_submodule_iff.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [even_smul_base_step hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h ↦ hi (by
      rw [IntegerProjectionGrading.upper_grade_subspace_eq_proj_image, mem_unit_submodule_iff] at hx
      obtain ⟨y, -, hy⟩ := hx
      have e : G.π i * G.uniformEventProb (Set.Ici ⌈a / (2 * n) - 1 / 2⌉) = 0 := by
        rw [IntegerProjectionGrading.uniformEventProb, IntegerProjectionGrading.grade_projection_mul_scalar_end, Set.indicator_of_notMem (fun h' ↦ absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
      rw [← congrFun hy ()]
      simpa using congrArg (fun z : M.toSubspaceSystem.admissibleEndomorphismAlgebra ↦ z.1 (y ())) e)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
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

theorem scalar_extension_comparison [Infinite K] (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m) : ∃ R : IsDegreeRealization K M.W m, R.toPolynomialSL2Representation = boundedActionData S hS := by
  obtain ⟨ϱ, hc, statusFlagWeight, hd, hl, rayClassCharacterData⟩ := (boundedActionData S hS).exists_sl2_rep_base_change
  exact ⟨{ boundedActionData S hS with
    idem i := congrArg Subtype.val (S.idem i)
    mul_eq_zero_of_ne i j h := congrArg Subtype.val (S.mul_eq_zero_of_ne i j h)
    out i hi := congrArg Subtype.val (proj_eq_zero_of_outside_bounds hS hi)
    upper_coeff_shifts_projection i l := congrArg Subtype.val (S.upper_coeff_shifts_projection i l)
    ϱ := ϱ, action_constant_lift := hc, action_upper_expansion := statusFlagWeight, action_diagonal_expansion := hd
    action_preserves_regular_tensors s g hg := hl s g fun i j ↦ mem_regular_algebra_iff.1 (hg i j)
    action_respects_evaluation := rayClassCharacterData }, rfl⟩

theorem stable_unit_submodule_of_stable (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m) {T : M.Sub Unit} (hT : S.IsEndomorphismStable T) : (boundedActionData S hS).IsEndomorphismStable (unitSubmodule T) :=
  fun l ↦ ⟨stab_iff_unit_submodule_invariant.1 (hT.2 l).1, stab_iff_unit_submodule_invariant.1 (hT.2 l).2⟩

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
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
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
theorem clearing_poly_eq_double_node_denom : D.divisorVanishingPolynomial = nodeDenominator b fun v => 2 * D.R v := by
  refine prod_congr rfl fun v _ ↦ ?_
  simp [hg v, node_matrix_coe, rowLinearPolynomial, sub_eq_add_neg]
theorem mem_generated_space_iff {e : ℕ} {x : Fin e → M.W} : x ∈ (D.divisorConstrainedLevel e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ indexedStep D v (D.R v - (j : ℕ))) ∧ generated_subspace_action M.W (homogeneousSubstitutionMatrix (projectiveChartMatrix (b v : OnePoint K)) e) u = x := by
  rw [DivisorFiltrationData.divisorConstrainedLevel, ← inf_univ_eq_iInf, SubspaceSystem.Sub.coe_subspace_finset_inf, inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v ↦ ?_
  rw [← hg v, SubspaceSystem.Sub.mem_subspace_map]
  refine exists_congr fun u ↦ and_congr_left' ?_
  simp only [mem_coordinate_product_iff, indexedStep, mem_unit_submodule_iff]
  push_cast
  rfl

/-- Dividing a constrained coefficient tensor by the node denominator gives a rational section with the required bound at infinity. -/
theorem coeff_tensor_mem_gen_of_section {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.divisorConstrainedLevel e).1) {c : ℤ} (hc : c + e ≤ D.totalWindowRadius + 1) :
    pairCopyEmbed K e x ∈ gen b (indexedStep D) c := by
  refine (Submodule.smul_mem_iff _ (inv_ne_zero (poly_to_rat_ne_zero (node_denominator_ne_zero _ _)))).1 (Submodule.subset_span (s := {w | SectionConstraints b (indexedStep D) c w}) ⟨fun v ↦ ?_, fun s hs ↦ regular_smul_mem_regular_tensors (inv_poly_mem_regular_of_eval_ne (node_denominator_eval_ne_of_off D.R hs))
    (by rw [coeff_tensor_apply]; exact sum_mem fun i _ ↦ tmul_mem_regular_tensor_subspace (poly_mem_regular_at_coe s _) trivial), ?_⟩)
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
    refine tmul_mem_regular_tensor_subspace (zpow_mul_div_mem_infty c (node_denominator_ne_zero b D.R) ?_) trivial
    rw [natDegree_X_pow, natDegree_node_denominator]
    simp only [DivisorFiltrationData.totalWindowRadius] at hc
    omega

/-- Coefficient tensors of generated sections lie in the rational section span under the degree bound. -/
theorem coeff_tensor_mem_gen_of_span {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.monomialGeneratedLevel e e').1) {c : ℤ}
    (hc : c + e ≤ D.totalWindowRadius + 1) : pairCopyEmbed K e' x ∈ gen b (indexedStep D) c := by
  rw [DivisorFiltrationData.monomialGeneratedLevel, RankedSubspaceSystem.coe_subspace_iSup_of_finite] at hx
  refine Submodule.iSup_induction _ (motive := fun x ↦ pairCopyEmbed K e' x ∈ gen b (indexedStep D) c) hx (fun i y hy ↦ ?_)
    (by simp) (fun _ _ hy hy' ↦ by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [coeff_tensor_mul_matrix (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (coeff_tensor_mem_gen_of_section hg hx0 hc)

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
  have hCoordIdentity := congrArg (co φ) h
  rw [coord_sum_poly_tmul, LinearMap.map_smul, hDenomFactorization, map_mul, map_pow, poly_to_rat_X_sub_C, smul_eq_mul] at hCoordIdentity
  have hR : localParameter (b v) ^ D.R v = localParameter (b v) ^ ((j : ℕ) + 1) * localParameter (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (local_parameter_ne_zero _)]; congr 1; push_cast; ring
  refine hDualSeparatesCoeff (coeff_eq_zero_of_local_pow_dvd (fun i ↦ φ (u i)) j (pow_dvd_of_local_parameter_factor (mul_mem (poly_mem_regular_at_coe _ q) hO) ?_))
  rw [hCoordIdentity, hR]; ring

variable [IsAlgClosed K]
/-- Clearing the denominator of a rational section gives a constrained polynomial tensor of any sufficiently large length. -/
theorem exists_coeff_tensor_of_section {c : ℤ} {w} (hw : SectionConstraints b (indexedStep D) c w) {e : ℕ} (he : (D.totalWindowRadius : ℤ) < c + e) :
    ∃ x ∈ (D.divisorConstrainedLevel e).1, pairCopyEmbed K e x = polyToRatFunc (nodeDenominator b D.R) • w := by
  have hc : ∀ u, u ∈ clear (SaturatedGradedFamily.const (⊤ : M.Sub Unit)).sat.mul := fun u ↦ by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (SaturatedGradedFamily.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ ↦ x, by rw [SaturatedGradedFamily.const_top_family_apply]; exact Submodule.mem_top, by simp [coeff_tensor_apply]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu h' => exact add_mem hu h'
  obtain ⟨q, hq, hI⟩ := hc (polyToRatFunc (nodeDenominator b D.R) • w)
  obtain ⟨e0, y, -, hy⟩ := IsPolynomialSection.cancel_poly_of_regular_at_roots (SaturatedGradedFamily.const (⊤ : M.Sub Unit)).sat hq (fun s _ ↦ by
    rcases em (∃ v, s = b v) with ⟨v, rfl⟩ | hs
    · obtain ⟨q, -, hDenomFactorization⟩ := exists_node_denominator_cofactor D.R (node_coords_injective hg) v
      rw [hDenomFactorization, map_mul, map_pow, poly_to_rat_X_sub_C, mul_comm, mul_smul]
      exact regular_smul_mem_regular_tensors (poly_mem_regular_at_coe _ _) (param_pow_smul_mem_regular (fun a ha ↦ by
        have hle := SubspaceSystem.Sub.subspace_le_iff_coe_le.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
        rw [(D.int v).2.2] at hle
        refine eq_bot_iff.2 fun x hx ↦ ?_
        simpa [Submodule.mem_bot, funext_iff] using hle (mem_unit_submodule_iff.1 hx)) (hw.node v))
    · exact regular_smul_mem_regular_tensors (poly_mem_regular_at_coe _ _) (hw.off s (not_exists.1 hs))) hI
  have hinf := hw.infty
  rw [← inv_smul_smul₀ (poly_to_rat_ne_zero (node_denominator_ne_zero b D.R)) w, hy, ← mul_smul] at hinf
  have he' : ((nodeDenominator b D.R).natDegree : ℤ) < c + e := by rw [natDegree_node_denominator]; exact he
  have hy0 : ∀ i : Fin e0, e ≤ (i : ℕ) → y i = 0 := fun i hi ↦ by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ ↦ ?_
    have hc : (∑ j : Fin e0, φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e0, φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := coord_mem_regular φ hinf
    rw [LinearMap.map_smul, coeff_tensor_apply, coord_sum_poly_tmul, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      zpow_mul_div_mem_infty_iff c h0 (node_denominator_ne_zero b D.R)] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨x, hx⟩ : ∃ x, pairCopyEmbed K e x = pairCopyEmbed K e0 y := ⟨_, by
    rw [coeff_tensor_matrix_eq_sum (fun j : Fin e0 ↦ X ^ (j : ℕ)) (PolynomialFiltrations.trunc K e e0) (fun r j ↦ (coeff_X_pow _ _).symm) y
      fun j ↦ (lt_or_ge (j : ℕ) e).imp HasMatrixSplitGain.polynomial_X_pow_degree_lt (hy0 j), coeff_tensor_apply]⟩
  refine ⟨x, (mem_generated_space_iff hg).2 fun v ↦ ?_, hx.trans hy.symm⟩
  have hChangeOfBasisEq : generated_subspace_action M.W (homogeneousSubstitutionMatrix (projectiveChartMatrix (b v : OnePoint K)) e)
      (generated_subspace_action M.W (homogeneousSubstitutionMatrix (projectiveChartMatrix ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [generated_action_apply_apply_eq_mul, ← homogeneous_substitution_matrix_mul, show projectiveChartMatrix ((-b v : K) : OnePoint K) * projectiveChartMatrix (b v : OnePoint K) = 1 by
      simp [node_matrix_coe, Matrix.one_fin_two], homogeneous_substitution_matrix_one, generated_subspace_action_one_apply]
  refine ⟨_, fun j ↦ local_coeff_mem_node_step hg v (hw.node v) ?_ j, hChangeOfBasisEq⟩
  rw [← coeff_tensor_change_origin, hChangeOfBasisEq, hx, hy]

/-- Values of regular elements in the generated rational section space lie in the corresponding divisor fiber step. -/
theorem value_mem_divisor_fiber_step {c : ℤ} {w} (hw : w ∈ gen b (indexedStep D) c) {s : K} {x : M.W} (hx : HasRegularSpecialization s w x) :
    x ∈ unitSubmodule ((D.divisorFiltration.evaluationFiber (s, 1)).step c) := by
  rw [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  refine value_mem_fiber_of_mem_clear (D.saturatedDivisorFamily (D.signedRelRank c)) (Submodule.span_le.2 (fun w' hw' ↦ ?_) hw) hx
  obtain ⟨y, hy, hy'⟩ := exists_coeff_tensor_of_section hg hw' (e := D.signedRelRank c) (by simp only [DivisorFiltrationData.signedRelRank, Int.ceil_intCast]; omega)
  exact ⟨nodeDenominator b D.R, node_denominator_ne_zero _ _, D.signedRelRank c, y, SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (D.divisor_level_le_generated_of_le le_rfl) hy, hy'.symm⟩

theorem action_commutes_with_map {c : ℤ} {s : K} {x : M.W} (hx : x ∈ unitSubmodule ((D.divisorFiltration.evaluationFiber (s, 1)).step c)) :
    ∃ w ∈ gen b (indexedStep D) c, HasRegularSpecialization s w x := by
  rw [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2] at hx
  change x ∈ unitSubmodule ((D.saturatedDivisorFamily (D.signedRelRank c)).evaluationFiber (s, 1)) at hx
  rw [DivisorFiltrationData.divisor_generated_eval_eq_diagonal _ _ (by simp : ((s, 1) : K × K) ≠ 0), mem_unit_submodule_iff, SubspaceSystem.Sub.mem_subspace_map] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨pairCopyEmbed K (D.signedRelRank c) y, ?_, ?_⟩
  · by_cases h : c + (D.signedRelRank c : ℤ) ≤ D.totalWindowRadius + 1
    · have h' := coeff_tensor_mem_gen_of_span hg ((min_le_left _ _).trans (Nat.le_add_right _ (2 * D.totalWindowRadius))) hy (c := c) (by push_cast; omega)
      rw [coeff_tensor_mul_matrix (le_of_eq (by rw [clearing_poly_eq_double_node_denom hg, natDegree_node_denominator, DivisorFiltrationData.totalWindowRadius, mul_sum]))] at h'
      exact (Submodule.smul_mem_iff _ (poly_to_rat_ne_zero (clearing_poly_eq_double_node_denom hg ▸ node_denominator_ne_zero _ _))).1 h'
    · have h0 : D.signedRelRank c = 0 := by simp only [DivisorFiltrationData.signedRelRank, Int.ceil_intCast] at h ⊢; omega
      rw [coeff_tensor_apply, sum_eq_zero  fun i _ ↦ absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using has_value_coeff_tensor s (D.signedRelRank c) y

end

section
open Matrix
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem sl2_mul_entry (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem sl2_inv_entries : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem diag_inv_mul_entries (j : Fin 2) :
    ((sl2DiagonalTorus t)⁻¹ * g) 0 j = t * g 0 j ∧ ((sl2DiagonalTorus t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl2_inv_entries (sl2DiagonalTorus t)
  rw [sl2_mul_entry, sl2_mul_entry, h₀, h₁, h₂, h₃]
  simp [sl2DiagonalTorus]
theorem mul_diag_inv_entries (i : Fin 2) :
    (g * (sl2DiagonalTorus t)⁻¹) i 0 = t * g i 0 ∧ (g * (sl2DiagonalTorus t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl2_inv_entries (sl2DiagonalTorus t)
  rw [sl2_mul_entry, sl2_mul_entry, h₀, h₁, h₂, h₃]
  simp [sl2DiagonalTorus, mul_comm]
end Entries

theorem even_node_product_eq_denom_mul_self : finiteNodeMultiplicityProduct n Finset.univ (fun v => (b v : OnePoint K)) = nodeDenominator b n * nodeDenominator b n := by
  rw [finiteNodeMultiplicityProduct, nodeDenominator, ← prod_mul_distrib]
  exact prod_congr rfl fun v _ ↦ by rw [← pow_add, ← two_mul]; rfl

private theorem mem_regular_of_mul_poly_eq {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * polyToRatFunc q = polyToRatFunc p) : r ∈ shiftedReference (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (poly_to_rat_ne_zero fun e ↦ hq (by simp [e])) h]
  exact div_poly_mem_regular_of_eval_ne p hq

/-- Columns represented by even sections give a regular matrix after removing the prescribed local node factor. -/
theorem regular_node_factor_of_sections (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, SatisfiesNodeMultiplicityBounds n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = polyToRatFunc (x j) / polyToRatFunc (nodeDenominator b n)) (h₁ : ∀ j, g 1 j = polyToRatFunc (y j) / polyToRatFunc (nodeDenominator b n)) (v : Fin k) :
    IsRegularSL2At (b v : OnePoint K) ((constantLift (sl2ProjectiveSection (l v)) * sl2DiagonalTorus (localParamPowUnit (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := exists_node_denominator_cofactor n hb v
  have hScalarSignOrAnnihilation : polyToRatFunc q ≠ 0 := poly_to_rat_ne_zero fun e ↦ hq (by simp [e])
  have hP' : polyToRatFunc (nodeDenominator b n) = localParameter (b v) ^ n v * polyToRatFunc q := by rw [hP, map_mul, map_pow, poly_to_rat_X_sub_C]
  have row : ∀ i j, ((constantLift (sl2ProjectiveSection (l v)))⁻¹ * g) i j =
      polyToRatFunc (C ((sl2ProjectiveSection (l v))⁻¹ i 0) * x j + C ((sl2ProjectiveSection (l v))⁻¹ i 1) * y j) /
        polyToRatFunc (nodeDenominator b n) := fun i j ↦ by
    rw [sl2_mul_entry, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [IsRegularSL2At, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · refine mem_regular_of_mul_poly_eq (C ((sl2ProjectiveSection (l v))⁻¹ 0 0) * x j + C ((sl2ProjectiveSection (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (diag_inv_mul_entries _ _ j).1, row, hP']
    simp only [localParamPowUnit, Units.val_mk0]
    field_simp [local_parameter_ne_zero]
  · obtain ⟨r, hr⟩ : (X - C (b v)) ^ (2 * n v) ∣ C ((sl2ProjectiveSection (l v))⁻¹ 1 0) * x j + C ((sl2ProjectiveSection (l v))⁻¹ 1 1) * y j := by
      have key : (X - C (b v)) ^ (2 * n v) ∣ fiberEquationPolynomial (l v) (x j) (y j) := by
        rcases (h j).2.2 v (mem_univ v) with h | h
        · simp [h]
        · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
      rw [(sl2_inv_entries _).2.2.1, (sl2_inv_entries _).2.2.2]
      generalize l v = s at key
      rcases s with _ | w
      · convert key.neg_right using 1
        show C (-1) * x j + C 0 * y j = -x j
        simp
      · convert key using 1
        show C (-w) * x j + C 1 * y j = y j - C w * x j
        simp
        ring
    refine mem_regular_of_mul_poly_eq r hq ?_
    rw [mul_assoc, (diag_inv_mul_entries _ _ j).2, row, hP', hr, map_mul, map_pow, poly_to_rat_X_sub_C]
    simp only [localParamPowUnit, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [local_parameter_ne_zero]
    ring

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
    (h : SatisfiesNodeMultiplicityBounds n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : SatisfiesNodeMultiplicityBounds n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = finiteNodeMultiplicityProduct n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (embedTransportSlot : f * y = f' * x) (s : K) :
    D'.divisorFiltration.evaluationFiber (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.projectiveOrbitFiltration (evalProjectivePolynomialPair f f' s) ⊞₂ D.divisorFiltration.evaluationFiber (s, 1) := by
  have hP := poly_to_rat_ne_zero (node_denominator_ne_zero b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![polyToRatFunc x / polyToRatFunc (nodeDenominator b n), polyToRatFunc x' / polyToRatFunc (nodeDenominator b n);
      polyToRatFunc y / polyToRatFunc (nodeDenominator b n), polyToRatFunc y' / polyToRatFunc (nodeDenominator b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_one_iff_eq (mul_ne_zero hP hP),
          ← map_mul polyToRatFunc (nodeDenominator b n), ← even_node_product_eq_denom_mul_self, ← hd]
        simp only [map_sub, map_mul]
        ring⟩
  have h₀ : ∀ j, g 0 j = polyToRatFunc (![x, x'] j) / polyToRatFunc (nodeDenominator b n) := fun j ↦ by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = polyToRatFunc (![y, y'] j) / polyToRatFunc (nodeDenominator b n) := fun j ↦ by fin_cases j <;> rfl
  have hN := natDegree_node_denominator b n
  have hc : RelatesRealizations b (fun v => sl2ProjectiveSection (l v)) n G g := by
    refine ⟨fun v ↦ ⟨_, regular_node_factor_of_sections (D := ![∑ v, n v - G, ∑ v, n v + G]) (node_coords_injective hg) g
      (fun j ↦ by fin_cases j <;> assumption) h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
      fun s hs i j ↦ ?_, ⟨g * (sl2DiagonalTorus (ratXPowUnit K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩
    · fin_cases i <;> fin_cases j <;> exact div_poly_mem_regular_of_eval_ne _ (node_denominator_eval_ne_of_off n hs)
    obtain ⟨hx, hy, -⟩ := h
    obtain ⟨hx', hy', -⟩ := h'
    simp only [IsRegularSL2At, Fin.forall_fin_two, mul_diag_inv_entries, h₀, h₁, ratXPowUnit, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact zpow_mul_div_mem_infty _ (node_denominator_ne_zero b n) (by simp; omega)
  have hcol : polyToRatFunc f * g 1 0 = polyToRatFunc f' * g 0 0 := by
    rw [h₀, h₁, cons_val_zero, cons_val_zero, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, embedTransportSlot]
  obtain ⟨a, c, hac⟩ := hf
  have hRatBezout : polyToRatFunc a * polyToRatFunc f + polyToRatFunc c * polyToRatFunc f' = 1 := by simpa using congrArg polyToRatFunc hac
  have hMatrixDetNeZero : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = polyToRatFunc a * g 0 0 + polyToRatFunc c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = polyToRatFunc f * ℓ := by linear_combination (-g 0 0) * hRatBezout - polyToRatFunc c * hcol - polyToRatFunc f * hℓ
  have e₁ : g 1 0 = polyToRatFunc f' * ℓ := by linear_combination (-g 1 0) * hRatBezout + polyToRatFunc a * hcol - polyToRatFunc f' * hℓ
  have hBasePos : ℓ ≠ 0 := fun h0 ↦ by simp [e₀, e₁, h0] at hMatrixDetNeZero
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ hBasePos
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (polyToRatFunc a * g 0 1 + polyToRatFunc c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (sl2DiagonalTorus (Units.mk0 ℓ hBasePos) * sl2UpperUnipotent β)) i j = polyToRatFunc (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, sl2_mul_entry]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [sl2DiagonalTorus, sl2UpperUnipotent]
    · linear_combination ℓ⁻¹ * e₀ + polyToRatFunc f * hinv
    · linear_combination (-(g 0 0) * (polyToRatFunc a * g 0 1 + polyToRatFunc c * g 1 1)) * hinv - polyToRatFunc c * hMatrixDetNeZero
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + polyToRatFunc f' * hinv
    · linear_combination (-(g 1 0) * (polyToRatFunc a * g 0 1 + polyToRatFunc c * g 1 1)) * hinv + polyToRatFunc a * hMatrixDetNeZero
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  let g₀ : SpecialLinearGroup (Fin 2) K := ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by rw [det_fin_two_of]; linear_combination hs⟩
  have h₀ : ∀ i j, IsRegularAtProjectivePoint (s : OnePoint K) ((g * (sl2DiagonalTorus (Units.mk0 ℓ hBasePos) * sl2UpperUnipotent β)) i j) ∧
      g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (sl2DiagonalTorus (Units.mk0 ℓ hBasePos) * sl2UpperUnipotent β)) i j) := fun i j ↦ by
    rw [hM]
    refine ⟨mem_regular_algebra_iff.1 (poly_mem_regular_at_coe s _), ?_⟩
    rw [RatFunc.eval_algebraMap]
    fin_cases i <;> fin_cases j <;> simp [g₀]
  have key : ∀ a a' : ℝ, (((2 * G : ℕ) : ℝ≥0) • unitFiltrationAction (S.ρ g₀) S.toIntegerProjectionGrading.gradingFiltration).step a ⊓ (D.divisorFiltration.evaluationFiber (s, 1)).step a' ≤
      (D'.divisorFiltration.evaluationFiber (s, 1)).step (a + a') := fun a a' ↦ by
    have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u ↦ by
      rw [map_inv]; exact congrArg (fun f : M.toSubspaceSystem.admissibleEndomorphismAlgebra ↦ f.1 u) (Units.inv_mul (S.ρ g₀))
    refine le_of_unit_submodule_le fun y hy' ↦ ?_
    have h₁ := unit_submodule_mono inf_le_left hy'
    rw [← unit_filtration_action_smul, unit_filtration_action_step] at h₁
    obtain ⟨u, hu, rfl⟩ := mem_unit_submodule_end_image_iff.1 h₁
    have hu' : u ∈ unitSubmodule ((D.divisorFiltration.evaluationFiber (s, 1)).step (⌈a'⌉ : ℤ)) := by
      have := unit_submodule_mono ((stabilizes_generated_spaces_and_fibers D (S.ρ g₀⁻¹).1 fun v a ↦ S.stab_rho_of_stable (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
        (mem_unit_submodule_end_image_iff.2 ⟨_, unit_submodule_mono inf_le_right hy', rfl⟩)
      rw [inv] at this
      simpa only [D.generated_fiber_step_eq, DivisorFiltrationData.signedRelRank, Int.ceil_intCast] using this
    rw [← sum_proj_apply_of_bounded hS u, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases h0 : (S.π i).1 u = 0
    · simp [h0]
    obtain ⟨R, hR⟩ := scalar_extension_comparison S hS
    have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x ↦ by rw [hR]; rfl
    have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x ↦ by rw [hR]; rfl
    obtain ⟨w, hw, hwx⟩ := action_commutes_with_map hg hu'
    have statusFlagWeight := R.action_respects_evaluation s _ g₀ h₀ _ _ (has_value_base_change (R.π i) hwx)
    rw [hρ, hπ] at statusFlagWeight
    refine unit_submodule_mono ((D'.divisorFiltration.evaluationFiber (s, 1)).anti ?_) (value_mem_divisor_fiber_step (hg' ▸ hg) (R.action_proj_mem_shifted_gen hc (fun v a ↦ ?_)
      (fun v a i x hx ↦ ?_) (fun v a i x hx ↦ ?_) (Units.mk0 ℓ hBasePos) β i hw) statusFlagWeight)
    · push_cast
      linarith [step_le_weight_of_proj_ne_zero hu h0, Int.le_ceil a']
    · exact hR ▸ stable_unit_submodule_of_stable S hS (hy v a)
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
      nodePairingScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      nodePairingScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.divisorFiltration.evaluationFiber (s, 1) =
      ((nodePairingScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.projectiveOrbitFiltration (evalProjectivePolynomialPair f g s) ⊞₂ D.divisorFiltration.evaluationFiber (s, 1) := by
  classical
  have hb : Set.InjOn (fun v ↦ (b v : OnePoint K)) (univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (RationalSectionTransfer.node_coords_injective hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_even_section_splitting n univ _ l hb
  have key {f g} := score_dichotomy_of_split (f := f) (g := g) hb hG h h' hd
  have fib {f g} := RationalSectionTransfer.fiber_eq_box_of_section_split (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases embedTransportSlot : f * y = g * x
  · rw [(key hfg).1 embedTransportSlot, fib hfg embedTransportSlot s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := hScoreMaximal f₀ g₀ h₀; have h2 := (key hfg).2 embedTransportSlot
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [MetricCone.zero_smul']

end

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ScoreAsymptotics
section

section scoreMaxima
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

/-- For even weights every coprime pair has the same distinguished even score or lies below its negative. -/
theorem exists_even_score_dichotomy (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → projectiveDiagonalNodeScore a N f g = 2 * G ∨ projectiveDiagonalNodeScore a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, -, h⟩ := exists_dominant_pair_even_weights ha N
  exact ⟨G, fun f g hfg ↦ (em _).imp (h f g hfg).1 (h f g hfg).2⟩

theorem maximizer_score_nonneg_of_even (ha : ∀ v, Even (a v)) (h : IsOptimalProjectivePolynomialPair a N f g) : 0 ≤ projectiveDiagonalNodeScore a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := exists_maximizer_nonneg_of_even a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem maximizer_of_nonneg_r3 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 ≤ projectiveDiagonalNodeScore a N f g) : IsOptimalProjectivePolynomialPair a N f g := by
  obtain ⟨G, hG⟩ := exists_even_score_dichotomy ha N
  have := hG f g h
  exact ⟨h, fun f' g' h' ↦ by have := hG f' g' h'; omega⟩


/-- For even weights, every coprime pair either induces the maximizing map or has score at most the negative maximum. -/
theorem map_eq_or_score_le_neg_max (ha : ∀ v, Even (a v)) (h : IsOptimalProjectivePolynomialPair a N f g) (h' : IsCoprime f' g') :
    evalProjectivePolynomialPair f g = evalProjectivePolynomialPair f' g' ∨ projectiveDiagonalNodeScore a N f' g' ≤ -projectiveDiagonalNodeScore a N f g := by
  by_cases hp' : 0 < projectiveDiagonalNodeScore a N f' g'
  · exact Or.inl (pair_map_eq_of_cross_mul_eq h.1 h' (cross_mul_eq_of_positive_scores ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := exists_even_score_dichotomy ha N
  have := hG f g h.1
  have := hG f' g' h'
  have := maximizer_score_nonneg_of_even ha h
  right
  omega

/-- A positive-score coprime pair induces the same projective map as every maximizing pair for even weights. -/
theorem maximizer_map_eq_of_positive (ha : ∀ v, Even (a v)) (h : IsOptimalProjectivePolynomialPair a N f g) (h' : IsCoprime f' g')
    (hp : 0 < projectiveDiagonalNodeScore a N f' g') : evalProjectivePolynomialPair f g = evalProjectivePolynomialPair f' g' :=
  (map_eq_or_score_le_neg_max ha h h').resolve_right fun e ↦ by
    have := maximizer_score_nonneg_of_even ha h
    omega

/-- The supremum of the integer scores of coprime polynomial pairs for the prescribed node weights. -/
def maxScore (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ projectiveDiagonalNodeScore a N f g = x}

theorem max_score_eq_of_maximizer (h : IsOptimalProjectivePolynomialPair a N f g) : maxScore a N = projectiveDiagonalNodeScore a N f g :=
  IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, by rintro _ ⟨f', g', h', rfl⟩; exact h.2 f' g' h'⟩

/-- The maximum score for even weights is Lipschitz with respect to the sum of absolute weight differences. -/
theorem abs_max_score_sub_le_sum {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |maxScore a N - maxScore a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_maximizer_nonneg_of_even a ha N
  obtain ⟨f', g', h', -⟩ := exists_maximizer_nonneg_of_even a' ha' N
  rw [max_score_eq_of_maximizer h, max_score_eq_of_maximizer h', abs_le]
  obtain ⟨l1, l2⟩ := abs_le.1 (abs_score_sub_le_sum a a' N f g)
  obtain ⟨l3, l4⟩ := abs_le.1 (abs_score_sub_le_sum a a' N f' g')
  constructor <;> linarith [h.2 f' g' h'.1, h'.2 f g h.1]

theorem score_le_sum_weights (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    projectiveDiagonalNodeScore a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, valuation_node_pairing_bound (a v) (id v) (id v) f g ≤ a v := fun v _ ↦ by
    unfold valuation_node_pairing_bound
    split_ifs <;> omega
  rw [projectiveDiagonalNodeScore, nodePairingScore]
  linarith [sum_le_sum hc, Int.natCast_nonneg (polynomialPairNatDegree f g)]
end scoreMaxima

section Expand
variable {k : Type} [Field k]

theorem pair_degree_expand (q : ℕ) (f g : k[X]) : polynomialPairNatDegree (expand k q f) (expand k q g) = q * polynomialPairNatDegree f g := by
  simp only [polynomialPairNatDegree, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem line_form_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    fiberEquationPolynomial l (expand k q f) (expand k q g) = expand k q (fiberEquationPolynomial l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

variable {p : ℕ} [Fact p.Prime]

/-- Prime expansion multiplies the projective vanishing order by the characteristic. -/
theorem projective_order_expand_prime (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    projectiveVanishingOrder b (p * D) (expand _ p q) = p * projectiveVanishingOrder b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    classical simp [ZMod.expand_card, ← count_roots, roots_pow]

/-- Prime expansion scales each local pairing by the characteristic when the node weight is scaled accordingly. -/
theorem node_score_expand_prime (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    valuation_node_pairing_bound (p * a) b l (expand _ p f) (expand _ p g) = p * valuation_node_pairing_bound a b l f g := by
  unfold valuation_node_pairing_bound
  rw [line_form_expand, pair_degree_expand, projective_order_expand_prime]
  simp only [expand_eq_zero (Fact.out : p.Prime).pos]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

/-- Simultaneously expanding the polynomial pair and multiplying the weights by the prime scales its score by that prime. -/
theorem score_expand_prime (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    projectiveDiagonalNodeScore (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * projectiveDiagonalNodeScore a N f g := by
  simp only [projectiveDiagonalNodeScore, nodePairingScore, node_score_expand_prime, pair_degree_expand]
  push_cast
  rw [mul_sub, mul_sum]
  ring


end Expand

end

section
open Filter Topology
open scoped NNReal

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section iteratedExpansion
/-- Iterated prime expansion scales the score by the corresponding prime power. -/
theorem score_expand_prime_pow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : projectiveDiagonalNodeScore (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * projectiveDiagonalNodeScore a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, score_expand_prime, ih]

theorem pair_map_expand_prime_pow (f g : (ZMod p)[X]) (j : ℕ) :
    evalProjectivePolynomialPair (expand _ (p ^ j) f) (expand _ (p ^ j) g) = evalProjectivePolynomialPair f g := by
  funext s
  simp only [evalProjectivePolynomialPair, pair_degree_expand, coeff_expand_mul' (pow_pos (Fact.out : p.Prime).pos j), expand_eval, ZMod.pow_card_pow]

/-- Iterated prime expansion preserves maximizers for correspondingly scaled even weights. -/
theorem maximizer_expand_prime_pow (ha : ∀ v, Even (a v)) (h : IsOptimalProjectivePolynomialPair a N f g) (j : ℕ) :
    IsOptimalProjectivePolynomialPair (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) :=
  maximizer_of_nonneg_r3 (fun v ↦ (ha v).mul_left _) (by simpa using h.1.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by rw [score_expand_prime_pow]; exact mul_nonneg (by positivity) (maximizer_score_nonneg_of_even ha h))

end iteratedExpansion

section normalizedError
theorem prime_pow_real_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

/-- An integer error bound between two prime power levels induces the corresponding normalized real inequality. -/
theorem normalize_abs_sub_le_sum {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := prime_pow_real_pos (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w ↦ by
    rw [pow_add]; field_simp [(prime_pow_real_pos (p := p) e).ne', (prime_pow_real_pos (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

/-- The difference of normalized maximum scores is bounded by the total difference of normalized even weights. -/
theorem normalized_max_score_sub_le (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(maxScore a' N : ℝ) / p ^ (e + j) - maxScore a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  obtain ⟨f, g, h, -⟩ := exists_maximizer_nonneg_of_even a ha N
  apply normalize_abs_sub_le_sum
  rw [max_score_eq_of_maximizer h, ← score_expand_prime_pow, ← max_score_eq_of_maximizer (maximizer_expand_prime_pow ha h j)]
  exact abs_max_score_sub_le_sum ha' fun v ↦ (ha v).mul_left _

/-- The normalized score of an expanded pair changes by at most the total normalized weight difference. -/
theorem normalized_expanded_score_sub_le (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(projectiveDiagonalNodeScore a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - projectiveDiagonalNodeScore a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply normalize_abs_sub_le_sum
  rw [← score_expand_prime_pow]
  exact abs_score_sub_le_sum _ _ _ _ _
end normalizedError

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem wt_even (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem wt_le_and_lt_add_two (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem normalized_weight_le (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (prime_pow_real_pos e)]; linarith [(wt_le_and_lt_add_two ω e v).1]

theorem weight_sub_error_le_normalized_wt (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (prime_pow_real_pos e), sub_mul, div_mul_cancel₀ _ (prime_pow_real_pos e).ne']
  linarith [(wt_le_and_lt_add_two ω e v).2]

theorem tendsto_const_div_prime_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- Dividing the even rounded weight by the corresponding prime power recovers the original weight in the limit. -/
theorem tendsto_normalized_wt (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (tendsto_const_div_prime_pow (p := p) 2))
    tendsto_const_nhds (weight_sub_error_le_normalized_wt ω · v) (normalized_weight_le ω · v)

omit [Fact p.Prime] in
theorem wt_prime_mul_eq_succ (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

/-- The total absolute difference from fixed reference weights converges under normalized rounding. -/
theorem tendsto_sum_abs_wt_sub_const (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ ↦ (((tendsto_normalized_wt ω v).comp (tendsto_atTop_mono (Nat.le_add_left · e) tendsto_id)).sub tendsto_const_nhds).abs

/-- The sum of absolute differences of two normalized rounded weight families converges to their total absolute difference. -/
theorem tendsto_sum_abs_wt_sub_wt (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ ↦ ((tendsto_normalized_wt ω v).sub (tendsto_normalized_wt ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

/-- The distance between normalized maxima at two levels is bounded by twice the node count divided by the smaller prime power. -/
private theorem dist_normalized_max_scores_le (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((maxScore (wt p ω m) N : ℝ) / p ^ m) (maxScore (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (normalized_max_score_sub_le (wt_even ω e) (wt_even ω _) e j).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun v _ ↦ abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [prime_pow_real_pos e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [normalized_weight_le ω (e + j) v, weight_sub_error_le_normalized_wt ω (e + j) v, normalized_weight_le ω e v, weight_sub_error_le_normalized_wt ω e v]

/-- The normalized maximal scores of the rounded weights converge to a nonnegative real number. -/
theorem exists_normalized_max_score_limit (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (maxScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e ↦ (maxScore (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e ↦ 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm ↦ ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (dist_normalized_max_scores_le ω N hn) (dist_normalized_max_scores_le ω N hm))
    · simpa using ((tendsto_const_div_prime_pow (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e ↦ div_nonneg ?_ (prime_pow_real_pos e).le⟩, hδ⟩
  obtain ⟨f, g, h, h'⟩ := exists_maximizer_nonneg_of_even _ (wt_even ω e) N
  exact_mod_cast max_score_eq_of_maximizer h ▸ h'

/-- A positive normalized maximum limit gives a common eventual projective map for every sequence of maximizing pairs. -/
theorem exists_eventual_maximizer_map {δ : ℝ} (hδ : Tendsto (fun e => (maxScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, IsOptimalProjectivePolynomialPair (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, evalProjectivePolynomialPair (F m) (G m) = φ := by
  obtain ⟨e, he1, hSecondLevelBound⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((tendsto_const_div_prime_pow (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb, -⟩ := exists_maximizer_nonneg_of_even _ (wt_even ω e) N
  rw [max_score_eq_of_maximizer hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (sum_le_card_nsmul _ _ _ fun v _ ↦ abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [normalized_weight_le ω e v, weight_sub_error_le_normalized_wt ω e v, div_pos two_pos (prime_pow_real_pos (p := p) e)]
  rw [mul_div_assoc] at hSecondLevelBound
  refine ⟨evalProjectivePolynomialPair f g, fun F G hFG ↦ ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_sum_abs_wt_sub_const ω (fun v ↦ (wt p ω e v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds (by linarith : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| < projectiveDiagonalNodeScore (wt p ω e) N f g / p ^ e)))
  refine eventually_atTop.2 ⟨e + J, fun m hm ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (normalized_expanded_score_sub_le (N := N) (wt p ω e) (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (prime_pow_real_pos (e + j))).1 (by linarith [hJ j (by omega)])
  rw [maximizer_map_eq_of_positive (wt_even ω _) (hFG _) (by simpa using hb.1.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), pair_map_expand_prime_pow]

/-- There is a sequence of coprime maximizing polynomial pairs for every level of the rounded weights. -/
theorem exists_maximizer_sequence (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsOptimalProjectivePolynomialPair (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m ↦ exists_maximizer_nonneg_of_even _ (wt_even ω m) N
  exact ⟨F, G, h⟩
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
  obtain ⟨δ, hδ⟩ := exists_normalized_max_score_limit ω N
  exact ⟨δ, if h0 : 0 < δ then (exists_eventual_maximizer_map ω hδ h0).choose else id, fun f g hb ↦
    ⟨hδ.congr fun e ↦ by rw [max_score_eq_of_maximizer (hb e)], fun h0 ↦ by rw [dif_pos h0]; exact (exists_eventual_maximizer_map ω hδ h0).choose_spec f g hb⟩⟩
/-- The nonnegative limit of normalized maximal scores for even approximations to the given real weights. -/
def limitScore (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (exists_score_limit_and_stable_map N ω).choose
/-- The projective map eventually induced by maximizing pairs whenever the normalized score limit is positive. -/
def limitPointMap (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exists_score_limit_and_stable_map N ω).choose_spec.choose
/-- The limiting normalized maximum score for a constant family of node weights. -/
abbrev uniformLimitScore (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := limitScore N fun _ => ω
/-- The limiting projective map selected for a constant family of node weights. -/
abbrev uniformLimitMap (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  limitPointMap N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
/-- Normalized maximizing scores converge to the limit score, and positive limit score forces eventual equality with the selected projective map. -/
theorem maximizer_limit_spec (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsOptimalProjectivePolynomialPair (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (projectiveDiagonalNodeScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limitScore N ω)) ∧
      (0 < limitScore N ω → ∀ᶠ e in atTop, evalProjectivePolynomialPair (f e) (g e) = limitPointMap N ω) :=
  (exists_score_limit_and_stable_map N ω).choose_spec.choose_spec f g h
private theorem tendsto_max_score_div_prime_pow :
    Tendsto (fun e ↦ (maxScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (limitScore N ω)) := by
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  exact (maximizer_limit_spec N ω F G hb).1.congr fun e ↦ by rw [max_score_eq_of_maximizer (hb e)]
/-- A fixed coprime pair with positive normalized expansion limit determines both the limit score and the limiting projective map. -/
theorem limit_of_positive_expanded_score {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (projectiveDiagonalNodeScore (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (limitScore N ω : ℝ) = δ ∧ limitPointMap N ω = evalProjectivePolynomialPair f g := by
  have hc e : IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := h.map (expand _ (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < projectiveDiagonalNodeScore (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he ↦ by exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_real_pos e)).1 he
  have hd := tendsto_nhds_unique (tendsto_max_score_div_prime_pow N ω) (hl.congr' (hpos.mono fun e he ↦ by
    dsimp only; rw [max_score_eq_of_maximizer (maximizer_of_nonneg_r3 (wt_even ω e) (hc e) he.le)]))
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  obtain ⟨e, he, hp⟩ := (((maximizer_limit_spec N ω F G hb).2 (by rwa [← NNReal.coe_pos, hd])).and hpos).exists
  exact ⟨hd, by rw [← he, maximizer_map_eq_of_positive (wt_even ω e) (hb e) (hc e) hp, pair_map_expand_prime_pow]⟩
/-- The limit score is Lipschitz with respect to the sum of absolute differences of real node weights. -/
theorem abs_limit_score_sub_le : |(limitScore N ω : ℝ) - limitScore N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_max_score_div_prime_pow N ω).sub (tendsto_max_score_div_prime_pow N ω')).abs
    (tendsto_sum_abs_wt_sub_wt ω ω') fun e ↦ by simpa only [add_zero] using normalized_max_score_sub_le (N := N) (wt_even ω' e) (wt_even ω e) e 0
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
  refine le_of_tendsto_of_tendsto (s.1.add s'.1) (tendsto_sum_abs_wt_sub_wt ω ω') (((s.2 h1).and (s'.2 h2)).mono fun e ⟨e1, e2⟩ ↦ ?_)
  have h3 := (map_eq_or_score_le_neg_max (wt_even ω' e) (hb' e) (hb e).1).resolve_left (by rw [e1, e2]; exact h.symm)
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
  exact_mod_cast score_le_sum_weights (wt p ω e) N (F e) (G e)
/-- Multiplying every weight by the prime scales the limit score and preserves the selected map whenever the score is positive. -/
theorem limit_score_and_map_prime_mul : limitScore N (fun v => p * ω v) = p * limitScore N ω ∧
    (0 < limitScore N ω → limitPointMap N (fun v => p * ω v) = limitPointMap N ω) := by
  have h1 := tendsto_nhds_unique (tendsto_max_score_div_prime_pow N (p * ω ·))
      ((((tendsto_max_score_div_prime_pow N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e ↦ by
    simp only [Function.comp_apply, wt_prime_mul_eq_succ, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)])
  refine ⟨by exact_mod_cast h1, fun h0 ↦ ?_⟩
  obtain ⟨F, G, hb⟩ := exists_maximizer_sequence ω N
  obtain ⟨e, he1, hSecondLevelBound⟩ := (((maximizer_limit_spec N (p * ω ·) (F <| · + 1) (G <| · + 1) fun e ↦ by
    rw [wt_prime_mul_eq_succ]; exact hb (e + 1)).2 (by rw [← NNReal.coe_pos, h1]; exact mul_pos (Nat.cast_pos.2 (Nat.Prime.pos Fact.out)) h0)).and
    ((tendsto_add_atTop_nat 1).eventually ((maximizer_limit_spec N ω F G hb).2 h0))).exists
  exact he1.symm.trans hSecondLevelBound
end Real
end

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ProjectiveCoordinates
section

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def constraintProjection (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

/-- Homogeneous evaluation is the finite sum of the polynomial coefficients times the corresponding homogeneous monomials. -/
theorem hom_eval_eq_coeff_sum (D : ℕ) (q : k[X]) (x y : A) :
    constraintProjection D q x y = ∑ i ∈ range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  simp only [constraintProjection, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem hom_eval_C_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    constraintProjection D (C c * q) x y = algebraMap k A c * constraintProjection D q x y := by simp [constraintProjection]

theorem hom_eval_sum {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    constraintProjection D (∑ i ∈ s, q i) x y = ∑ i ∈ s, constraintProjection D (q i) x y := by simp [constraintProjection]

/-- Homogeneous evaluation preserves products when the declared degrees bound the polynomial degrees. -/
theorem hom_eval_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    constraintProjection (D + E) (p * q) x y = constraintProjection D p x y * constraintProjection E q x y := by
  rw [constraintProjection, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem natDegree_linear_pow_le {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem hom_eval_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    constraintProjection n (L ^ n) x y = constraintProjection 1 L x y ^ n := by
  induction n with
  | zero => simp [constraintProjection]
  | succ n ih => rw [pow_succ, hom_eval_mul (natDegree_linear_pow_le hL n) hL, ih, pow_succ]

theorem hom_eval_linear (a b : k) (x y : A) :
    constraintProjection 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [hom_eval_eq_coeff_sum, sum_range_succ, coeff_C, coeff_X]
  ring

theorem hom_eval_mul_coords (D : ℕ) (q : k[X]) (c x y : A) : constraintProjection D q (c * x) (c * y) = c ^ D * constraintProjection D q x y := by
  rw [hom_eval_eq_coeff_sum, hom_eval_eq_coeff_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (mem_range_succ_iff.mp hi)]
  ring

/-- Homogeneous evaluation after two linear substitutions agrees with evaluation at the substituted homogeneous coordinates. -/
theorem hom_eval_comp_linear (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    constraintProjection D (constraintProjection D q L L') x y = constraintProjection D q (constraintProjection 1 L x y) (constraintProjection 1 L' x y) := by
  rw [hom_eval_eq_coeff_sum D q L L', hom_eval_sum, hom_eval_eq_coeff_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hm := hom_eval_mul (natDegree_linear_pow_le hL i) (natDegree_linear_pow_le hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)] at hm
  rw [algebraMap_eq, mul_assoc, hom_eval_C_mul, hm, hom_eval_linear_pow hL, hom_eval_linear_pow hL', mul_assoc]

/-- The chosen numerator coordinate of a projective point, equal to one at infinity. -/
def projectiveNumerator (s : OnePoint k) : k := s.elim 1 id
/-- The chosen denominator coordinate of a projective point, equal to zero at infinity and one elsewhere. -/
def projectiveDenominator (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := constraintProjection D q (projectiveNumerator s) (projectiveDenominator s)
def windowLogLinearForm (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem natDegree_left_le_pair_degree (f g : k[X]) : f.natDegree ≤ polynomialPairNatDegree f g := le_max_left _ _

theorem natDegree_right_le_pair_degree (f g : k[X]) : g.natDegree ≤ polynomialPairNatDegree f g := le_max_right _ _

theorem projective_val_infty (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := by
  show constraintProjection D q (1 : k) 0 = _
  rw [hom_eval_eq_coeff_sum, sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ ↦ .inr (by omega)

theorem projective_val_coe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := by
  show constraintProjection D q v 1 = _
  rw [constraintProjection, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem nat_degree_linear_form_le_one (s : OnePoint k) : (windowLogLinearForm s).natDegree ≤ 1 := by
  induction s using OnePoint.rec <;> simp [windowLogLinearForm]

theorem projective_val_point_factor (s : OnePoint k) : val 1 (windowLogLinearForm s) s = 0 := by
  induction s using OnePoint.rec <;> simp [projective_val_infty, projective_val_coe, windowLogLinearForm, coeff_one]

/-- A linear polynomial vanishing at a projective point is a constant multiple of the point factor. -/
theorem exists_C_mul_point_factor {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * windowLogLinearForm s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [projective_val_infty, windowLogLinearForm]⟩
  | coe v =>
    rw [projective_val_coe hL] at h; simp at h
    exact ⟨a, by rw [show b = -(a * v) by linear_combination h]; simp [windowLogLinearForm]; ring⟩

theorem coprime_point_factor_of_val_ne_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (windowLogLinearForm s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [projective_val_coe hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd ↦ h (dvd_iff_isRoot.mp hd)

theorem line_form_eq_hom_eval (l : OnePoint k) (f g : k[X]) : fiberEquationPolynomial l f g = constraintProjection 1 (windowLogLinearForm l) g f := by
  cases l with
  | infty => show f = constraintProjection 1 (1 : k[X]) g f; simp [constraintProjection]
  | coe v =>
    rw [show windowLogLinearForm (v : OnePoint k) = C 1 * X + C (-v) by simp [windowLogLinearForm, sub_eq_add_neg], hom_eval_linear]
    show g - C v * f = _; simp [algebraMap_eq]; ring

/-- The map of a polynomial pair is the projective ratio of its homogeneous values at the common pair degree. -/
theorem pair_map_eq_ratio_vals (f g : k[X]) (s : OnePoint k) :
    evalProjectivePolynomialPair f g s = projectiveRatio (val (polynomialPairNatDegree f g) f s) (val (polynomialPairNatDegree f g) g s) := by
  induction s using OnePoint.rec <;> simp [projective_val_infty, projective_val_coe, natDegree_left_le_pair_degree, natDegree_right_le_pair_degree,
    evalProjectivePolynomialPair]

/-- A projective order bound is equivalent to factoring off the corresponding point factor power with the remaining degree budget. -/
theorem le_order_iff_factor_pow_mul {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ projectiveVanishingOrder b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = windowLogLinearForm b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h ↦ ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem projective_order_C_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    projectiveVanishingOrder b D (C c * q) = projectiveVanishingOrder b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  induction b using OnePoint.rec <;> simp [projectiveVanishingOrder, natDegree_C_mul hc, rootMultiplicity_mul, hc, hq]

private theorem false_of_both_top_coeff_zero {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (polynomialPairNatDegree f g) = 0)
    (hg : g.coeff (polynomialPairNatDegree f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [polynomialPairNatDegree, hgd] using hg
  exact not_isCoprime_zero_zero h

/-- Coprime polynomial coordinates cannot vanish simultaneously at a projective point when evaluated at their common degree. -/
theorem coprime_pair_vals_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomialPairNatDegree f g) f s ≠ 0 ∨ val (polynomialPairNatDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [projective_val_infty, projective_val_infty]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact false_of_both_top_coeff_zero h e hc.1 hc.2
    · have e' : polynomialPairNatDegree g f = polynomialPairNatDegree f g := max_comm _ _
      exact false_of_both_top_coeff_zero h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [projective_val_coe (natDegree_left_le_pair_degree f g), projective_val_coe (natDegree_right_le_pair_degree f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

/-- The common degree bound is attained if either homogeneous coordinate is nonzero at infinity. -/
theorem pair_degree_eq_of_val_infty_ne {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : polynomialPairNatDegree f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [projective_val_infty] at h <;> simp [polynomialPairNatDegree, le_natDegree_of_ne_zero h]

theorem projective_ratio_mul_cancel {c : k} (hc : c ≠ 0) (x y : k) : projectiveRatio (c * x) (c * y) = projectiveRatio x y := by
  by_cases hx : x = 0 <;> simp [projectiveRatio, hx, hc, mul_div_mul_left]

/-- Every nonzero coordinate pair is a nonzero scalar multiple of the chosen coordinates of its projective ratio. -/
theorem exists_scalar_mul_ratio_coords {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * projectiveNumerator (projectiveRatio x y) ∧ x = c * projectiveDenominator (projectiveRatio x y) := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨y, by simpa using h, by simp [projectiveRatio, projectiveNumerator, projectiveDenominator]⟩
  · exact ⟨x, hx, by simp [projectiveRatio, projectiveNumerator, projectiveDenominator, hx, mul_div_cancel₀]⟩

end

section

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def subtractProfiles (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  constraintProjection D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem natDegree_mobius_subst_le (D : ℕ) (q : k[X]) : (subtractProfiles γ D q).natDegree ≤ D := by
  rw [subtractProfiles, hom_eval_eq_coeff_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  rw [algebraMap_eq, mul_assoc]
  exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ((add_le_add (natDegree_linear_pow_le natDegree_linear_le i)
    (natDegree_linear_pow_le natDegree_linear_le _)).trans (Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)).le))

/-- Homogeneous evaluation of a substituted polynomial agrees with evaluation at the matrix-transformed coordinates. -/
theorem hom_eval_mobius_subst (D : ℕ) (q : k[X]) (x y : A) : constraintProjection D (subtractProfiles γ D q) x y =
    constraintProjection D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [subtractProfiles, hom_eval_comp_linear _ _ natDegree_linear_le natDegree_linear_le, hom_eval_linear, hom_eval_linear]

/-- Successive homogeneous substitutions correspond to multiplication of their coordinate matrices. -/
theorem mobius_subst_comp (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : subtractProfiles γ' D (subtractProfiles γ D q) = subtractProfiles (γ * γ') D q := by
  rw [subtractProfiles, hom_eval_mobius_subst, subtractProfiles]
  congr 1 <;> simp only [algebraMap_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem mobius_subst_inv_subst {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : subtractProfiles γ⁻¹ D (subtractProfiles γ D q) = q := by
  rw [mobius_subst_comp, mul_inv_cancel]; simp [subtractProfiles, constraintProjection, hq]

theorem mobius_subst_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : subtractProfiles γ D q = 0 ↔ q = 0 :=
  ⟨fun h ↦ by rw [← mobius_subst_inv_subst γ hq, h]; simp [subtractProfiles, constraintProjection], by rintro rfl; simp [subtractProfiles, constraintProjection]⟩

/-- Möbius substitution respects multiplication with additive degree bounds. -/
theorem mobius_subst_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    subtractProfiles γ (D + E) (p * q) = subtractProfiles γ D p * subtractProfiles γ E q := hom_eval_mul hp hq _ _

theorem mobius_subst_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : subtractProfiles γ n (L ^ n) = subtractProfiles γ 1 L ^ n :=
  hom_eval_linear_pow hL n _ _

private theorem mobius_subst_add (D : ℕ) (p q : k[X]) : subtractProfiles γ D (p + q) = subtractProfiles γ D p + subtractProfiles γ D q := by
  simp [subtractProfiles, constraintProjection]

theorem line_form_sub (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    fiberEquationPolynomial l (subtractProfiles γ D f) (subtractProfiles γ D g) = subtractProfiles γ D (fiberEquationPolynomial l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [fiberEquationPolynomial, subtractProfiles, constraintProjection, homogenize_sub, algebraMap_eq]

private theorem det_fin_two_ne_zero : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using γ.det_ne_zero

theorem matrix_coords_ne_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  have := det_fin_two_ne_zero γ
  by_contra! H
  refine h.elim (· (mul_left_cancel₀ this ?_)) (· (mul_left_cancel₀ this ?_))
  · linear_combination γ 1 1 * H.1 - γ 0 1 * H.2
  · linear_combination γ 0 0 * H.2 - γ 1 0 * H.1

theorem projective_coords_ne_zero (s : OnePoint k) : projectiveNumerator s ≠ 0 ∨ projectiveDenominator s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [projectiveNumerator, projectiveDenominator]

variable [DecidableEq k]

theorem smul_point_eq_ratio_coords (s : OnePoint k) :
    γ • s = projectiveRatio (γ 1 0 * projectiveNumerator s + γ 1 1 * projectiveDenominator s) (γ 0 0 * projectiveNumerator s + γ 0 1 * projectiveDenominator s) := by
  induction s using OnePoint.rec <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, projectiveRatio, projectiveNumerator, projectiveDenominator]

/-- At each point, homogeneous substitution scales evaluation at the transformed point by a fixed nonzero scalar raised to the degree. -/
theorem exists_scale_projective_val_subst (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (subtractProfiles γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, ha, hb⟩ := exists_scalar_mul_ratio_coords (matrix_coords_ne_zero γ (projective_coords_ne_zero s)).symm
  refine ⟨c, hc, fun D q ↦ ?_⟩
  rw [smul_point_eq_ratio_coords]
  unfold val
  rw [hom_eval_mobius_subst, ← hom_eval_mul_coords, ← ha, ← hb]
  simp

/-- Pulling back the factor of a transformed point gives a nonzero constant multiple of the original point factor. -/
theorem subst_point_factor_of_smul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ subtractProfiles γ 1 (windowLogLinearForm (γ • b)) = C c * windowLogLinearForm b := by
  obtain ⟨c', -, hc'⟩ := exists_scale_projective_val_subst γ b
  obtain ⟨c, hc⟩ := exists_C_mul_point_factor (natDegree_mobius_subst_le γ 1 _) (by rw [hc', projective_val_point_factor, mul_zero])
  refine ⟨c, fun h0 ↦ (by cases γ • b with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v : windowLogLinearForm (γ • b) ≠ 0) ?_, hc⟩
  rwa [h0, C_0, zero_mul, mobius_subst_eq_zero_iff γ (nat_degree_linear_form_le_one _)] at hc

theorem order_smul_le_order_subst (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder (γ • b) D q ≤ projectiveVanishingOrder b D (subtractProfiles γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (le_order_iff_factor_pow_mul hq h₀).1 le_rfl
  generalize projectiveVanishingOrder (γ • b) D q = m at hD hqr ⊢
  obtain ⟨c, -, hc⟩ := subst_point_factor_of_smul γ b
  subst hD hqr
  refine (le_order_iff_factor_pow_mul (natDegree_mobius_subst_le γ _ _) (mt (mobius_subst_eq_zero_iff γ hq).1 h₀)).2
    ⟨E, C (c ^ m) * subtractProfiles γ E r, rfl, (natDegree_C_mul_le _ _).trans (natDegree_mobius_subst_le γ E r), ?_⟩
  rw [mobius_subst_mul γ (natDegree_linear_pow_le (nat_degree_linear_form_le_one _) m) hr, mobius_subst_linear_pow γ (nat_degree_linear_form_le_one _),
    hc, mul_pow, ← C_pow]
  ring

/-- The vanishing order of a substituted polynomial equals the original order at the transformed point. -/
theorem projective_order_mobius_subst (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder b D (subtractProfiles γ D q) = projectiveVanishingOrder (γ • b) D q := by
  have := order_smul_le_order_subst γ⁻¹ (γ • b) (natDegree_mobius_subst_le γ D q) (mt (mobius_subst_eq_zero_iff γ hq).1 h₀)
  rw [inv_smul_smul, mobius_subst_inv_subst γ hq] at this
  exact le_antisymm this (order_smul_le_order_subst γ b hq h₀)

/-- The homogeneous coordinates of a substituted coprime polynomial pair have no common projective zero. -/
theorem subst_pair_vals_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomialPairNatDegree f g) (subtractProfiles γ (polynomialPairNatDegree f g) f) s ≠ 0 ∨ val (polynomialPairNatDegree f g) (subtractProfiles γ (polynomialPairNatDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, statusFlagWeight⟩ := exists_scale_projective_val_subst γ s
  simpa [statusFlagWeight, hc] using coprime_pair_vals_ne_zero h (γ • s)

private theorem coprime_of_coprime_linear_comb {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  rcases h with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · exact ⟨α * a + β, α * b, by rw [← h, ← hw]; ring⟩
  · exact ⟨α * a, α * b + β, by rw [← h, ← hw]; ring⟩

theorem projective_val_linear_comb (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp [val, constraintProjection]

theorem natDegree_linear_comb_le_pair_degree (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ polynomialPairNatDegree f g :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_right_le_pair_degree f g))
    ((natDegree_C_mul_le _ _).trans (natDegree_left_le_pair_degree f g)))

end

section

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem pair_degree_map (f g : k[X]) : polynomialPairNatDegree (f.map φ) (g.map φ) = polynomialPairNatDegree f g := by
  simp [polynomialPairNatDegree]
theorem line_form_map (l : OnePoint k) (f g : k[X]) :
    fiberEquationPolynomial (l.map φ) (f.map φ) (g.map φ) = (fiberEquationPolynomial l f g).map φ := by
  induction l using OnePoint.rec <;> simp [fiberEquationPolynomial]
/-- Vanishing order at a projective point is preserved by extension of the coefficient field. -/
theorem projective_order_map (b : OnePoint k) (D : ℕ) (q : k[X]) :
    projectiveVanishingOrder (b.map φ) D (q.map φ) = projectiveVanishingOrder b D q := by
  induction b using OnePoint.rec <;> simp [projectiveVanishingOrder, ← eq_rootMultiplicity_map φ.injective]
/-- The local pairing is unchanged by a field homomorphism applied to the points and polynomial coordinates. -/
theorem node_score_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    valuation_node_pairing_bound a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = valuation_node_pairing_bound a b l f g := by
  unfold valuation_node_pairing_bound
  rw [line_form_map, pair_degree_map, projective_order_map]
  split_ifs <;> simp_all
theorem projective_ratio_map (x y : k) : projectiveRatio (φ x) (φ y) = (projectiveRatio x y).map φ := by
  by_cases x = 0 <;> simp_all [projectiveRatio]
/-- Projective evaluation of polynomial pairs commutes with coefficient field extension. -/
theorem pair_map_field_map (f g : k[X]) (s : OnePoint k) :
    evalProjectivePolynomialPair (f.map φ) (g.map φ) (s.map φ) = (evalProjectivePolynomialPair f g s).map φ := by
  induction s using OnePoint.rec <;> simp [evalProjectivePolynomialPair, pair_degree_map, ← projective_ratio_map]
end

end Shukta.DigitFiltrations.ProjectiveCoordinates
namespace Shukta.DigitFiltrations
section
open ProjectiveCoordinates

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
/-- The degree-bounded polynomial obtained by homogeneous substitution of a general linear matrix into the source coordinates. -/
def mobiusPullback (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] := subtractProfiles γ D q
/-- Changing source coordinates preserves coprimality and transports the weighted score and projective map by precomposition. -/
theorem score_and_map_source_transform (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (mobiusPullback γ (polynomialPairNatDegree f g) f) (mobiusPullback γ (polynomialPairNatDegree f g) g) ∧
      nodePairingScore a N b l (mobiusPullback γ (polynomialPairNatDegree f g) f) (mobiusPullback γ (polynomialPairNatDegree f g) g) =
        nodePairingScore a N (fun v => γ • b v) l f g ∧
      ∀ s, evalProjectivePolynomialPair (mobiusPullback γ (polynomialPairNatDegree f g) f) (mobiusPullback γ (polynomialPairNatDegree f g) g) s =
        evalProjectivePolynomialPair f g (γ • s) := by
  unfold mobiusPullback
  have e := pair_degree_eq_of_val_infty_ne (natDegree_mobius_subst_le γ _ f) (natDegree_mobius_subst_le γ _ g) (subst_pair_vals_ne_zero γ h OnePoint.infty)
  refine ⟨?_, ?_, fun s ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := id h
    obtain ⟨c, hc0, hc⟩ := subst_point_factor_of_smul γ (γ⁻¹ • OnePoint.infty)
    rw [smul_inv_smul] at hc
    change subtractProfiles γ 1 1 = _ at hc
    have h1 := mobius_subst_linear_pow γ (L := 1) (by simp) (max a.natDegree b.natDegree + polynomialPairNatDegree f g)
    rw [one_pow, hc, ← hab, mobius_subst_add, mobius_subst_mul γ (le_max_left _ _) (natDegree_left_le_pair_degree f g),
      mobius_subst_mul γ (le_max_right _ _) (natDegree_right_le_pair_degree f g)] at h1
    refine coprime_of_coprime_linear_comb h1 ((subst_pair_vals_ne_zero γ h (γ⁻¹ • OnePoint.infty)).imp ?_ ?_) <;>
      intro statusFlagWeight <;>
      exact ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
        (coprime_point_factor_of_val_ne_zero (natDegree_mobius_subst_le γ _ _) statusFlagWeight)).pow_left
  · simp only [nodePairingScore, e]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    have hq := PolynomialSplitting.line_form_degree_le_pair_degree (l v) f g
    simp only [valuation_node_pairing_bound, e, line_form_sub, mobius_subst_eq_zero_iff γ hq]
    by_cases h0 : fiberEquationPolynomial (l v) f g = 0 <;> simp [h0, projective_order_mobius_subst γ (b v) hq]
  · obtain ⟨c, hc, H⟩ := exists_scale_projective_val_subst γ s
    rw [pair_map_eq_ratio_vals, pair_map_eq_ratio_vals, e, H, H, projective_ratio_mul_cancel (pow_ne_zero _ hc)]
/-- Changing target coordinates preserves coprimality and the weighted score while postcomposing the projective map. -/
theorem score_and_map_target_transform (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      nodePairingScore a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f)
          (C (γ 0 0) * g + C (γ 0 1) * f) =
        nodePairingScore a N b l f g ∧
      ∀ s, evalProjectivePolynomialPair (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s =
        γ • evalProjectivePolynomialPair f g s := by
  have e := pair_degree_eq_of_val_infty_ne (natDegree_linear_comb_le_pair_degree (γ 1 0) (γ 1 1) f g)
    (natDegree_linear_comb_le_pair_degree (γ 0 0) (γ 0 1) f g) (by
    simpa only [projective_val_linear_comb] using (matrix_coords_ne_zero γ (coprime_pair_vals_ne_zero h OnePoint.infty).symm).symm)
  refine ⟨?_, ?_, fun s ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := h
    obtain ⟨u, hu⟩ := (isUnit_C.2 (det_fin_two_ne_zero γ).isUnit).exists_left_inv
    simp only [map_sub, map_mul] at hu
    exact ⟨u * (C (γ 0 0) * a - C (γ 0 1) * b), u * (C (γ 1 1) * b - C (γ 1 0) * a), by linear_combination u * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * hab + hu⟩
  · simp only [nodePairingScore, e]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    obtain ⟨c, hc, h'⟩ := subst_point_factor_of_smul γ (l v)
    have hl := hom_eval_mobius_subst γ 1 (windowLogLinearForm (γ • l v)) g f
    rw [h', hom_eval_C_mul] at hl
    simp only [algebraMap_eq, ← line_form_eq_hom_eval] at hl
    simp [valuation_node_pairing_bound, e, ← hl, projective_order_C_mul _ _ hc, hc]
  · obtain ⟨c, hc, hy, hx⟩ := exists_scalar_mul_ratio_coords (coprime_pair_vals_ne_zero h s)
    rw [pair_map_eq_ratio_vals, pair_map_eq_ratio_vals, e, projective_val_linear_comb, projective_val_linear_comb, smul_point_eq_ratio_coords]
    exact (congrArg₂ projectiveRatio (by linear_combination γ 1 0 * hy + γ 1 1 * hx) (by linear_combination γ 0 0 * hy + γ 0 1 * hx)).trans
      (projective_ratio_mul_cancel hc _ _)
omit [DecidableEq k] in
/-- Field extension preserves the weighted score and commutes with the associated projective map. -/
theorem score_and_map_field_extension {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : nodePairingScore a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) =
      nodePairingScore a N b l f g ∧
      ∀ s, evalProjectivePolynomialPair (f.map φ) (g.map φ) (s.map φ) = (evalProjectivePolynomialPair f g s).map φ := by
  exact ⟨by simp only [nodePairingScore, pair_degree_map, node_score_map],
    pair_map_field_map φ f g⟩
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


/-- The sum of projective vanishing orders of a nonzero polynomial over a finite set is bounded by its declared degree. -/
theorem sum_projective_order_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  calc ∑ v ∈ N, projectiveVanishingOrder v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), projectiveVanishingOrder v D q :=
        sum_le_sum_of_subset fun v hv ↦ by cases v <;> simp_all [S, e]
    _ = (D - q.natDegree) + ∑ x ∈ S, q.roots.count x := by
        rw [sum_insert (by simp [e]), sum_map]
        simp [e]
    _ ≤ (D - q.natDegree) + Multiset.card q.roots := Nat.add_le_add_left ((sum_le_sum_of_subset subset_union_left).trans_eq (Multiset.sum_count_eq_card (s := S ∪ q.roots.toFinset) fun x hx ↦ by simp [hx])) _
    _ ≤ D := by have := card_roots' q; omega

theorem projective_order_le_degree {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    projectiveVanishingOrder v D q ≤ D := by
  simpa using sum_projective_order_le hq hD {v}

theorem projective_order_pow {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    projectiveVanishingOrder v (n * D) (q ^ n) = n * projectiveVanishingOrder v D q := by
  cases v with
  | infty =>
    simp only [projective_order_infty, natDegree_pow, mul_tsub]
  | coe x =>
    simp only [projective_order_coe]
    induction n with
    | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
    | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]; ring

theorem pair_degree_pow (f g : k[X]) (n : ℕ) : polynomialPairNatDegree (f ^ n) (g ^ n) = n * polynomialPairNatDegree f g := by
  unfold polynomialPairNatDegree
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

/-- A coprime pair whose line form vanishes identically has degree zero. -/
theorem pair_degree_zero_of_line_form_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : fiberEquationPolynomial l f g = 0) :
    polynomialPairNatDegree f g = 0 := by
  cases l with
  | infty =>
    obtain rfl : f = 0 := hl
    simp [polynomialPairNatDegree, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)]
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.mp hl
    have := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have := natDegree_C_mul_le v f
    unfold polynomialPairNatDegree
    omega

theorem line_form_zero_point_unique {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : fiberEquationPolynomial l f g = 0) (hl' : fiberEquationPolynomial l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l <;> cases l' <;> simp only [line_form_infty, line_form_coe] at hl hl'
  · rfl
  · exact absurd hl' (hinf _ hl)
  · exact absurd hl (hinf _ hl')
  · rename_i v w
    rw [C_inj.mp (mul_right_cancel₀ (fun hf ↦ hinf _ hf hl) (by linear_combination hl' - hl : C v * f = C w * f))]

theorem node_score_eq_min_of_ne_zero (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : fiberEquationPolynomial l f g ≠ 0) :
    valuation_node_pairing_bound a b l f g = min (a : ℤ) (2 * projectiveVanishingOrder b (polynomialPairNatDegree f g) (fiberEquationPolynomial l f g) - a) := by
  simp [valuation_node_pairing_bound, hl]

theorem node_score_le_weight (a : ℕ) (b l : OnePoint k) (f g : k[X]) : valuation_node_pairing_bound a b l f g ≤ a := by
  unfold valuation_node_pairing_bound
  split_ifs <;> simp

/-- A constant coprime pair has uniform score at most twice the weight minus the total node weight. -/
theorem uniform_score_le_of_degree_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomialPairNatDegree f g = 0) : projectiveDiagonalNodeScore (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hPointwiseTermControl : ∀ v ∈ N,
      valuation_node_pairing_bound a v v f g ≤ -a + if fiberEquationPolynomial v f g = 0 then 2 * (a : ℤ) else 0 := fun v _ ↦ by
    split_ifs with h0
    · linarith [node_score_le_weight a v v f g]
    · rw [node_score_eq_min_of_ne_zero a v v h0, hD, Nat.le_zero.mp (projective_order_le_degree h0 ((PolynomialSplitting.line_form_degree_le_pair_degree v f g).trans hD.le) v)]
      simp
  have hsum := sum_le_sum hPointwiseTermControl
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hZeroFormCardLeOne : ((N.filter fun v ↦ fiberEquationPolynomial v f g = 0).card : ℤ) ≤ 1 := by
    exact_mod_cast card_le_one.mpr fun x hx y hy ↦ line_form_zero_point_unique h (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [show projectiveDiagonalNodeScore (fun _ ↦ a) N f g = ∑ v ∈ N, valuation_node_pairing_bound a v v f g by
    simp [projectiveDiagonalNodeScore, nodePairingScore, hD]]
  nlinarith [Int.natCast_nonneg a]

/-- A nonconstant coprime pair has uniform score given by the sum of truncated local orders minus twice its degree. -/
theorem uniform_score_eq_sum_min (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomialPairNatDegree f g ≠ 0) :
    projectiveDiagonalNodeScore (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) - a) - 2 * polynomialPairNatDegree f g := by
  unfold projectiveDiagonalNodeScore nodePairingScore
  congr 1
  exact sum_congr rfl fun v _ ↦
    node_score_eq_min_of_ne_zero a v v fun h0 ↦ hD (pair_degree_zero_of_line_form_zero h h0)

theorem line_order_le_pair_degree {f g : k[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) (v : OnePoint k) :
    projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) ≤ polynomialPairNatDegree f g :=
  projective_order_le_degree (fun h0 ↦ hD (pair_degree_zero_of_line_form_zero h h0)) (PolynomialSplitting.line_form_degree_le_pair_degree v f g) v

/-- The uniform score of a nonconstant coprime pair is bounded using the node count and the common polynomial degree. -/
theorem uniform_score_le_card_mul_min (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomialPairNatDegree f g ≠ 0) :
    projectiveDiagonalNodeScore (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * polynomialPairNatDegree f g - a) - 2 * polynomialPairNatDegree f g := by
  rw [uniform_score_eq_sum_min a N h hD, ← nsmul_eq_mul, ← sum_const]
  exact sub_le_sub_right (sum_le_sum fun v _ ↦ min_le_min le_rfl (by have := line_order_le_pair_degree h hD v; omega)) _

/-- Every coprime pair has nonpositive uniform score on a set of two projective points. -/
theorem uniform_score_nonpos_of_card_two (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : projectiveDiagonalNodeScore (fun _ => a) N f g ≤ 0 := by
  by_cases hD : polynomialPairNatDegree f g = 0
  · simpa [h2] using uniform_score_le_of_degree_zero a N h hD
  · have ht := uniform_score_le_card_mul_min a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    omega

end

section

variable {k : Type} [Field k]

theorem wronskian_sub_C_mul (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

/-- A nonzero Wronskian has degree at most twice the degree of the polynomial pair minus two. -/
theorem wronskian_natDegree_add_two_le {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * polynomialPairNatDegree f g := by
  have hf := natDegree_left_le_pair_degree f g
  have hg := natDegree_right_le_pair_degree f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have hlc : f.coeff (polynomialPairNatDegree f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by rintro rfl; exact hW (wronskian_zero_left g))
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (polynomialPairNatDegree f g) = g.coeff (polynomialPairNatDegree f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ polynomialPairNatDegree f g - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
    rw [coeff_sub, coeff_C_mul]
    obtain rfl | hn' : n = polynomialPairNatDegree f g ∨ polynomialPairNatDegree f g < n := by omega
    · rw [hc, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  rw [← wronskian_sub_C_mul f g c] at hW ⊢
  have := natDegree_wronskian_lt_add hW
  omega

/-- The nonvanishing Wronskian bounds the total line form orders by twice the pair degree plus the node count minus two. -/
theorem sum_line_orders_le_of_wronskian_ne {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) + 2 ≤ 2 * polynomialPairNatDegree f g + N.card := by
  have := wronskian_natDegree_add_two_le hW
  have hsum := sum_projective_order_le hW (show (wronskian f g).natDegree ≤ 2 * polynomialPairNatDegree f g - 2 by omega) N
  have hle := sum_le_sum fun v (_ : v ∈ N) ↦ show projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) ≤ projectiveVanishingOrder v (2 * polynomialPairNatDegree f g - 2) (wronskian f g) + 1 by
    induction v using OnePoint.rec with
    | infty =>
      simp only [line_form_infty, projective_order_infty]
      have h2 := natDegree_wronskian_lt_add hW
      have h3 := natDegree_right_le_pair_degree f g
      omega
    | coe c =>
      simp only [line_form_coe, projective_order_coe]
      have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
      have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
        rw [← wronskian_sub_C_mul f g c, wronskian]
        exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
          (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
      have := (le_rootMultiplicity_iff hW).mpr hd
      omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hle
  omega

end

section

variable {p : ℕ} [Fact p.Prime]

theorem C_frobenius_pow (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem line_form_frobenius_pow (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    fiberEquationPolynomial v (f ^ p ^ i) (g ^ p ^ i) = fiberEquationPolynomial v f g ^ p ^ i := by
  cases v <;> simp [sub_pow_char_pow, mul_pow, C_frobenius_pow]

/-- A polynomial over the prime field with zero derivative is a prime power. -/
theorem exists_prime_pow_of_derivative_zero {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

/-- Every nonconstant coprime pair over the prime field is a common Frobenius power of a coprime pair with nonzero Wronskian. -/
theorem exists_separable_frobenius_root {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, polynomialPairNatDegree f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := exists_prime_pow_of_derivative_zero hf
    obtain ⟨g₁, rfl⟩ := exists_prime_pow_of_derivative_zero hg
    rw [pair_degree_pow] at hD hn
    have hFirstGrowthConstantNonneg := right_ne_zero_of_mul hD
    have hlt : polynomialPairNatDegree f₁ g₁ < n := by
      rw [← hn]
      nlinarith [hp.two_le, Nat.pos_of_ne_zero hFirstGrowthConstantNonneg]
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hBaseInfLeTarget⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) hFirstGrowthConstantNonneg rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, hBaseInfLeTarget⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

/-- Frobenius powers scale the local line form order of a nonconstant coprime pair by the corresponding prime power. -/
theorem line_order_frobenius_pow {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : projectiveVanishingOrder v (polynomialPairNatDegree (f ^ p ^ i) (g ^ p ^ i)) (fiberEquationPolynomial v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) := by
  rw [pair_degree_pow, line_form_frobenius_pow, projective_order_pow fun h0 ↦ hD (pair_degree_zero_of_line_form_zero h h0)]

theorem pair_degree_mul_X_pow_of_coprime {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    polynomialPairNatDegree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [polynomialPairNatDegree, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

/-- The uniform score of a monomial direction on three nodes satisfies two complementary linear bounds. -/
theorem three_score_mul_X_pow_le {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    projectiveDiagonalNodeScore (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := pair_degree_mul_X_pow_of_coprime h
  have := uniform_score_le_card_mul_min a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

/-- A large uniform score on three nodes forces a Frobenius monomial direction with exponent in the specified weight interval. -/
theorem three_score_bound_or_frobenius (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * projectiveDiagonalNodeScore (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : polynomialPairNatDegree f g = 0
  · have := uniform_score_le_of_degree_zero a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hBaseInfLeTarget⟩ := exists_separable_frobenius_root h hD
  have hReducedDegreeNeZero : polynomialPairNatDegree f₀ g₀ ≠ 0 := by
    rw [pair_degree_pow] at hD
    exact right_ne_zero_of_mul hD
  have hb : (2 * polynomialPairNatDegree f₀ g₀ + 1) * projectiveDiagonalNodeScore (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i) ≤ 3 * a := by
    have hA := sum_line_orders_le_of_wronskian_ne hBaseInfLeTarget N
    rw [uniform_score_eq_sum_min a N h hD]
    simp_rw [line_order_frobenius_pow h₀ hReducedDegreeNeZero i, pair_degree_pow]
    rw [h3] at hA
    set D := polynomialPairNatDegree f₀ g₀
    have key : ∀ y : ℤ, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * y - a) ≤ a + 2 * D * y := fun y ↦ by
      rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith [(Nat.cast_nonneg D : (0 : ℤ) ≤ D)]
    have hsum := sum_le_sum fun x (_ : x ∈ N) ↦ key ((p ^ i * projectiveVanishingOrder x D (fiberEquationPolynomial x f₀ g₀) : ℕ) : ℤ)
    rw [← mul_sum, sum_add_distrib, sum_const, h3, ← mul_sum] at hsum
    have hS : ∑ x ∈ N, p ^ i * projectiveVanishingOrder x D (fiberEquationPolynomial x f₀ g₀) ≤ p ^ i * (2 * D + 1) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    zify at hS
    have hDerivedEstimate := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
    simp only [nsmul_eq_mul] at hsum
    push_cast at hsum hDerivedEstimate ⊢
    linarith
  by_cases h1 : polynomialPairNatDegree f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, projectiveVanishingOrder v (polynomialPairNatDegree f₀ g₀) (fiberEquationPolynomial v f₀ g₀) = 0
    · obtain ⟨v, statusFlagWeight, ho⟩ := hz
      classical
      left
      rw [uniform_score_eq_sum_min a N h hD, ← add_sum_erase N _ statusFlagWeight, line_order_frobenius_pow h₀ hReducedDegreeNeZero, ho, mul_zero]
      have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * projectiveVanishingOrder w (polynomialPairNatDegree (f₀ ^ p ^ i) (g₀ ^ p ^ i)) (fiberEquationPolynomial w (f₀ ^ p ^ i) (g₀ ^ p ^ i)) - a) ≤ polynomialPairNatDegree (f₀ ^ p ^ i) (g₀ ^ p ^ i) := fun w _ ↦ by
        have := line_order_le_pair_degree h hD w
        omega
      have := sum_le_card_nsmul _ _ _ hle
      rw [card_erase_of_mem statusFlagWeight, h3] at this
      simp at this
      omega
    · push Not at hz
      obtain rfl : g₀ = f₀ * X := by
        have hf := natDegree_left_le_pair_degree f₀ g₀
        have hg := natDegree_right_le_pair_degree f₀ g₀
        rw [h1] at hf hg hz
        by_contra hSideCondition
        have hP : g₀ - f₀ * X ≠ 0 := sub_ne_zero.mpr hSideCondition
        have hd : (g₀ - f₀ * X).natDegree ≤ max g₀.natDegree (f₀.natDegree + 1) :=
          (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)))
        have key : ∀ v ∈ N, 1 ≤ projectiveVanishingOrder v 2 (g₀ - f₀ * X) := by
          intro v statusFlagWeight
          have hv' := hz v statusFlagWeight
          induction v using OnePoint.rec with
          | infty =>
            simp only [line_form_infty, projective_order_infty] at hv' ⊢
            omega
          | coe c =>
            simp only [line_form_coe, projective_order_coe] at hv' ⊢
            have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
            apply (rootMultiplicity_pos hP).mpr
            simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
            linear_combination hr
        have hsum := sum_projective_order_le (D := 2) hP (by omega) N
        have hcard := card_nsmul_le_sum N _ 1 key
        rw [smul_eq_mul, mul_one] at hcard
        omega
      rw [mul_pow] at h ⊢
      have := three_score_mul_X_pow_le a h3 (pow_ne_zero i (Fact.out : p.Prime).ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ polynomialPairNatDegree f₀ g₀ := by omega
    rcases le_or_gt 0 (projectiveDiagonalNodeScore (fun _ ↦ a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

/-- The uniform score of a Frobenius monomial has an explicit formula in the weight, exponent and node count. -/
theorem uniform_score_one_X_prime_pow (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    projectiveDiagonalNodeScore (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hD : polynomialPairNatDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [polynomialPairNatDegree]
  have ho : ∀ v : OnePoint (ZMod p), projectiveVanishingOrder v (p ^ e) (fiberEquationPolynomial v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    cases v with
    | infty => simp
    | coe v =>
      rw [line_form_coe, projective_order_coe, mul_one, ← C_frobenius_pow v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [uniform_score_eq_sum_min a N isCoprime_one_left (by rw [hD]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero), hD]
  simp [ho]

theorem pair_map_one_X_prime_pow (e : ℕ) : evalProjectivePolynomialPair (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  cases s <;> simp [evalProjectivePolynomialPair, polynomialPairNatDegree, projectiveRatio, coeff_one, (Fact.out : p.Prime).ne_zero, ZMod.pow_card_pow]

end

section

section RenamingActionSection
variable {k : Type} [Field k] [DecidableEq k]

/-- A positive-score map for constant even weights is invariant under simultaneous conjugation by a node-preserving projective involution. -/
theorem positive_map_involution_equivariant (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < projectiveDiagonalNodeScore (fun _ => a) N f g) (s : OnePoint k) : γ • evalProjectivePolynomialPair f g (γ • s) = evalProjectivePolynomialPair f g s := by
  obtain ⟨hB, hSourceScoreTransform, hSourceMapTransform⟩ := score_and_map_source_transform γ (fun _ ↦ a) N id (γ • ·) h
  obtain ⟨hF, hTargetScoreTransform, flatWindowProfile⟩ := score_and_map_target_transform γ (fun _ ↦ a) N id (γ • ·) hB
  have back : nodePairingScore (fun _ ↦ a) N (fun v ↦ γ • id v) (γ • ·) f g = projectiveDiagonalNodeScore (fun _ ↦ a) N f g := by
    unfold projectiveDiagonalNodeScore nodePairingScore
    congr 1
    exact sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ ↦ rfl
  have key : ∀ {F G : k[X]}, nodePairingScore (fun _ ↦ a) N id (fun v ↦ γ • γ • v) F G = projectiveDiagonalNodeScore (fun _ ↦ a) N F G :=
    fun {F G} ↦ by
      unfold projectiveDiagonalNodeScore nodePairingScore
      congr 1
      exact sum_congr rfl fun v statusFlagWeight ↦ by simp only [id, hγ v statusFlagWeight]
  have pos := hpos
  rw [← back, ← hSourceScoreTransform, ← hTargetScoreTransform, key] at pos
  rw [congrFun (pair_map_eq_of_cross_mul_eq h hF (cross_mul_eq_of_positive_scores (fun _ ↦ ha) h hF hpos pos)) s, flatWindowProfile, hSourceMapTransform]

/-- The projective transformation exchanging zero and three and fixing two and six when the characteristic differs from two. -/
def tripleInvolution (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem triple_involution_val (h2 : (2 : k) ≠ 0) : (tripleInvolution h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem triple_involution_smul_of_eq (h2 : (2 : k) ≠ 0) (s t : k) (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    tripleInvolution h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, triple_involution_val, hs']
  rw [div_eq_iff hs']
  linear_combination e

/-- The only projective fixed points of the chosen involution are six and two. -/
theorem triple_involution_fixed_points (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : tripleInvolution h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [triple_involution_val, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx ↦ by simp [triple_involution_val, OnePoint.smul_some_eq_ite, hx] at hs
    simp [triple_involution_val, OnePoint.smul_some_eq_ite, hx] at hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -(div_eq_iff hx).1 hs
    rcases mul_eq_zero.1 this with h | h <;> simp [sub_eq_zero.1 h]

end RenamingActionSection

variable {p : ℕ} [Fact p.Prime]

theorem mem_zero_two_three_iff {v : OnePoint (ZMod p)} :
    v ∈ projectiveTestNodes p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  aesop

/-- A positive-score map on the distinguished triple sends six to six or two for primes at least seven. -/
theorem positive_map_six_eq_six_or_two (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < projectiveDiagonalNodeScore (fun _ => a) (projectiveTestNodes p) f g) :
    evalProjectivePolynomialPair f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      evalProjectivePolynomialPair f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  have e := triple_involution_smul_of_eq h2
  have hN : ∀ v ∈ projectiveTestNodes p, tripleInvolution h2 • v ∈ projectiveTestNodes p ∧ tripleInvolution h2 • tripleInvolution h2 • v = v := fun v statusFlagWeight ↦ by
    rcases mem_zero_two_three_iff.1 statusFlagWeight with rfl | rfl | rfl <;>
      simp [mem_zero_two_three_iff, e 0 3 (fun h ↦ h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring), e 2 2 (fun h ↦ h2 (by linear_combination -h)) (by ring), e 3 0 (fun h ↦ h2 (by linear_combination -2 * h)) (by ring)]
  refine triple_involution_fixed_points h2 ?_
  have := positive_map_involution_equivariant (tripleInvolution h2) (fun v statusFlagWeight ↦ (hN v statusFlagWeight).1) (fun v statusFlagWeight ↦ (hN v statusFlagWeight).2) ha h hpos (6 : ZMod p)
  rwa [e 6 6 (fun h ↦ h2 (by linear_combination h)) (by ring)] at this

end

section
open Filter Topology
open scoped NNReal
open ScoreAsymptotics

def realizeFiltration (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊



theorem uniform_weight_le_prime_pow_mul (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (realizeFiltration p ω e : ℝ) ≤ p ^ e * ω := by
  have h := NNReal.coe_le_coe.2 (Nat.floor_le (a := (p : ℝ≥0) ^ e * ω / 2) (by positivity))
  push_cast at h
  unfold realizeFiltration
  push_cast
  linarith

theorem prime_pow_mul_lt_uniform_wt_add_two (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < realizeFiltration p ω e + 2 := by
  have h := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω / 2))
  push_cast at h
  unfold realizeFiltration
  push_cast
  linarith

variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)



/-- A uniform affine bound on all finite scores yields an upper bound on their normalized limit. -/
theorem uniform_limit_le_of_score_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (projectiveDiagonalNodeScore (fun _ => realizeFiltration p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (uniformLimitScore N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_maximizer_sequence (fun _ ↦ ω) N
  refine le_of_tendsto_of_tendsto' (maximizer_limit_spec _ _ f g hfg).1 (by simpa using tendsto_const_nhds.add (tendsto_const_div_prime_pow (p := p) c)) fun e ↦ ?_
  have hp := prime_pow_real_pos (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  exact h e _ _ (hfg e).1

/-- A positive normalized score for the identity direction determines the uniform limit score and makes the limiting map the identity. -/
theorem uniform_limit_eq_of_identity_pos (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (uniformLimitScore N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ uniformLimitMap N ω = id := by
  have key : ∀ e,
      (projectiveDiagonalNodeScore (fun _ ↦ realizeFiltration p ω e) N (expand _ (p ^ e) 1)
          (expand _ (p ^ e) X) : ℝ) / p ^ e =
        N.card * min ((realizeFiltration p ω e : ℝ) / p ^ e) (2 - realizeFiltration p ω e / p ^ e) - 2 := fun e ↦ by
    have hp := prime_pow_real_pos (p := p) e
    rw [map_one, expand_X, uniform_score_one_X_prime_pow, show (2 : ℝ) - realizeFiltration p ω e / p ^ e = (2 * p ^ e - realizeFiltration p ω e) / p ^ e by field_simp, min_div_div_right hp.le]
    push_cast
    field_simp
  have hw := tendsto_normalized_wt (p := p) (fun _ ↦ ω) default
  have := limit_of_positive_expanded_score N (fun _ ↦ ω) (f := 1) (g := X) isCoprime_one_left h <|
    (((hw.min (tendsto_const_nhds.sub hw)).const_mul (N.card : ℝ)).sub_const 2).congr fun e ↦ (key e).symm
  exact ⟨this.1, this.2.trans (by simpa using pair_map_one_X_prime_pow (p := p) 0)⟩


/-- The explicit positive uniform score formula extends to both endpoints of the interval by continuity. -/
theorem uniform_limit_eq_on_closed_interval {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (uniformLimitScore N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      Set.EqOn (fun x ↦ (uniformLimitScore N x : ℝ)) (fun x ↦ N.card * min (x : ℝ) (2 - x) - 2)
          (Set.Ioo u v) :=
    fun x hx ↦ (uniform_limit_eq_of_identity_pos N x (h x hx)).1
  exact heq.closure (LipschitzWith.of_dist_le_mul (K := N.card) fun x y ↦ by
      rw [Real.dist_eq, NNReal.dist_eq]
      simpa [sum_const, nsmul_eq_mul] using abs_limit_score_sub_le N (fun _ ↦ x) (fun _ ↦ y)).continuous
    (by fun_prop) (closure_Ioo huv.ne ▸ hω)


/-- The uniform limit score equals total weight minus two when the individual weight is at most one and total weight at least two. -/
theorem uniform_limit_score_lower_branch (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (uniformLimitScore N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have h2 : N.card = 2 := by
      have : 1 < N.card := by exact_mod_cast (show (1 : ℝ) < N.card by nlinarith [ω.coe_nonneg])
      omega
    rw [le_antisymm (uniform_limit_le_of_score_bound N ω (b := 0) (c := 0) fun e f g hfg ↦ by
      simpa using (Int.cast_le (R := ℝ)).2 (uniform_score_nonpos_of_card_two (realizeFiltration p ω e) h2 hfg)) (NNReal.coe_nonneg _)]
    rw [h2] at h₁ ⊢
    push_cast at h₁ ⊢
    linarith
  · have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast hc
    rw [uniform_limit_eq_on_closed_interval N ω (u := 2 / N.card)
      (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_lt_one (by linarith)]; linarith)
      (by
        rintro x ⟨hx1, hx2⟩
        rw [← NNReal.coe_lt_coe] at hx1 hx2
        push_cast at hx1 hx2
        rw [div_lt_iff₀ (by linarith)] at hx1
        rw [min_eq_left (by linarith)]; linarith)
      ⟨by rw [← NNReal.coe_le_coe]; push_cast; rw [div_le_iff₀ (by linarith)]; linarith, h₂⟩, min_eq_left (by linarith)]



/-- A positive uniform limit map is represented by a coprime pair of positive score for some even integer weight. -/
theorem exists_positive_pair_of_limit_pos (h : 0 < uniformLimitScore N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < projectiveDiagonalNodeScore (fun _ => a) N f g ∧ evalProjectivePolynomialPair f g = uniformLimitMap N ω := by
  obtain ⟨f, g, hfg⟩ := exists_maximizer_sequence (fun _ ↦ ω) N
  obtain ⟨ht, statusFlagWeight⟩ := maximizer_limit_spec _ _ f g hfg
  obtain ⟨e, he, hMapAtChosenLevel⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (statusFlagWeight h)).exists
  refine ⟨realizeFiltration p ω e, f e, g e, even_two_mul _, (hfg e).1, ?_, hMapAtChosenLevel⟩
  exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_real_pos e)).1 he

end

end Shukta.DigitFiltrations.UniformWeightBounds
namespace Shukta.DigitFiltrations
section
open scoped NNReal

open UniformWeightBounds
variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
/-- The lower uniform weight branch has score equal to total weight minus two and identity map whenever positive. -/
theorem uniform_limit_lower_and_map (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (uniformLimitScore N ω : ℝ) = N.card * ω - 2 ∧ (0 < uniformLimitScore N ω → uniformLimitMap N ω = id) := by
  have hd := uniform_limit_score_lower_branch N ω h₁ h₂
  refine ⟨hd, fun h0 ↦ (uniform_limit_eq_of_identity_pos N ω ?_).2⟩
  have hω : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith)]
  linarith [NNReal.coe_pos.2 h0]

/-- The upper three-node branch has score four minus three times the weight and identity map whenever positive. -/
theorem three_limit_upper_and_map (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (uniformLimitScore N ω : ℝ) = 4 - 3 * ω ∧ (0 < uniformLimitScore N ω → uniformLimitMap N ω = id) := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have hd : (uniformLimitScore N ω : ℝ) = 4 - 3 * ω := by
    rw [uniform_limit_eq_on_closed_interval N ω (v := 4 / 3) (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
      (by
        rintro x ⟨hx1, hx2⟩
        rw [← NNReal.coe_lt_coe] at hx1 hx2
        push_cast at hx1 hx2
        rw [h3, min_eq_right (by linarith)]; push_cast; linarith)
      ⟨h₁, by rw [← NNReal.coe_le_coe]; push_cast; linarith⟩, h3, min_eq_right (by linarith)]
    push_cast
    ring
  refine ⟨hd, fun h0 ↦ (uniform_limit_eq_of_identity_pos N ω ?_).2⟩
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith [NNReal.coe_pos.2 h0]

/-- Outside the prime power intervals, five times the three-node limit score is bounded by three times the weight. -/
theorem five_mul_three_limit_le_three_mul (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * uniformLimitScore N ω ≤ 3 * ω := by
  rw [← NNReal.coe_le_coe]
  push_cast
  suffices (uniformLimitScore N ω : ℝ) ≤ 3 * ω / 5 by linarith
  refine uniform_limit_le_of_score_bound N ω (c := 6) fun e f g hfg ↦ ?_
  have hL := uniform_weight_le_prime_pow_mul p ω e
  have h0 : (0 : ℝ) ≤ 3 * ω / 5 * p ^ e := by positivity
  rcases three_score_bound_or_frobenius (realizeFiltration p ω e) h3 hfg with h5 | ⟨j, rfl, hj, -⟩
  · have := (Int.cast_le (R := ℝ)).2 h5
    push_cast at this
    nlinarith
  · have := (Int.cast_le (R := ℝ)).2 ((three_score_mul_X_pow_le (realizeFiltration p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans (min_le_right _ _))
    push_cast at this
    have hpe := ScoreAsymptotics.prime_pow_real_pos (p := p) e
    have hj' : 2 * (p : ℝ) ^ j < 3 * realizeFiltration p ω e := by exact_mod_cast hj
    have h2 := prime_pow_mul_lt_uniform_wt_add_two p ω e
    by_contra hc
    refine h ((j : ℤ) - e) ?_
    rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
      ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
    constructor <;> nlinarith

/-- When the distinguished triple has positive limit score, the limiting map sends six to six or two. -/
theorem uniform_limit_map_six_cases (hp : 7 ≤ p) (h : 0 < uniformLimitScore (projectiveTestNodes p) ω) :
    uniformLimitMap (projectiveTestNodes p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      uniformLimitMap (projectiveTestNodes p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hc, hg, statusFlagWeight⟩ := exists_positive_pair_of_limit_pos _ ω h
  exact statusFlagWeight ▸ positive_map_six_eq_six_or_two hp ha hc hg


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
theorem node_first_rows_pairwise_independent (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    projectiveChartMatrix (N.equivFin.symm v).1 0 0 * projectiveChartMatrix (N.equivFin.symm w).1 0 1 ≠
      projectiveChartMatrix (N.equivFin.symm v).1 0 1 * projectiveChartMatrix (N.equivFin.symm w).1 0 0 := fun _ _ h ↦ rows_ne_r6 (by simpa using h)
/-- The divisor data assembled from a finite set of projective nodes and their uniformly rounded filtrations. -/
def nodeDivisorData (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (R : ℕ) : DivisorFiltrationData M N.card where
  g v := projectiveChartMatrix (N.equivFin.symm v).1
  det v := by rw [projective_chart_det_eq_one]; exact one_ne_zero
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
  nodeDivisorData (N.image (Λ.inverseIterate f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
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
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := fun a b h ↦ by
  induction a <;> induction b <;> simp_all [(algebraMap (ZMod p) K).injective.eq_iff]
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

/-- Two linear forms sharing a nonzero kernel vector are proportional when the first belongs to an invertible matrix. -/
theorem exists_smul_first_row_of_common_zero {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j ↦ ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

/-- The distinct first-row condition makes any choice of corresponding projective zeros injective. -/
theorem node_injective_of_factor_zero (D : DivisorFiltrationData M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw ↦ by_contra fun hSideCondition ↦ ?_
  obtain ⟨c, hc⟩ := exists_smul_first_row_of_common_zero (D.det v) (projective_coordinates_ne_zero (nd w)) (hvw ▸ hg v) (hg w)
  apply D.pairwise_distinct_directions hSideCondition
  simp [congrFun hc 0, congrFun hc 1]
  ring


variable [Infinite K]

/-- Extending divisor data by zero filtrations and scaling a nonzero evaluation representative leaves the fiber unchanged. -/
theorem fiber_eq_of_zero_extension (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) (hg' : ∀ v, D'.windowLogLinearForm (e v) (toRealCoordinates (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.divisorFiltration.evaluationFiber (c • p) = D.divisorFiltration.evaluationFiber p := by
  simpa using generated_fiber_shift_of_embedding D D' e (fun _ ↦ 0)
    (fun v ↦ exists_smul_first_row_of_common_zero (D.det v) (projective_coordinates_ne_zero (nd v)) (hg v) (hg' v)) (fun v ↦ by simp [hz v]) h0 p c hc

/-- The rounded divisor fiber for an injectively indexed family of projective nodes. -/
def indexedRoundConv (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (R : ℕ) (s : OnePoint K) : DigitFiltration M := (indexedDivisorData nd y R).divisorFiltration.evaluationFiber (toRealCoordinates s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → DigitFiltration M) (R R' : ℕ) (s : OnePoint K)

/-- Divisor data with the specified points and rounded filtrations give the canonical indexed rounded convolution. -/
theorem divisor_fiber_eq_indexed_round_conv (D : DivisorFiltrationData M k) (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) (hz : ∀ v, D.z v = truncateToIntegralFiltration R (y v)) :
    D.divisorFiltration.evaluationFiber (toRealCoordinates s) = indexedRoundConv nd y R s := by
  simpa [indexedRoundConv] using fiber_eq_of_zero_extension _ D (.refl _) (indexed_divisor_factor_at_node nd y R) hg hz
    (fun w hw ↦ absurd ⟨w, rfl⟩ hw) (toRealCoordinates s) one_ne_zero

/-- Reindexing by an embedding and adding zero inputs preserves the indexed rounded convolution. -/
theorem indexed_round_conv_zero_extension {targetNodes : Fin k' ↪ OnePoint K} {y' : Fin k' → DigitFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, targetNodes (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : indexedRoundConv targetNodes y' R s = indexedRoundConv nd y R s := by
  simpa [indexedRoundConv] using fiber_eq_of_zero_extension _ (indexedDivisorData targetNodes y' R) e (indexed_divisor_factor_at_node nd y R)
    (fun v ↦ hn v ▸ indexed_divisor_factor_at_node targetNodes y' R (e v)) (fun v ↦ congrArg (truncateToIntegralFiltration R) (hy v))
    (fun w hw ↦ (congrArg (truncateToIntegralFiltration R) (h0 w hw)).trans (IsBoundedIntegralFiltration.inducedConstruction.mono R.zero_le).truncateToIntegralFiltration) (toRealCoordinates s) one_ne_zero

/-- The distance between rounded convolutions is bounded by the sum of the distances between their rounded inputs. -/
theorem dist_indexed_round_conv_le : dist (indexedRoundConv nd y R s) (indexedRoundConv nd y' R' s) ≤ ∑ v, dist (truncateToIntegralFiltration R (y v)) (truncateToIntegralFiltration R' (y' v)) :=
  dist_generated_fibers_le_sum (indexedDivisorData nd y R) (indexedDivisorData nd y' R') rfl (toRealCoordinates s) (projective_coordinates_ne_zero s)

/-- The sum of the rounded input pairings with a fixed filtration is bounded by the convolution pairing. -/
theorem sum_pairing_le_indexed_round_conv (u : DigitFiltration M) : ∑ v, conePairing (truncateToIntegralFiltration R (y v)) u ≤ conePairing (indexedRoundConv nd y R s) u := PolynomialFiltrations.sum_pairing_le_pairing (indexedDivisorData nd y R) (toRealCoordinates s) (projective_coordinates_ne_zero s) u

/-- The degree of the indexed rounded convolution is the sum of the rounded input degrees. -/
theorem degree_indexed_round_conv : (indexedRoundConv nd y R s).slopeMoment = ∑ v, (truncateToIntegralFiltration R (y v)).slopeMoment := (indexedDivisorData nd y R).generated_fiber_mean_eq_sum (projective_coordinates_ne_zero s)

/-- The step ranks of an indexed rounded convolution are independent of the evaluation point. -/
theorem indexed_round_conv_step_rank_eq (s' : OnePoint K) (a : ℝ) : val ((indexedRoundConv nd y R s).step a) = val ((indexedRoundConv nd y R s').step a) := by
  simp only [indexedRoundConv, DivisorFiltrationData.generated_fiber_step_eq]
  exact (SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ (projective_coordinates_ne_zero s)).trans (SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ (projective_coordinates_ne_zero s')).symm

theorem indexed_round_conv_mono (h : ∀ v, y v ≤ y' v) : indexedRoundConv nd y R s ≤ indexedRoundConv nd y' R s := fun a ↦ by
  simp only [indexedRoundConv, FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  exact SaturatedGradedFamily.evaluation_fiber_mono (generated_step_mono_inputs (indexedDivisorData nd y R) (indexedDivisorData nd y' R) rfl (fun v a ↦ by simp only [indexedDivisorData, truncateToIntegralFiltration, ValuedFiltration.step_discretize_levels]; exact ValuedFiltration.filtration_truncate_mono _ (h v) _) a) _

/-- Compatible integer shifts of the rounded inputs shift their convolution by the sum of those integers. -/
theorem indexed_round_conv_shift (q : Fin k → ℤ) (h : ∀ v, truncateToIntegralFiltration R' (y' v) = (truncateToIntegralFiltration R (y v)).translateLevels (q v)) :
    indexedRoundConv nd y' R' s = (indexedRoundConv nd y R s).translateLevels (∑ v, q v : ℤ) := by
  simpa [indexedRoundConv] using generated_fiber_shift_of_embedding (indexedDivisorData nd y R) (indexedDivisorData nd y' R') (.refl _) q (fun v ↦ ⟨1, (one_smul K _).symm⟩) h
    (fun w hw ↦ absurd ⟨w, rfl⟩ hw) (toRealCoordinates s) 1 one_ne_zero

/-- Rank-preserving subspace homomorphisms commute with the indexed rounded convolution. -/
theorem indexed_round_conv_map_hom {M' : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M') (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    indexedRoundConv nd (fun v ↦ RankedSubspaceSystem.mapFiltration φ hφ (y v)) R s = RankedSubspaceSystem.mapFiltration φ hφ (indexedRoundConv nd y R s) :=
  generated_fiber_map_eq φ hφ (indexedDivisorData nd y R) (indexedDivisorData nd (fun v ↦ RankedSubspaceSystem.mapFiltration φ hφ (y v)) R) rfl
    (fun v ↦ by simp only [indexedDivisorData, truncateToIntegralFiltration, ← RankedSubspaceSystem.map_filtration_truncate]; rfl) (toRealCoordinates s)

/-- The rounded convolution at two distinct nodes is the box sum of the two rounded inputs. -/
theorem indexed_round_conv_fin_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → DigitFiltration M) :
    indexedRoundConv nd y R s = truncateToIntegralFiltration R (y 0) ⊞₂ truncateToIntegralFiltration R (y 1) :=
  generated_fiber_two_eq_box (indexedDivisorData nd y R) (toRealCoordinates s) (projective_coordinates_ne_zero s)

theorem indexed_round_conv_fin_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → DigitFiltration M) : indexedRoundConv nd y R s = truncateToIntegralFiltration R (y 0) := generated_fiber_one_eq_input (indexedDivisorData nd y R) (toRealCoordinates s) (projective_coordinates_ne_zero s)

theorem indexed_round_conv_fin_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → DigitFiltration M) : indexedRoundConv nd y R s = 0 := generated_fiber_empty_eq_zero (indexedDivisorData nd y R) (toRealCoordinates s) (projective_coordinates_ne_zero s)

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
  have hE : ∀ v, (move (indexedDivisorData targetNodes y R) γ).windowLogLinearForm v (toRealCoordinates (nd v)) = 0 := fun v ↦ by
    obtain ⟨c, -, hc⟩ := exists_nonzero_smul_projective_action γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have statusFlagWeight := (chart_row_eval_eq_zero_iff (targetNodes v) _).2 rfl
    simp only [DivisorFiltrationData.windowLogLinearForm, move, indexedDivisorData, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at statusFlagWeight ⊢
    linear_combination projectiveChartMatrix (γ • nd v) 0 0 * hc.1 + projectiveChartMatrix (γ • nd v) 0 1 * hc.2 + c * statusFlagWeight
  obtain ⟨c, hc₀, hc⟩ := exists_nonzero_smul_projective_action γ s
  have h₁ := generated_fiber_change_coordinates _ (move (indexedDivisorData targetNodes y R) γ) γ γ.det_ne_zero (fun _ ↦ rfl) rfl (toRealCoordinates s)
  have h₂ := fiber_eq_of_zero_extension _ _ (.refl _) (indexed_divisor_factor_at_node targetNodes y R)
    (indexed_divisor_factor_at_node targetNodes y R) (fun _ ↦ rfl) (fun w hw ↦ absurd ⟨w, rfl⟩ hw) (toRealCoordinates (γ • s)) hc₀
  rw [← divisor_fiber_eq_indexed_round_conv nd y R s _ hE (fun _ ↦ rfl), h₁, hc, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => IsAdmissibleReindexing.frobeniusAction K p

theorem frobenius_up_coe (e : ℕ) (a : K) : (Λ).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [IsAdmissibleReindexing.up, IsAdmissibleReindexing.frobeniusAction, coe_frobeniusEquiv, iterate_frobenius]

theorem projective_coordinates_up_one (e : ℕ) (s : OnePoint K) :
    ((toRealCoordinates s).1 ^ p ^ e, (toRealCoordinates s).2 ^ p ^ e) = toRealCoordinates ((Λ).up e s) := by
  cases s with
  | infty => simp [toRealCoordinates, IsAdmissibleReindexing.up, (Fact.out : p.Prime).ne_zero]
  | coe a => rw [frobenius_up_coe]; simp [toRealCoordinates]

theorem projective_chart_up_one_eq_map (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    projectiveChartMatrix ((Λ).up e s) 0 i = projectiveChartMatrix s 0 i ^ p ^ e := by
  cases s with
  | infty => fin_cases i <;> simp [projectiveChartMatrix, IsAdmissibleReindexing.up, zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
  | coe a =>
    rw [frobenius_up_coe]
    fin_cases i
    · simp [projectiveChartMatrix]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

/-- Frobenius transport of nodes and scaling of rounded inputs give the corresponding scaled rounded convolution. -/
theorem indexed_round_conv_frobenius (e : ℕ) {targetNodes : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (Λ).up e (targetNodes v))
    (hz : ∀ v, truncateToIntegralFiltration R' (y' v) = (p : ℝ≥0) ^ e • truncateToIntegralFiltration R (y v)) :
    indexedRoundConv targetNodes y' R' s = (p : ℝ≥0) ^ e • indexedRoundConv nd y R ((Λ).up e s) := by
  unfold indexedRoundConv
  rw [← projective_coordinates_up_one]
  exact PolynomialFiltrations.frobeniusAction p e (indexedDivisorData nd y R) (indexedDivisorData targetNodes y' R') (toRealCoordinates s) (projective_coordinates_ne_zero s)
    (fun v i ↦ (congrArg (fun t ↦ projectiveChartMatrix t 0 i) (h v)).trans (projective_chart_up_one_eq_map p e (targetNodes v) i)) hz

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
  simp only [IsAdmissibleReindexing.Q, pow_add, Nat.cast_mul, mul_comm]

theorem down_add_levels (f e : ℕ) (s : OnePoint K) : Λ.inverseIterate (f + e) s = Λ.inverseIterate f (Λ.inverseIterate e s) := by
  simp [IsAdmissibleReindexing.inverseIterate, Function.iterate_add, OnePoint.map_comp]

theorem up_down_add_levels (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.inverseIterate (f + e) s) = Λ.inverseIterate f s := by
  rw [add_comm, down_add_levels, IsAdmissibleReindexing.up_apply_inverse_iterate]

/-- The embedding of projective points induced by the inverse level transport. -/
def downEmbedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.inverseIterate f, Function.LeftInverse.injective (Λ.up_apply_inverse_iterate
    f)⟩

def indexedStep (f : ℕ) (x : DigitFiltration M) : DigitFiltration M := (Λ.Q f)⁻¹ • truncateToIntegralFiltration (f * Λ.q ^ f) (Λ.Q f • x)

/-- Every indexed filtration becomes integral within the specified radius after multiplication by the level scale. -/
def IsScaledIntegral (f : ℕ) (w : Fin k → DigitFiltration M) (R : ℕ) : Prop := ∀ v, IsBoundedIntegralFiltration (Λ.Q f • w v) R

theorem scaled_round_is_integral (f : ℕ) (y : Fin k → DigitFiltration M) : IsScaledIntegral Λ f (fun v => indexedStep Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [indexedStep, smul_inv_smul₀ (level_scale_ne_zero Λ f)] using truncate_to_integral_is_bounded _ (Λ.Q f • y v)

variable {Λ} in
theorem IsScaledIntegral.lift {f R : ℕ} {w : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (e : ℕ) : IsScaledIntegral Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [level_scale_add, mul_smul]
  exact (h v).smul (Λ.q ^ e)

/-- The scaled rounding error is bounded by a mesh contribution and the distance to truncation. -/
theorem dist_scaled_round_le (f : ℕ) (x : DigitFiltration M) : dist x (indexedStep Λ f x) ≤ √M.totalValuation / Λ.Q f + dist x (x.truncateRange f) := by
  have hQ := level_scale_ne_zero Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [IsAdmissibleReindexing.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.truncateRange f) _).trans (add_le_add le_rfl ?_)
  rw [indexedStep, truncateToIntegralFiltration, hc, ValuedFiltration.truncate_smul_mul_eq hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.truncateRange f)]
  rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val one_pos _).trans_eq (one_mul _)

variable [Infinite K]

/-- The indexed rounded convolution after transporting the nodes and normalizing the scaled filtrations. -/
def scaledConv (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → DigitFiltration M) (R : ℕ) (s : OnePoint K) : DigitFiltration M :=
  (Λ.Q f)⁻¹ • indexedRoundConv (nd.trans (downEmbedding Λ f)) (fun v => Λ.Q f • w v) R (Λ.inverseIterate f s)

/-- The normalized indexed convolution approximation with radius determined by the level and its scaling factor. -/
def indexedConvApprox (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (s : OnePoint K) (f : ℕ) : DigitFiltration M :=
  scaledConv Λ f nd y (f * Λ.q ^ f) s

theorem indexed_conv_approx_eq_scaled_conv (nd : Fin k ↪ OnePoint K) (y : Fin k → DigitFiltration M) (s : OnePoint K) (f : ℕ) :
    indexedConvApprox Λ nd y s f = scaledConv Λ f nd (fun v => indexedStep Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [indexedConvApprox, scaledConv]
  rw [← divisor_fiber_eq_indexed_round_conv _ _ _ _ (indexedDivisorData _ (fun v ↦ Λ.Q f • indexedStep Λ f (y v)) _) (indexed_divisor_factor_at_node _ _ _)]
  · rfl
  intro v
  simpa only [indexedDivisorData, indexedStep, smul_inv_smul₀ (level_scale_ne_zero Λ f)] using (truncate_to_integral_is_bounded _ (Λ.Q f • y v)).truncateToIntegralFiltration

variable {Λ} in
/-- At a common integral level the distance between scaled convolutions is bounded by the sum of input distances. -/
theorem dist_scaled_conv_same_level_le {f R R' : ℕ} {w w' : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (h' : IsScaledIntegral Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (scaledConv Λ f nd w R s) (scaledConv Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [scaledConv]
  rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv]
  grw [dist_indexed_round_conv_le]
  apply le_of_eq
  simp only [mul_sum, (h _).truncateToIntegralFiltration, (h' _).truncateToIntegralFiltration, MetricCone.dist_smul_eq_mul_dist, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (level_scale_ne_zero Λ f)), one_mul]
end IsFrameOrthogonal

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => IsAdmissibleReindexing.frobeniusAction K p

omit [Infinite K] in
theorem frobenius_scale_eq_prime_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [IsAdmissibleReindexing.Q, IsAdmissibleReindexing.frobeniusAction]

omit [Infinite K] in
theorem tendsto_frobenius_scale_atTop : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [frobenius_scale_eq_prime_pow, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
/-- Normalized rounding at increasing prime power levels converges to the original filtration. -/
theorem tendsto_scaled_round (x : DigitFiltration M) : Tendsto (fun f => indexedStep Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun f ↦ (dist_comm _ _).trans_le (dist_scaled_round_le _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.totalValuation)).div_atTop (tendsto_frobenius_scale_atTop (K := K) p)
    |>.add (ValuedFiltration.tendsto_dist_truncate_nat x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → DigitFiltration M) (s : OnePoint K)
variable {p}

/-- Increasing the approximation level and scaling the radius accordingly preserves the convolution of integral data. -/
theorem scaled_conv_lift_level {f R : ℕ} {w : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (e : ℕ) :
    scaledConv Λ (f + e) nd w (p ^ e * R) s = scaledConv Λ f nd w R s := by
  have hQ := frobenius_scale_eq_prime_pow (K := K) p e
  simp only [scaledConv]
  rw [indexed_round_conv_frobenius (nd.trans (downEmbedding Λ f)) (fun v ↦ (Λ).Q f • w v) _ R _ _ p e
      (targetNodes := nd.trans (downEmbedding Λ (f + e))) fun v ↦ (up_down_add_levels _ f e (nd v)).symm,
    up_down_add_levels, level_scale_add, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (level_scale_ne_zero _ e),
    mul_one]
  intro v
  rw [(h v).truncateToIntegralFiltration, level_scale_add, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).truncateToIntegralFiltration

/-- The distance between scaled convolutions at arbitrary integral levels is bounded by the sum of their input distances. -/
theorem dist_scaled_conv_le {f f' R R' : ℕ} {w w' : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (h' : IsScaledIntegral Λ f' w' R') :
    dist (scaledConv Λ f nd w R s) (scaledConv Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← scaled_conv_lift_level nd s h f', ← scaled_conv_lift_level nd s h' f, add_comm f' f]
  exact dist_scaled_conv_same_level_le (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

/-- The distance between approximations at different levels is bounded by the sum of their input approximation distances. -/
theorem dist_indexed_conv_approx_le (f f' : ℕ) :
    dist (indexedConvApprox Λ nd y s f) (indexedConvApprox Λ nd y' s f') ≤ ∑ v, dist (indexedStep Λ f (y v)) (indexedStep Λ f' (y' v)) := by
  rw [indexed_conv_approx_eq_scaled_conv, indexed_conv_approx_eq_scaled_conv]
  exact dist_scaled_conv_le nd s (scaled_round_is_integral _ f y) (scaled_round_is_integral _ f' y')

variable (p) in
/-- The limiting normalized convolution for an injectively indexed finite family of projective nodes. -/
def indexedConv : DigitFiltration M :=
  haveI : Nonempty (DigitFiltration M) := ⟨0⟩
  limUnder atTop (indexedConvApprox Λ nd y s)

variable (p) in
/-- The indexed Frobenius approximations converge to the indexed projective convolution. -/
theorem tendsto_indexed_conv_approx : Tendsto (indexedConvApprox Λ nd y s) atTop (𝓝 (indexedConv p nd y s)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_finsetSum univ fun v _ ↦ tendsto_iff_dist_tendsto_zero.1 (tendsto_scaled_round p (y v))).eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn ↦ (dist_indexed_conv_approx_le nd y y s n N).trans_lt ((sum_le_sum fun v _ ↦ dist_triangle_right _ _ (y v)).trans_lt ?_)⟩
  rw [sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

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
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => indexedConv p nd (w n) s) l (𝓝 (indexedConv p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_indexed_conv_le p nd (w n) y s) ?_
  simpa using tendsto_finsetSum univ fun v _ ↦ tendsto_iff_dist_tendsto_zero.1 (h v)

end

end Shukta.DigitFiltrations.IndexedConvolution
end
end
