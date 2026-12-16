module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.CharP.Two

/-! Introduces finite-alphabet tensors, spectral restrictions, Walsh characters, and the cone of tensor valuations. -/

@[expose] public section

namespace TensorRestrictionTheory
open Finset

def SpectralResolution {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype Y]
    (S : (V → X) → K) (T : (V → Y) → K) : Prop :=
  ∃ A : V → X → Y → K, ∀ x, S x = ∑ y : V → Y, (∏ v, A v (x v) (y v)) * T y

/-- Asserts that an element is a sum of the specified number of terms satisfying a predicate. -/
def IsFiniteSumOf {α : Type} [AddCommMonoid α] (P : α → Prop) (r : ℕ) (F : α) : Prop :=
  ∃ t : Fin r → α, (∀ i, P (t i)) ∧ F = ∑ i, t i

/-- Denotes the vector space of binary tuples of a specified length. -/
abbrev BinaryCube (n : ℕ) := Fin n → ZMod 2

/-- Gives the matrix of signs obtained from the binary dot product of the row and column indices. -/
def walshCharacterMatrix (K : Type) [Field K] (n : ℕ) : Matrix (BinaryCube n) (BinaryCube n) K :=
  fun x y => (-1) ^ (∑ i, x i * y i).val

section
open Filter

variable {M : Type*} [Mul M] [One M]

structure Cone (c : M → ℝ) (C : Set (M → ℝ)) : Prop where
  closed : IsClosed C
  add : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C
  smul : ∀ f ∈ C, ∀ a : ℝ, 0 ≤ a → a • f ∈ C
  tr : ∀ f ∈ C, ∀ S, (fun U => f (S * U)) ∈ C
  comm : ∀ f ∈ C, ∀ S T U, f (S * (T * U)) = f (T * (S * U))
  one : ∀ f ∈ C, ∀ S, f (S * 1) = f S
  pointwise_bound : ∀ f ∈ C, ∀ U, 0 ≤ f U ∧ f U ≤ c U * f 1

variable {c : M → ℝ} {C : Set (M → ℝ)}

/-- The unit normalized slice of a closed cone of bounded functions is compact. -/
lemma Cone.is_compact_normalized_cone_slice (h : Cone c C) : IsCompact {f ∈ C | f 1 = 1} :=
  (isCompact_univ_pi fun U => isCompact_Icc (a := 0) (b := c U)).of_isClosed_subset
    (h.closed.inter (isClosed_eq (continuous_apply 1) continuous_const)) fun f hf U _ => by
      simpa [hf.2] using h.pointwise_bound f hf.1 U

lemma Cone.restrictToDigitInterval (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) :
    Cone c {f ∈ C | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} := by
  refine ⟨?_, fun f hf g hg => ⟨h.add f hf.1 g hg.1, fun r hr U => ?_⟩,
    fun f hf a ha => ⟨h.smul f hf.1 a ha, fun r hr U => ?_⟩,
    fun f hf S => ⟨h.tr f hf.1 S, fun r hr U => ?_⟩,
    fun f hf => h.comm f hf.1, fun f hf => h.one f hf.1, fun f hf => h.pointwise_bound f hf.1⟩
  · simp only [Set.setOf_and, Set.setOf_forall, Set.setOf_mem_eq]
    exact h.closed.inter (isClosed_biInter fun r _ => isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop))
  · dsimp; linarith [hf.2 r hr U, hg.2 r hr U]
  · dsimp
    nlinarith [hf.2 r hr U]
  · simpa only [h.comm f hf.1 S] using hf.2 r hr (S * U)

lemma Cone.joinVal (h : Cone c C) (p : ℕ → M → ℝ) (hp : ∀ n, p n ∈ C) (N : ℕ) :
    ∑ n ∈ range N, p n ∈ C :=
  N.rec (by simpa using h.smul _ (hp 0) 0 le_rfl) fun N ih => sum_range_succ p N ▸ h.add _ ih _ (hp N)

lemma Cone.filtrationUltralimit (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) (e : ℝ × M × ℝ × M → ℝ)
    (H : ∀ ε > 0, ∃ f ∈ C, 0 < f 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 + ε * e r * f 1) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 := by
  choose p hFiniteOrExistenceWitness hp1 hApproximateConeConstraint using fun n : ℕ => H (1 / (n + 1)) (by positivity)
  let q := fun n => (p n 1)⁻¹ • p n
  have hNormalizedConeMembership : ∀ n, q n ∈ {f ∈ C | f 1 = 1} := fun n =>
    ⟨h.smul _ (hFiniteOrExistenceWitness n) _ (inv_nonneg.2 (hp1 n).le), by simp [q, (hp1 n).ne']⟩
  obtain ⟨g, ⟨hConeLimitMem, hg1⟩, hg⟩ := h.is_compact_normalized_cone_slice.ultrafilter_le_nhds ((Ultrafilter.of atTop).map q)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hNormalizedConeMembership)))
  refine ⟨g, hConeLimitMem, hg1, fun r hr => ?_⟩
  have hε := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left (Ultrafilter.of_le atTop)
  have hb := ((((continuous_apply r.2.2.2).tendsto g).comp hg).const_mul r.2.2.1).add
    (hε.mul_const (e r))
  simp at hb
  refine le_of_tendsto_of_tendsto' ((((continuous_apply r.2.1).tendsto g).comp hg).const_mul r.1)
    hb fun n => ?_
  have := mul_le_mul_of_nonneg_left (hApproximateConeConstraint n r hr) (inv_nonneg.2 (hp1 n).le)
  simp [q]
  linear_combination this + (1 / (n + 1) * e r) * inv_mul_cancel₀ (hp1 n).ne'

/-- A normalized cone element can be chosen to satisfy a uniform upper or lower comparison with a fixed translate. -/
lemma Cone.exists_normalized_shift_comparison (h : Cone c C) (S) {l : ℝ} (hl : 0 < l) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ((∀ U, l * g U ≤ g (S * U)) ∨ ∀ U, g (S * U) ≤ l * g U) := by
  let p : ℕ → M → ℝ := fun n => n.rec f fun _ q => l⁻¹ • fun U => q (S * U)
  have hFiniteOrExistenceWitness : ∀ n, p n ∈ C := fun n =>
    n.rec hf fun _ ih => h.smul _ (h.tr _ ih S) _ (inv_nonneg.2 hl.le)
  have hrec : ∀ n U, p n (S * U) = l * p (n + 1) U := fun n U =>
    (mul_inv_cancel_left₀ hl.ne' _).symm
  have hf' : ∀ U, 0 ≤ f U ∧ f U ≤ c U := fun U => by simpa [h1] using h.pointwise_bound f hf U
  have lc : ∀ U, 0 ≤ l * c U := fun U => by nlinarith [hf' U]
  have p0 := fun n U => (h.pointwise_bound _ (hFiniteOrExistenceWitness n) U).1
  have hTelescopingSum : ∀ N U, (∑ n ∈ range N, p n) (S * U)
      = l * (∑ n ∈ range N, p n) U + l * p N U - l * f U := by
    intro N U
    have := sum_range_succ' (fun n => p n U) N
    simp only [sum_range_succ] at this
    simp only [Finset.sum_apply, hrec, ← mul_sum]
    linear_combination (-l) * this
  have hB1 : ∀ N, 1 ≤ (∑ n ∈ range (N + 1), p n) 1 := fun N => by
    rw [Finset.sum_apply, sum_range_succ', show p 0 1 = 1 from h1]
    linarith [sum_nonneg fun n (_ : n ∈ range N) => p0 (n + 1) 1]
  by_cases hs : ∀ η > 0, ∃ N, p (N + 1) 1 < η
  · refine (h.filtrationUltralimit (Set.range fun U => (1, S * U, l, U)) (fun r => l * c r.2.2.2)
      fun ε hε => ?_).imp fun g ⟨hg, hg1, hR⟩ =>
        ⟨hg, hg1, Or.inr fun U => by simpa using hR _ (Set.mem_range_self U)⟩
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨_, h.joinVal p hFiniteOrExistenceWitness (N + 1), zero_lt_one.trans_le (hB1 N), ?_⟩
    simp only [Set.forall_mem_range]
    intro U
    linarith [hTelescopingSum (N + 1) U, mul_nonneg hl.le (hf' U).1,
      mul_le_mul_of_nonneg_left (h.pointwise_bound _ (hFiniteOrExistenceWitness (N + 1)) U).2 hl.le,
      mul_le_mul_of_nonneg_left hN.le (lc U),
      mul_le_mul_of_nonneg_left (hB1 N) (mul_nonneg hε.le (lc U))]
  · push_neg at hs
    obtain ⟨η, hη, hSeriesTermLowerBound⟩ := hs
    refine (h.filtrationUltralimit (Set.range fun U => (l, U, 1, S * U)) (fun r => l * c r.2.1)
      fun ε hε => ?_).imp fun g ⟨hg, hg1, hR⟩ =>
        ⟨hg, hg1, Or.inl fun U => by simpa using hR _ (Set.mem_range_self U)⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ε * η))
    refine ⟨_, h.joinVal p hFiniteOrExistenceWitness (N + 1), zero_lt_one.trans_le (hB1 N), ?_⟩
    simp only [Set.forall_mem_range]
    intro U
    have hBN : (N : ℝ) * η ≤ (∑ n ∈ range (N + 1), p n) 1 := by
      rw [Finset.sum_apply, sum_range_succ']
      have := sum_le_sum fun n (_ : n ∈ range N) => hSeriesTermLowerBound n
      simp at this
      linarith [p0 0 1]
    have e1 : 1 ≤ ε * (∑ n ∈ range (N + 1), p n) 1 := by
      nlinarith [(div_le_iff₀ (mul_pos hε hη)).1 hN]
    linarith [hTelescopingSum (N + 1) U, mul_nonneg hl.le (p0 (N + 1) U),
      mul_le_mul_of_nonneg_left (hf' U).2 hl.le, mul_le_mul_of_nonneg_left e1 (lc U)]

theorem Cone.invariantPart (h : Cone c C) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ∀ S U, g (S * U) = g S * g U := by
  classical
  have one' : ∀ {D}, Cone c D → ∀ g ∈ D, ∀ U, g (1 * U) = g U :=
    fun hD g hg U => by simpa [hD.one _ (hD.tr g hg _), hD.one g hg] using hD.comm g hg 1 U 1
  let k : ℝ × M × ℝ × M → Set (M → ℝ) := fun r =>
    ⋂ U, {g | r.1 * g (r.2.1 * U) ≤ r.2.2.1 * g (r.2.2.2 * U)}
  let t : M × {l : ℝ // 0 < l} → Set (M → ℝ) := fun i =>
    k (i.2, 1, 1, i.1) ∪ k (1, i.1, i.2, 1)
  have fin : ∀ (s : Finset _) D, Cone c D →
      ∀ f ∈ D, f 1 = 1 → ({f ∈ D | f 1 = 1} ∩ ⋂ i ∈ s, t i).Nonempty := by
    intro s
    refine Finset.induction_on s (fun D _ f hf h1 => ⟨f, ⟨hf, h1⟩, by simp⟩) ?_
    intro i s _ ih D hD f hf h1
    obtain ⟨g₀, hg₀, hShiftComparisonNormalization, hA⟩ := hD.exists_normalized_shift_comparison i.1 i.2.2 hf h1
    have hA : g₀ ∈ t i := by simpa [t, k, one' hD g₀ hg₀] using hA
    obtain ⟨r, hr, hk⟩ : ∃ r, g₀ ∈ k r ∧ k r ⊆ t i :=
      hA.elim (⟨_, ·, Set.subset_union_left⟩) (⟨_, ·, Set.subset_union_right⟩)
    obtain ⟨g, ⟨⟨hMemDepthDifference, hLevelRepresentationFormula⟩, hg1⟩, hgs⟩ := ih _ (hD.restrictToDigitInterval {r}) g₀ ⟨hg₀, by simpa [k] using hr⟩ hShiftComparisonNormalization
    exact ⟨g, ⟨hMemDepthDifference, hg1⟩, Set.mem_iInter₂.2 fun j hj => (mem_insert.1 hj).elim
      (fun e => e ▸ hk (by simpa [k] using hLevelRepresentationFormula)) (Set.mem_iInter₂.1 hgs j)⟩
  obtain ⟨g, ⟨hConeLimitMem, hg1⟩, hgt⟩ := h.is_compact_normalized_cone_slice.inter_iInter_nonempty t
    (fun i => by apply IsClosed.union <;> exact isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop))
    (fin · C h f hf h1)
  simp [t, k, one' h g hConeLimitMem] at hgt
  refine ⟨g, hConeLimitMem, hg1, fun S U => ?_⟩
  have hNonnegativeOrCompatible := fun V => (h.pointwise_bound g hConeLimitMem V).1
  have A : ∀ l > 0, (l * g U ≤ g (S * U) ∧ l ≤ g S) ∨ (g (S * U) ≤ l * g U ∧ g S ≤ l) :=
    fun l hl => by
      simpa [hg1, h.one g hConeLimitMem S] using (hgt S l hl).imp (fun h' => And.intro (h' U) (h' 1)) fun h' => And.intro (h' U) (h' 1)
  have hConeValueAddOnePos : 0 < g U + 1 := by linarith [hNonnegativeOrCompatible U]
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε => ?_ <;>
    obtain ⟨δ, total_error_nonneg, hMeshUpper⟩ : ∃ δ > 0, δ * (g U + 1) = ε :=
      ⟨ε / (g U + 1), div_pos hε hConeValueAddOnePos, div_mul_cancel₀ _ hConeValueAddOnePos.ne'⟩
  · rcases A (g S + δ) (by linarith [hNonnegativeOrCompatible S]) with ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith
    · nlinarith [hNonnegativeOrCompatible U]
  · by_cases hl : 0 < g S - δ
    · rcases A _ hl with ⟨h2, -⟩ | ⟨-, h2⟩
      · nlinarith [hNonnegativeOrCompatible U]
      · linarith
    · nlinarith [hNonnegativeOrCompatible U, hNonnegativeOrCompatible (S * U)]

end
section
variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma SpectralResolution.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : SpectralResolution S T) (h' : SpectralResolution T R) : SpectralResolution S R :=
  let ⟨A, hA⟩ := h
  let ⟨B, hB⟩ := h'
  ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => by
    simp_rw [hA, hB, mul_sum, Fintype.prod_sum, sum_mul, prod_mul_distrib, mul_assoc]
    exact sum_comm⟩

omit [Fintype X] in
lemma SpectralResolution.subtractProfiles {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : SpectralResolution S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma SpectralResolution.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : SpectralResolution S T :=
  .subtractProfiles (fun _ _ => 1) g fun x => by simp [h]

lemma SpectralResolution.reductionChain_refl (S : (V → X) → K) : SpectralResolution S S :=
  .sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma SpectralResolution.localExpansion {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : SpectralResolution S T :=
  .subtractProfiles (fun v x => if v = o then a x else 1) g fun x => by simp [h]

/-- Forms the pointwise product on paired inputs by evaluating each tensor on its corresponding component. -/
def tensorProductLocalFactorization (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma SpectralResolution.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : SpectralResolution S T) (h' : SpectralResolution S' T') : SpectralResolution (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') :=
  let ⟨A, hA⟩ := h
  let ⟨B, hB⟩ := h'
  ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => by
    rw [tensorProductLocalFactorization, hA, hB, sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V _ _).symm
      _ _ fun p => by simp [tensorProductLocalFactorization, prod_mul_distrib]; ring⟩

/-- At a distinguished site, reads a parameter from the first component and applies the selected tensor to all second components. -/
def siteIndexedTensor (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

/-- A weighted summation over a single site's parameter gives a spectral restriction from the corresponding localized tensor. -/
lemma SpectralResolution.spectral_restriction_single_site_sum (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    SpectralResolution (fun z : V → Y => ∑ t, a (z o) t * G t z) (siteIndexedTensor o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨0, fun z => by simp [prod_eq_zero (mem_univ o)]⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra hSideCondition
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have statusFlagWeight := prod_ne_zero_iff.1 (left_ne_zero_of_mul hSideCondition) v (mem_univ v)
    dsimp at statusFlagWeight ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => statusFlagWeight (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp [siteIndexedTensor]
    rw [Fintype.prod_eq_single o] <;> simp_all

open Classical in
noncomputable def unitStep (p : Prop) : K := if p then 1 else 0
lemma prop_indicator_apply (p : Prop) [Decidable p] : (unitStep p : K) = if p then 1 else 0 := by
  unfold unitStep; congr
@[simp] lemma prop_indicator_true_eq_one : (unitStep True : K) = 1 := by
  simp [unitStep]
@[simp] lemma prop_indicator_false_eq_zero : (unitStep False : K) = 0 := by
  simp [unitStep]
lemma prod_prop_indicator (p : X → Prop) : (∏ i, unitStep (p i) : K) = unitStep (∀ i, p i) := by
  simp [unitStep, Fintype.prod_boole]
@[simp] lemma sum_indicator_eq_left_apply (a : X) (f : X → K) : ∑ i, unitStep (a = i) * f i = f a := by
  classical
  simp [prop_indicator_apply]
@[simp] lemma sum_indicator_eq_right_apply (a : X) (f : X → K) : ∑ i, unitStep (i = a) * f i = f a := by
  classical
  simp [prop_indicator_apply]

/-- Packages a tensor's finite local alphabet with a scalar valued function on configurations of that alphabet. -/
structure FiniteAlphabetTensor (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] FiniteAlphabetTensor.fin
/-- Packages a function on finite local configurations as a tensor with its local type and finiteness instance. -/
abbrev ofFiniteTensor (f : (V → X) → K) : FiniteAlphabetTensor K V := ⟨X, f⟩
instance : Mul (FiniteAlphabetTensor K V) := ⟨fun S T => ofFiniteTensor (tensorProductLocalFactorization S.f T.f)⟩
instance : One (FiniteAlphabetTensor K V) := ⟨ofFiniteTensor fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => SpectralResolution (FiniteAlphabetTensor.f S) (FiniteAlphabetTensor.f T)

private lemma tensor_mul_value (S T : FiniteAlphabetTensor K V) : (S * T).f = tensorProductLocalFactorization S.f T.f := rfl
private lemma tensor_one_value : (1 : FiniteAlphabetTensor K V).f = fun _ => 1 := rfl

/-- Requires monotonicity under spectral restriction, subadditivity at each finite input type, and vanishing on zero. -/
structure IsTensorValuation (ψ : FiniteAlphabetTensor K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (ofFiniteTensor (F + G)) ≤ ψ (ofFiniteTensor F) + ψ (ofFiniteTensor G)
  zero : ∀ (X : Type) [Fintype X], ψ (ofFiniteTensor (0 : (V → X) → K)) = 0

variable {ψ φ : FiniteAlphabetTensor K V → ℝ}

lemma IsTensorValuation.transportData (h : IsTensorValuation ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : SpectralResolution S T) :
    ψ (ofFiniteTensor S) ≤ ψ (ofFiniteTensor T) :=
  h.mono _ _ H
lemma IsTensorValuation.subtractProfiles (h : IsTensorValuation ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (ofFiniteTensor S) ≤ ψ (ofFiniteTensor T) :=
  h.transportData (.sub' g H)

lemma IsTensorValuation.joinVal (h : IsTensorValuation ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (ofFiniteTensor (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (ofFiniteTensor (F i)) :=
  le_sum_of_subadditive (fun F => ψ (ofFiniteTensor F)) (h.zero X).le (h.add X) s F

lemma IsTensorValuation.comparison_bound_of_compatibility (h : IsTensorValuation ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (ofFiniteTensor (F i)) ≤ b) :
    ψ (ofFiniteTensor G) ≤ Fintype.card ι * b :=
  (funext fun x => by simp [hG] : G = ∑ i, F i) ▸ (h.joinVal _ F).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma IsTensorValuation.entropyProfile_nonneg (h : IsTensorValuation ψ) (T) : 0 ≤ ψ T :=
  (h.zero _).ge.trans (h.mono _ T (.localExpansion default (fun _ => 0) (fun _ x => x) fun x => by simp))

open Classical in
lemma single_config_restriction_of_nonzero (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    SpectralResolution (fun x => if x = y then F y else 0) T :=
  .subtractProfiles (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma IsTensorValuation.pointwise_bound (h : IsTensorValuation ψ) (T : FiniteAlphabetTensor K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.comparison_bound_of_compatibility (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (single_config_restriction_of_nonzero T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

/-- Tensor valuations form a cone controlled by the cardinality of the input configuration space. -/
lemma tensor_valuations_form_cone : Cone (fun T : FiniteAlphabetTensor K V => (Fintype.card (V → T.X) : ℝ)) {ψ | IsTensorValuation ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.entropyProfile_nonneg U, hf.pointwise_bound U⟩⟩
  · rw [show {ψ : FiniteAlphabetTensor K V → ℝ | IsTensorValuation ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) from
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩]
    simp only [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    iterate 2 exact isClosed_le (by fun_prop) (by fun_prop)
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact fun f hf g hg => ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
      fun X _ F G => (add_le_add (hf.add X F G) (hg.add X F G)).trans_eq (add_add_add_comm _ _ _ _),
      fun X _ => by simp [hf.zero, hg.zero]⟩
  · exact fun f hf a ha => ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
      fun X _ F G => (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _), fun X _ => by simp [hf.zero]⟩
  · exact fun f hf S => ⟨fun U U' h => hf.mono _ _ (.mul (.reductionChain_refl S.f) h),
      fun X _ F G => (hf.add _ _ _).trans_eq' (congrArg (f ∘ ofFiniteTensor) (funext fun z => (mul_add _ _ _).symm)),
      fun X _ => (congrArg (f ∘ ofFiniteTensor) (funext fun z => mul_zero _)).trans (hf.zero _)⟩
  · refine fun f hf S T U => le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact .sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => mul_left_comm _ _ _
  · exact fun f hf S => le_antisymm (hf.mono _ _ (.sub' (fun _ p => p.1) fun x => mul_one _))
      (hf.mono _ _ (.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))

structure CoordinateSubspace (φ : FiniteAlphabetTensor K V → ℝ) : Prop extends IsTensorValuation φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem IsTensorValuation.finiteCoordinateSubmodule (h : IsTensorValuation ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × FiniteAlphabetTensor K V × ℝ × FiniteAlphabetTensor K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, CoordinateSubspace φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, hR'⟩, h1', hm⟩ := (tensor_valuations_form_cone.restrictToDigitInterval R).invariantPart ⟨h, hR⟩ h1
  exact ⟨φ, ⟨hφ, h1', hm⟩, fun r hr => by simpa [tensor_valuations_form_cone.one φ hφ] using hR' r hr 1⟩

lemma CoordinateSubspace.mul' (h : CoordinateSubspace φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (ofFiniteTensor (tensorProductLocalFactorization S T)) = φ (ofFiniteTensor S) * φ (ofFiniteTensor T) :=
  h.mul (ofFiniteTensor S) (ofFiniteTensor T)

/-- A nonzero tensor evaluation gives a lower bound of one for its normalized valuation. -/
lemma CoordinateSubspace.one_le_of_nonzero_evaluation (h : CoordinateSubspace φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (ofFiniteTensor T) :=
  h.one ▸ h.mono 1 _ (.localExpansion (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma CoordinateSubspace.single_site_tensor_valuation_le_one (h : CoordinateSubspace φ) (o : V) (a : X → K) : φ (ofFiniteTensor fun z : V → X => a (z o)) ≤ 1 :=
  (h.mono _ 1 (.localExpansion (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def approx_tensor_pow (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma CoordinateSubspace.pow (h : CoordinateSubspace φ) (T : (V → X) → K) (n : ℕ) : φ (ofFiniteTensor (approx_tensor_pow n T)) = φ (ofFiniteTensor T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.subtractProfiles (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [approx_tensor_pow]).trans h.one.le) (h.one_le_of_nonzero_evaluation _ (fun _ => Fin.elim0) (by simp [approx_tensor_pow]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.subtractProfiles (fun _ z => (z 0, Fin.tail z)) fun z => ?_)
      (h.subtractProfiles (fun _ p => Fin.cons p.1 p.2) fun z => ?_) <;>
    simp [approx_tensor_pow, tensorProductLocalFactorization, Fin.prod_univ_succ, Fin.tail]

end
section
open Filter

lemma le_of_pow_le_polynomial_mul_pow {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  dsimp
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' hr0.le]

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] {φ : FiniteAlphabetTensor K V → ℝ}

noncomputable def localParameter (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  unitStep (x u = x v ∧ x u = x w)

noncomputable def g (φ : FiniteAlphabetTensor K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (ofFiniteTensor (localParameter K Bool u v w))) / Real.log 2
noncomputable def d (φ : FiniteAlphabetTensor K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma CoordinateSubspace.triple_indicator_mono_card (h : CoordinateSubspace φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (ofFiniteTensor (localParameter K X u v w)) ≤ φ (ofFiniteTensor (localParameter K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.subtractProfiles (fun _ => f) fun x => by simp [localParameter]

lemma CoordinateSubspace.triple_indicator_vector_valuation_eq_pow (h : CoordinateSubspace φ) (n u v w) :
    φ (ofFiniteTensor (localParameter K (Fin n → X) u v w)) = φ (ofFiniteTensor (localParameter K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [approx_tensor_pow, localParameter, prod_prop_indicator, funext_iff, forall_and]


lemma CoordinateSubspace.triple_valuation_exponent_nonneg (h : CoordinateSubspace φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_of_nonzero_evaluation _ default (by simp [localParameter]))) (by positivity)
lemma CoordinateSubspace.tensor_distance_nonneg (h : CoordinateSubspace φ) (u v) : 0 ≤ d φ u v := h.triple_valuation_exponent_nonneg u v v

lemma CoordinateSubspace.binary_triple_indicator_eq_two_pow (h : CoordinateSubspace φ) (u v w) : φ (ofFiniteTensor (localParameter K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (one_pos.trans_le (h.one_le_of_nonzero_evaluation _ default (by simp [localParameter])))).symm

private lemma le_of_two_sided_power_comparisons {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  le_of_pow_le_polynomial_mul_pow 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma CoordinateSubspace.triple_indicator_valuation_eq_card_pow (h : CoordinateSubspace φ) [Nonempty X] (u v w) :
    φ (ofFiniteTensor (localParameter K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.triple_indicator_mono_card hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.triple_valuation_exponent_nonneg u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.triple_indicator_vector_valuation_eq_pow, h.binary_triple_indicator_eq_two_pow, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (le_of_two_sided_power_comparisons Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (le_of_two_sided_power_comparisons Fintype.card_ne_zero (one_pos.trans_le (h.one_le_of_nonzero_evaluation _ (fun _ => Classical.arbitrary X) (by simp [localParameter]))) (by positivity)
      q.2 p.1)

lemma CoordinateSubspace.triple_indicator_le_pow_of_card_le (h : CoordinateSubspace φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (ofFiniteTensor (localParameter K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show localParameter K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  rw [h.triple_indicator_valuation_eq_card_pow, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.triple_valuation_exponent_nonneg u v w)

lemma CoordinateSubspace.pow_le_triple_indicator_of_le_card (h : CoordinateSubspace φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (ofFiniteTensor (localParameter K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.triple_indicator_valuation_eq_card_pow, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.triple_valuation_exponent_nonneg u v w)

lemma left_le_of_paired_comparison {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma CoordinateSubspace.move (h : CoordinateSubspace φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (ofFiniteTensor (siteIndexedTensor u G)) ≤ 2 ^ (r * d φ u v) * φ (ofFiniteTensor (siteIndexedTensor v G)) := by
  refine (h.transportData ?_).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.triple_indicator_le_pow_of_card_le hr u v v) (h.entropyProfile_nonneg _)
  rcases eq_or_ne u v with rfl | huv
  · exact .sub' (fun _ p => (p.1, p)) fun z => by simp [tensorProductLocalFactorization, siteIndexedTensor, localParameter]
  have := SpectralResolution.spectral_restriction_single_site_sum v (fun _ _ => (1 : K)) fun t (z : V → X × Y) =>
    unitStep ((z u).1 = t) * G t fun w => (z w).2
  simp only [one_mul, sum_indicator_eq_left_apply] at this
  exact this.trans (.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
    simp [siteIndexedTensor, tensorProductLocalFactorization, localParameter, Ne.symm huv])

lemma tensor_distance_comm (u v) : d φ u v = d φ v u := by
  unfold d g localParameter
  simp only [and_self, eq_comm]

lemma CoordinateSubspace.tensor_distance_self (h : CoordinateSubspace φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.subtractProfiles (fun _ => @id Bool) fun x => by simp [localParameter]).trans
    (h.single_site_tensor_valuation_le_one u fun _ : Bool => (1:K))) (h.one_le_of_nonzero_evaluation (localParameter K Bool u u u) default (by simp [localParameter]))]

lemma CoordinateSubspace.tensor_distance_le_one (h : CoordinateSubspace φ) (u v) : d φ u v ≤ 1 := by
  have := h.comparison_bound_of_compatibility (G := localParameter K Bool u v v)
    (fun b x => unitStep (x u = b) * unitStep (x v = b))
    (fun x => by unfold localParameter; cases x u <;> cases x v <;> simp)
    fun b => (h.transportData (.localExpansion u (fun t => unitStep (t = b)) (fun _ => id) fun x => rfl)).trans
      (h.single_site_tensor_valuation_le_one v fun t : Bool => unitStep (t = b))
  exact left_le_of_paired_comparison ((h.binary_triple_indicator_eq_two_pow u v v).symm.trans_le (by simpa using this))

lemma CoordinateSubspace.upperTriangularBound (h : CoordinateSubspace φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := unitStep (s = z w)
  have h2 : φ (ofFiniteTensor (siteIndexedTensor v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.tensor_distance_self, Real.rpow_zero]; exact h.single_site_tensor_valuation_le_one v fun p : Bool × Bool => unitStep (p.1 = p.2)
    · exact (h.subtractProfiles (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [localParameter, siteIndexedTensor, G, hvw.symm]).trans (h.binary_triple_indicator_eq_two_pow v w w).le
  refine left_le_of_paired_comparison ((h.binary_triple_indicator_eq_two_pow u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.subtractProfiles (fun _ b => (b, b)) fun x => by simp [localParameter, siteIndexedTensor, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma CoordinateSubspace.extendedFilteredRank (h : CoordinateSubspace φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (ofFiniteTensor fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.transportData (.spectral_restriction_single_site_sum p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.single_site_tensor_valuation_le_one q fun pr : X × Y => b pr.2 pr.1)))

end
section
variable {α : Type} [AddCommMonoid α] {P : α → Prop}
lemma IsFiniteSumOf.ofSubspaceFamily {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : IsFiniteSumOf P r F :=
  ⟨t ∘ (Fintype.equivFinOfCardEq hr).symm, fun _ => h _,
    hF.trans (Equiv.sum_comp _ t).symm⟩
lemma IsFiniteSumOf.add {r s F G} (h : IsFiniteSumOf P r F) (h' : IsFiniteSumOf P s G) : IsFiniteSumOf P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact .ofSubspaceFamily (Sum.elim t u) (Sum.rec ht hu) (by simp)
    (Fintype.sum_sum_type (Sum.elim t u)).symm
end
section
variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : FiniteAlphabetTensor K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma SpectralResolution.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : SpectralResolution S T) :
    SpectralResolution (push σ S) (push σ T) := by
  rcases h with ⟨A, hA⟩
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨hSecondParameterCondition⟩⟩
  · exact ⟨0, fun z => by simp [TensorRestrictionTheory.push, hA]⟩
  refine ⟨fun v ξ t => ∏ w, if σ w = v then A w (ξ w) (t w) else unitStep (t w = hSecondParameterCondition), fun z => ?_⟩
  rw [TensorRestrictionTheory.push, hA]
  refine Fintype.sum_of_injective (fun y v w => if σ w = v then y w else hSecondParameterCondition)
    (fun y y' e => funext fun w => by simpa using congr_fun (congr_fun e (σ w)) w) _ _
    (fun η hη => ?_) fun y => ?_
  · obtain ⟨v, w, statusFlagWeight, hw⟩ : ∃ v w, σ w ≠ v ∧ η v w ≠ hSecondParameterCondition := by
      by_contra! hc
      exact hη ⟨fun w => η (σ w) w, by ext v w; by_cases σ w = v <;> simp_all⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v)
      (prod_eq_zero (mem_univ w) (by simp [statusFlagWeight, hw]))) _
  · rw [prod_comm]
    congr 1
    · refine prod_congr rfl fun w _ =>
        ((Fintype.prod_eq_single (σ w) fun v statusFlagWeight => ?_).trans (by simp)).symm
      simp [statusFlagWeight.symm]
    · simp [TensorRestrictionTheory.push]

theorem CoordinateSubspace.spliceConfig (h : CoordinateSubspace φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : FiniteAlphabetTensor K W → ℝ, CoordinateSubspace φ' ∧
      (∀ T : FiniteAlphabetTensor K V, φ T ≤ φ' (ofFiniteTensor fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  obtain ⟨B, hB⟩ : ∃ B : FiniteAlphabetTensor K W → ℝ, ∀ S, B S =
      (∏ ω ∈ range n, φ (ofFiniteTensor (push (σ ω) S.f))) ^ (n : ℝ)⁻¹ := ⟨_, fun _ => rfl⟩
  have p1 : ∀ s, φ (ofFiniteTensor (push s (1 : FiniteAlphabetTensor K W).f)) = 1 := fun s =>
    le_antisymm (h.single_site_tensor_valuation_le_one default fun _ => 1) (h.one_le_of_nonzero_evaluation _ (fun _ _ => ()) one_ne_zero)
  have hConstantInputLowerScaleLimit : B 1 = 1 := by simp [hB, p1]
  have exclSet : ∀ S T, B (S * T) = B S * B T := fun S T => by
      rw [hB, hB, hB, ← Real.mul_rpow (prod_nonneg fun _ _ => h.entropyProfile_nonneg _)
        (prod_nonneg fun _ _ => h.entropyProfile_nonneg _), ← prod_mul_distrib]
      refine congrArg (· ^ _) (prod_congr rfl fun ω _ => ?_)
      rw [← h.mul']
      exact le_antisymm (h.subtractProfiles (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
        (h.subtractProfiles (fun _ z w => (z.1 w, z.2 w)) fun _ => rfl)
  have hDominatingBound : ∀ (T : FiniteAlphabetTensor K V) S, SpectralResolution (up f T.f) S.f → φ T ≤ B S := fun T S hT => by
      rw [hB, Real.le_rpow_inv_iff_of_pos (h.entropyProfile_nonneg _) (prod_nonneg fun _ _ => h.entropyProfile_nonneg _)
        (Nat.cast_pos.2 hn), Real.rpow_natCast]
      simpa using prod_le_prod₀ (s := range n) (fun _ _ => h.entropyProfile_nonneg T) fun ω _ =>
          (h.subtractProfiles (fun _ t _ => t) fun x => by
            simp [push, up, hσ]).trans (h.transportData (.push (σ ω) hT))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FiniteAlphabetTensor K W → ℝ, ∀ U, ψ U = sSup {r | ∃ T : FiniteAlphabetTensor K V, ∃ S,
      0 < B S ∧ SpectralResolution (up f T.f) (U * S).f ∧ r = φ T / B S} := ⟨_, fun _ => rfl⟩
  have hUnitValueCondition : 0 < B 1 := hConstantInputLowerScaleLimit ▸ one_pos
  have e0 : ∀ U : FiniteAlphabetTensor K W, SpectralResolution (up f (ofFiniteTensor (0 : (V → Empty) → K)).f) (U * 1).f :=
    fun _ => ⟨0, fun x => (x default).elim⟩
  have hi : ∀ U (T : FiniteAlphabetTensor K V) S, 0 < B S → SpectralResolution (up f T.f) (U * S).f → φ T / B S ≤ ψ U :=
    fun U T S hS hT => hψ U ▸ le_csSup ⟨B U, by
      rintro _ ⟨T, S, hS, hT, rfl⟩; exact (div_le_iff₀ hS).2 (exclSet U S ▸ hDominatingBound T _ hT)⟩ ⟨T, S, hS, hT, rfl⟩
  have lo : ∀ U c, (∀ (T : FiniteAlphabetTensor K V) S, 0 < B S → SpectralResolution (up f T.f) (U * S).f → φ T / B S ≤ c) →
      ψ U ≤ c := fun U c H =>
    hψ U ▸ csSup_le ⟨_, _, 1, hUnitValueCondition, e0 U, rfl⟩ fun _ ⟨T, S, hS, hT, e⟩ => e ▸ H T S hS hT
  have nn : ∀ U, 0 ≤ ψ U := fun U => (div_nonneg (h.entropyProfile_nonneg _) hUnitValueCondition.le).trans (hi U _ 1 hUnitValueCondition (e0 U))
  have z0 : ∀ T : FiniteAlphabetTensor K V, (∀ x, T.f x = 0) → φ T = 0 := by
    rintro ⟨X, F⟩ hF
    obtain rfl : F = 0 := funext hF
    exact h.zero X
  have hG : IsTensorValuation ψ := by
    refine ⟨fun U U' hU => lo _ _ fun T S hS hT =>
        hi _ T S hS (hT.trans (.mul hU (.reductionChain_refl S.f))),
      fun X _ F G => lo _ _ fun T S hS hT => ?_,
      fun X _ => le_antisymm (lo _ _ fun T S hS hT => ?_) (nn _)⟩
    · obtain ⟨A, hA⟩ := hT
      rcases isEmpty_or_nonempty T.X with hX | ⟨⟨x0⟩⟩
      · rw [z0 T fun x => isEmptyElim (x default), zero_div]
        exact add_nonneg (nn _) (nn _)
      let c := fun F' (x : V → T.X) =>
        ∑ y, (∏ w, A w (if f (σ 0 w) = w then x (σ 0 w) else x0) (y w)) * tensorProductLocalFactorization F' S.f y
      have cr : ∀ F', SpectralResolution (up f (ofFiniteTensor (c F')).f) (ofFiniteTensor F' * S).f := fun F' =>
        ⟨fun w t => A w (if f (σ 0 w) = w then t else x0), fun z => by
          simp only [up, c]
          exact sum_congr rfl fun y _ => congrArg (· * _) (prod_congr rfl fun w _ => by
            split_ifs with hw <;> simp [hw])⟩
      have eT : T.f = c F + c G := funext fun x => by
        have := hA fun w => if f (σ 0 w) = w then x (σ 0 w) else x0
        simp [up, hσ, c, tensor_mul_value, tensorProductLocalFactorization, add_mul, mul_add, sum_add_distrib] at this ⊢
        exact this
      have := div_le_div_of_nonneg_right (h.add T.X (c F) (c G)) hS.le
      rw [← eT, add_div] at this
      exact this.trans (add_le_add (hi _ _ S hS (cr F)) (hi _ _ S hS (cr G)))
    · obtain ⟨A, hA⟩ := hT
      rw [z0 T fun x => by simpa [up, hσ, tensor_mul_value, ofFiniteTensor, tensorProductLocalFactorization] using hA fun w => x (σ 0 w), zero_div]
  obtain ⟨φ', hφ', hR⟩ := hG.finiteCoordinateSubmodule (le_antisymm
      (lo 1 1 fun T S hS hT => (div_le_one hS).2 (by simpa [exclSet, hConstantInputLowerScaleLimit] using hDominatingBound T _ hT))
      (by simpa [h.one, hConstantInputLowerScaleLimit] using
        hi 1 1 1 hUnitValueCondition (.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    {r | (∃ S, 0 < B S ∧ r = (1, S, B S, 1)) ∨ ∃ T, r = (φ T, 1, 1, ofFiniteTensor (up f T.f))} (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U <;> dsimp only <;> rw [one_mul (ψ _)]
      · refine lo _ _ fun T S' hS' hT => ?_
        have := hi (1 * U) T (S' * S) (exclSet S' S ▸ mul_pos hS' hS)
          (hT.trans (.sub' (fun _ p => (((), p.1.2), p.2, p.1.1)) fun x => by
            simp only [tensor_mul_value, tensor_one_value, tensorProductLocalFactorization]; ring))
        rwa [exclSet, ← div_div, div_le_iff₀' hS] at this
      · rcases (h.entropyProfile_nonneg T).eq_or_lt with h0 | h0
        · simp [← h0, nn]
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS hT => ?_
        rw [le_div_iff₀' h0, mul_div_assoc', ← h.mul]
        exact hi _ (T * T') S hS ((SpectralResolution.mul (.reductionChain_refl (up f T.f)) hT).trans
          (.sub' (fun _ p => ((p.1, p.2.1.2), p.2.2)) fun x => by
            simp only [tensor_mul_value, tensor_one_value, ofFiniteTensor, tensorProductLocalFactorization]; ring)))
  have hle : ∀ S, 0 < B S → φ' S ≤ B S := fun S hS => by simpa [hφ'.one] using hR _ (.inl ⟨S, hS, rfl⟩)
  have hT : ∀ T, φ T ≤ φ' (ofFiniteTensor (up f T.f)) := fun T => by simpa [hφ'.one] using hR _ (.inr ⟨T, rfl⟩)
  refine ⟨φ', hφ', hT, (and_iff_right_of_imp fun hMatchedBarycenterFamily u v => le_antisymm ?_ ?_).2 fun a b => ?_⟩
  · simpa [hσ, hn] using hMatchedBarycenterFamily (f u) (f v)
  · exact left_le_of_paired_comparison ((h.binary_triple_indicator_eq_two_pow u v v).symm.trans_le
      ((hT _).trans_eq (hφ'.binary_triple_indicator_eq_two_pow (f u) (f v) (f v))))
  have pos : 0 < B (ofFiniteTensor (localParameter K Bool a b b)) := hB _ ▸ Real.rpow_pos_of_pos (prod_pos fun ω _ =>
    one_pos.trans_le (h.one_le_of_nonzero_evaluation _ default (by simp [push, localParameter]))) _
  have := ((hle _ pos).trans_eq (hB _)).trans
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => h.entropyProfile_nonneg _)
      (prod_le_prod₀ (fun _ _ => h.entropyProfile_nonneg _) fun ω _ =>
        (congrArg (φ ∘ ofFiniteTensor) (by ext z; simp only [push, localParameter, and_self, sum_indicator_eq_left_apply])).trans_le
          (h.extendedFilteredRank (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
            (fun (y : W → Bool) i => unitStep (y a = i)) fun y i => unitStep (i = y b))) (by positivity))
  simp only [one_mul, hφ'.binary_triple_indicator_eq_two_pow, ← Real.rpow_sum_of_pos two_pos,
    ← Real.rpow_mul two_pos.le] at this
  rw [← le_div_iff₀' (Nat.cast_pos.2 hn), div_eq_mul_inv]
  exact left_le_of_paired_comparison this

lemma CoordinateSubspace.sum_switch_distances_eq (h : CoordinateSubspace φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have e : ∀ ω, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      (if ω < k then d φ a b else 0) + (if k ≤ ω ∧ ω < k' then d φ x b else 0) := fun ω => by
    split_ifs <;> simp_all [h.tensor_distance_self] <;> omega
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (range n).filter (· < k) = range k by ext; simp; omega,
    show (range n).filter (fun ω => k ≤ ω ∧ ω < k') = Ico k k' by ext; simp; omega]
  simp [Nat.cast_sub h1]

end
section
variable {K : Type} [Field K] {n : ℕ}
lemma cube_character_add_left (x x' y : BinaryCube n) : walshCharacterMatrix K n (x + x') y = walshCharacterMatrix K n x y * walshCharacterMatrix K n x' y := by
  simp only [walshCharacterMatrix, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma cube_character_comm (x y : BinaryCube n) : walshCharacterMatrix K n x y = walshCharacterMatrix K n y x := by
  simp only [walshCharacterMatrix, mul_comm]
lemma cube_character_add_right (x y y' : BinaryCube n) : walshCharacterMatrix K n x (y + y') = walshCharacterMatrix K n x y * walshCharacterMatrix K n x y' := by
  simp [cube_character_comm x, cube_character_add_left]
lemma cube_character_mul_self (x y : BinaryCube n) : walshCharacterMatrix K n x y * walshCharacterMatrix K n x y = 1 := by
  simp only [walshCharacterMatrix, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma sum_normalized_char_product_eq_delta (h2 : (2:K) ≠ 0) (x y : BinaryCube n) :
    ∑ t, (2 ^ n)⁻¹ * walshCharacterMatrix K n x t * walshCharacterMatrix K n t y = unitStep (x = y) := by
  simp only [mul_assoc, cube_character_comm _ y, ← cube_character_add_left, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [cube_character_add_left, cube_character_mul_self, h2]
  rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
  have he : walshCharacterMatrix K n (x + y) (Pi.single i 1) = -1 := by
    simp [walshCharacterMatrix, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : BinaryCube n)) (walshCharacterMatrix K n (x + y))
  simp [cube_character_add_right, he] at hS
  have : (2:K) * ∑ t, walshCharacterMatrix K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, unitStep, hxy]

