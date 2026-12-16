module

public import Mathlib
public import RankedSubspace.FilteredSymmetries
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Probability.FreshBlockSampling
public import DigitFiltration.Equivariance.RayEquivalence
import DigitFiltration.Equivariance.AutomorphismLifts
public import DigitFiltration.Profiles.RoundingEnergy
public import Filtration.Valued.StepComparisons
public import Filtration.Partition.EntropyInputs
public import Ultraproduct.RankedSystems
import RankedSubspace.IndependentSublattices
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Equivariance.LinearFrames
public import DigitFiltration.Probability.StabilizerGeometry

/-! Proves digit carry formulas, constructs finitary renamings over prime-power rings, and derives joint uniformity from independent reduced linear forms. -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Shukta.DigitFiltrations

namespace LinearDigitRenamings
open Matrix

variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {s : Finset σ}
  {P : Matrix σ σ R → Prop}

/-- Allows distinct source and target rows, with a nonunit coefficient for additions crossing into the selected block. -/
def IsAdmissibleRowAddition (s : Finset σ) (l l' : σ) (c : R) : Prop := l ≠ l' ∧ (l ∈ s → l' ∉ s → ¬IsUnit c)

structure FrameActionData (s : Finset σ) (P : Matrix σ σ R → Prop) : Prop where
  scale : ∀ g (l : σ) (β : Rˣ), P g → P (g.updateRow l ((β : R) • g l))
  add : ∀ g (l l' : σ) (c : R), IsAdmissibleRowAddition s l l' c → P g → P (g.updateRow l (g l + c • g l'))

theorem is_unit_stable_under_row_ops : FrameActionData s (IsUnit : Matrix σ σ R → Prop) :=
  ⟨fun g l β ↦ by simp [isUnit_iff_isUnit_det, det_updateRow_smul], fun g l l' c h ↦ by simp [isUnit_iff_isUnit_det, det_updateRow_add_smul_self g h.1]⟩

theorem FrameActionData.update_rows_add_scaled_pivot (hP : FrameActionData s P) (g : Matrix σ σ R) (j : σ) (c : σ → R) (u : Finset σ)
    (hu : ∀ l ∈ u, IsAdmissibleRowAddition s l j (c l)) (h : P g) :
    P (of fun l ↦ if l ∈ u then g l + c l • g j else g l) := by
  induction u using Finset.induction_on with
  | empty => simpa
  | insert a u ha ih =>
    have hSeparatorCondition : j ∉ u := fun hj ↦ (hu j (Finset.mem_insert_of_mem hj)).1 rfl
    convert hP.add _ a j (c a) (hu a (by simp))
      (ih fun l hl ↦ hu l (Finset.mem_insert_of_mem hl)) using 1
    ext i k
    by_cases hi : i = a <;> simp [hi, ha, hSeparatorCondition]

structure EquivariantRankArrow (s t : Finset σ) (g : Matrix σ σ R) : Prop where
  unit : IsUnit g
  block : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')
  done : ∀ j ∈ t, ∀ l, g l j = if l = j then 1 else 0

variable [IsLocalRing R] {t : Finset σ} {g : Matrix σ σ R}


theorem EquivariantRankArrow.add (h : EquivariantRankArrow s t g) {l l' : σ} {c : R} (hc : IsAdmissibleRowAddition s l l' c) (hl' : l' ∉ t) :
    EquivariantRankArrow s t (g.updateRow l (g l + c • g l')) := by
  refine ⟨is_unit_stable_under_row_ops.add g l l' c hc h.unit, fun k hk k' hk' ↦ ?_, fun j hj k ↦ ?_⟩
  all_goals rcases eq_or_ne k l with rfl | hIdxEq
  · simpa using IsLocalRing.nonunits_add (h.block _ hk _ hk') fun hu ↦ if hl' : l' ∈ s then h.block l' hl' _ hk' (isUnit_of_mul_isUnit_right hu)
      else hc.2 hk hl' (isUnit_of_mul_isUnit_left hu)
  all_goals simp [updateRow_apply, h.block, h.done, *]
  aesop

open Finset in
theorem FrameActionData.induction (hP : FrameActionData s P) (h1 : P 1) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')) : P g := by
  refine strongInduction (p := fun u ↦ ∀ g, EquivariantRankArrow s uᶜ g → P g) (fun u ih g h ↦ ?_) .univ g ⟨hg, hs, by simp⟩
  rcases u.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
  · convert h1
    ext l j
    simpa [one_apply] using h.done j (by simp) l
  obtain ⟨j, hju, hjs⟩ : ∃ j ∈ u, j ∈ s → ∀ l ∈ u, l ∈ s := by grind
  have hj : j ∉ uᶜ := by simpa
  have next g' (hg' : EquivariantRankArrow s (insert j uᶜ) g') : P g' := ih _ (erase_ssubset hju) g' (by simp_all)
  have clear {g} (h : EquivariantRankArrow s uᶜ g) (one : g j j = 1) : P g := by
    have hneg : ∀ k ∈ univ.erase j, IsAdmissibleRowAddition s k j (-g k j) := fun k hk ↦
      ⟨ne_of_mem_erase hk, fun a b ↦ by simpa using h.block k a j b⟩
    convert hP.update_rows_add_scaled_pivot _ j (fun k ↦ g k j) (univ.erase j)
      (fun k hk ↦ ⟨ne_of_mem_erase hk, (h.block k · j)⟩) (next _ ⟨is_unit_stable_under_row_ops.update_rows_add_scaled_pivot g j _ _ hneg h.unit, fun k hk k' hk' ↦ ?_, fun i hi k ↦ ?_⟩) using 1
    · aesop
    · rcases eq_or_ne k j with rfl | hkj
      · simpa using h.block k hk k' hk'
      · simpa [hkj] using (h.add (hneg k (by simp_all)) hj).block k hk k' hk'
    · rcases mem_insert.mp hi with rfl | IsEligiblePermMatch
      · aesop
      · rcases eq_or_ne k j with rfl | hkj <;> simp [h.done i IsEligiblePermMatch, (ne_of_mem_of_not_mem IsEligiblePermMatch hj).symm, *]
  have hUnitPivotSuffices : ∀ {g}, EquivariantRankArrow s uᶜ g → IsUnit (g j j) → P g := by
    rintro g hg ⟨β, hb⟩
    convert hP.scale _ j β (clear ⟨is_unit_stable_under_row_ops.scale (s := s) g j β⁻¹ hg.unit, fun k hk k' hk' ↦ ?_, fun i hi k ↦ ?_⟩ (by simp_all)) using 1
    · simp [smul_smul]
    all_goals rcases eq_or_ne k j with rfl | hIdxEq <;> simp [updateRow_apply, hg.block, hg.done, *] <;> grind
  by_cases hSelectedIndex : IsUnit (g j j)
  · simp_all
  obtain ⟨h', e⟩ := h.unit.exists_left_inv
  obtain ⟨l, -, hl⟩ := IsLocalRing.exists_of_isUnit_sum (by simp [← mul_apply, e] : IsUnit (∑ l, h' j l * g l j))
  have hlt : l ∉ uᶜ := fun hl' ↦ by
    have := congrFun (congrFun e j) l
    simp [mul_apply, h.done l hl', (ne_of_mem_of_not_mem hl' hj).symm] at this
    simp_all
  have hc : IsAdmissibleRowAddition s j l (1 : R) :=
    by grind [IsAdmissibleRowAddition, Finset.mem_compl]
  convert hP.add _ j l (-1) ⟨hc.1, by simp_all⟩ (hUnitPivotSuffices (h.add hc hlt) ?_) using 1
  · simp [hc.1.symm]
  simpa [hSelectedIndex] using
    IsLocalRing.isUnit_or_isUnit_of_isUnit_add (by simp_all : IsUnit (g j j + g l j + -g j j))

end LinearDigitRenamings

variable (p : ℕ)

def reducedSubspaceHom (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))

/-- Extracts the digit at a given position in the base expansion of the canonical modular representative. -/
def zmodBaseDigit (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)

/-- Drops the least significant digit of a prime-power residue and returns the remaining digits in the smaller residue ring. -/
def dropLowestDigit (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))

def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))

variable {p} [Fact p.Prime]

/-- The canonical ring homomorphism from a positive prime-power residue ring to residues modulo the base prime. -/
private def primePowerReductionHom (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem lowest_digit_eq_reduction {n : ℕ} x : zmodBaseDigit p 0 x = primePowerReductionHom p n x := by
  simp [zmodBaseDigit, primePowerReductionHom]

theorem zmod_truncate_eq_cast_hom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    reducedSubspaceHom p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by simp [reducedSubspaceHom]

theorem zmod_truncate_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reducedSubspaceHom p j (x + y) = reducedSubspaceHom p j x + reducedSubspaceHom p j y := by simp [zmod_truncate_eq_cast_hom h, map_add]

theorem zmod_truncate_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reducedSubspaceHom p j (x * y) = reducedSubspaceHom p j x * reducedSubspaceHom p j y := by simp [zmod_truncate_eq_cast_hom h, map_mul]

theorem zmod_truncate_same_exponent {n : ℕ} (x : ZMod (p ^ n)) : reducedSubspaceHom p n x = x := ZMod.natCast_zmod_val x

theorem zmod_truncate_truncate {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    reducedSubspaceHom p i (reducedSubspaceHom p j x) = reducedSubspaceHom p i x := by simp only [reducedSubspaceHom, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p h)]


theorem is_unit_truncate_prime_power {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (reducedSubspaceHom p j x) := (zmod_truncate_eq_cast_hom h x).symm ▸ hx.map _

theorem is_unit_iff_lowest_digit_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ zmodBaseDigit p 0 x ≠ 0 := by
  rw [zmodBaseDigit, pow_zero, Nat.div_one, ne_eq, ZMod.natCast_eq_zero_iff,
    ← ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out n.succ_pos, ZMod.natCast_zmod_val]

private theorem dig {i j : ℕ} (h : i < j) (N : ℕ) : zmodBaseDigit p i (N : ZMod (p ^ j)) = ↑(N / p ^ i) := open Nat in by
  rw [zmodBaseDigit, ZMod.val_natCast, ← add_sub_of_le h.le, pow_add, mod_mul_right_div_self,
    ZMod.natCast_eq_natCast_iff', mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem zmod_digit_truncate {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    zmodBaseDigit p i (reducedSubspaceHom p j x) = zmodBaseDigit p i x := dig h _

theorem digit_drop_lowest_digit (i j : ℕ) (x : ZMod (p ^ (j + 1))) : zmodBaseDigit p i (dropLowestDigit p j x) = zmodBaseDigit p (i + 1) x := open Nat ZMod in by
  rw [zmodBaseDigit, zmodBaseDigit, dropLowestDigit, val_cast_of_lt, Nat.div_div_eq_div_mul, ← pow_succ']
  exact Nat.div_lt_of_lt_mul $ pow_succ' p j ▸ val_lt x

theorem lowest_digit_add {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    zmodBaseDigit p 0 (x + y) = zmodBaseDigit p 0 x + zmodBaseDigit p 0 y := by simp [zmodBaseDigit]

theorem lowest_digit_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    zmodBaseDigit p 0 (x * y) = zmodBaseDigit p 0 x * zmodBaseDigit p 0 y := by simp [zmodBaseDigit]

theorem equal_fiber_sizes_truncate {j n : ℕ} (h : j ≤ n) : HasEqualFiberSizes (reducedSubspaceHom p j : ZMod (p ^ n) → _) := by
  convert equal_fiber_sizes_of_surjective_add_hom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.ringHom_surjective _) using 1
  exact funext $ zmod_truncate_eq_cast_hom h

theorem bijective_prime_power_digit_expansion (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => zmodBaseDigit p i x := open Nat ZMod in by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h ↦ val_injective _ ?_, by simp⟩
  have e (k) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with
    | zero => grind
    | succ k ih =>
      rw [mod_pow_succ, mod_pow_succ, ih (by omega)]
      congr 2
      simpa [zmodBaseDigit, natCast_eq_natCast_iff'] using congrFun h ⟨k, hk⟩
  simpa [mod_eq_of_lt (val_lt _)] using e n le_rfl

theorem bijective_low_digit_and_drop (j : ℕ) :
    Function.Bijective fun x => (zmodBaseDigit p 0 x, dropLowestDigit p j x) := open Nat ZMod in by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun ⟨a, b⟩ ↦ ⟨↑(a.val + p * b.val), ?_⟩, by simp [pow_succ']⟩
  simp only [lowest_digit_eq_reduction, map_natCast, dropLowestDigit, val_natCast, pow_succ' p j, mod_mul_right_div_self, ZMod.natCast_mod,
    add_mul_div_left _ _ (Nat.Prime.pos Fact.out)]
  simp [div_eq_of_lt a.val_lt]

private theorem efs {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommGroup β] [AddCommGroup γ] (e : α ≃ β) (f : β →+ γ)
    (hf : Function.Surjective f) : HasEqualFiberSizes (f ∘ e) := fun c ↦ by
  rw [Fintype.card_congr e, ← equal_fiber_sizes_of_surjective_add_hom f hf c]
  exact congrArg (· * _) (Nat.card_congr $ e.subtypeEquiv fun _ ↦ Iff.rfl)

theorem equal_fiber_sizes_base_digit {i n : ℕ} (h : i < n) : HasEqualFiberSizes (zmodBaseDigit p i : ZMod (p ^ n) → _) :=
  efs (.ofBijective _ (bijective_prime_power_digit_expansion n)) (Pi.evalAddMonoidHom (fun _ : Fin n ↦ ZMod p) ⟨i, h⟩) (Function.surjective_eval _)

theorem equal_fiber_sizes_drop_lowest_digit (j : ℕ) : HasEqualFiberSizes (dropLowestDigit p j) :=
  efs (.ofBijective _ (bijective_low_digit_and_drop j)) (.snd (ZMod p) _) Prod.snd_surjective

/-- The carry in addition after dropping the lowest digit depends only on the two lowest digits. -/
theorem exists_add_carry_of_low_digits (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    dropLowestDigit p j (x + y) = dropLowestDigit p j x + dropLowestDigit p j y + κ (zmodBaseDigit p 0 x) (zmodBaseDigit p 0 y) := open ZMod Nat in by
  refine ⟨fun a b ↦ if p ≤ a.val + b.val then 1 else 0, fun x y ↦ ?_⟩
  simp [-ZMod.natCast_val, dropLowestDigit, zmodBaseDigit, val_add, pow_succ' p j,
    mod_mul_right_div_self, Nat.add_div (Nat.Prime.pos Fact.out), apply_ite]
  simp_all

/-- The correction to multiplying the higher digits by a fixed residue depends only on the lowest input digit. -/
theorem exists_mul_carry_of_low_digit (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    dropLowestDigit p j (β * x) = reducedSubspaceHom p j β * dropLowestDigit p j x + κ (zmodBaseDigit p 0 x) := open Nat ZMod in by
  refine ⟨fun a ↦ ↑(β.val * a.val / p), fun x ↦ ?_⟩
  simp only [dropLowestDigit, reducedSubspaceHom, zmodBaseDigit, pow_zero, Nat.div_one, val_natCast, val_mul, pow_succ' p j, mod_mul_right_div_self, ZMod.natCast_mod]
  conv_lhs => rw [← mod_add_div x.val p, mul_add, mul_left_comm β.val p, add_mul_div_left _ _ (Nat.Prime.pos Fact.out)]
  grind

theorem drop_digit_and_low_digit_add_shift (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    dropLowestDigit p j (x + up p j y) = dropLowestDigit p j x + y ∧ zmodBaseDigit p 0 (x + up p j y) = zmodBaseDigit p 0 x := open Nat ZMod in by
  rw [show x + up p j y = ↑(x.val + p * y.val) by simp [up], lowest_digit_eq_reduction, map_natCast]
  simp only [dropLowestDigit, val_natCast, pow_succ' p j, mod_mul_right_div_self, ZMod.natCast_mod,
    add_mul_div_left _ _ (Nat.Prime.pos Fact.out)]
  simp [zmodBaseDigit]

theorem shift_digit_truncation_eq_mul_base (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (reducedSubspaceHom p j x) = p * x := by
  rw [up, reducedSubspaceHom, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

/-- A digit of a linear combination is a linear expression in the current input digits plus a correction depending on the lower digits. -/
theorem exists_digit_carry_for_weighted_sum {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      zmodBaseDigit p i (∑ α, a α * x α) = ∑ α, zmodBaseDigit p 0 (a α) * zmodBaseDigit p i (x α) + κ fun α => reducedSubspaceHom p i (x α) := open Nat Finset in by
  let b := p ^ i
  refine ⟨fun z ↦ ↑((∑ k, (a k).val * (z k).val) / b), fun x ↦ ?_⟩
  rw [show ∑ k, a k * x k = ↑((∑ k, (a k).val * ((x k).val % b)) +
      b * ∑ k, (a k).val * ((x k).val / b)) by
    simp [mul_sum, ← sum_add_distrib, mul_left_comm b, ← mul_add, mod_add_div], dig hi, add_mul_div_left _ _ (pow_pos (Nat.Prime.pos Fact.out) i)]
  simp [-ZMod.natCast_val, reducedSubspaceHom, zmodBaseDigit, b, add_comm]

open Filter


/-- The subgroup of linear automorphisms that fix all sufficiently large standard basis vectors. -/
def finitaryLinearAutomorphismGroup (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    simp_all
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    simp

/-- A bound sets a basis cutoff above which the map fixes vectors and below which their images remain in the initial block. -/
def finitaryLinearAutomorphismGroup.HasFiniteSupportBound {R : Type} [CommRing R] (g : finitaryLinearAutomorphismGroup R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n

open LinearDigitRenamings Finset Finsupp finitaryLinearAutomorphismGroup

theorem finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound {R : Type} [CommRing R] (g : finitaryLinearAutomorphismGroup R) : ∀ᶠ n in atTop, finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n := by
  obtain ⟨N, h⟩ := eventually_atTop.1 g.2
  filter_upwards [eventually_ge_atTop N, tendsto_finset_range.eventually
    (eventually_ge_atTop ((range N).biUnion fun l ↦ (g.1 (single l 1)).support))] with n hn hb
  grind [HasFiniteSupportBound]

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def constraintProjection (a : ℕ →₀ ZMod q) : DigitSampleSpace → ZMod q := fun ω => a.sum fun l c => c * tensorFunctional q (ι l) ω

/-- Returns the finite set of modular digit coordinates for copy indices in the given prefix. -/
def prefixDigitCoordinates (n : ℕ) : Finset RichIndex := (Finset.range n).image fun l => digitCoordinate q (ι l)

/-- Constructs a homomorphism from finitary linear automorphisms to digit renamings compatible with linear forms and coordinate support bounds. -/
theorem exists_finitary_digit_renaming_hom : ∃ ρ : finitaryLinearAutomorphismGroup (ZMod q) →* DigitRenamingGroup, 2 ≤ q → ∀ g,
    (∀ a, renameDigits (ρ g) (constraintProjection q ι a) = constraintProjection q ι (g.1 a)) ∧
    ∀ n, finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n → Renaming (ρ g).1 (prefixDigitCoordinates q ι n) := by
  by_cases hq : 2 ≤ q
  · have hr g n (h : HasFiniteSupportBound g n) := renaming_of_finsupp_basis_support ι hq (eval_linear_renaming_symm ι hq g.1)
      (linear_renaming_symm_apply_off_coords ι hq g.1) (T := range n) (by simpa using h.1) (by simpa using h.2)
    exact ⟨((LinearDigitRenamings.generated_subspace_action ι hq).comp (finitaryLinearAutomorphismGroup _).subtype).codRestrict _ fun g ↦
      (eventually_has_finite_support_bound g).exists.elim fun n h ↦ ⟨_, hr g n h⟩,
      fun _ g ↦ ⟨fun a ↦ funext fun ω ↦ eval_linear_renaming_symm ι hq g.1 ω a, hr g⟩⟩
  simp_all

def asymptoticSlope : finitaryLinearAutomorphismGroup (ZMod q) →* DigitRenamingGroup := (exists_finitary_digit_renaming_hom q ι).choose

variable {q}

theorem finitary_rename_digit_linear_form (hq : 2 ≤ q) (g : finitaryLinearAutomorphismGroup (ZMod q)) (a) :
    renameDigits (asymptoticSlope q ι g) (constraintProjection q ι a) = constraintProjection q ι (g.1 a) := (exists_finitary_digit_renaming_hom q ι).choose_spec hq g |>.1 a

theorem finitary_renaming_on_prefix_support (hq : 2 ≤ q) {g : finitaryLinearAutomorphismGroup (ZMod q)} {n} (h : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n) :
    Renaming (asymptoticSlope q ι g).1 (prefixDigitCoordinates q ι n) := (exists_finitary_digit_renaming_hom q ι).choose_spec hq g |>.2 n h

theorem digit_linear_form_single_one (l : ℕ) : constraintProjection q ι (Finsupp.single l 1) = tensorFunctional q (ι l) := funext fun ω ↦ eval_finsupp_single_one ι ω l

theorem hom_eval_add (a b) : constraintProjection q ι (a + b) = fun ω => constraintProjection q ι a ω + constraintProjection q ι b ω := funext fun ω ↦ map_add (ev q ι ω) a b

theorem digit_linear_form_smul (c : ZMod q) (a) : constraintProjection q ι (c • a) = fun ω => c * constraintProjection q ι a ω := funext fun ω ↦ (ev q ι ω).map_smul c a

theorem digit_linear_form_depends_on_prefix {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (constraintProjection q ι a) (prefixDigitCoordinates q ι n : Set RichIndex) := fun _ _ hω ↦
  eval_eq_of_agree_on_coeff_support ι fun _ hl ↦
    hω _ (mem_image_of_mem _ (h hl))

theorem prefix_digit_tuple_realizes_block (hq : 2 ≤ q) (n : ℕ) :
    (DigitBlock.replicatedSupport (prefixDigitCoordinates q ι n)).Is fun ω (l : Fin n) => tensorFunctional q (ι l) ω := by
  ext x y
  change _ ↔ coordPartition _ x y
  rw [coordPartition, Setoid.ker_def, Setoid.ker_def]
  simp only [funext_iff, Fin.forall_iff, Subtype.forall, modular_digit_eq_iff_coordinate_eq hq, prefixDigitCoordinates,
    DigitBlock.replicatedSupport, forall_mem_image, mem_range]

theorem finitary_renaming_on_support_union (hq : 2 ≤ q) {g : finitaryLinearAutomorphismGroup (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (asymptoticSlope q ι g).1 (s.image (fun l => digitCoordinate q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => digitCoordinate q (ι l)) := by
  rw [← image_union]
  refine renaming_of_finsupp_basis_support ι hq (fun ω a ↦ congrFun (finitary_rename_digit_linear_form ι hq g a) ω) (fun ω k hk ↦ ?_)
    (fun l hl ↦ h l (hl ∘ mem_union_left _)) fun l hl ↦ ?_
  · obtain ⟨N, hN⟩ := (eventually_has_finite_support_bound g).exists
    simpa using (congrFun ((finitary_renaming_on_prefix_support ι hq hN).1
      ((asymptoticSlope q ι g).val.symm ω)) ⟨k, fun hm ↦ hk _ (mem_image.1 hm).choose_spec.2⟩).symm
  grind

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Reduces every finitely supported coefficient from a prime-power residue ring to its prime residue field. -/
def reduceFinsuppModPrime (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (zmodBaseDigit p 0) (by simp [zmodBaseDigit])

private theorem base_dvd_of_lowest_digit_zero {x : ZMod (p ^ (n + 1))} (h : zmodBaseDigit p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  refine (ZMod.natCast_zmod_val x) ▸ map_dvd (Nat.castRingHom _) ?_
  simpa only [zmodBaseDigit, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] using h

/-- Provides the normalized prime residue section and its nilpotent kernel generator in a prime-power residue ring. -/
private def primeReductionLift (p n : ℕ) [Fact p.Prime] : ReductionLiftData (primePowerReductionHom p n) where
  sec c := c.val
  section_maps_zero := by simp
  section_maps_one := by rw [ZMod.val_one, Nat.cast_one]
  reduce_section_eq c := by simp
  π := p
  nil := ⟨n + 1, by aesop⟩
  dvd x h := base_dvd_of_lowest_digit_zero ((lowest_digit_eq_reduction x).trans h)

private theorem reduce_mod_prime_eq_map_range a : reduceFinsuppModPrime a = LinearDigitRenamings.localSubspaceOrderHom (primePowerReductionHom p n) a := Finsupp.ext fun k ↦ lowest_digit_eq_reduction $ a k

/-- Finitary automorphisms reduce surjectively modulo the prime, with lifts that preserve any given finite basis support bound. -/
theorem exists_surjective_finitary_mod_prime : ∃ b : finitaryLinearAutomorphismGroup (ZMod (p ^ (n + 1))) →* finitaryLinearAutomorphismGroup (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceFinsuppModPrime a) = reduceFinsuppModPrime (g.1 a)) ∧ ∀ h m, finitaryLinearAutomorphismGroup.HasFiniteSupportBound h m → ∃ g, b g = h ∧ finitaryLinearAutomorphismGroup.HasFiniteSupportBound g m := open LinearEquiv in by
  let T := primeReductionLift p n
  let b : finitaryLinearAutomorphismGroup (ZMod (p ^ (n + 1))) →* finitaryLinearAutomorphismGroup (ZMod p) :=
    .mk' (fun g ↦ ⟨reduceFinsuppLinearEquiv (primePowerReductionHom p n) g.1, g.2.mono fun k hk ↦ by
        simp [reduceFinsuppLinearEquiv, reduce_end_apply_single_one, hk, reduce_finsupp_single]⟩)
      fun _ _ ↦ Subtype.ext $ toLinearMap_injective $ reduce_finsupp_end_mul _ ..
  have lift h m (hm : HasFiniteSupportBound h m) :
      ∃ g, b g = h ∧ HasFiniteSupportBound g m := by
    obtain ⟨g, hg, hv⟩ := T.exists_linear_equiv_lift_with_basis h.1 _ (fun _ ↦ T.reduce_lift_finsupp _)
    have fix k (hk : m ≤ k) : g (single k 1) = single k 1 := by
      rw [hv, hm.1 k hk, T.lift_finsupp_single_one]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl ↦ hv l ▸ (T.lift_finsupp_support_subset _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h ↦ ?_, fun g a ↦ ?_, lift⟩
  · let ⟨m, hm⟩ := (eventually_has_finite_support_bound h).exists
    grind
  · simp [reduce_mod_prime_eq_map_range]
    exact reduce_end_apply_reduce_vector _ g.1.toLinearMap a

theorem exists_finitary_map_standard_frame {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceFinsuppModPrime (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : finitaryLinearAutomorphismGroup (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := open Function in by
  obtain ⟨e, he, hae⟩ := exists_finitary_linear_equiv_of_indep _ h i
  let T := primeReductionLift p n
  obtain ⟨g, -, hg⟩ := T.exists_linear_equiv_lift_with_basis e
    (extend i a fun k ↦ T.lift (e (single k 1))) fun k ↦ by
    rcases em (∃ l, i l = k) with ⟨l, rfl⟩ | hk
    · simp [i.injective.extend_apply, hae, reduce_mod_prime_eq_map_range]
    · simp only [extend_apply' _ _ _ hk, T.reduce_lift_finsupp]
  refine ⟨⟨g, ?_⟩, fun l ↦ (hg _).trans (i.injective.extend_apply ..)⟩
  filter_upwards [he, eventually_all.2 fun l ↦ eventually_ne_atTop (i l)] with k hf ho
  rw [hg, extend_apply' _ _ _ (by aesop), hf, T.lift_finsupp_single_one]

/-- Digit linear forms over a prime-power ring are jointly uniform when their coefficient vectors are independent after reduction modulo the prime. -/
theorem uniform_digit_forms_of_indep_reduction {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceFinsuppModPrime (a i)) : IsLocallyUniform fun ω α => constraintProjection _ ι (a α) ω := by
  have hq : 2 ≤ p ^ (n + 1) := Nat.one_lt_pow n.succ_ne_zero Fact.out
  let e := Fintype.equivFin σ
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame _ (h.comp _ e.symm.injective) Fin.valEmbedding
  convert (uniform_of_distinct_digit_coordinates hq
    (e.toEmbedding.trans (Fin.valEmbedding.trans ι))).renameDigits (asymptoticSlope _ ι g) using 1
  funext ω α
  rw [← e.symm_apply_apply α, ← hg, ← finitary_rename_digit_linear_form ι hq, digit_linear_form_single_one]
  simp

theorem uniform_digit_forms_of_linear_indep {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : IsLocallyUniform fun ω α => constraintProjection p ι (a α) ω := by
  have hq : 2 ≤ p := Nat.Prime.two_le Fact.out
  let i := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  obtain ⟨g, hg, ha⟩ := exists_finitary_linear_equiv_of_indep a h i
  convert (uniform_of_distinct_digit_coordinates hq (i.trans ι)).renameDigits (asymptoticSlope p ι ⟨g, hg⟩) using 1
  funext ω α
  rw [← ha α, ← finitary_rename_digit_linear_form ι hq ⟨g, hg⟩, digit_linear_form_single_one]
  rfl

/-- Proves a predicate on invertible matrices with a zero cross-block reduction using unit row scalings and allowed row additions. -/
theorem prime_power_matrix_block_induction {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, zmodBaseDigit p 0 (g l l') = 0) : P g := by
  let R := ZMod (p ^ (n + 1))
  have nz (x : R) : ¬IsUnit x ↔ zmodBaseDigit p 0 x = 0 := by rw [is_unit_iff_lowest_digit_ne_zero, not_not]
  have : Nontrivial R := ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero Fact.out).ne'
  have : IsLocalRing R := .of_nonunits_add fun a b ha hb ↦ (nz _).2 (by
    rw [lowest_digit_add, (nz _).1 ha, (nz _).1 hb, add_zero])
  refine FrameActionData.induction ⟨hu, fun g l l' c hc h ↦ ?_⟩ h1 hg
    fun l hl l' hl' ↦ (nz _).2 (hs l hl l' hl')
  have step (w : R) (H : ∀ g, P g → P (g.updateRow l (g l + w • g l'))) (a : R) :
      P (g.updateRow l (g l + (a * w) • g l')) := by
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => simp_all
    | succ k ih =>
      convert H _ ih using 1
      simp [hc.1.symm, add_mul, add_smul, add_assoc]
  by_cases h' : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := base_dvd_of_lowest_digit_zero ((nz c).1 (hc.2 h'.1 h'.2))
    simpa only [mul_comm] using step p (fun A ↦ hp A l l' hc.1) k
  · simpa only [mul_one] using step 1 (fun A hA ↦ by simpa using ha A l l' hc.1 (by tauto) hA) c


/-- Combines two variables along a finite slope and selects the second variable at infinity. -/
def projectiveLinearDigit {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

/-- Selects the second variable at finite slopes and the first variable at infinity. -/
def projectiveComplementDigit {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

/-- Sends a coordinate pair to the slope coordinate and its complement, swapping the coordinates at infinity. -/
private def projectiveCoordinateEquiv {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

/-- The projective change of digit coordinates preserves joint uniformity and the information in the original pair. -/
theorem projective_pair_uniform_and_equivalent {p q : ℕ} [NeZero q] {E₁ E₂ : DigitSampleSpace → ZMod q} (h : IsLocallyUniform (commonRefinement E₁ E₂))
    (s : OnePoint (ZMod p)) :
    IsLocallyUniform (commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s)) ∧
      IsDeterminedBy (commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s)) (commonRefinement E₁ E₂) ∧
      IsDeterminedBy (commonRefinement E₁ E₂) (commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s)) := by
  rw [show commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s) =
      projectiveCoordinateEquiv s ∘ commonRefinement E₁ E₂ by cases s <;> rfl]
  exact ⟨DigitProbabilityLemmas.locally_uniform_comp_equiv h _, fun _ _ ↦ congrArg _, fun _ _ e ↦ (projectiveCoordinateEquiv s).injective e⟩

-- REGION_B_START
open Topology
open scoped NNReal

open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : RankedSubspaceSystem.{0} K}

variable (p) in
/-- A closed relation on pairs of filtrations is stable under scaling, convolution, and the prescribed projective fiber operations. -/
structure IsFiberwiseFiltrationCone (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (primeFieldSection z (primePointEmbedding p s), primeFieldSection z' (primePointEmbedding p s)) ∈ 𝒦

theorem map_filtration_cone_compatibility (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (h : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    primeFieldSection (fun v => RankedSubspaceSystem.mapFiltration φ h (z v)) t = RankedSubspaceSystem.mapFiltration φ h (primeFieldSection z t) :=
  projective_conv_map_hom (N := univ.map (primePointEmbedding p)) (z := z ∘ Function.invFun (primePointEmbedding p))
      (s := t) p φ h

private theorem support_not_subset_range_of_nonzero {v : DigitVector p} {i l} (statusFlagWeight : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h ↦
  (hl.trans_lt (mem_range.1 (h (mem_support_iff.2 statusFlagWeight)))).false

theorem IsFiniteNonzeroCovector.finite_norm_of_nonzero_representation {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h'
  exact h.1 (lhom_ext fun l c ↦ by simp [show (single l c : DigitVector p) = c • e p l by simp [e], h' l])

private theorem realization_eq_box_of_level_add {a : SubspaceSystemAction _ M} (X : ProjectiveDigitRealization a) {d i}
    (hd : coordinateCovector p i d = 0) (h0 : d ≠ 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (coordinateCovector p i) := by
  rw [← X.vector_box_eq_of_span_eq (u := d) (v := e p i) (u' := d + e p i) (v' := e p i) (LinearIndependent.pair_iff.2 fun s t hst ↦ by
      simp_all [show t = 0 by simpa [hd] using congrArg (coordinateCovector p i) hst])
    (by simpa using ProjectivePlanePairs.span_pair_eq_span_add_smul d (e p i) (1 : ZMod p))]
  exact ((X.reversed_directions_are_opposite (coordinate_covector_is_finite i) (by simp)).box_box_opposite_cancel
    (X.realizations_compatible_self.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) h0 (Or.inl hd))).symm

variable {𝒦 : Set (M.F × N.F)} (hCone : IsFiberwiseFiltrationCone p 𝒦) {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}

namespace IsFiberwiseFiltrationCone

include hCone

theorem pullbackTensorValuation (φ : M'.toSubspaceSystem.Hom M.toSubspaceSystem)
    (h : ∀ A : M'.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (ψ : N'.toSubspaceSystem.Hom N.toSubspaceSystem) (k : ∀ A : N'.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (ψ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    IsFiberwiseFiltrationCone p {x : M'.F × N'.F | (RankedSubspaceSystem.mapFiltration φ h x.1, RankedSubspaceSystem.mapFiltration ψ k x.2) ∈ 𝒦} := by
  open RankedSubspaceSystem in
  exact ⟨hCone.closed.preimage ((isometry_map_filtration φ h).continuous.prodMap (isometry_map_filtration ψ k).continuous),
    fun c x hx ↦ by simpa [map_filtration_smul] using hCone.smul c _ hx,
    fun x hx y hy ↦ by simpa [map_filtration_convolution] using hCone.box _ hx _ hy,
    fun z z' s hz ↦ by simpa [map_filtration_cone_compatibility] using hCone.fib _ _ s hz⟩

/-- A closed pair cone contains consecutive limit coordinates after undoing a common factor of one half. -/
theorem mem_of_box_average_half_limits {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u v}
    (hx : Tendsto (inductiveMean x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (inductiveMean y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  simpa using hCone.smul 2 _ (hCone.closed.mem_of_tendsto (hx.prodMk_nhds hy) (.of_forall fun n ↦ by
    induction n with
    | zero => aesop
    | succ n ih =>
      simp only [inductiveMean, geodesic_interpolate_eq_box _ _ (⟨by positivity, by bound⟩ : 1 / ((n:ℝ) + 2) ∈ Set.Icc 0 1)]
      exact hCone.box (_ • inductiveMean x n, _ • inductiveMean y n) (hCone.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
        (hCone.smul _ _ (h (n + 1)))))

theorem generated_subspace_action (g g' : finitaryDigitAutomorphisms p) : IsFiberwiseFiltrationCone p {x : M.F × N.F | (a.actOnFiltration2 g x.1, b.actOnFiltration2 g' x.2) ∈ 𝒦} :=
  hCone.pullbackTensorValuation _ (a.subspaceRank g Unit) _ (b.subspaceRank g' Unit)

end IsFiberwiseFiltrationCone

namespace IsFiberwiseFiltrationCone

variable [IsAlgClosed K] (hM : M.totalValuation = 1) (hN : N.totalValuation = 1) {X : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b}
  (B : ProfileRepresentation X) (B' : ProfileRepresentation X') {i : ℕ}
  (hH : ∀ φ, IsFiniteNonzeroCovector p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include hCone hM hN hH

/-- Preserves pair membership for a vector and a dual functional when the functional vanishes on a prefix and the required vector pairs occur eventually. -/
theorem perturbed_vector_dual_pair_mem_of_tail (d : DigitVector p) {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.filtrationEntropyProfile γ).F d, (B'.filtrationEntropyProfile γ).F d) ∈ 𝒦 ∧ ((B.filtrationEntropyProfile γ).H φ, (B'.filtrationEntropyProfile γ).H φ) ∈ 𝒦 := open ProjectiveDigitRealization in by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d] ![φ] (by simp_all) (by simp_all)
  simp at hg
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and (hφ.2.and (eventually_ge_atTop i))).and ((g.2 : ∀ᶠ m in atTop, g.1 (e p m) = e p m).and
    (finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors g)))
  have c := hCone.generated_subspace_action (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.filtrationEntropyProfile γ).tendsto_point_swap_averages n
  obtain ⟨hf', hh'⟩ := (B'.filtrationEntropyProfile γ).tendsto_point_swap_averages n
  have A := c.mem_of_box_average_half_limits ?_ hf hf'
  have C := c.mem_of_box_average_half_limits ?_ hh hh'
  · simp_all [vector_equivariant _ g _ (digit_basis_vector_ne_zero 0), covector_equivariant _ g _ (coordinate_covector_is_finite 0)]
  all_goals
    intro l
    simp only [Set.mem_ofPred_eq, ← SubspaceSystemAction.filtration_action_mul2]
    obtain ⟨⟨⟨hem, hFs⟩, hpm, him⟩, hgm, hcm⟩ := hn (l + n + 1) (by omega)
    generalize hm : l + n + 1 = m at *
    set G := g * finitaryBasisSwap p 1 m
    have c := hCone.generated_subspace_action (a := a) (b := b) G G
    refine (fun H ↦ B.profile_pair_mem_closed_conv_cone hM hN B' _ c.closed c.smul c.box H
      (fun l t ↦ c.fib _ _ _ fun v ↦ c.smul l _ (H v)) γ _) fun s ↦ c.smul _ _ (c.box (X.F (projectiveDigitVector s),
      X'.F (projectiveDigitVector s)) ?_ (X.H (projectiveDigitCovector s), X'.H (projectiveDigitCovector s)) ?_)
    · simp only [Set.mem_ofPred_eq, vector_equivariant _ _ _ (projective_vector_ne_zero s)]
      induction s using OnePoint.rec with
      | infty =>
        rwa [show G.1 (projectiveDigitVector OnePoint.infty) = e p m by
          change g.1 ((finitaryBasisSwap p 1 m).1 (e p 1)) = e p m
          rw [finitaryBasisSwap, finitary_permutation_apply_basis, Equiv.swap_apply_left, hgm]]
      | coe s =>
        rw [show G.1 (projectiveDigitVector ↑s) = d + s • e p m by
          change g.1 ((finitaryBasisSwap p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
          rw [map_add, map_smul, finitaryBasisSwap, finitary_permutation_apply_basis, finitary_permutation_apply_basis, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), map_add, map_smul, hg.1, hgm]]
        exact hFs s
    · have h2 : contragredientAction G (coordinateCovector p 0) = φ := by
        change contragredientAction g (contragredientAction (finitaryBasisSwap p 1 m) (coordinateCovector p 0)) = φ
        rw [finitaryBasisSwap, finitary_perm_action_coordinate_covector, Equiv.swap_apply_of_ne_of_ne zero_ne_one
          (by omega), hg.2]
      simp only [Set.mem_ofPred_eq, covector_equivariant _ _ _ (projective_covector_is_finite s)]
      induction s using OnePoint.rec with
      | infty =>
        subst h2
        exact hH _ hφ hi
      | coe s =>
        rw [show projectiveDigitCovector ↑s ∘ₗ G.1.symm.toLinearMap = s • φ - coordinateCovector p m by
          change (s • coordinateCovector p 0 - coordinateCovector p 1) ∘ₗ _ = _
          rw [LinearMap.sub_comp, LinearMap.smul_comp]
          change s • contragredientAction G (coordinateCovector p 0) -
            contragredientAction g (contragredientAction (finitaryBasisSwap p 1 m) (coordinateCovector p 1)) = _
          rw [h2, finitaryBasisSwap, finitary_perm_action_coordinate_covector, Equiv.swap_apply_left, hcm]]
        refine hH _ ⟨fun h ↦ ?_, ?_⟩ fun k hk ↦ ?_
        · simpa [hpm] using LinearMap.congr_fun h (e p m)
        · filter_upwards [hφ.2, eventually_gt_atTop m] with k hk hmk
          simp [hk, hmk.ne]
        · simp [hi k hk, show m ≠ k by omega]


theorem projectiveLineSubspace {d₀ : DigitVector p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : DigitVector p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.filtrationEntropyProfile γ).F d₀, (B'.filtrationEntropyProfile γ).F d₀) ∈ 𝒦 := by
  have hd0 : coordinateCovector p i d₀ = 0 := by
    by_contra h
    exact support_not_subset_range_of_nonzero (by simpa) le_rfl hi
  have H := fun c : ZMod p ↦
    perturbed_vector_dual_pair_mem_of_tail hCone hM hN B B' hH (c • d₀ + e p i) (coordinate_covector_is_finite i)
      (fun l hl ↦ by aesop) (by simp_all)
      (eventually_atTop.2 ⟨i + 1, fun m hm ↦ ⟨by
        simpa using hF 0 (e p m) (digit_basis_vector_ne_zero m) fun l hl ↦ by simp [e] at hl
                                                                              omega, fun s ↦ by
        rw [add_assoc]
        exact hF c _ (fun h ↦ by simpa [show i ≠ m by omega] using congrArg (coordinateCovector p i) h)
          fun l hl ↦ by
            by_contra
            simp [e, show i ≠ l by omega, show m ≠ l by omega] at hl⟩⟩) γ
  simp only [realization_eq_box_of_level_add _ hd0 h₀]
  simpa using hCone.box _ (hCone.box _ (H 1).1 _ (H 0).1) _ (H 1).2

theorem all (hF : ∀ d : DigitVector p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.filtrationEntropyProfile γ).F d, (B'.filtrationEntropyProfile γ).F d) ∈ 𝒦) ∧
      ∀ φ, IsFiniteNonzeroCovector p φ → (∀ l < i, φ (e p l) = 0) → ((B.filtrationEntropyProfile γ).H φ, (B'.filtrationEntropyProfile γ).H φ) ∈ 𝒦 := by
  have T := fun {v : DigitVector p} {l} (hl : i ≤ l) (hv : v l ≠ 0) ↦ eventually_atTop.2 ⟨l + 1, fun m hm ↦
      And.intro (hF (e p m) (support_not_subset_range_of_nonzero (l := m) (by simp [e]) (by omega)))
        fun s : ZMod p ↦ hF (v + s • e p m) (support_not_subset_range_of_nonzero
          (by simpa [e, single_apply, show m ≠ l by omega] using hv) hl)⟩
  refine ⟨fun d h0 ↦ ?_, fun φ hf hq ↦ ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine projectiveLineSubspace hCone hM hN B B' hH h0 hsub (fun c d' hd' hsupp ↦ hF _ ?_) γ
      obtain ⟨l, hl⟩ := support_nonempty_iff.2 hd'
      exact support_not_subset_range_of_nonzero (by simp_all [by_contra fun h ↦ support_not_subset_range_of_nonzero h (hsupp l hl) hsub])
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := not_subset.1 hsub
      have hil : i ≤ l := by simp_all
      rw [mem_support_iff] at hl
      exact (perturbed_vector_dual_pair_mem_of_tail hCone hM hN B B' hH _ ((coordinate_covector_is_finite l).smul (inv_ne_zero hl))
        (fun k hk ↦ by simp [show l ≠ k by omega]) (by simp [coordinateCovector, hl])
            (T hil hl) γ).1
  · obtain ⟨l, hl⟩ := hf.finite_norm_of_nonzero_representation
    have hil : i ≤ l := by grind
    exact (perturbed_vector_dual_pair_mem_of_tail hCone hM hN B B' hH ((φ (e p l))⁻¹ • e p l) hf hq
      (by simp_all) (T hil (by simpa [e, single_apply] using hl)) γ).2

end IsFiberwiseFiltrationCone

-- REGION_B_END
open MeasureTheory

variable {p : ℕ} [Fact p.Prime]

/-- A quadratic kernel of the base raised to the fractional part of the input, with matching values at period endpoints. -/
private def logPeriodicQuadraticKernel (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
private lemma continuous_log_periodic_kernel : Continuous (logPeriodicQuadraticKernel p) := by
  have hs : Continuous fun y : ℝ ↦ 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by
    fun_prop (disch := exact_mod_cast Nat.Prime.ne_zero Fact.out)
  exact hs.continuousOn.comp_fract'' (by simp 
                                         ring)
private lemma log_periodic_kernel_periodic : Function.Periodic (logPeriodicQuadraticKernel p) 1 := fun t ↦ by simp [logPeriodicQuadraticKernel]
/-- Integrates the periodic kernel against a measure after shifting the base logarithm of its argument. -/
private def logPeriodicMeasureAverage (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, logPeriodicQuadraticKernel p (Real.logb p μ - u) ∂m
open Real Int in
private lemma rounded_power_integral_eq_periodic_avg {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * logPeriodicMeasureAverage p m (logb p l) := by
  rw [logPeriodicMeasureAverage, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm).mono fun μ hμ ↦ ?_)
  have hμ0 : 0 < μ := by grind
  have hc : (⌈logb p (l / μ)⌉ : ℝ) =
      logb p (l / μ) + fract (logb p μ - logb p l) := by
    rw [fract, logb_div hl.ne' hμ0.ne', ← neg_sub, ceil_neg]
    grind
  dsimp only
  rw [← rpow_intCast, hc, rpow_add (by positivity), rpow_logb (by positivity) (by aesop) (div_pos hl hμ0)]
  simp [logPeriodicQuadraticKernel]
  field_simp
/-- Finite measures on one base interval with equal mass agree if all rounded-power quadratic integrals are ordered. -/
theorem measure_eq_of_rounded_power_integral_le {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := open Real BoundedMeasurableProfile intervalIntegral in by
  have hp : 1 < p := Fact.out
  have hWitnessSecondCondition : (0 : ℝ) < p := by positivity
  have hk (u : ℝ) : logPeriodicMeasureAverage p m u ≤ logPeriodicMeasureAverage p m' u := by
    have hpos := rpow_pos_of_pos hWitnessSecondCondition u
    have hh := le _ (toNNReal_pos.2 hpos)
    rw [coe_toNNReal _ hpos.le, rounded_power_integral_eq_periodic_avg hp h hpos, rounded_power_integral_eq_periodic_avg hp h' hpos,
      logb_rpow hWitnessSecondCondition (by aesop)] at hh
    simp_all
  refine measure_eq_of_rounding_energies h h' fun l hl ↦ ?_
  simp [profileRoundingEnergy, const, roundUpGeometric, hl.ne']
  rw [rounded_power_integral_eq_periodic_avg hp h (NNReal.coe_pos.2 hl), rounded_power_integral_eq_periodic_avg hp h' (NNReal.coe_pos.2 hl),
    show logPeriodicMeasureAverage p m = logPeriodicMeasureAverage p m' from funext fun u ↦ ?_]
  obtain ⟨C, hC⟩ := (log_periodic_kernel_periodic.compact_of_continuous one_ne_zero (continuous_log_periodic_kernel (p := p))).isBounded.exists_norm_le
  have hI (n) [IsFiniteMeasure n] (a) : ∫ u in a..a + 1, logPeriodicMeasureAverage p n u = ∫ _μ, (∫ t in 0..1, logPeriodicQuadraticKernel p t) ∂n := by
    rw [integral_of_le (by linarith)]
    unfold logPeriodicMeasureAverage
    rw [integral_integral_swap]
    · congr 1 with v
      rw [← integral_of_le (by linarith), integral_comp_sub_left
        (logPeriodicQuadraticKernel p), show logb p v - a = logb p v - (a + 1) + 1 by ring,
        log_periodic_kernel_periodic.intervalIntegral_add_eq, zero_add]
    · refine Integrable.of_bound ?_ C (.of_forall fun _ ↦ hC _ (Set.mem_range_self _))
      exact (continuous_log_periodic_kernel.measurable.comp (by unfold logb
                                                                fun_prop)).aestronglyMeasurable
  have hc (n) [IsFiniteMeasure n] : Continuous (logPeriodicMeasureAverage p n) :=
    continuous_of_dominated (fun u ↦ (continuous_log_periodic_kernel.measurable.comp
      (by unfold logb
          fun_prop)).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _ (Set.mem_range_self _)) (integrable_const C)
      (.of_forall fun _ ↦ continuous_log_periodic_kernel.comp (by fun_prop))
  set F := fun u ↦ logPeriodicMeasureAverage p m' u - logPeriodicMeasureAverage p m u
  have hF : Continuous F := by fun_prop
  have hint : ∫ x in (u - 1 / 2)..(u - 1 / 2) + 1, F x = 0 := by
    rw [intervalIntegral.integral_sub ((hc m').intervalIntegrable _ _)
      ((hc m).intervalIntegrable _ _),
      hI, hI]
    simp [Measure.real, hm]
  rw [integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
    (Eventually.of_forall fun x ↦ sub_nonneg.2 (hk x)) (hF.intervalIntegrable _ _)] at hint
  have := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hint)
    isOpen_Ioo hF.continuousOn continuousOn_const (x := u) ⟨by linarith, by linarith⟩
  simp at this
  linarith


open RankedSubspaceSystem SubspaceSystem SubspaceSystem.Sub

variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_rank_pow_eq_card_mul (X : M.Sub Unit) : subspaceRank (M := M) (X.pow ι) = Fintype.card ι * subspaceRank X := by
  simpa [subspaceRank] using
    congrArg ENNReal.toReal (M.toRelativeRankSubspaceSystem.rel_pow_eq_fintype_card_mul ι X ⊥)

/-- This subtracts the zero-filtration baseline from the rank of a test subspace intersected with a powered filtration step. -/
def centeredRankIntegrand (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  subspaceRank (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then subspaceRank S else 0

/-- This integrates the centered rank of the test subspace along the powered filtration. -/
def integratedFiltrationRank (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, centeredRankIntegrand x S a

theorem integrated_rank_unit_eq_pairing (x : M.F) (S : M.Sub Unit) : integratedFiltrationRank x S = conePairing (ValuedFiltration.unitStep S) x := by
  rw [ValuedFiltration.pairing_unit_step_eq_integral_val_inf, integratedFiltrationRank]
  congr 1 with a
  rw [centeredRankIntegrand, subspace_pow_unit_eq, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]

theorem centeredRankIntegrand_eq_zero_of_isEmpty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : centeredRankIntegrand x S = 0 := by
  ext
  simp [centeredRankIntegrand, subspace_eq_of_isEmpty_index S ⊥, subspace_rank_bot]

section Power

variable (M ι) [Nonempty ι]

theorem inv_card_ne_zero : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

/-- This is the finite-power subspace lattice with rank normalized by the cardinality of its index type. -/
abbrev NormalizedPowerSubspace : Type := (M.rescaleRank _ (inv_card_ne_zero ι)).Sub ι

variable {M ι}

/-- This views a subspace of the finite power in the corresponding normalized-rank system. -/
def toNormalizedPowerSubspace (S : M.Sub ι) : NormalizedPowerSubspace M ι := S

theorem val_toNormalizedPowerSubspace (S : M.Sub ι) : val (toNormalizedPowerSubspace S) = subspaceRank S / Fintype.card ι :=
  (rank_rescaled_system M _ (inv_card_ne_zero ι) S).trans (by rw [div_eq_inv_mul]
                                                              simp)

variable (ι)

/-- This order homomorphism sends a unit subspace to its finite power with normalized rank. -/
def normalizedPower : M.Sub Unit →o NormalizedPowerSubspace M ι := ⟨fun U ↦ U.pow ι, fun _ _ h ↦ subspace_coordinate_power_mono h⟩

theorem val_normalizedPower (U : M.Sub Unit) : val (normalizedPower ι U) = val U := by
  change val (toNormalizedPowerSubspace (U.pow ι)) = _
  rw [val_toNormalizedPowerSubspace, subspace_rank_pow_eq_card_mul, lattice_val_eq_subspace_rank, mul_div_cancel_left₀ _ (by positivity)]

def replicateFiltration (x : M.F) : ValuedFiltration (NormalizedPowerSubspace M ι) := ValuedFiltration.mapValuationPreserving (normalizedPower ι) (val_normalizedPower ι) subspace_coordinate_power_top x

theorem norm_normalizedPowerFiltration (x : M.F) : radialNorm (replicateFiltration ι x) = radialNorm x := by
  have h0 : replicateFiltration ι (0 : M.F) = 0 := ValuedFiltration.map_valuation_preserving_zero _ (val_normalizedPower ι) subspace_coordinate_power_top
  rw [radialNorm, radialNorm, ← h0]
  exact ValuedFiltration.dist_map_eq_of_preserves_inf _ (val_normalizedPower ι) _ (subspace_coordinate_power_inf · ·) x 0

variable {ι}

theorem rank_integrand_eq_card_mul_normalized (x : M.F) (S : M.Sub ι) (a : ℝ) : centeredRankIntegrand x S a = Fintype.card ι *
    (val (toNormalizedPowerSubspace S ⊓ (replicateFiltration ι x).step a) - if a ≤ 0 then val (toNormalizedPowerSubspace S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [show (replicateFiltration ι x).step a = (x.step a).pow ι from
    ValuedFiltration.step_map_valuation_preserving _ (val_normalizedPower ι) subspace_coordinate_power_top x a, centeredRankIntegrand]
  change _ = _ * (val (toNormalizedPowerSubspace (S ⊓ (x.step a).pow ι)) - _)
  rw [val_toNormalizedPowerSubspace, val_toNormalizedPowerSubspace, mul_sub, mul_div_cancel₀ _ hc]
  grind

/-- Integrated rank in a nonempty finite power is the index cardinality times a pairing in the normalized power system. -/
theorem integrated_rank_eq_card_mul_pairing (x : M.F) (S : M.Sub ι) :
    integratedFiltrationRank x S = Fintype.card ι * conePairing (ValuedFiltration.unitStep (toNormalizedPowerSubspace S)) (replicateFiltration ι x) := by
  rw [integratedFiltrationRank, ValuedFiltration.pairing_unit_step_eq_integral_val_inf, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (rank_integrand_eq_card_mul_normalized x S))

end Power

theorem integrated_rank_add_le_box (x y : M.F) (S : M.Sub ι) : integratedFiltrationRank x S + integratedFiltrationRank y S ≤ integratedFiltrationRank (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty]
  · simp [integrated_rank_eq_card_mul_pairing, show replicateFiltration ι (x ⊞₂ y) = _ from ValuedFiltration.map_box_of_preserves_inf _ (val_normalizedPower ι) subspace_coordinate_power_top (subspace_coordinate_power_inf · ·) x y, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pairing_sum_le_pairing_box _ _ _) (by positivity)

/-- For each test subspace there is a nonnegative constant bounding its integrated rank above by a multiple of the filtration norm. -/
theorem exists_integrated_rank_norm_bound (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, integratedFiltrationRank x S ≤ C * radialNorm x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x ↦ by simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty]⟩
  refine ⟨Fintype.card ι * radialNorm (ValuedFiltration.unitStep (toNormalizedPowerSubspace S)),
    mul_nonneg (by positivity) dist_nonneg, fun x ↦ ?_⟩
  rw [integrated_rank_eq_card_mul_pairing, mul_assoc, ← norm_normalizedPowerFiltration ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_cone_pairing_le_mul_norm _ _)) (by positivity)

theorem integrated_rank_shifted_indicator (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    integratedFiltrationRank ((ValuedFiltration.unitStep U).translateLevels c) S = subspaceRank (M := M) (S ⊓ U.pow ι) + c * subspaceRank S := open ValuedFiltration in by
  cases isEmpty_or_nonempty ι
  · simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty, subspace_eq_of_isEmpty_index S ⊥, subspace_rank_bot]
  have hP : replicateFiltration ι ((unitStep U).translateLevels c) = (replicateFiltration ι (unitStep U)).translateLevels c := rfl
  rw [integrated_rank_eq_card_mul_pairing, hP, pairing_translate_right, show replicateFiltration ι (unitStep U) = unitStep (normalizedPower ι U)
    from map_valuation_preserving_unit_step _ _ _ _, pairing_unit_step_unit_step, slope_moment_unit_step, show val (toNormalizedPowerSubspace S ⊓ normalizedPower ι U) = _ from val_toNormalizedPowerSubspace (S ⊓ U.pow ι), val_toNormalizedPowerSubspace]
  field_simp

theorem integrated_rank_top (x : M.F) : integratedFiltrationRank x (⊤ : M.Sub ι) = Fintype.card ι * x.slopeMoment := by
  rw [← ValuedFiltration.pairing_unit_step_top_eq_moment, ← integrated_rank_unit_eq_pairing, integratedFiltrationRank, integratedFiltrationRank, ← integral_const_mul]
  congr 1 with a
  simp [centeredRankIntegrand, subspace_rank_pow_eq_card_mul, rank_top_eq_card_mul_system_rank]
  grind

/-- A pointwise rank comparison between pairs of test subspaces yields the corresponding integrated filtration comparison. -/
theorem integrated_rank_inequality_of_step_rank {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (x : M.F) (A : M.Sub ι₁) (B : M.Sub ι₂) (C : M.Sub ι₃) (D : M.Sub ι₄)
    (h : ∀ X : M.Sub Unit, subspaceRank (M := M) (A ⊓ X.pow _) + subspaceRank (M := M) (B ⊓ X.pow _) ≤
      subspaceRank (M := M) (C ⊓ X.pow _) + subspaceRank (M := M) (D ⊓ X.pow _)) (e : subspaceRank A + subspaceRank B = subspaceRank C + subspaceRank D) :
    integratedFiltrationRank x A + integratedFiltrationRank x B ≤ integratedFiltrationRank x C + integratedFiltrationRank x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) : Integrable (centeredRankIntegrand x T) := by
    cases isEmpty_or_nonempty ι
    · exact centeredRankIntegrand_eq_zero_of_isEmpty x T ▸ integrable_zero _ _ _
    · exact funext (rank_integrand_eq_card_mul_normalized x T) ▸ (ValuedFiltration.integrable_centered_val_inf_step _ _).const_mul _
  unfold integratedFiltrationRank
  rw [← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a ↦ ?_
  simp [centeredRankIntegrand]
  grind

/-- The integrated rank against two subspaces sums to at most the integrated ranks against their join and meet. -/
theorem integrated_rank_supermodular (x : M.F) (A B : M.Sub ι) :
    integratedFiltrationRank x A + integratedFiltrationRank x B ≤ integratedFiltrationRank x (A ⊔ B) + integratedFiltrationRank x (A ⊓ B) := by
  refine integrated_rank_inequality_of_step_rank _ _ _ _ _ (fun X ↦ ?_) (by rw [subspace_rank_modular])
  have h1 := subspace_rank_modular (A ⊓ X.pow ι) (B ⊓ X.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [subspace_rank_mono (sup_le (inf_le_inf_right (X.pow ι) (le_sup_left (b := B)))
    (inf_le_inf_right (X.pow ι) (le_sup_right (a := A))))]

/-- With mean zero and nonpositivity on generated subspaces, vanishing on the generators implies vanishing on the full generated system. -/
theorem integrated_rank_zero_of_generators {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.slopeMoment = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), IsGeneratedSubspace 𝒰 ι S → integratedFiltrationRank x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, integratedFiltrationRank x U = 0) {S : M.Sub ι} (hS : IsGeneratedSubspace 𝒰 ι S) : integratedFiltrationRank x S = 0 := by
  induction hS with
  | gen hU => simp_all
  | bot ι => simp [integratedFiltrationRank, centeredRankIntegrand, subspace_rank_bot]
  | @inf ι _ A B hA hB | @sup ι _ A B hA hB =>
    linarith [integrated_rank_supermodular x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA =>
    linarith [integrated_rank_inequality_of_step_rank x A (⊥ : M.Sub ι) (A ⊓ pullbackTensorValuation t ⊥) (A.map t)
      (fun X ↦ by
        rw [inf_right_comm, bot_inf_eq, subspace_rank_bot]
        have h := ContinuousValuedLattice.val_le_val_of_le (le_inf (subspace_map_mono t (@inf_le_left _ _ A _))
          ((subspace_map_mono t inf_le_right).trans (matrix_map_pow_le t X)))
        rw [lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank] at h
        linarith [rank_eq_matrix_image_add_kernel t (A ⊓ X.pow ι)])
      (by rw [subspace_rank_bot, rank_eq_matrix_image_add_kernel t A]
          ring), (by simp [integratedFiltrationRank, centeredRankIntegrand, subspace_rank_bot] : integratedFiltrationRank x (⊥ : M.Sub ι) = 0), le _ _ (hA.map t),
      le _ _ (hA.inf ((IsGeneratedSubspace.bot _).comap t))]
  | @comap ι κ _ _ t B hB =>
    linarith [integrated_rank_inequality_of_step_rank x (⊤ : M.Sub ι) (B ⊓ map t ⊤) (B.pullbackTensorValuation t) (map t ⊤)
      (fun X ↦ by
        have h₂ := rank_eq_matrix_image_add_kernel t (X.pow ι ⊓ pullbackTensorValuation t B)
        rw [subspace_inf_pullback_map, inf_assoc, ← subspace_pullback_inf, inf_bot_eq, inf_comm _ B] at h₂
        have h₃ := ContinuousValuedLattice.val_inf_increment_le B (le_inf (subspace_map_mono t le_top) (matrix_map_pow_le t X))
        simp [lattice_val_eq_subspace_rank] at h₃
        rw [top_inf_eq, inf_comm (pullbackTensorValuation t B), inf_assoc B]
        linarith [rank_eq_matrix_image_add_kernel t (X.pow ι)])
      (by
        have h₁ := rank_eq_matrix_image_add_kernel t (⊤ : M.Sub ι)
        have h₂ := rank_eq_matrix_image_add_kernel t (pullbackTensorValuation t B)
        rw [← top_inf_eq (pullbackTensorValuation t B), subspace_inf_pullback_map, inf_assoc, ← subspace_pullback_inf, inf_bot_eq] at h₂
        simp [inf_comm _ B] at h₁ h₂
        linarith), integrated_rank_supermodular x B (map t ⊤), le _ _ (hB.sup ((IsGeneratedSubspace.top ι).map t)), le _ _ (hB.comap t), hm ▸ integrated_rank_top (ι := ι) x]

/-- Zero integrated rank on generated unit subspaces forces zero pairing with every filtration whose steps lie in their closure. -/
theorem pairing_zero_of_generated_rank_zero {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.slopeMoment = 0)
    (h : ∀ S, IsGeneratedSubspace 𝒰 Unit S → integratedFiltrationRank x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.generatedSubspaceClosure 𝒰 Unit) :
    conePairing x y = 0 := open ValuedFiltration in by
  have key (T) (hT : T ∈ M.generatedSubspaceClosure 𝒰 Unit) : conePairing (unitStep T) x = 0 := by
    by_contra hne
    have hp := abs_pos.2 hne
    have hn : 0 ≤ radialNorm x := dist_nonneg
    obtain ⟨B, hB, hd⟩ := hT ((|conePairing (unitStep T) x| / (radialNorm x + 1)) ^ 2) (by positivity)
    have h1 := abs_pairing_unit_step_sub_le T B x
    rw [← integrated_rank_unit_eq_pairing x B, h B hB, sub_zero] at h1
    have hs := (Real.sqrt_lt' (by positivity)).2 hd
    have h2 : radialNorm x * (|conePairing (unitStep T) x| / (radialNorm x + 1)) < |conePairing (unitStep T) x| := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  rw [cone_pairing_comm, pairing_eq_integral_centered_step y x]
  simp_all



variable {K : Type} [Field K]
structure BoundedLevel (W : FilteredSubspaceSystem K) where
  M : RankedSubspaceSystem.{0} K
  φ : M.toSubspaceSystem.Hom W.M.toSubspaceSystem
  pairwise_split : RankedSubspaceSystem.IsRankPreservingHom φ
  F : IndexedPartitionFiltration RichIndex → M.F
  map_F : ∀ x : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → RankedSubspaceSystem.mapFiltration φ (pairwise_split Unit) (F x) = W.F x
  act : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace BoundedLevel
variable {W : FilteredSubspaceSystem K} (b : BoundedLevel W)
theorem map_step_lifted_realization {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem lifted_filtration_map_injective : Function.Injective (mapFiltration b.φ (b.pairwise_split Unit)) :=
  (isometry_map_filtration _ _).injective
theorem totalValuation : b.M.totalValuation = 1 := b.pairwise_split.totalValuation.symm.trans W.mass
theorem realization_step_equivariant (g : finiteRenamingGroup RichIndex) (x : IndexedPartitionFiltration RichIndex) (a : ℝ) (h : x.HasFiniteFiltrationSupport) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  b.pairwise_split.injective_app_of_rank_preserving $ by
    rw [b.map_act, b.map_step_lifted_realization h, W.realization_step_equivariant g x a h, b.map_step_lifted_realization (isAdmissibleClass_finiteSupport.move h g.2)]
theorem rank_inf_lifted_realization_steps {x x' : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) (h' : x'.HasFiniteFiltrationSupport) (a a' : ℝ) :
    subspaceRank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      subspaceRank (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.map_step_lifted_realization h, ← b.map_step_lifted_realization h', ← Hom.subspace_hom_app_inf, b.pairwise_split]
theorem monotoneMajorant : HasGaussianPairLaw IndexedPartitionFiltration.HasFiniteFiltrationSupport b.F := fun I x x' hx hx' ↦ by
  simpa only [b.rank_inf_lifted_realization_steps hx hx'] using W.chain I x x' hx hx'
theorem exists_fin_subspace_presentation (x x' : IndexedPartitionFiltration RichIndex) (h : x.HasFiniteFiltrationSupport) (h' : x'.HasFiniteFiltrationSupport) : ∃ p q r, ∀ a a',
    subspaceRank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = bivariateGaussianTailProb p q r a a' := by
  simpa only [b.rank_inf_lifted_realization_steps h h'] using W.normal x x' h h'
theorem scaleFiltration (ξ : ℝ≥0) (x : IndexedPartitionFiltration RichIndex) (hξ : ξ ≠ 0) (h : x.HasFiniteFiltrationSupport) :
    b.F (x.scaleFiltration ξ) = ξ • b.F x := b.lifted_filtration_map_injective $ by
  rw [b.map_F _ (isAdmissibleClass_finiteSupport.scale h (by positivity)), map_filtration_smul,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset RichIndex) (x x' : IndexedPartitionFiltration RichIndex) (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.lifted_filtration_map_injective $ by
  rw [map_filtration_convolution, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset RichIndex) (x : IndexedPartitionFiltration RichIndex) (h : x.IsSupportedFiltration I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ b.F x := b.lifted_filtration_map_injective $ by
  rw [map_filtration_convolution, map_filtration_smul, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩, W.lift ϱ I x h]
theorem common_lift_preserves_distance (ϱ : ℝ≥0) (I : Finset RichIndex) (x x' : IndexedPartitionFiltration RichIndex) (h : x.IsSupportedFiltration I)
    (h' : x'.IsSupportedFiltration I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  simp only [← (isometry_map_filtration b.φ (b.pairwise_split Unit)).dist_eq (b.F _), b.map_F _ ⟨I, h⟩, b.map_F _ ⟨I, h'⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.common_lift_preserves_distance ϱ I x x' h h']
theorem rank_iSup_eq_rel_finset_sup {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → IndexedPartitionFiltration RichIndex}
    (h : ∀ i, (y i).HasFiniteFiltrationSupport) (a : κ → ℝ) :
    subspaceRank (M := b.M) (⨆ i, localFiltrationBoxDefect (v · i) ((b.F (y i)).step (a i))) =
      subspaceRank (M := W.M) (⨆ i, localFiltrationBoxDefect (v · i) ((W.F (y i)).step (a i))) := by
  rw [← b.pairwise_split ρ, b.pairwise_split.rank_preserving_hom_app_iSup]
  simp [Hom.subspace_hom_app_vector_image, b.map_step_lifted_realization (h _)]
theorem finitePower {m : ℕ} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsSupportedFiltration (c.I j)) :
    subspaceRank (M := b.M) (⨆ i, localFiltrationBoxDefect (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      subspaceRank (M := b.M) (⨆ i, localFiltrationBoxDefect (fun r => v r i)
        ((b.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))) :=
  (b.rank_iSup_eq_rel_finset_sup v (fun i ↦ (c.hasFiniteSupport_replication_pow (h i)).1) a).trans $ (W.power c v x a h).trans
    (b.rank_iSup_eq_rel_finset_sup v (fun i ↦ (c.hasFiniteSupport_replication_pow (h i)).2) a).symm
def shukta_witness_of_extremal_flat : FilteredSubspaceSystem K where
  M := b.M
  mass := b.totalValuation
  F := b.F
  act := b.act.toSubspaceSystemAction
  subspace_action_preserves_rank := b.act.subspaceRank
  realization_step_equivariant := b.realization_step_equivariant
  chain := b.monotoneMajorant
  normal := b.exists_fin_subspace_presentation
  scale := b.scaleFiltration
  add := b.add
  lift := b.lift
  common_lift_preserves_distance := b.common_lift_preserves_distance
  power := b.finitePower
theorem matrix_map_smul_eq_of_ne_zero (g : finiteRenamingGroup RichIndex) (y : b.shukta_witness_of_extremal_flat.M.F) :
    RankedSubspaceSystem.mapFiltration b.φ (b.pairwise_split Unit) (g • y) = g • RankedSubspaceSystem.mapFiltration b.φ (b.pairwise_split Unit) y :=
  ValuedFiltration.ext (funext fun a ↦ b.map_act g Unit (y.step a))
theorem exists_lift_generating_step : ∀ U ∈ W.generatingFiltrationSteps, ∃ V ∈ b.shukta_witness_of_extremal_flat.generatingFiltrationSteps, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ ↦ ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.map_step_lifted_realization hx a⟩
theorem generated_hull_eq_univ_of_range {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι) :
    b.shukta_witness_of_extremal_flat.M.generatedSubspaceClosure b.shukta_witness_of_extremal_flat.generatingFiltrationSteps ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε ↦ let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := exists_generated_preimage_of_gens b.φ b.exists_lift_generating_step hB
    ⟨A', hA', (isometric_hom_rel_eq b.φ (b.pairwise_split ι) A A').symm.trans_lt (e ▸ hd)⟩
end BoundedLevel
theorem exists_neighborhood_rank_le (W : FilteredSubspaceSystem K) :
    ∃ b : BoundedLevel W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι := by
  classical
  have hF (x : IndexedPartitionFiltration RichIndex) (hx : x.HasFiniteFiltrationSupport) :
      W.F x ∈ Set.range (mapFiltration (W.M.generatedSubsystemInclusion W.generatingFiltrationSteps) (generated_inclusion_preserves_rank Unit)) := by
    rw [range_generated_filtration_map]
    exact fun a ↦ generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := SubspaceSystemAction.action_commutes_with_map (𝒰 := W.generatingFiltrationSteps) ⟨W.act, W.subspace_action_preserves_rank⟩
    fun g U hU ↦ generated_mem_generated_closure (FilteredSubspaceSystem.IsGeneratedSubspace.generated_subspace_action (SubspaceSystem.IsGeneratedSubspace.gen hU) g)
  exact ⟨⟨W.M.gen W.generatingFiltrationSteps, W.M.generatedSubsystemInclusion W.generatingFiltrationSteps, generated_inclusion_preserves_rank,
    fun x ↦ if h : x.HasFiniteFiltrationSupport then (hF x h).choose else 0,
    fun x hx ↦ by grind, act, hact⟩,
    fun ι _ ↦ range_generated_inclusion⟩
structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
/-- This is the square of the reciprocal logarithm of the scale parameter. -/
def invLogScaleSq (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
end Sc
/-- This is the subtype of primes between the specified power of the scale and twice that power. -/
def PrimeScaleWindow (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
end Shukta.DigitFiltrations
-- REGION_A_START
namespace Shukta.DigitFiltrations.DigitProbability
open scoped BigOperators
open MeasureTheory DigitProbabilityLemmas Finset
variable {Γ Δ Θ : Type}

theorem uniform_event_prob_nonneg (A : DigitSampleSpace → Prop) : 0 ≤ uniformEventProb A := measureReal_nonneg
theorem finite_entropy_formula (A : DigitSampleSpace → Prop) : uniformEventProb A ≤ 1 := measureReal_le_one
theorem uniform_event_prob_mono {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono h
theorem fin_prob_congr {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : uniformEventProb A = uniformEventProb B := DigitProbabilityLemmas.fin_prob_congr h
theorem eventProb_eq_zero_of_forall_not {A : DigitSampleSpace → Prop} (h : ∀ ω, ¬A ω) : uniformEventProb A = 0 := digit_prob_eq_zero_of_false h
theorem eventProb_true : uniformEventProb (fun _ => True) = 1 := digit_prob_eq_one_of_forall fun _ ↦ trivial
theorem eventProb_le_add_of_covered {A B C : DigitSampleSpace → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : uniformEventProb A ≤ uniformEventProb B + uniformEventProb C :=
  (uniform_event_prob_mono (B := fun ω ↦ B ω ∨ C ω) fun ω ↦ by grind).trans (measureReal_union_le _ _)
theorem eventProb_le_add_disagreement (Z Z' : DigitSampleSpace → Γ) (P : Γ → Prop) :
    uniformEventProb (fun ω => P (Z ω)) ≤ uniformEventProb (fun ω => P (Z' ω)) + uniformEventProb fun ω => Z ω ≠ Z' ω :=
  eventProb_le_add_of_covered (by grind)

theorem loc_map_pair {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.commonRefinement h').comp fun c ↦ f c.1 c.2
theorem local_const_variable (c : Γ) : Loc fun _ : DigitSampleSpace => c := ⟨∅, fun _ _ _ ↦ rfl⟩
theorem eventProb_eq_sum_of_finite_values {A : DigitSampleSpace → Prop} {W : DigitSampleSpace → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : uniformEventProb A = ∑ w ∈ s, uniformEventProb fun ω => A ω ∧ W ω = w :=
  (sum_joint_atom_prob_eq_event hW hA fun ω _ ↦ hs ω).symm.trans
    (sum_congr rfl fun _ _ ↦ fin_prob_congr fun _ ↦ and_comm)
theorem tight_of_eventual_support_bound {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex) ∧ DependsOn Z' (I : Set RichIndex) :=
  exists_common_finite_support h h'

theorem indep_const_of_local {Z : DigitSampleSpace → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, local_const_variable (), by simp [uniformEventProb]⟩
theorem indep_of_left_factor {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {Y : DigitSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z) :
    Indep Y Z' := h.mono hY (determined_by_refl Z')
theorem indep_of_right_factor {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {Y : DigitSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z') :
    Indep Z Y := h.mono (determined_by_refl Z) hY
theorem eventProb_indep_and_value_eq_mul {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    uniformEventProb (fun ω => P (Z ω) ∧ Z' ω = z) = uniformEventProb (fun ω => P (Z ω)) * uniformEventProb fun ω => Z' ω = z :=
  event_prob_mul_of_indep h P (· = z)
theorem eventProb_eq_uniform_slice_average [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : uniformEventProb (fun ω => P (Z ω) (E ω)) = 𝔼 c, uniformEventProb fun ω => P (Z ω) c := by
  rw [eventProb_eq_sum_of_finite_values (loc_map_pair h.2.1 hE.1 P) hE.1 fun _ ↦ mem_univ _,
    expect_eq_sum_div_card, card_univ, sum_div]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← mul_one_div, ← hE.2 c, ← eventProb_indep_and_value_eq_mul h.symm (P · c) c]
  exact fin_prob_congr fun ω ↦ by grind
open Classical in
theorem eventProb_uniform_eq_indicator_average [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) (P : Γ → Prop) :
    uniformEventProb (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [event_prob_of_locally_uniform hE]
  simp [SharedLabelAssignment.uniformEventProb, expect_eq_sum_div_card, sum_boole]
open Classical in
/-- For a uniform variable independent of the context, event probability is bounded by the maximum permitted fiber cardinality divided by the target cardinality. -/
theorem eventProb_le_uniform_fiber_card [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    uniformEventProb (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := exists_finset_cover_of_local h.2.1
  have ht : ∀ ω, Z ω ∈ s.filter fun z ↦ ∃ ω, Z ω = z := by aesop
  rw [eventProb_eq_uniform_slice_average hE h, expect_eq_sum_div_card, card_univ]
  gcongr
  rw [sum_congr rfl fun c _ ↦ (uniform_event_prob_comp_equiv h.2.1 (P · c) ht).trans
    (sum_filter _ _), sum_comm]
  refine (sum_le_sum (g := fun z ↦ m * uniformEventProb fun ω ↦ Z ω = z) fun z hz ↦ ?_).trans_eq
    (by rw [← mul_sum, sum_fiber_dens_eq_one h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (mem_filter.1 hz).2
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) measureReal_nonneg

open Classical in
/-- For two functions on a finite space, a fiber-preserving permutation realizes the disagreement as a difference of joint event probabilities. -/
private theorem exists_fiber_perm_disagreement_eq {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      SharedLabelAssignment.uniformEventProb (fun x ↦ f x ≠ f' (e x)) =
        SharedLabelAssignment.uniformEventProb (fun x ↦ (k x, f' x) ∈ A) - SharedLabelAssignment.uniformEventProb fun x ↦ (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := univ.filter fun x ↦ f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := by aesop
  obtain ⟨⟨e, ke⟩, he⟩ := @Finite.exists_min _ _ _ ⟨⟨1, fun _ ↦ rfl⟩⟩ _ fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} ↦
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq ↦ by
    refine (he ⟨e * Equiv.swap x y, fun z ↦ ?_⟩).not_gt
      (card_lt_card ⟨fun z hz ↦ ?_, fun sub ↦ (mem _ y).1 (sub hy) ?_⟩)
    · aesop
    · by_cases z = x <;> by_cases z = y <;> simp_all [Equiv.swap_apply_of_ne_of_ne]
    simp_all
  let A := (fun x ↦ (k x, f' (e x))) '' ↑(D e)
  have split : (univ.filter fun x ↦ (k (e x), f' (e x)) ∈ A) =
      D e ∪ univ.filter fun x ↦ (k x, f x) ∈ A := by
    grind
  refine ⟨e, A, ke, ?_⟩
  rw [← finite_uniform_prob_equiv e fun x ↦ (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold SharedLabelAssignment.uniformEventProb
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert ((congrArg card split).trans (card_union_of_disjoint (disjoint_left.2 fun x hx hx' ↦ by grind))).symm
theorem exists_fresh_conditional_sampler [Fintype Γ] [Nonempty Γ] {Z : DigitSampleSpace → Δ} {V : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      uniformEventProb (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, uniformEventProb fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : DigitSampleSpace → Γ, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := exists_uniform_indep_of_local Γ integerNodeProjectiveConv
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv.commonRefinement (hV.commonRefinement u₀.1)
  have hC : DependsOn Z I := fun _ _ e ↦ congrArg Prod.fst (hI e)
  have hT : DependsOn V I := fun _ _ e ↦ congrArg (·.2.1) (hI e)
  have hD : DependsOn E₀ I := fun _ _ e ↦ congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := exists_fiber_perm_disagreement_eq (fun x ↦ Z (extendFromDenseImage I x)) (fun x ↦ E₀ (extendFromDenseImage I x))
    fun x ↦ V (extendFromDenseImage I x)
  obtain ⟨g, hg, act⟩ := exists_renaming_extending_local I e
  let k : DigitRenamingGroup := ⟨g, I, hg⟩
  have tg : ∀ ω, restrictDigitCoordinates I (g ω) = e (restrictDigitCoordinates I ω) := fun ω ↦ funext (act ω)
  have dep : DependsOn (fun ω ↦ E₀ ω ≠ V (g ω)) I := fun ω ω' eq ↦ by
    dsimp only
    rw [hD eq, ← apply_fill_restrict_of_depends_on hT (g ω), ← apply_fill_restrict_of_depends_on hT (g ω'), tg, tg, depends_on_restrict_digit_coordinates I eq]
  have := h A
  rw [← eventProb_eq_uniform_slice_average u₀ i₀ fun z c ↦ (z, c) ∈ A] at this
  refine ⟨renameDigits k E₀, u₀.renameDigits k, (funext fun ω ↦ by simpa [k] using (by rw [← apply_fill_restrict_of_depends_on hC (g _), tg, ke, apply_fill_restrict_of_depends_on hC] : Z (g (g.symm ω)) = Z (g.symm ω))) ▸ i₀.renameDigits k,
    (sub_le_iff_le_add'.2 this).trans_eq' ?_⟩
  rw [show (fun ω ↦ renameDigits k E₀ ω ≠ V ω) = renameDigits k fun ω ↦ E₀ ω ≠ V (g ω) from funext fun ω ↦ by aesop, digit_event_prob_rename k ⟨I, dep⟩, event_prob_eq_finite_coordinate_prob dep, event_prob_eq_finite_coordinate_prob (fun _ _ e ↦ congrArg (· ∈ A) (Prod.ext (hC e) (hT e))), event_prob_eq_finite_coordinate_prob (fun _ _ e ↦ congrArg (· ∈ A) (Prod.ext (hC e) (hD e))), cylProb,
    cylProb, cylProb, ← he]
  congr 1
  funext x
  rw [← apply_fill_restrict_of_depends_on hT (g _), tg, restrict_digits_fill_eq]
/-- An independent uniform approximation for one context can be adjusted to another with error increase bounded by twice their disagreement probability. -/
theorem exists_uniform_approx_indep_new_context [Fintype Γ] [Nonempty Γ] {L L' : DigitSampleSpace → Δ} {V E : DigitSampleSpace → Γ} (hL : Loc L)
    (hV : Loc V) (hE : IsLocallyUniform E) (hi : Indep E L') : ∃ E' : DigitSampleSpace → Γ, IsLocallyUniform E' ∧ Indep E' L ∧
      uniformEventProb (fun ω => E' ω ≠ V ω) ≤ uniformEventProb (fun ω => E ω ≠ V ω) + 2 * uniformEventProb fun ω => L ω ≠ L' ω := by
  refine exists_fresh_conditional_sampler hL hV fun A ↦ ?_
  have h₃ := expect_le_expect (s := univ) fun c _ ↦ eventProb_le_add_disagreement L' L fun z ↦ (z, c) ∈ A
  rw [expect_add_distrib, Fintype.expect_const, ← eventProb_eq_uniform_slice_average hE hi fun z c ↦ (z, c) ∈ A] at h₃
  linarith [fin_prob_congr (A := fun ω ↦ L ω ≠ L' ω) fun _ ↦ ne_comm, eventProb_le_add_disagreement (fun ω ↦ (L ω, V ω)) (fun ω ↦ (L' ω, E ω)) (· ∈ A), eventProb_le_add_of_covered (A := fun ω ↦ (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω ↦ L ω ≠ L' ω)
    (C := fun ω ↦ E ω ≠ V ω) (by grind)]
/-- A finite-valued independent approximation can be chosen from the context, target, and fresh disjoint coordinates without increasing its error. -/
theorem exists_indep_approx_with_fresh_support [Fintype Γ] {Z : DigitSampleSpace → Δ} {V E₀ : DigitSampleSpace → Γ} (hV : Loc V) (h₀ : IsLocallyUniform E₀)
    (hi : Indep E₀ Z) (I : Finset RichIndex) :
    ∃ (E : DigitSampleSpace → Γ) (U : Finset RichIndex), Disjoint I U ∧ IsLocallyUniform E ∧ Indep E Z ∧
      uniformEventProb (fun ω => E ω ≠ V ω) ≤ uniformEventProb (fun ω => E₀ ω ≠ V ω) ∧ IsDeterminedBy E (commonRefinement (commonRefinement Z V) (restrictDigitCoordinates U)) := by
  have hP := hi.2.1.commonRefinement hV
  obtain ⟨K, hK⟩ := id hP
  obtain ⟨g, U, hd, hg, hf⟩ := IsConditionallyIndependent.exists_renaming_of_fiber_card_eq ⟨hP, h₀.1, hP, fun c z e ↦ by
    by_cases hce : c = e
    · grind
    · simp +contextual [eventProb_eq_zero_of_forall_not, hce]⟩
    (determined_by_refl _)
    (hK.mono (coe_subset.2 (subset_union_left (s₂ := I))))
  have hRenamedVariableEq : renameDigits g Z = Z := congrArg (Prod.fst ∘ ·) hg
  have hgV : renameDigits g V = V := congrArg (Prod.snd ∘ ·) hg
  refine ⟨renameDigits g E₀, U, disjoint_of_subset_left subset_union_right hd, h₀.renameDigits g,
    hRenamedVariableEq ▸ hi.renameDigits g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact digit_event_prob_rename g (loc_map_pair h₀.1 hV (· ≠ ·))






variable {q q' : ℕ}

theorem coordinate_digit_dependsOn_singleton (q l : ℕ) :
    DependsOn (tensorFunctional q l) (({digitCoordinate q l} : Finset RichIndex) : Set RichIndex) := fun ω ω' e ↦
  congrArg (fun a : Fin _ ↦ (a.1 : ZMod q)) (e _ (by simp))

def localPrimeTriple [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (AlphabetFamily.size (digitCoordinate q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans ⟨(·.1), fun x ↦ ⟨x.val, x.val_lt⟩, fun a ↦ Fin.ext (ZMod.val_cast_of_lt a.2), ZMod.natCast_zmod_val⟩
theorem digit_variable_eq_coordinate_equiv [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : DigitSampleSpace) :
    tensorFunctional q l ω = localPrimeTriple h l (ω (digitCoordinate q l)) := rfl

theorem coordinate_digit_uniform [NeZero q] (h : 2 ≤ q) (l : ℕ) : IsLocallyUniform (tensorFunctional q l) :=
  uniform_of_realizes_block_of_card (modular_digit_realizes_singleton_block h l)
    ((card_single_digit_assignments h l).trans (ZMod.card q).symm)

theorem indep_coordinate_digits_of_ne {l l' : ℕ} (ne : digitCoordinate q l ≠ digitCoordinate q' l') : Indep (tensorFunctional q l) (tensorFunctional q' l') :=
  indep_of_disjoint_coordinate_support (coordinate_digit_dependsOn_singleton q l) (coordinate_digit_dependsOn_singleton q' l') (disjoint_singleton.2 ne)

variable {m : ℕ} [NeZero q] [NeZero m]

/-- An independent bounded integer shift wraps a uniform residue with probability at most the shift bound divided by the modulus. -/
theorem eventProb_modular_wrap_le {X : DigitSampleSpace → ZMod q} {V : DigitSampleSpace → ℤ} (hX : IsLocallyUniform X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    uniformEventProb (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (eventProb_le_uniform_fiber_card hX hi (fun v x ↦ ((x + v).val : ℤ) ≠ x.val + v)
    fun ω ↦ ?_).trans_eq (by aesop)
  refine (hb ω).trans' ?_
  generalize V ω = v
  exact_mod_cast (by
    refine (Nat.cast_le.2 (card_le_card_of_injOn (fun x : ZMod q ↦ (x.val : ℤ))
      (t := Ico 0 (-v) ∪ Ico (q - v) q) (fun x hx ↦ ?_) fun x _ y _ h ↦ ?_)).trans ?_
    · have hx' := (mem_filter.1 hx).2
      rw [show x + (v : ZMod q) = ((x.val + v : ℤ) : ZMod q) by simp, ZMod.val_intCast] at hx'
      have := ZMod.val_lt x
      simp only [mem_coe, mem_union, mem_Ico]
      by_contra hn
      exact hx' (Int.emod_eq_of_lt (by omega) (by omega))
    · exact ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)
    · refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
      simp 
      grind)



theorem exists_interval_subspace_order_map (hm : m ≤ q) {X : DigitSampleSpace → ZMod q} {Z : DigitSampleSpace → Δ} (hX : IsLocallyUniform X) (hi : Indep X Z) :
    ∃ E : DigitSampleSpace → ZMod m, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  obtain ⟨U, hU, h⟩ := exists_uniform_indep_of_local (ZMod m) (hX.1.commonRefinement hi.2.1)
  have h₁ := (h.box_assoc_on_compatible_points hi).2
  obtain ⟨-, h₂⟩ := h₁.shearTransform hX fun p ↦ Equiv.addRight (p.1.val : ZMod q)
  obtain ⟨hE, h₃⟩ := (h₂.box_assoc_on_compatible_points (indep_of_right_factor h (determined_by_pair_right X Z))).2.shearTransform hU
    fun p ↦ Equiv.subLeft (p.1.val : ZMod m)
  refine ⟨_, hE, indep_of_right_factor h₃ (determined_by_pair_right _ Z), (uniform_event_prob_mono fun ω hE e ↦ hE ?_).trans
    (eventProb_modular_wrap_le hX (indep_of_right_factor h₁ fun _ _ e ↦ by simp_all) (V := fun ω ↦ ((U ω).val : ℤ)) fun ω ↦ by exact_mod_cast (ZMod.val_lt _).le)⟩
  have := congrArg (Int.cast : ℤ → ZMod m) e
  simp at this ⊢
  simp_all

end Shukta.DigitFiltrations.DigitProbability
-- REGION_A_END
namespace Shukta.DigitFiltrations
def liftModularBasisVector {q : ℕ} (X : DigitSampleSpace → ZMod q) : DigitSampleSpace → ℤ := fun ω => ((X ω).val : ℤ)
/-- This reduces an integer-valued random variable pointwise into the specified residue ring. -/
def reduceIntVariable (m : ℕ) (V : DigitSampleSpace → ℤ) : DigitSampleSpace → ZMod m := fun ω => (V ω : ZMod m)
def shiftBy {q : ℕ} (X : DigitSampleSpace → ZMod q) (V : DigitSampleSpace → ℤ) : DigitSampleSpace → ZMod q := fun ω => X ω + (V ω : ZMod q)
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩

structure Box (q q' : ℕ) where
  targetDigitIndex : ℕ
  sourceDigitIndex : ℕ
  ne : digitCoordinate q targetDigitIndex ≠ digitCoordinate q' sourceDigitIndex
  g : ℕ → DigitRenamingGroup
  g_add : ∀ v v', g (v + v') = g v * g v'
  reindexSubspace : ∀ v, Renaming (g v).1 {digitCoordinate q targetDigitIndex, digitCoordinate q' sourceDigitIndex}
  shift_adds_source_multiple : ∀ v : ℕ, renameDigits (g v) (tensorFunctional q targetDigitIndex) = shiftBy (tensorFunctional q targetDigitIndex) fun ω => v * liftModularBasisVector (tensorFunctional q' sourceDigitIndex) ω
  shift_fixes_source_digit : ∀ v, renameDigits (g v) (tensorFunctional q' sourceDigitIndex) = tensorFunctional q' sourceDigitIndex
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : DigitSampleSpace → ZMod q := tensorFunctional q B.targetDigitIndex
abbrev Y : DigitSampleSpace → ZMod q' := tensorFunctional q' B.sourceDigitIndex
end Box
open Filter Topology MeasureTheory
open scoped ENNReal
open MetricCone

/-- The filtration is top at the negative radius and bottom at every slope greater than the radius. -/
def HasBoundedSlopeRange {L : Type*} [NormalizedCompleteValuedLattice L] (z : ValuedFiltration L) (R : ℝ) : Prop :=
  z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

/-- The filtration has bounded slopes and each step agrees with the step at the next grid point obtained by rounding up. -/
def HasSlopeGrid {L : Type*} [NormalizedCompleteValuedLattice L] (z : ValuedFiltration L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ HasBoundedSlopeRange z R

variable {K : Type} [Field K] [Infinite K]

/-- This packages a ranked evaluation lattice with a degree, rank-preserving evaluations, and the required loss and lifting properties. -/
structure DegreeEvaluationLattice (M : RankedSubspaceSystem.{0} K) (hM : M.totalValuation = 1) where
  S : Type
  [rk : NormalizedCompleteValuedLattice S]
  evaluation_lattice_mass_one : totalValuation S = 1
  ev : K → S →o M.Sub Unit
  val_eval_eq_family_val : ∀ s x, val (ev s x) = val x
  evaluation_top : ∀ s, ev s ⊤ = ⊤
  constantLift : BoundedLatticeHom (M.Sub Unit) S
  evaluation_constant_section : ∀ s U, ev s (constantLift U) = U
  dg : S → ℝ≥0∞
  completed_degree_const_eq_zero : ∀ U, dg (constantLift U) = 0
  degree_le_of_tendsto_dist_zero : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞),
    Tendsto (fun i => ContinuousValuedLattice.valuationDistance (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤
      dg x + dg y
  push : ∀ φ : M.toSubspaceSystem.Hom M.toSubspaceSystem,
    (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) (φ.app ι A) = RankedSubspaceSystem.subspaceRank A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧
      (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k), ∃ h : ValuedFiltration S,
    (∀ s a, ev s (h.step a) = ((D.h hM).evaluationFiber (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).degreeDefect ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = ValuedFiltration.unitStep (U v)) →
      (∀ v, D.g v = PolynomialFiltrations.projectiveChartMatrix (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ conePairing (ValuedFiltration.unitStep x) h
attribute [instance] DegreeEvaluationLattice.rk
end Shukta.DigitFiltrations
-- REGION C1 (editable):
namespace Shukta.DigitFiltrations.DigitReplication

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem embedded_dual_zero_outside_range (φ : DigitCovector p) {n : ℕ} (h : n ∉ Set.range ι) : embedDigitCovector ι φ (e p n) = 0 := by
  simp [embedDigitCovector, e, h]

theorem embedded_dual_apply_disjoint_block (h : Disjoint (Set.range ι) (Set.range ι')) (φ : DigitCovector p) (v : DigitVector p) :
    embedDigitCovector ι φ (embedDigitVector ι' v) = 0 := by
  rw [embedDigitCovector, LinearMap.comp_apply, ← map_zero φ]
  congr 1
  ext m
  exact Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem reindex_vector_ne_zero {v : DigitVector p} (h : v ≠ 0) : embedDigitVector ι v ≠ 0 := by
  simpa using (embed_digit_vector_injective ι).ne h

theorem action_fixes_embedded_of_basis_fixed {g : finitaryDigitAutomorphisms p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : DigitVector p) : g.1 (embedDigitVector ι v) = embedDigitVector ι v :=
  LinearMap.congr_fun (Finsupp.basisSingleOne.ext (f₁ := g.1.toLinearMap ∘ₗ embedDigitVector ι) (f₂ := embedDigitVector ι) fun n ↦ by
    simpa [embedDigitVector, e] using h n) v

/-- The homomorphism acts by the same automorphism inside every designated block and fixes every coordinate outside those blocks. -/
def IsBlockDiagonalAction (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (embedDigitVector (t l) v) = embedDigitVector (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev HasLeaveOneOutProjection (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem real_ultralimit_compatible_bound {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t) (s : Finset L) :
    ∃ δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p, IsBlockDiagonalAction t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g ↦ ⟨by simp, fun n _ ↦ rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := exists_finitary_reindex_hom (p := p) (t a)
    have hD := fun g ↦ action_fixes_embedded_of_basis_fixed fun k ↦ (hδ g).2 _ fun l hl ↦
      Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl ha)) ⟨k, rfl⟩
    have hR := fun g l (hl : l ∈ s) ↦ action_fixes_embedded_of_basis_fixed fun k ↦
      (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl ha)) ⟨k, rfl⟩)
    have hcomm : ∀ h g, Commute (ρ h) (δ g) := fun h g ↦
      Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.basisSingleOne.ext fun n ↦ by
        change (ρ h).1 ((δ g).1 (e p n)) = (δ g).1 ((ρ h).1 (e p n))
        obtain ⟨m, rfl⟩ | hna := em (n ∈ Set.range (t a))
        · rw [← embed_digit_vector_basis, hD, (hρ h).1, hD]
        obtain ⟨l, hl, m, rfl⟩ | hns := em (∃ l ∈ s, n ∈ Set.range (t l))
        · rw [(hρ h).2 _ hna, ← embed_digit_vector_basis, (hδ g).1 l hl, hR h l hl]
        push Not at hns
        rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]))
    refine ⟨(ρ.noncommCoprod δ hcomm).comp (.prod (.id _) (.id _)),
      fun g ↦ ⟨fun l hl v ↦ ?_, fun n hn ↦ ?_⟩⟩ <;> change (ρ g).1 ((δ g).1 _) = _
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · simp_all
      · rw [(hδ g).1 l hl, hR g l hl]
    · rw [(hδ g).2 n fun l hl ↦ hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (by simp))]

theorem IsBlockDiagonalAction.contragredientAction [Fintype L] {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t) {δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p}
    (h : IsBlockDiagonalAction t Finset.univ δ)
    (g : finitaryDigitAutomorphisms p) (l : L) (φ : DigitCovector p) : contragredientAction (δ g) (embedDigitCovector (t l) φ) = embedDigitCovector (t l) (contragredientAction g φ) := by
  refine Finsupp.basisSingleOne.ext fun n ↦ ?_
  show embedDigitCovector (t l) φ ((δ g)⁻¹.1 (e p n)) = embedDigitCovector (t l) _ (e p n)
  rw [← map_inv]
  obtain ⟨l', m, rfl⟩ | hb := em (∃ l', n ∈ Set.range (t l'))
  · rw [← embed_digit_vector_basis, (h g⁻¹).1 l' (by simp)]
    by_cases hl : l = l'
    · subst hl
      rw [embed_covector_apply_embed_vector, embed_covector_apply_embed_vector]
      rfl
    · simp only [embedded_dual_apply_disjoint_block (ht hl)]
  push Not at hb
  rw [(h g⁻¹).2 n fun l' _ ↦ hb l']
  simp [embedded_dual_zero_outside_range _ (hb l)]

end Shukta.DigitFiltrations.DigitReplication
namespace Shukta.DigitFiltrations
open scoped NNReal
open MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {Ξ x y z : M.F}

theorem IsReductionCompatible.reductionChain_refl (Ξ x : M.F) : IsReductionCompatible Ξ x x := by
  simp [IsReductionCompatible, commonRayDistance]
theorem IsReductionCompatible.trans (h : IsReductionCompatible Ξ x y) (h' : IsReductionCompatible Ξ y z) : IsReductionCompatible Ξ x z := by
  unfold IsReductionCompatible at *
  linarith [ray_dist_triangle Ξ x y z, ray_dist_nonneg Ξ x z]
theorem IsReductionCompatible.smul (h : IsReductionCompatible Ξ x y) (c : ℝ≥0) : IsReductionCompatible Ξ (c • x) (c • y) := by
  simp_all [IsReductionCompatible, ray_dist_smul]
theorem IsReductionCompatible.ray_dist_eq_transport_dist (h : IsReductionCompatible Ξ x y) (z : M.F) : commonRayDistance Ξ x z = commonRayDistance Ξ y z := by
  unfold IsReductionCompatible at h
  linarith [ray_dist_comm Ξ x y, ray_dist_triangle Ξ x y z, ray_dist_triangle Ξ y x z]

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.RelativeFiltrationLimits
open Filter Topology MeasureTheory MetricCone CompleteCAT0Space
open scoped NNReal

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

instance (x y : M.F) : IsFiniteMeasure (slopeGapLaw x y) := by unfold slopeGapLaw
                                                               infer_instance

theorem slope_difference_mem_lp_two (x y : M.F) : MemLp (fun t : ℝ => t) 2 (slopeGapLaw x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((x.memLp_fst_joint_slope_measure y).sub (x.memLp_snd_joint_slope_measure y))

theorem integrable_gaussian_tail_shifted {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h, Pi.add_apply] <;>
        nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)])

theorem tendsto_dist_truncate_ultralimit {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
    (· ^ 2)
    (.of_forall fun A ↦ by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA ↦ .of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs t]
      bound)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA ↦ by
      simp_all))

/-- The squared distance is bounded by twice the clipped second moment plus twice the squared clipping level times the mass. -/
theorem dist_sq_le_clipped_integral_add_mass (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂slopeGapLaw x y) + 2 * A ^ 2 * M.totalValuation := by
  have hint := integrable_gaussian_tail_shifted (slope_difference_mem_lp_two x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (slope_difference_mem_lp_two x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t ↦ by
      have h1 : |t| ≤ max (|t| - A) 0 + |A| := by grind
      simp only [Pi.add_apply]
      nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|), pow_le_pow_left₀ (abs_nonneg t) h1 2]
  simp at this
  rw [show ∫ t, t ^ 2 ∂slopeGapLaw x y = dist x y ^ 2 by
      rw [slopeGapLaw, integral_map (by fun_prop) (by fun_prop), ValuedFiltration.dist_sq_eq_slope_difference_moment],
    integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul,
    show (slopeGapLaw x y).real Set.univ = M.totalValuation by
      rw [slopeGapLaw, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, ValuedFiltration.joint_slope_measure_real_univ]
      rfl] at this
  linarith

theorem pairing_left_box {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (V x : X) :
    conePairing V (x ⊞₂ V) = conePairing V x + conePairing V V := by
  rw [cone_box_comm x V]
  unfold conePairing
  rw [dist_left_box_eq_radial_norm, radial_norm_sq_box, dist_self]
  unfold conePairing
  ring

theorem relative_dist_eq_of_pairing_add {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    commonRayDistance V u u' = dist u u' := by
  unfold commonRayDistance
  simp_rw [RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add h]
  simp

theorem relative_dist_shift_eq_of_pairing_add {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    commonRayDistance V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold commonRayDistance
  simp_rw [show ∀ (t : ℝ≥0) w, (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w ↦ by
    simpa using box_ray_shift_add w V 1 t, RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add h]
  simp

theorem slope_difference_box_right_eq_zero (V u : M.F) : slopeGapLaw (u ⊞₂ V) V = slopeGapLaw u 0 := by
  have h0 : ValuedFiltration.jointSlopeMeasure u (0 : M.F) = u.slopeMeasure.map (fun a ↦ (a, (0 : ℝ))) :=
    FiltrationMeasureTheory.joint_slope_eq_graph_map_of_steps measurable_const fun b ↦ by
      by_cases hb : b ≤ 0 <;> simp_all [ValuedFiltration.zero_filtration_step]
  unfold slopeGapLaw
  rw [cone_box_comm u V, V.joint_slope_measure_swap (V ⊞₂ u), ValuedFiltration.joint_measure_convolution_compat, h0, ← V.joint_slope_snd_map_eq_slope_measure u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  aesop

/-- The difference of pairings with a fixed filtration is bounded by the polarization expression using the relative distance. -/
theorem pairing_sub_le_relative_dist_bound (V x u : M.F) :
    conePairing x u - conePairing V u ≤ (dist x V ^ 2 + radialNorm u ^ 2 - commonRayDistance V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (ray_dist_nonneg V x (u ⊞₂ V)) (ray_dist_le_dist V x (u ⊞₂ V)) 2
  linarith [dist_sq_eq_norm_sq_sub_pairing x (u ⊞₂ V), dist_sq_eq_norm_sq_sub_pairing x V, radial_norm_sq_box u V, MetricCone.pairing_sum_le_pairing_box x u V, cone_pairing_comm V u]

/-- An additive pairing and a convolution identity express the squared distance to the reference filtration by a parallelogram formula. -/
theorem dist_sq_of_box_eq_relative_shift {V x y z : M.F} (h : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add (pairing_left_box V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using smul_box_smul_same (1 : ℝ≥0) 1 V] at h1
  rw [← h1]
  simp only [dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_box]
  rw [← cone_pairing_self ((2 : ℝ≥0) • V), cone_pairing_smul_smul,
    cone_pairing_smul_right, cone_pairing_self, cone_pairing_comm (x ⊞₂ y) V, h, cone_pairing_comm x V, cone_pairing_comm y V]
  push_cast
  ring

theorem relative_dist_le_of_box_eq {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : commonRayDistance V z x ≤ dist y V :=
  le_trans (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩
                            simp⟩ 1) (by rw [one_smul, ← e]
                                         simpa using dist_box_le_sum_dist x y x V)

theorem exists_action_of_eventual_subgroups {I : Type} {𝒰 : Ultrafilter I} {P : I → RankedSubspaceSystem.{0} K}
    (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, RankedSubspaceSystem.SubspaceSystemAction (H i) (P i)) :
    ∃ (B : RankedSubspaceSystem.SubspaceSystemAction Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.inducedValuation S) =
        U.inducedValuation fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.exists_equivariant_group_action b
  let π : Γ → ∀ i, H i := fun g i ↦ if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in 𝒰, π g i = g := fun g ↦
    (hH g).mono fun i h ↦ by aesop
  refine ⟨⟨⟨fun g ↦ c.hom (π g), fun ι _ A ↦ ?_, fun g h ι _ A ↦ ?_⟩, fun g ↦ c.subspaceRank (π g)⟩, π, hπ,
    fun g ↦ hc (π g)⟩
  · rw [show π 1 = 1 from funext fun i ↦ Subtype.ext (by aesop)]
    exact c.one ι A
  obtain ⟨S, rfl⟩ := U.surjective_quotient_projection A
  rw [← c.mul, hc, hc]
  refine U.cls_eq_of_eventually_eq ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e ↦ ?_)
  rw [(Subtype.ext (by simp_all) : π (g * h) i = (π g * π h) i)]

variable {d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V : M.F} {V' : N.F} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel d V V')
include h

theorem embedded_shift_slope_measure (x : M.F) : (d.actOnFiltration2 x ⊞₂ V').slopeMeasure = slopeGapLaw x V := by
  have hz : ∀ z : N.F, z.slopeMeasure = slopeGapLaw z 0 := fun z ↦ by
    have e := congrArg (Measure.map fun q ↦ 2 * q.1 - q.2) (z.joint_measure_convolution_compat 0)
    rw [box_zero_right, ValuedFiltration.joint_slope_measure_self_eq_diagonal, Measure.map_map, Measure.map_map] at e
    · simpa only [slopeGapLaw, Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
        Measure.map_id'] using e
    all_goals fun_prop
  have e := slope_gap_law_box_of_pairing_additive V' (d.actOnFiltration2 x) (d.actOnFiltration2 V)
    (h.opposite_pairs.symm.pairing_box_eq_add_of_flat_locus (h.pairwise_split x).symm (h.pairwise_split V).symm)
  rw [h.opposite_pairs] at e
  rw [hz, e, slopeGapLaw, slopeGapLaw]
  exact congrArg _ (ValuedFiltration.joint_slope_measure_map_of_pairing_le _ _ _ (h.cone_pairing_eq_joint_moment x).le)

theorem relative_shift_dist_eq (x y : M.F) : dist (d.actOnFiltration2 x ⊞₂ V') (d.actOnFiltration2 y ⊞₂ V') = commonRayDistance V x y := by
  rw [h.opposite_pairs.symm.dist_box_le_sum_dist (h.pairwise_split x).symm (h.pairwise_split y).symm, h.model_dist_eq_iInf_convolution_dist]
  rfl

theorem normalized_embedding_box_shift (u : M.F) : d.actOnFiltration2 (u ⊞₂ V) ⊞₂ V' = d.actOnFiltration2 u := by
  rw [d.filtration_action_convolution (h.cone_pairing_eq_joint_moment u), h.opposite_pairs.box_box_opposite_cancel (h.pairwise_split u)]

end Shukta.DigitFiltrations.RelativeFiltrationLimits
namespace Shukta.DigitFiltrations
namespace DigitFrameOperations
open Filter
open scoped BigOperators
open Finsupp Submodule
section
variable {R : Type} [CommRing R] {g g' : finitaryLinearAutomorphismGroup R} {d : ℕ}
/-- The submodule of finitely supported vectors whose support lies in the specified finite set. -/
abbrev finiteCoordinateSubmodule (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) :=
  supported R R (s : Set ℕ)
theorem mem_coordinate_submodule_iff_support {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ finiteCoordinateSubmodule R s ↔ a.support ⊆ s :=
  mem_supported R a
theorem single_mem_coordinate_submodule {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ finiteCoordinateSubmodule R s :=
  single_mem_supported R 1 h
theorem coordinate_submodule_eq_span_single (s : Finset ℕ) : finiteCoordinateSubmodule R s = span R ((fun l => single l (1 : R)) '' s) :=
  supported_eq_span_single R (s : Set ℕ)
theorem supported_aut_maps_range_into_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {a : ℕ →₀ R} (ha : a ∈ finiteCoordinateSubmodule R (Finset.range d)) :
    g.1 a ∈ finiteCoordinateSubmodule R (Finset.range d) := by
  rw [coordinate_submodule_eq_span_single] at ha ⊢
  refine span_le.2 ?_ ((map_span g.val.toLinearMap _).le ⟨a, ha, rfl⟩)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact (coordinate_submodule_eq_span_single _).le (mem_coordinate_submodule_iff_support.2 (hg.2 l (by simp_all)))
theorem identity_aut_supported_in_range (d : ℕ) : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (1 : finitaryLinearAutomorphismGroup R) d :=
  ⟨fun _ _ ↦ rfl, fun _ hl ↦ support_single_subset.trans (by simp_all)⟩
theorem aut_supported_in_larger_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {d' : ℕ} (h : d ≤ d') : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d' := by
  grind [finitaryLinearAutomorphismGroup.HasFiniteSupportBound]
theorem mul_aut_supported_in_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hg' : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g' d) : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (g * g') d :=
  ⟨fun l hl ↦ by simp [hg.1 l hl, hg'.1 l hl], fun l hl ↦ mem_coordinate_submodule_iff_support.1 (supported_aut_maps_range_into_range hg (supported_aut_maps_range_into_range hg' (single_mem_coordinate_submodule (Finset.mem_range.2 hl))))⟩
theorem inv_aut_supported_in_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g⁻¹ d := by
  refine ⟨fun l hl ↦ g.val.injective ((g.val.apply_symm_apply _).trans (hg.1 l hl).symm), fun k hk l hl ↦ Finset.mem_range.2 (by_contra fun h ↦ ?_)⟩
  have : ∀ m, g.1 (single m 1) l = single m 1 l := fun m ↦ by
    by_cases hm : m < d
    · simp [show m ≠ l by omega, notMem_support_iff.1 fun h' ↦ h (by simpa using hg.2 m hm h')]
    · rw [hg.1 m (not_lt.1 hm)]
  exact mem_support_iff.1 hl ((LinearMap.congr_fun (Finsupp.basisSingleOne.ext (f₁ := (lapply l).comp g.1.toLinearMap) (f₂ := lapply l) this) (g.val.symm (single k 1))).symm.trans (by simp [single_apply]; omega))
theorem supported_aut_maps_range_onto_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    (finiteCoordinateSubmodule R (Finset.range d)).map g.1.toLinearMap = finiteCoordinateSubmodule R (Finset.range d) :=
  le_antisymm (fun _ ⟨_, ha, h⟩ ↦ h ▸ supported_aut_maps_range_into_range hg ha) fun a ha ↦ ⟨g.val.symm a,
    supported_aut_maps_range_into_range (inv_aut_supported_in_range hg) ha, g.val.apply_symm_apply a⟩
/-- The dilatransvection with invertible multiplier and a functional vanishing on all sufficiently late basis vectors. -/
def finitaryDilatransvection (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : finitaryLinearAutomorphismGroup R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem finitary_dilatransvection_apply {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (x : ℕ →₀ R) :
    (finitaryDilatransvection ψ w h hψ).1 x = x + ψ x • w := rfl
theorem dilatransvection_supported_in_range {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0) (h₂ : w ∈ finiteCoordinateSubmodule R (Finset.range d)) :
    finitaryLinearAutomorphismGroup.HasFiniteSupportBound (finitaryDilatransvection ψ w h hψ) d :=
  ⟨fun l hl ↦ by simp_all [finitary_dilatransvection_apply], fun l hl ↦ mem_coordinate_submodule_iff_support.1 (add_mem (single_mem_coordinate_submodule (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))⟩
theorem eq_sum_single_of_supported_in_range {a : ℕ →₀ R} (ha : a ∈ finiteCoordinateSubmodule R (Finset.range d)) :
    a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ a l • single l (1 : R)) d]
  nth_rw 1 [← sum_single a]
  rw [sum_of_support_subset a (mem_coordinate_submodule_iff_support.1 ha) single (by simp)]
  simp
theorem is_unit_supported_aut_matrix (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  refine .of_mul_eq_one (.of fun β γ ↦ g.1.symm (single β 1) (π γ)) ?_
  ext α γ
  have key := DFunLike.congr_fun (g.1.symm_apply_apply (single (π α) 1)) (π γ : ℕ)
  rw [eq_sum_single_of_supported_in_range (mem_coordinate_submodule_iff_support.2 (hg.2 _ (π α).2)), map_sum] at key
  simp only [map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at key
  simp [Matrix.mul_apply, key, Matrix.one_apply, single_apply, Fin.val_inj]
end
variable {F : Type} [Field F] {d : ℕ}
theorem finrank_finite_coordinate_submodule (s : Finset ℕ) : Module.finrank F (finiteCoordinateSubmodule F s) = s.card := by
  simp [(supportedEquivFinsupp (M := F) (R := F) (s : Set ℕ)).finrank_eq]
/-- Two submodules of a finite coordinate range admit a common adapted basis obtained by a supported automorphism. -/
theorem exists_common_coordinate_basis {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ finiteCoordinateSubmodule F (Finset.range d))
    (h' : S' ≤ finiteCoordinateSubmodule F (Finset.range d)) : ∃ (g : finitaryLinearAutomorphismGroup F) (s s' : Finset ℕ), finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d ∧
      s ⊆ Finset.range d ∧ s' ⊆ Finset.range d ∧ S = (finiteCoordinateSubmodule F s).map g.1.toLinearMap ∧
      S' = (finiteCoordinateSubmodule F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t0, hPositiveOrNonneg, hIntersectionSpanWitness, hIntersectionBasisIndependent⟩ :=
    exists_linearIndependent F ((S ⊓ S' : Submodule F _) : Set (ℕ →₀ F))
  rw [span_eq] at hIntersectionSpanWitness
  have hIntersectionBasisIndependent : LinearIndepOn F id t0 := hIntersectionBasisIndependent
  have hLinearExtensionality : ∀ U, S ⊓ S' ≤ U →
      ∃ t, t0 ⊆ t ∧ LinearIndepOn F id t ∧ span F t = U := fun U hU ↦ by
    obtain ⟨t, htU, h0t, hUt, hli⟩ := exists_linearIndepOn_extension hIntersectionBasisIndependent
      fun x hx ↦ hU (hPositiveOrNonneg hx)
    exact ⟨t, h0t, hli, le_antisymm (span_le.2 htU) (by simp_all)⟩
  obtain ⟨t1, hWitnessSideConditions, hFirstExtensionIndependent, rfl⟩ := hLinearExtensionality S inf_le_left
  obtain ⟨t2, hSecondBasisContainsIntersection, hSecondExtensionIndependent, rfl⟩ := hLinearExtensionality S' inf_le_right
  obtain ⟨w, hwV, huw, hTruncationCorrespondence, hExtendedBasisIndependent⟩ := exists_linearIndepOn_extension (hFirstExtensionIndependent.union (hSecondExtensionIndependent.mono Set.sdiff_subset) $
    disjoint_def.2 fun x hx1 hx2 ↦ by
      have := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1
        (Set.union_sdiff_cancel hSecondBasisContainsIntersection ▸ hSecondExtensionIndependent)).2.2
      simp at *
      exact disjoint_def.1 this x (hIntersectionSpanWitness ▸ ⟨hx1, span_mono Set.sdiff_subset hx2⟩) hx2) (Set.union_subset
    (fun x hx ↦ h (subset_span hx)) fun x hx ↦ h' (subset_span hx.1))
  have hExtendedBasisSpansRange :=
    le_antisymm (span_le.2 hwV) (by simp_all)
  obtain ⟨b, hb⟩ := (Finset.range d).finite_toSet.exists_bijOn_of_encard_eq (t := w) (by
    rw [← toENat_rank_span_set ((linearIndependent_single_one F ℕ).linearIndepOn _), ← toENat_rank_span_set hExtendedBasisIndependent, Set.image_id, hExtendedBasisSpansRange, ← supported_eq_span_single])
  let v : ℕ → ℕ →₀ F := fun l ↦ if l < d then b l else single l 1
  have hlo : ∀ l ∈ (Finset.range d : Set ℕ), v l = b l := by aesop
  have hhi : ∀ l ∈ (Finset.range d : Set ℕ)ᶜ, v l = single l 1 := by aesop
  have hUniformPointwiseBound : span F (v '' (Finset.range d)) = finiteCoordinateSubmodule F (Finset.range d) := by
    rw [Set.image_congr hlo, hb.image_eq, hExtendedBasisSpansRange]
  have hUpperTailCondition : span F (v '' (Finset.range d : Set ℕ)ᶜ) = supported F F (Finset.range d : Set ℕ)ᶜ := by
    rw [supported_eq_span_single, Set.image_congr hhi]
  have hli : LinearIndependent F v := by
    rw [← linearIndepOn_univ_iff, ← Set.union_compl_self (Finset.range d : Set ℕ)]
    refine (((linearIndepOn_iff_image hb.injOn).2 (hb.image_eq ▸ hExtendedBasisIndependent)).congr fun l hl ↦ (hlo l hl).symm).union (((linearIndependent_single_one
      F ℕ).linearIndepOn _).congr fun l hl ↦ (hhi l hl).symm) ?_
    rw [hUniformPointwiseBound, hUpperTailCondition]
    exact disjoint_supported_supported disjoint_compl_right
  let E := (Module.Basis.mk hli (by
    rw [top_le_iff, ← Set.image_univ, ← Set.union_compl_self (Finset.range d : Set ℕ), Set.image_union, span_union, hUniformPointwiseBound, hUpperTailCondition, ← supported_union, Set.union_compl_self, supported_univ])).repr.symm
  have hE : ∀ l, E (single l 1) = v l := by aesop
  have h1 : ∀ l, d ≤ l → E (single l 1) = single l 1 := by simp_all
  have hgb : ∀ l < d, E (single l 1) = b l := fun l hl ↦ (hE l).trans (hlo l (by simp_all))
  have key : ∀ t ⊆ b '' Finset.range d, span F t = (finiteCoordinateSubmodule F ((Finset.range d).filter (b · ∈ t))).map E.toLinearMap := fun t ht ↦ by
    rw [coordinate_submodule_eq_span_single, map_span, ← Set.image_comp]
    congr 1
    ext x
    exact ⟨fun hx ↦ by obtain ⟨l, hl, rfl⟩ := ht hx; aesop, by aesop⟩
  refine ⟨⟨E, eventually_atTop.2 ⟨d, h1⟩⟩, _, _, ⟨h1, fun l hl ↦ ?_⟩, Finset.filter_subset _ _, Finset.filter_subset _ _,
    key _ (hb.image_eq ▸ Set.subset_union_left.trans huw),
    key _ (hb.image_eq ▸ (by grind : t2 ⊆ t1 ∪ t2 \ t0).trans huw)⟩
  rw [hE]
  exact mem_coordinate_submodule_iff_support.1 (hUniformPointwiseBound ▸ subset_span (Set.mem_image_of_mem v (Finset.mem_range.2 hl)))
end DigitFrameOperations
open scoped NNReal
open MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

/-- Records an opposite frame, a flat target cone, and ray and pairing comparisons for the generators of a filtration relation. -/
structure HasCompatibleSpanGenerators (Ξ oppositeFiltration : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  opposite_pairs : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration
  flat : IsFlatSubcone ℬ
  pairwise_split : ∀ y ∈ ℬ, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y
  mem : ∀ x y, S x y → y ∈ ℬ
  tendsto_of_approximation : ∀ x y, S x y → IsReductionCompatible Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → conePairing y y' ≤ conePairing x x'

variable {Ξ oppositeFiltration : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.mem_left_box_cone_of_span {𝒦 : Set M.F} (hCone : IsBoxCone 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) :
    x ∈ 𝒦 :=
  h.rec (hS _ _ ·) hCone.zero (fun c _ _ _ ↦ hCone.smul c _) fun _ _ ih ih' ↦ hCone.box _ ih _ ih'
namespace HasCompatibleSpanGenerators
variable (G : HasCompatibleSpanGenerators Ξ oppositeFiltration ℬ S)
include G

theorem matrixSupSubspace_mem_lattice (h : Span S x y) : y ∈ ℬ :=
  h.rec (G.mem _ _ ·) G.flat.zero (fun c _ _ _ ↦ G.flat.smul c _) fun _ _ ih ih' ↦ G.flat.box _ ih _ ih'
private theorem span_pairing_le_of_generator_bound {u v} (statusFlagWeight : v ∈ ℬ) (huv : ∀ x y, S x y → conePairing v y ≤ conePairing u x)
    (h : Span S x y) : conePairing v y ≤ conePairing u x := by
  induction h with
  | gen hs => simp_all
  | zero => simp
  | smul c _ ih =>
    simp only [cone_pairing_smul_right]
    gcongr
  | box ha hb ih ih' =>
    rw [G.flat.add _ (G.matrixSupSubspace_mem_lattice ha) _ (G.matrixSupSubspace_mem_lattice hb) _ statusFlagWeight]
    exact (add_le_add ih ih').trans (pairing_sum_le_pairing_box _ _ _)
theorem span_pairing_right_le_left (h : Span S x y) (h' : Span S x' y') : conePairing y y' ≤ conePairing x x' := by
  refine G.span_pairing_le_of_generator_bound (G.matrixSupSubspace_mem_lattice h) (fun a b hab ↦ ?_) h'
  rw [cone_pairing_comm y, cone_pairing_comm x]
  exact G.span_pairing_le_of_generator_bound (G.mem _ _ hab) (G.ge a b · · hab) h
theorem ray_equiv_of_span (h : Span S x y) : IsReductionCompatible Ξ x y :=
  h.rec (G.tendsto_of_approximation _ _ ·) (.reductionChain_refl _ _) (fun c _ _ _ ih ↦ ih.smul c) fun ha hb ih ih' ↦
    (pairing_le_of_ray_equiv G.opposite_pairs (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice ha)) (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice hb)) ih ih').2
      (G.span_pairing_right_le_left ha hb)
/-- The generated relation preserves cone pairing between any two related pairs. -/
theorem span_preserves_cone_pairing (h : Span S x y) (h' : Span S x' y') : conePairing x x' = conePairing y y' :=
  le_antisymm (pairing_le_of_ray_equiv G.opposite_pairs (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice h)) (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice h'))
    (G.ray_equiv_of_span h) (G.ray_equiv_of_span h')).1 (G.span_pairing_right_le_left h h')
theorem span_left_eq_of_common_right (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (sq_eq_zero_iff.1 ?_)
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, G.span_preserves_cone_pairing h h, G.span_preserves_cone_pairing h' h', G.span_preserves_cone_pairing h h']
  ring
/-- The set of first components in the generated relation is a flat subcone. -/
theorem span_left_projection_flat : IsFlatSubcone {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul c _ := fun ⟨_, h⟩ ↦ ⟨_, h.smul c⟩
  box _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ ↦ ⟨_, h.box h'⟩
  add _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ ↦ by
    rw [G.span_preserves_cone_pairing hz (h.box h'), G.span_preserves_cone_pairing hz h, G.span_preserves_cone_pairing hz h',
      G.flat.add _ (G.matrixSupSubspace_mem_lattice h) _ (G.matrixSupSubspace_mem_lattice h') _ (G.matrixSupSubspace_mem_lattice hz)]
end HasCompatibleSpanGenerators
namespace HasBoundedSlopeRange
open Filter Topology MeasureTheory Set
open scoped ENNReal
open ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L} {R R' : ℝ}

theorem step_eq_top_of_le_neg_radius (h : HasBoundedSlopeRange x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem entropyProfile_nonneg (h : HasBoundedSlopeRange x R) (hm : totalValuation L = 1) : 0 ≤ R := by
  by_contra! hR
  rw [totalValuation, ← h.1, h.2 (-R) (by linarith), NormalizedCompleteValuedLattice.val_bot] at hm
  simp at hm

theorem bounded_slope_range_box_same_radius (hx : HasBoundedSlopeRange x R) (hy : HasBoundedSlopeRange y R) : HasBoundedSlopeRange (x ⊞₂ y) (2 * R) := by
  simp only [filtration_box_eq_join_val]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc ↦ ?_), fun c hc ↦ eq_bot_iff.2 ?_⟩
  · exact le_iSup_of_le (-R) (by simp [hx.1, hy.step_eq_top_of_le_neg_radius (a := c + R) (by grind)])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a ↦ ?_)
    rcases le_or_gt a R with ha | ha
    · simp [hy.2 (c' - a) (by linarith)]
    · simp [hx.2 a ha]



theorem discretizeLevels (h : HasBoundedSlopeRange x R) {δ : ℝ} (hδ : 0 < δ) : HasBoundedSlopeRange (x.discretizeLevels δ 0 hδ) (R + δ) := by
  simp only [HasBoundedSlopeRange, step_discretize_levels, sub_zero]
  refine ⟨h.step_eq_top_of_le_neg_radius ?_, fun a ha ↦ h.2 _ ?_⟩
  · nlinarith [Int.ceil_lt_add_one (-(R + δ) / δ), mul_div_cancel₀ (-(R + δ)) hδ.ne']
  · linarith [(div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))]

theorem finite_range_discretize_of_bounded (h : HasBoundedSlopeRange x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.discretizeLevels δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ ↦ x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.step_eq_top_of_le_neg_radius h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · rw [div_lt_iff₀ hδ]
    linarith
  · rw [lt_div_iff₀ hδ]
    linarith

end HasBoundedSlopeRange
namespace SlopeRangeEstimates

variable {L : Type*} [NormalizedCompleteValuedLattice L] {x z : ValuedFiltration L} {R ϑ : ℝ} {r : ℕ}

theorem radial_norm_le_of_bounded_slopes (hL : totalValuation L = 1) (hR : 0 ≤ R) (hx : HasBoundedSlopeRange x R) : radialNorm x ≤ R := by
  nlinarith [ValuedFiltration.radial_norm_sq_le_of_bounded_steps hx.1 hx.2]

end SlopeRangeEstimates
end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
open MeasureTheory DigitProbability DigitProbabilityLemmas

variable {Γ Δ Θ : Type}

theorem uniform_event_prob_mono {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B := measureReal_mono h
theorem eventProb_le_add_of_covered {A B C : DigitSampleSpace → Prop} {b c : ℝ} (hb : uniformEventProb B ≤ b) (hc : uniformEventProb C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : uniformEventProb A ≤ b + c :=
  (DigitProbability.eventProb_le_add_of_covered h).trans (add_le_add hb hc)
theorem event_prob_or_le_add {B C : DigitSampleSpace → Prop} {b c : ℝ} (hb : uniformEventProb B ≤ b) (hc : uniformEventProb C ≤ c) :
    uniformEventProb (fun ω => B ω ∨ C ω) ≤ b + c :=
  eventProb_le_add_of_covered hb hc fun _ hB hC h ↦ h.elim hB hC

theorem determined_by_refl (Z : DigitSampleSpace → Γ) : IsDeterminedBy Z Z := by simp [IsDeterminedBy]

theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E)
    (h : Indep E Z) (hf : IsDeterminedBy f Z) :
    IsLocallyUniform (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  simpa only [Equiv.coe_addRight, Function.FactorsThrough.extend_apply hf] using h.shearTransform hE fun z ↦ Equiv.addRight (Function.extend Z f 0 z)
/-- A uniform replacement jointly independent of the second input with the first input can attain the given mismatch bound. -/
theorem exists_uniform_coupling_indep_of_pair [Fintype Γ] {A : DigitSampleSpace → Δ} {B : DigitSampleSpace → Θ} {V E₀ : DigitSampleSpace → Γ} (h : Indep A B)
    (hV : IsDeterminedBy V A) (h₀ : IsLocallyUniform E₀) : ∃ E : DigitSampleSpace → Γ, IsLocallyUniform E ∧ Indep (commonRefinement E A) B ∧
      uniformEventProb (fun ω => E ω ≠ V ω) ≤ uniformEventProb fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.commonRefinement h.2.1
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := exists_indep_approx_with_fresh_support (h.1.local_of_determined_by hV) h₀ (indep_const_of_local h₀.1) I
  refine ⟨E, hE, ((indep_of_disjoint_coordinate_support (depends_on_restrict_digit_coordinates U) hI hU.symm).box_assoc_on_compatible_points h).1.mono (fun ω ω' e ↦ by aesop) (determined_by_refl B), hle⟩

end Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
namespace Shukta.DigitFiltrations.ShiftedLatticeFiltration

/-- States that a scale tuple satisfies the lower bounds 100 <= t, 100 * t^2 <= lam, and lam <= J. -/
structure IsValidScaleTuple (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J

end Shukta.DigitFiltrations.ShiftedLatticeFiltration

end
end
