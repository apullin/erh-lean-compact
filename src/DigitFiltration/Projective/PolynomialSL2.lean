module

public import DigitFiltration.Projective.RealizationOperations

/-! Constructs scalar extensions of polynomial special linear representations and proves that regular specialization preserves invariant subspaces. -/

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
private theorem is_regular_at_iff_mem_valuation_ring {s : OnePoint K} {r : RatFunc K} :
    IsRegularAtProjectivePoint s r ↔ r ∈ LocalBaseChange.restrictScalarsMatrix s :=
  LocalBaseChange.mem_projective_valuation_ring_iff.symm
private theorem tmul_mem_regular_tensor_subspace {s : OnePoint K} {S : Submodule K W} {r} {x}
    (hr : r ∈ LocalBaseChange.restrictScalarsMatrix s) (hx : x ∈ S) : r ⊗ₜ x ∈ regularTensorSubspace s S :=
  Submodule.subset_span ⟨r, x, is_regular_at_iff_mem_valuation_ring.2 hr, hx, rfl⟩
open LocalBaseChange in
private theorem contract_regular_tensor_mem_valuation {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W)
    {w} (hw : w ∈ regularTensorSubspace s S) :
    contractTensorWithCovector (RatFunc K) f w ∈ restrictScalarsMatrix s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    rw [contract_tensor_with_covector_tmul]
    exact smul_mem_projective_valuation_ring _ (is_regular_at_iff_mem_valuation_ring.1 hr)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower]; exact smul_mem_projective_valuation_ring a h
open LocalBaseChange in
theorem HasRegularSpecialization.eq_of_same_limit_data {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : HasRegularSpecialization c w x)
    (h' : HasRegularSpecialization c w x') : x = x' := by
  obtain ⟨v, statusFlagWeight, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e := congrArg (contractTensorWithCovector (RatFunc K) f) e
  simp only [map_add, map_smul, contract_tensor_with_covector_tmul, smul_eq_mul,
    RatFunc.smul_eq_C_mul, mul_one] at e
  refine const_eq_uniformizer_mul_imp_zero (sub_mem (contract_regular_tensor_mem_valuation f hv') (contract_regular_tensor_mem_valuation f statusFlagWeight)) ?_
  rw [map_sub, map_sub]; linear_combination e
def PolynomialSL2Representation.IsEndomorphismStable {n : ℕ} (R : PolynomialSL2Representation K W n) (S : Submodule K W) :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
/-- A base-changed endomorphism preserving the original subspace preserves its regular extension after multiplication by a regular scalar. -/
private theorem base_change_smul_mem_regular_subspace {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ LocalBaseChange.restrictScalarsMatrix s) {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w} (hw : w ∈ regularTensorSubspace s S) : r • T.baseChange (RatFunc K) w ∈ regularTensorSubspace s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact tmul_mem_regular_tensor_subspace (mul_mem hr (is_regular_at_iff_mem_valuation_ring.1 hr')) (hT x hx)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
/-- A polynomial in a regular parameter with subspace-preserving endomorphism coefficients preserves the regular tensor subspace. -/
private theorem polynomial_end_sum_mem_regular_subspace {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ LocalBaseChange.restrictScalarsMatrix s) N {T : ℕ → Module.End K W}
    (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w} (hw : w ∈ regularTensorSubspace s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ regularTensorSubspace s S := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun l _ ↦ base_change_smul_mem_regular_subspace (pow_mem hr l) (hT l) hw
private theorem HasRegularSpecialization.inducedConstruction (c : K) : HasRegularSpecialization c (0 : RatFunc K ⊗[K] W) 0 :=
  ⟨0, zero_mem _, by simp⟩
private theorem HasRegularSpecialization.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x'} (h : HasRegularSpecialization c w x)
    (h' : HasRegularSpecialization c w' x') : HasRegularSpecialization c (w + w') (x + x') := by
  obtain ⟨v, statusFlagWeight, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  exact ⟨v + v', add_mem statusFlagWeight hv', by rw [tmul_add, smul_add]; abel⟩
/-- Regular specialization commutes with a base-changed endomorphism and evaluates the accompanying regular scalar. -/
private theorem HasRegularSpecialization.specialize_regular_smul_end {c : K} r
    (T : Module.End K W) {w : RatFunc K ⊗[K] W} {x} (h : HasRegularSpecialization c w x) :
    HasRegularSpecialization c (r.1 • T.baseChange (RatFunc K) w) (LocalBaseChange.ev c r • T x) := by
  obtain ⟨v, statusFlagWeight, rfl⟩ := h
  obtain ⟨r', hr', hr⟩ := LocalBaseChange.exists_eval_add_uniformizer_mul r
  have key : r.1 ⊗ₜ[K] T x =
      1 ⊗ₜ (LocalBaseChange.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [tmul_smul, smul_tmul', RatFunc.smul_eq_C_mul, mul_one,
      smul_tmul', smul_eq_mul, ← add_tmul, ← hr]
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) v, add_mem
    (tmul_mem_regular_tensor_subspace hr' Submodule.mem_top)
    (base_change_smul_mem_regular_subspace r.2 (fun _ _ ↦ Submodule.mem_top) statusFlagWeight), ?_⟩
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm r.1, smul_add, add_assoc]
open Finset in
private theorem HasRegularSpecialization.hasSum_dirichlet_expansion {c : K} r N
    (T : ℕ → Module.End K W) {w : RatFunc K ⊗[K] W} {x} (h : HasRegularSpecialization c w x) :
    HasRegularSpecialization c ((∑ l ∈ range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ range N, LocalBaseChange.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using HasRegularSpecialization.inducedConstruction (W := W) c
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    simpa [map_pow] using ih.add (h.specialize_regular_smul_end (r ^ N) (T N))
open LocalBaseChange Subgroup in
/-- A multiplicatively closed property holding for both root groups holds for every special linear matrix over a local ring. -/
private theorem sl2_induction_on_root_groups {A} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (sl2LowerUnipotent a)) (hu : ∀ a, p (sl2UpperUnipotent a))
    (hm : ∀ g h, p g → p h → p (g * h)) g : p g := by
  have h0 : sl2LowerUnipotent (0 : A) = 1 :=
    sl2_ext_of_matrix_eq (by simp [sl2_lower_unipotent_coe, one_fin_two])
  have hu0 : sl2UpperUnipotent (0 : A) = 1 :=
    sl2_ext_of_matrix_eq (by simp [sl2_upper_unipotent_coe, one_fin_two])
  have hg : g ∈ closure (Set.range (sl2LowerUnipotent (A := A)) ∪ Set.range sl2UpperUnipotent) := by
    rw [sl2_root_groups_generate_of_local_ring]; exact mem_top g
  induction hg using closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← sl2_lower_unipotent_add, add_neg_cancel, h0])]
      exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← sl2_upper_unipotent_add, add_neg_cancel, hu0])]
      exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
open LocalBaseChange in
private theorem nonempty_integral_realization {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, IsRegularAtProjectivePoint s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (restrictScalarsMatrix s),
      SpecialLinearGroup.map (restrictScalarsMatrix s).subtype g' = g := by
  let M : Matrix (Fin 2) (Fin 2) (restrictScalarsMatrix s) :=
    fun i j ↦ ⟨g i j, is_regular_at_iff_mem_valuation_ring.1 (hg i j)⟩
  have hM : (restrictScalarsMatrix s).subtype.mapMatrix M = g := ext fun _ _ ↦ rfl
  refine ⟨⟨M, Subtype.ext ?_⟩, sl2_ext_of_matrix_eq hM⟩
  show (restrictScalarsMatrix s).subtype M.det = 1
  rw [RingHom.map_det, hM, g.2]
open LocalBaseChange in
private def PolynomialSL2Representation.rep {n : ℕ} (R : PolynomialSL2Representation K W n) :
    IsDegreeRealization K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a ↦ R.ρ (sl2LowerUnipotent a),
    fun a b ↦ by rw [sl2_lower_unipotent_add, map_mul], R.rep_lower_unipotent_eq⟩
  v := ⟨2 * n + 1, R.V, fun a ↦ R.ρ (sl2UpperUnipotent a),
    fun a b ↦ by rw [sl2_upper_unipotent_add, map_mul], R.rep_upper_unipotent_eq⟩
  lower_family_eq_rep _ := rfl
  upper_family_eq_rep _ := rfl
open Module in
/-- Acts on the scalar-extended module by extending each endomorphism and scaling by its tensor coefficient. -/
private def tensorEndBaseChange (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] End K W →ₐ[F] End F (F ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (End.baseChangeHom K F W)
    fun _ _ ↦ Algebra.commute_algebraMap_left _ _
private theorem tensor_end_base_change_tmul (F : Type) [Field F] [Algebra K F] a (T : Module.End K W) :
    tensorEndBaseChange F (a ⊗ₜ T) = a • T.baseChange F := by simp only [tensorEndBaseChange, Algebra.smul_def]; rfl
open LocalBaseChange Finset in
/-- The representation on the scalar-extended module agrees on original matrices and has the prescribed polynomial root and torus actions. -/
private theorem PolynomialSL2Representation.exists_sl2_end_rep_base_change [Infinite K] {n : ℕ} (R : PolynomialSL2Representation K W n) (F : Type)
    [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (sl2LowerUnipotent α)).1 = ∑ l ∈ range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (sl2UpperUnipotent β)).1 = ∑ l ∈ range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (sl2DiagonalTorus t)).1 =
        ∑ i ∈ Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := (PolynomialSL2Representation.rep R).exists_sl2_rep_base_change F
  refine ⟨(Units.map (tensorEndBaseChange (K := K) (W := W) F : F ⊗[K] Module.End K W →* _)).comp ϱ,
    fun g ↦ ?_, fun α ↦ ?_, fun β ↦ ?_, fun t ↦ ?_⟩
  · simp [hc, tensor_end_base_change_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hl, PolynomialUnitFamily.action_unit_val_eq_polynomial,
      PolynomialUnitFamily.evalUnitFamilyPolynomial, MonoidHom.coe_coe, map_sum, tensor_end_base_change_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hu, PolynomialUnitFamily.action_unit_val_eq_polynomial,
      PolynomialUnitFamily.evalUnitFamilyPolynomial, MonoidHom.coe_coe, map_sum, tensor_end_base_change_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hd, MonoidHom.coe_coe,
      (PolynomialSL2Representation.rep R).torus_family_eq_weight_sum _ (fun i ↦ -2 * i - 1) R.π R.rep_diagonal_torus_eq t, map_sum, tensor_end_base_change_tmul,
      Units.val_zpow_eq_zpow_val]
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
  obtain ⟨ϱ, hc, hl, hu, hd⟩ := R.exists_sl2_end_rep_base_change (RatFunc K)
  refine ⟨ϱ, hc, hu, hd, fun s g hg S hS ↦ ?_, fun c g g₀ hg ↦ ?_⟩
  · obtain ⟨g', rfl⟩ := nonempty_integral_realization g hg
    clear hg
    induction g' using sl2_induction_on_root_groups with
    | hl a =>
      intro w hw; rw [sl2_map_lower_unipotent, hl]
      exact polynomial_end_sum_mem_regular_subspace a.2 _ (fun l ↦ (hS l).1) hw
    | hu a =>
      intro w hw; rw [sl2_map_upper_unipotent, hu]
      exact polynomial_end_sum_mem_regular_subspace a.2 _ (fun l ↦ (hS l).2) hw
    | hm g h hg hh =>
      intro w hw; rw [map_mul, map_mul, Units.val_mul, End.mul_apply]; exact hg _ (hh w hw)
  · obtain ⟨g', rfl⟩ := nonempty_integral_realization g fun i j ↦ (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (ev c) g' :=
      sl2_ext_of_matrix_eq (ext fun i j ↦ (hg i j).2)
    clear hg
    induction g' using sl2_induction_on_root_groups with
    | hl a =>
      intro w x h; simp only [sl2_map_lower_unipotent, hl, R.rep_lower_unipotent_eq]; exact h.hasSum_dirichlet_expansion a _ _
    | hu a =>
      intro w x h; simp only [sl2_map_upper_unipotent, hu, R.rep_upper_unipotent_eq]; exact h.hasSum_dirichlet_expansion a _ _
    | hm g h hg hh =>
      intro w x hw; simp only [map_mul, Units.val_mul, End.mul_apply]
      exact hg _ _ (hh _ _ hw)
end Shukta.DigitFiltrations
