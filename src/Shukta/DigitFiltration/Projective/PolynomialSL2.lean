module

public import Shukta.DigitFiltration.Projective.RealizationOperations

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
private theorem base_change_smul_mem_regular_subspace {s S r}
    (hr : r ∈ restrictScalarsMatrix s) {T : End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w} (hw : w ∈ regularTensorSubspace s S) : r • T.baseChange (RatFunc K) w ∈ regularTensorSubspace s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact Submodule.subset_span ⟨_, _, mem_projective_valuation_ring_iff.1 (mul_mem hr (mem_projective_valuation_ring_iff.2 hr')), hT x hx, rfl⟩
  | zero => simp
  | add _ _ _ _ h h' => simpa using add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
private theorem HasRegularSpecialization.hasSum_dirichlet_expansion {c : K} (a : restrictScalarsMatrix (c : OnePoint K)) s (T : ℕ → End K W) {w x}
    (h : HasRegularSpecialization c w x) :
    HasRegularSpecialization c (∑ l ∈ s, a.1 ^ l • (T l).baseChange (RatFunc K) w) (∑ l ∈ s, ev c a ^ l • T l x) := by
  obtain ⟨v, hv, rfl⟩ := h
  choose r' hr' e using fun l ↦ exists_eval_add_uniformizer_mul (a ^ l)
  refine ⟨∑ l ∈ s, (r' l ⊗ₜ T l x + a.1 ^ l • (T l).baseChange _ v), sum_mem fun l _ ↦ add_mem
    (Submodule.subset_span ⟨_, _, mem_projective_valuation_ring_iff.1 (hr' l), Submodule.mem_top, rfl⟩)
    (base_change_smul_mem_regular_subspace (pow_mem a.2 l) (fun _ _ ↦ Submodule.mem_top) hv), ?_⟩
  rw [tmul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have key : (a.1 ^ l) ⊗ₜ[K] T l x = 1 ⊗ₜ (ev c a ^ l • T l x) + (RatFunc.X - RatFunc.C c) • (r' l ⊗ₜ T l x) := by
    rw [tmul_smul, smul_tmul', RatFunc.smul_eq_C_mul, mul_one, smul_tmul', smul_eq_mul, ← add_tmul, ← map_pow,
      ← SubmonoidClass.coe_pow, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm (a.1 ^ l), smul_add, add_assoc]
/-- A multiplicatively closed property holding for both root groups holds for every special linear matrix over a local ring. -/
private theorem sl2_induction_on_root_groups {A} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (sl2LowerUnipotent a)) (hu : ∀ a, p (sl2UpperUnipotent a))
    (hm : ∀ g h, p g → p h → p (g * h)) g : p g := by
  have h0 : sl2LowerUnipotent (0 : A) = 1 := by simpa using sl2_lower_unipotent_add (0 : A) 0
  have hu0 : sl2UpperUnipotent (0 : A) = 1 := by simpa using sl2_upper_unipotent_add (0 : A) 0
  induction sl2_root_groups_generate_of_local_ring (A := A) ▸ Subgroup.mem_top g using Subgroup.closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right (by rw [← sl2_lower_unipotent_add, add_neg_cancel, h0])]; exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right (by rw [← sl2_upper_unipotent_add, add_neg_cancel, hu0])]; exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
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
  let r : IsDegreeRealization K (End K W) :=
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
