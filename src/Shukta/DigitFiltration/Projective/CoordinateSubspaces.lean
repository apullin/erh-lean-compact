module

public import Shukta.DigitFiltration.Equivariance.LinearFrames

/-! Defines projective coordinate subspaces and proves induction on finite-dimensional spans by adjoining independent vectors. -/

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace Shukta.DigitFiltrations.Top
variable {p : ℕ} [Fact p.Prime]

/-- The projective coordinate subspaces are the linear subspaces of the finitely supported coordinate space over the prime field. -/
abbrev CoordinateSubspace (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (DigitVector p)
abbrev projectiveLineSubspace (d : DigitVector p) : CoordinateSubspace p := span (ZMod p) {d}
abbrev tensorFunctional (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : CoordinateSubspace p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : CoordinateSubspace p := tensorFunctional p (Finset.range n)

open Finsupp finitaryDigitAutomorphisms

instance instFiniteDimensionalZModSubtypeDigitVectorMemCoordinateSubspaceTensorFunctional (s : Finset ℕ) : FiniteDimensional (ZMod p) (tensorFunctional p s) := by
  rw [tensorFunctional, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem supported_empty_eq_bot : tensorFunctional p ∅ = ⊥ := by simp [tensorFunctional]
theorem supported_insert_eq_line_sup i (s : Finset ℕ) :
    tensorFunctional p (insert i s) = projectiveLineSubspace (e p i) ⊔ tensorFunctional p s := by
  rw [tensorFunctional, Finset.coe_insert, Set.insert_eq, supported_union,
    supported_eq_span_single, Set.image_singleton, ← e]
theorem basis_mem_supported_iff {i} {s : Finset ℕ} : e p i ∈ tensorFunctional p s ↔ i ∈ s := by
  simp [e, mem_supported]
theorem supported_inf_coord_ker s (i : ℕ) :
    tensorFunctional p s ⊓ LinearMap.ker (coordinateCovector p i) = tensorFunctional p (s.erase i) := by
  ext v; simp [mem_supported', coordinateCovector]; grind
theorem eventually_mem_initial_coordinate_span (v : DigitVector p) : ∀ᶠ n in atTop, v ∈ A p n :=
  eventually_atTop.2 <| v.support.exists_nat_subset_range.imp fun _ h _ hn ↦ h.trans (Finset.range_mono hn)

theorem finrank_line_sup_of_not_mem {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(projectiveLineSubspace d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h := finrank_sup_add_finrank_inf_eq (projectiveLineSubspace d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (by aesop), add_comm] at h
  exact_mod_cast h
theorem line_sup_inf_ker_eq_of_apply_ne_zero {B} {d} {φ : DigitCovector p} (hd : d ∈ B) (h : φ d ≠ 0) :
    projectiveLineSubspace d ⊔ B ⊓ LinearMap.ker φ = B := by
  rw [inf_comm B, ← sup_inf_assoc_of_le _ (span_singleton_le_iff_mem .. |>.2 hd),
    φ.span_singleton_sup_ker_eq_top h, top_inf_eq]
theorem finrank_inf_ker_add_one {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} {φ : DigitCovector p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrank_line_sup_of_not_mem (B := B ⊓ LinearMap.ker φ) (d := d) fun hv ↦ h hv.2
  rwa [line_sup_inf_ker_eq_of_apply_ne_zero hd h] at this
theorem not_mem_line_sup_of_independent {C : CoordinateSubspace p} {u v} (hu : u ∉ C) (statusFlagWeight : v ∉ projectiveLineSubspace u ⊔ C) :
    u ∉ projectiveLineSubspace v ⊔ C := fun h ↦ statusFlagWeight <| by
  rw [← span_eq C] at h hu ⊢
  rw [← span_insert] at h ⊢
  exact mem_span_insert_exchange h hu
/-- Proves a property of a finite dimensional subspace by adjoining independent vectors above a given initial subspace. -/
theorem finite_subspace_induction_on_span {P : CoordinateSubspace p → Prop} {C B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (projectiveLineSubspace d ⊔ D)) : P B := by
  rcases le.eq_or_lt with rfl | h
  · exact base
  obtain ⟨d, hd, hn⟩ := SetLike.exists_of_lt h
  have hl := sup_le (span_singleton_le_iff_mem .. |>.2 hd) le
  exact finite_subspace_induction_on_span hl (step C d le hd hn base) step
termination_by finrank (ZMod p) B - finrank (ZMod p) C
decreasing_by
  have := finiteDimensional_of_le hl
  have := finrank_mono hl
  have := finrank_lt_finrank_of_lt (covBy_span_singleton_sup hn).1
  omega

open Fin Set in
theorem exists_dual_eval_eq_one {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    ∃ φ : DigitCovector p, IsFiniteNonzeroCovector p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := finBasis (ZMod p) B
  let v := B.subtype ∘ b
  have hs : span (ZMod p) (range v) = B := by
    simp only [v, range_comp, span_image, b.span_eq, map_subtype_top]
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors (cons d v)
    (linearIndependent_finCons.2 ⟨b.linearIndependent.map' _ B.ker_subtype, hs.symm ▸ hd⟩)
  refine ⟨φ 0, hφ 0, h 0 0, fun _ hv ↦ (span_le (p := LinearMap.ker (φ 0))).2 ?_ (hs.ge hv)⟩
  rintro _ ⟨i, rfl⟩
  simpa [(succ_ne_zero i).symm] using h 0 i.succ
theorem exists_translate_dist_sq_eq_two_norm_sq {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (finitaryBasisSwap p 0 n).1 v = v := by
  obtain ⟨φ, hφ, hφd, hB⟩ := exists_dual_eval_eq_one hd
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame ![d] ![φ] (by simpa using hφ) (by simpa using hφd)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  obtain ⟨s, hs⟩ := FG.of_finite (N := B.map (g⁻¹).1.toLinearMap)
  filter_upwards [(eventually_all_finset s).2 fun v _ ↦ eventually_mem_initial_coordinate_span v] with n hn v hv
  have h0 : v 0 = 0 := by
    simpa [← hg.2, coordinateCovector] using hB (g.1 v) ((mem_map_equiv _).1 hv)
  have hn' := (mem_supported' _ _).1 (span_le.2 hn (hs.ge hv)) n (by simp)
  exact Finsupp.ext (Equiv.apply_swap_eq_self (h0.trans hn'.symm))
theorem exists_common_covering_system {u v} (statusFlagWeight : v ≠ 0) (hu : u ∉ projectiveLineSubspace v) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors ![u, v] <|
    linearIndependent_fin2.2 ⟨statusFlagWeight, by simpa [mem_span_singleton] using hu⟩
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def partitionStabilizer (B : CoordinateSubspace p) : Subgroup (finitaryDigitAutomorphisms p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem eventually_mem_initial_span_stabilizer (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in atTop, g ∈ partitionStabilizer (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_fixes_coordinate_covectors g⁻¹)
  refine eventually_atTop.2 ⟨N, fun n hn v ↦ ?_⟩
  have h i (hi : n ≤ i) : (g.1 v) i = v i := LinearMap.congr_fun (hN i (hn.trans hi)) v
  simp +contextual [mem_supported', h]
theorem map_subspace_eq_of_mem_stabilizer {B} {g : finitaryDigitAutomorphisms p} (hg : g ∈ partitionStabilizer B) : B.map g.1.toLinearMap = B :=
  Submodule.ext fun v ↦ by simpa using (hg (g.1.symm v)).symm
open LinearMap in
theorem map_inf_ker_of_mem_stabilizer {B} {g} (hg : g ∈ partitionStabilizer B) (φ : DigitCovector p) :
    (B ⊓ ker φ).map g.1.toLinearMap = B ⊓ ker (contragredientAction g φ) := by
  rw [map_inf _ g.1.injective, map_subspace_eq_of_mem_stabilizer hg, map_equiv_eq_comap_symm, contragredientAction, ker_comp]

end Shukta.DigitFiltrations.Top
