module

public import DigitFiltration.Equivariance.LinearFrames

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

theorem mem_supported_iff_outside_eq_zero {s} {v : DigitVector p} : v ∈ tensorFunctional p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem mem_initial_span_iff_tail_zero {n} {v : DigitVector p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_supported_iff_outside_eq_zero]
theorem coordinate_covector_apply i v : coordinateCovector p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (tensorFunctional p s) := by
  rw [tensorFunctional, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem supported_empty_eq_bot : tensorFunctional p ∅ = ⊥ := by rw [tensorFunctional, Finset.coe_empty, Finsupp.supported_empty]
theorem supported_insert_eq_line_sup i (s : Finset ℕ) :
    tensorFunctional p (insert i s) = projectiveLineSubspace (e p i) ⊔ tensorFunctional p s := by
  rw [tensorFunctional, tensorFunctional, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem basis_mem_supported_iff {i} {s : Finset ℕ} : e p i ∈ tensorFunctional p s ↔ i ∈ s := by
  simp [mem_supported_iff_outside_eq_zero, e, Finsupp.single_apply]; grind
theorem supported_inf_coord_ker s (i : ℕ) :
    tensorFunctional p s ⊓ LinearMap.ker (coordinateCovector p i) = tensorFunctional p (s.erase i) := by
  ext v; simp [mem_supported_iff_outside_eq_zero, coordinate_covector_apply]; grind
theorem eventually_mem_initial_coordinate_span (v : DigitVector p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ ↦ eventually_gt_atTop i).mono fun _ hn ↦
    mem_initial_span_iff_tail_zero.2 fun i hi ↦ by_contra fun h ↦ (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem eventually_le_initial_span_of_finite (B : CoordinateSubspace p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ ↦ eventually_mem_initial_coordinate_span v] with n hn
  exact hS ▸ span_le.2 fun v statusFlagWeight ↦ hn v statusFlagWeight

theorem finrank_line_sup_of_not_mem {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(projectiveLineSubspace d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h ↦ hd (h ▸ B.zero_mem)
  have := finrank_sup_add_finrank_inf_eq (projectiveLineSubspace d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem line_sup_inf_ker_eq_of_apply_ne_zero {B} {d} {φ : DigitCovector p} (hd : d ∈ B) (h : φ d ≠ 0) :
    projectiveLineSubspace d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v statusFlagWeight ↦ ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem statusFlagWeight (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem finrank_inf_ker_add_one {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} {φ : DigitCovector p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrank_line_sup_of_not_mem (B := B ⊓ LinearMap.ker φ) (d := d) fun h' ↦ h (mem_inf.1 h').2
  rwa [line_sup_inf_ker_eq_of_apply_ne_zero hd h] at this
theorem not_mem_line_sup_of_independent {C : CoordinateSubspace p} {u v} (hu : u ∉ C) (statusFlagWeight : v ∉ projectiveLineSubspace u ⊔ C) :
    u ∉ projectiveLineSubspace v ⊔ C := fun h ↦ statusFlagWeight <| by
  have key (w : DigitVector p) : projectiveLineSubspace w ⊔ C = span (ZMod p) (insert w (C : Set (DigitVector p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
/-- Proves a property of a finite dimensional subspace by adjoining independent vectors above a given initial subspace. -/
theorem finite_subspace_induction_on_span {P : CoordinateSubspace p → Prop} {C B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (projectiveLineSubspace d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn ↦ eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, hChosenWitnessMem, hSeparatingWitness⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h ↦ by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 hChosenWitnessMem) hD
    have h2 := finrank_line_sup_of_not_mem hSeparatingWitness
    norm_cast at h2
    have h3 := finrank_mono hle
    exact ih _ hle (step D d hD hChosenWitnessMem hSeparatingWitness hP) (by rw [h2] at h3 ⊢; omega)

open Fin Set in
theorem exists_dual_eval_eq_one {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    ∃ φ : DigitCovector p, IsFiniteNonzeroCovector p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let P (D : CoordinateSubspace p) : Prop :=
    ∃ n, ∃ b : Fin n → DigitVector p,
      LinearIndependent (ZMod p) b ∧ span (ZMod p) (range b) = D
  have hFamily : P B := by
    refine finite_subspace_induction_on_span (P := P) (C := ⊥) bot_le ?_ ?_
    · refine ⟨0, elim0, linearIndependent_empty_type, ?_⟩
      rw [range_eq_empty, span_empty]
    · intro D x _ _ hx hD
      obtain ⟨n, b, hb, hSpan⟩ := hD
      refine ⟨n + 1, cons x b, ?_, ?_⟩
      · rw [linearIndependent_finCons, hSpan]
        exact ⟨hb, hx⟩
      · rw [range_cons, span_insert, hSpan]
  obtain ⟨n, b, hb, hSpanningFamily⟩ := hFamily
  have hw : LinearIndependent (ZMod p) (cons d b) := by
    rw [linearIndependent_finCons, hSpanningFamily]
    exact ⟨hb, hd⟩
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors _ hw
  have hB : span (ZMod p) (range b) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v statusFlagWeight ↦ hB (by rwa [hSpanningFamily])⟩
theorem exists_translate_dist_sq_eq_two_norm_sq {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (finitaryBasisSwap p 0 n).1 v = v := by
  obtain ⟨φ, hφ, hFunctionalValue, hFunctionalVanishesOnSubspace⟩ := exists_dual_eval_eq_one hd
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d] ![φ] (by simpa using hφ) (by simpa using hFunctionalValue)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [eventually_le_initial_span_of_finite (B.map (g⁻¹).1.toLinearMap)] with n hn v statusFlagWeight
  have hComponentIdentity : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 statusFlagWeight
    exact (hg.2 ▸ hFunctionalVanishesOnSubspace w hw : contragredientAction g (coordinateCovector p 0) w = 0)
  have hAuxiliaryVectorBound := mem_initial_span_iff_tail_zero.1 (hn statusFlagWeight) n le_rfl
  ext j; simp [finitaryBasisSwap, finitaryPermutationAction, Equiv.swap_apply_def]; grind
theorem exists_common_covering_system {u v} (statusFlagWeight : v ≠ 0) (hu : u ∉ projectiveLineSubspace v) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, hDualRepresentativeFormula⟩ := exists_finite_biorthogonal_covectors ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using statusFlagWeight,
    fun a h ↦ hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame _ φ hφ hDualRepresentativeFormula
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def partitionStabilizer (B : CoordinateSubspace p) : Subgroup (finitaryDigitAutomorphisms p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem eventually_le_comap_initial_span (g : finitaryDigitAutomorphisms p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [eventually_le_initial_span_of_finite ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, tensorFunctional, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with windowUpperEndpointNNReal | windowUpperEndpointNNReal
  · exact hn (mem_map_of_mem (basis_mem_supported_iff.2 (Finset.mem_range.2 windowUpperEndpointNNReal)))
  · rw [hN i windowUpperEndpointNNReal]; exact basis_mem_supported_iff.2 hi
theorem eventually_mem_initial_span_stabilizer (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in atTop, g ∈ partitionStabilizer (A p n) := by
  filter_upwards [eventually_le_comap_initial_span g, eventually_le_comap_initial_span g⁻¹] with n h₁ h₂
  exact fun v ↦ ⟨fun statusFlagWeight ↦ g.1.symm_apply_apply v ▸ h₂ statusFlagWeight, fun statusFlagWeight ↦ h₁ statusFlagWeight⟩
theorem map_subspace_eq_of_mem_stabilizer {B} {g : finitaryDigitAutomorphisms p} (hg : g ∈ partitionStabilizer B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v ↦ (hg v).2) fun v statusFlagWeight ↦
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using statusFlagWeight), by simp⟩
open LinearMap in
theorem map_inf_ker_of_mem_stabilizer {B} {g} (hg : g ∈ partitionStabilizer B) (φ : DigitCovector p) :
    (B ⊓ ker φ).map g.1.toLinearMap = B ⊓ ker (contragredientAction g φ) := by
  rw [map_inf _ g.1.injective, map_subspace_eq_of_mem_stabilizer hg, map_equiv_eq_comap_symm, contragredientAction, ker_comp]

end Shukta.DigitFiltrations.Top
