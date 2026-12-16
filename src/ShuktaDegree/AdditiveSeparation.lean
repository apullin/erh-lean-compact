module

public import Mathlib
import ShuktaDegree.Elimination.RepeatedMatrixSplits

/-! Constructs invariant majorants for weighted generator relations using finite-group averaging and nonpositive weights on the relation kernel. -/

@[expose] public section

namespace Shukta.AdditiveSeparation

variable {A B : Type*}

/-- Combines the generators using a finitely supported family of natural multiplicities. -/
noncomputable def multisetCombination (c : A → B →₀ ℤ) (n : A →₀ ℕ) := n.sum fun a k ↦ k • c a

private noncomputable def valuationFiltrationPairingSum (γ : A → ℝ) (n : A →₀ ℕ) := n.sum fun a k ↦ (k : ℝ) * γ a

private theorem multiset_combination_add (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    multisetCombination c (n + n') = multisetCombination c n + multisetCombination c n' :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) fun _ _ _ ↦ add_smul _ _ _

private theorem multiset_combination_single (c : A → B →₀ ℤ) (a : A) k :
    multisetCombination c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem valuation_pairing_sum_add_counts (γ : A → ℝ) (n n' : A →₀ ℕ) : valuationFiltrationPairingSum γ (n + n') = valuationFiltrationPairingSum γ n + valuationFiltrationPairingSum γ n' :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by push_cast; ring

private theorem valuation_pairing_sum_single (γ : A → ℝ) (a : A) k :
    valuationFiltrationPairingSum γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

/-- Packages the combination of generators with finite natural multiplicities as an additive homomorphism. -/
private noncomputable def multisetCombinationHom (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) := .mk' _ (multiset_combination_add c)

/-- Sums the real weights of generators with finitely supported natural multiplicities as an additive homomorphism. -/
private noncomputable def valuationWeightHom (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ := .mk' _ (valuation_pairing_sum_add_counts γ)

private theorem combination_of_zero_counts (c : A → B →₀ ℤ) : multisetCombination c 0 = 0 := Finsupp.sum_zero_index

open Finsupp AddMonoidHom in
/-- Representing both signs of each basis vector suffices to represent every integer vector by a nonnegative combination. -/
private theorem combination_surj_of_signed_basis {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, multisetCombination c n = single b 1)
    (neg : ∀ b, ∃ n, multisetCombination c n = -single b 1) v : ∃ n, multisetCombination c n = v := by
  change v ∈ mrange (multisetCombinationHom c)
  induction v using induction_linear with
  | zero => exact zero_mem _
  | add v w statusFlagWeight hw => exact add_mem statusFlagWeight hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using nsmul_mem (show _ ∈ mrange (multisetCombinationHom c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ mrange (multisetCombinationHom c) from neg b) m

open Finsupp in
private theorem add_hom_eq_sum_basis_values (F : (B →₀ ℤ) →+ ℝ) v :
    F v = v.sum fun b k ↦ (k : ℝ) * F (single b 1) := by
  induction v using induction_linear with
  | zero => simp
  | add v w statusFlagWeight hw => simp [sum_add_index', add_mul, statusFlagWeight, hw]
  | single b k =>
    rw [sum_single_index (by simp), ← zsmul_eq_mul, ← map_zsmul, smul_single,
      smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R} [MulAction G X] [AddCommMonoid R] (g : G) :
    (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

open Finsupp in
private theorem move_finsupp_single {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X)
    (r : R) : move g (single x r) = single (g • x) r :=
  mapDomain_single

variable [MulAction G B]

/-- Generates an additive subgroup from differences between basis elements related by the specified group elements. -/
private noncomputable def orbitDifferenceSubgroup B [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem orbit_difference_subgroup_mono {s t : Set G} (hst : s ⊆ t) : orbitDifferenceSubgroup B s ≤ orbitDifferenceSubgroup B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, b, statusFlagWeight⟩ ↦ ⟨g, hst hg, b, statusFlagWeight⟩

variable [MulAction G A]

private theorem move_generator_eq_of_equivariant {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (a : A) : move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem multiset_combination_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (n : A →₀ ℕ) : multisetCombination c (move g n) = move g (multisetCombination c n) := by
  induction n using Finsupp.induction_linear <;>
    simp_all [combination_of_zero_counts, multiset_combination_add, multiset_combination_single, move_finsupp_single, move_generator_eq_of_equivariant hc]

omit [MulAction G B] in
private theorem valuation_pairing_sum_move {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G)
    (n : A →₀ ℕ) : valuationFiltrationPairingSum γ (move g n) = valuationFiltrationPairingSum γ n := by
  induction n using Finsupp.induction_linear <;> simp_all [valuation_pairing_sum_add_counts, valuation_pairing_sum_single, move_finsupp_single]

/-- Finite-group averaging bounds the weight of a combination whose vector is generated by orbit differences. -/
private theorem weight_nonpos_of_orbit_difference {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (hWeightNonposOnKernel : ∀ n : A →₀ ℕ, multisetCombination c n = 0 → valuationFiltrationPairingSum γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ}
    (hn : multisetCombination c n ∈ orbitDifferenceSubgroup B s) : valuationFiltrationPairingSum γ n ≤ 0 := by
  have hk : orbitDifferenceSubgroup B s ≤ (∑ h : H, move (h : G) : (B →₀ ℤ) →+ (B →₀ ℤ)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      AddMonoidHom.finsetSum_apply, move_finsupp_single]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hs hg⟩) _ _ fun h ↦ by simp [mul_smul]
  have h := hWeightNonposOnKernel (∑ h : H, move (h : G) n) <| by
    change multisetCombinationHom c _ = 0
    simpa [map_sum, multisetCombinationHom, multiset_combination_move hc] using hk hn
  change valuationWeightHom γ _ ≤ 0 at h
  simp [map_sum, valuationWeightHom, valuation_pairing_sum_move hγ] at h
  exact nonpos_of_mul_nonpos_right h (Nat.cast_pos.2 Fintype.card_pos)

open Finset in
omit [MulAction G A] in
/-- Collects weighted combinations whose coefficient vectors agree modulo orbit differences from a finite set of group elements. -/
private noncomputable def weightedRelationMonoid (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ)
    (γ : A → ℝ) : AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), multisetCombination c n - x.1 ∈ orbitDifferenceSubgroup B (s : Set G) ∧
    valuationFiltrationPairingSum γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [combination_of_zero_counts], Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro ⟨v, t⟩ ⟨w, u⟩ ⟨s, n, hn, hg⟩ ⟨s', m, hm, hg'⟩
    refine ⟨s ∪ s', n + m, ?_, by rw [valuation_pairing_sum_add_counts, hg, hg']; rfl⟩
    rw [multiset_combination_add, Prod.fst_add, add_sub_add_comm]
    exact add_mem (orbit_difference_subgroup_mono (coe_subset.2 subset_union_left) hn)
      (orbit_difference_subgroup_mono (coe_subset.2 subset_union_right) hm)

omit [MulAction G A] in
private theorem combination_weight_mem_relation_monoid (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (multisetCombination c n, valuationFiltrationPairingSum γ n) ∈ weightedRelationMonoid G c γ :=
  ⟨∅, n, by simp, rfl⟩

open Finsupp in
omit [MulAction G A] in
private theorem orbit_difference_mem_relation_monoid (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (single b 1 - single (g • b) 1, (0 : ℝ)) ∈ weightedRelationMonoid G c γ :=
  ⟨{g}, 0, by
    simp only [combination_of_zero_counts, zero_sub, neg_sub]
    exact AddSubgroup.subset_closure ⟨g, by simp, b, rfl⟩, sum_zero_index⟩

end Symmetry

open Finsupp in
/-- For a locally finite group, invariant generator constraints with nonpositive kernel weights admit an invariant linear majorant. -/
theorem exists_invariant_generator_majorant {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (hWeightNonposOnKernel : ∀ n : A →₀ ℕ, multisetCombination c n = 0 → (n.sum fun a k ↦ (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, multisetCombination c n = single b 1)
    (neg : ∀ b, ∃ n, multisetCombination c n = -single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k ↦ (k : ℝ) * f b) ∧
      ∀ (g : G) b, f (g • b) = f b := by
  classical
  have hRelationMonoidNonpositive : HasNonpositiveVerticalPart (weightedRelationMonoid G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := @Fintype.ofFinite _ (hG s)
    exact weight_nonpos_of_orbit_difference hc hγ hWeightNonposOnKernel Subgroup.subset_closure (by simpa using hn)
  obtain ⟨F, hF⟩ := hRelationMonoidNonpositive.exists_additive_majorant fun v ↦ by
    obtain ⟨n, rfl⟩ := combination_surj_of_signed_basis pos neg v
    exact ⟨_, combination_weight_mem_relation_monoid c γ n⟩
  refine ⟨fun b ↦ F (single b 1), fun a ↦ ?_, fun g b ↦ ?_⟩
  · have h := hF _ _ (combination_weight_mem_relation_monoid c γ (single a 1))
    rwa [multiset_combination_single, valuation_pairing_sum_single, one_smul, Nat.cast_one, one_mul, add_hom_eq_sum_basis_values F] at h
  · have h1 := hF _ _ (orbit_difference_mem_relation_monoid c γ g b)
    have h2 := hF _ _ (orbit_difference_mem_relation_monoid c γ g⁻¹ (g • b))
    rw [inv_smul_smul] at h2
    rw [map_sub] at h1 h2
    linarith

end Shukta.AdditiveSeparation
