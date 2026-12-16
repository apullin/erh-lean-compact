module

public import Mathlib
import Shukta.ShuktaDegree.Elimination.RepeatedMatrixSplits

/-! Constructs invariant majorants for weighted generator relations using finite-group averaging and nonpositive weights on the relation kernel. -/

@[expose] public section

namespace Shukta.AdditiveSeparation

variable {A B : Type*}

/-- Combines the generators using a finitely supported family of natural multiplicities. -/
noncomputable def multisetCombination (c : A → B →₀ ℤ) (n : A →₀ ℕ) := n.sum fun a k ↦ k • c a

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
  -- Use coefficient vectors indexed by orbits to build invariance into the majorant.
  let q := Quotient.mk (MulAction.orbitRel G B)
  let C := linearCombination ℕ c
  let W := linearCombination ℕ γ
  let D := lmapDomain ℤ ℕ q
  let P := (D.comp C).prod W
  have hS : HasNonpositiveVerticalPart (AddMonoidHom.mrange P) := by
    rintro t ⟨n, hn⟩
    let v := C n
    obtain ⟨hz, rfl⟩ : mapDomain q v = 0 ∧ W n = t := Prod.mk.inj hn
    -- Generate a finite subgroup from the moves to orbit representatives on the support.
    choose g hg using fun b ↦ Quotient.exact (Quotient.out_eq (q b))
    let H := Subgroup.closure (v.support.image g : Set G)
    let := @Fintype.ofFinite H (hG _)
    let T := ∑ h : H, lmapDomain ℤ ℕ ((h : G) • · : B → B)
    -- Averaging gives the same result after collecting the coefficients by orbit.
    have hTv : (mapDomain q v).sum (fun b k ↦ T (single b.out k)) = T v := by
      rw [sum_mapDomain_index (by simp) (by simp [single_add])]
      conv_rhs => rw [← sum_single v, map_finsuppSum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      let u : H := ⟨g b, Subgroup.subset_closure (Finset.mem_image_of_mem _ hb)⟩
      simp [T, LinearMap.sum_apply, mapDomain_single, ← hg b]
      exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun h ↦ by simp [u, mul_smul]
    rw [hz, sum_zero_index] at hTv
    let m := ∑ h : H, mapDomain ((h : G) • ·) n
    have hm : C m = 0 := by
      rw [hTv]
      simp [m, map_sum, T, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      refine LinearMap.congr_fun (lmapDomain_linearCombination ℕ _ (lmapDomain ℤ ℕ _) fun a ↦ ?_) n
      ext b
      obtain ⟨b, rfl⟩ := MulAction.surjective (h : G) b
      simp [hc, MulAction.injective (h : G)]
    have h : W m ≤ 0 := by
      simpa [W, linearCombination_apply, nsmul_eq_mul] using hWeightNonposOnKernel m hm
    simp [m, map_sum, W, Function.comp_def, hγ, nsmul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right h (by positivity)
  obtain ⟨F, hF⟩ := hS.exists_additive_majorant fun v ↦ by
    obtain ⟨v, rfl⟩ := mapDomain_surjective Quotient.mk_surjective v
    let S := AddMonoidHom.mrange C
    have hv : v ∈ S := by
      rw [← sum_single v]
      refine sum_mem fun b _ ↦ ?_
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (v b) <;> rw [hm]
      · simpa using S.nsmul_mem (pos b) m
      · simpa using S.nsmul_mem (neg b) m
    obtain ⟨n, rfl⟩ := hv
    exact ⟨W n, n, rfl⟩
  let F' := F.comp D.toAddMonoidHom
  refine ⟨fun b ↦ F' (single b 1), fun a ↦ ?_, fun g b ↦ ?_⟩
  · have h : W (single a 1) ≤ F' (C (single a 1)) := hF _ _ ⟨single a 1, rfl⟩
    simpa only [C, W, linearCombination_single, one_smul, ← zsmul_eq_mul, ← map_zsmul,
      smul_single_one, ← map_finsuppSum, sum_single] using h
  · simp [F', D, q, mapDomain_single, MulAction.orbitRel.Quotient.quotient_smul_eq]

end Shukta.AdditiveSeparation
