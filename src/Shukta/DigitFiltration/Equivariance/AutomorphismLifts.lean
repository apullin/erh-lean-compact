module

public import Mathlib

/-! Lifts finitary linear automorphisms along ring reductions with prescribed basis images and completes finite independent families to finitary bases. -/

@[expose] public section

open Filter Finsupp

open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.LinearDigitRenamings

section Reduction

variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def localSubspaceOrderHom (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero

/-- Reduces the coefficients of the images of standard basis vectors to obtain an endomorphism over the target ring. -/
def reduceFinsuppEnd (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => localSubspaceOrderHom φ (f (single l 1))

theorem reduce_finsupp_add (a b : ℕ →₀ R) : localSubspaceOrderHom φ (a + b) = localSubspaceOrderHom φ a + localSubspaceOrderHom φ b := by ext; simp [localSubspaceOrderHom]

theorem reduce_finsupp_smul (c : R) (a : ℕ →₀ R) : localSubspaceOrderHom φ (c • a) = φ c • localSubspaceOrderHom φ a := by
  ext; simp [localSubspaceOrderHom]

theorem reduce_finsupp_single (l : ℕ) (c : R) : localSubspaceOrderHom φ (single l c) = single l (φ c) := by
  simp [localSubspaceOrderHom]

theorem reduce_end_apply_single_one (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    reduceFinsuppEnd φ f (single l 1) = localSubspaceOrderHom φ (f (single l 1)) := by
  simp [reduceFinsuppEnd]

theorem reduce_end_apply_reduce_vector (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    reduceFinsuppEnd φ f (localSubspaceOrderHom φ a) = localSubspaceOrderHom φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [localSubspaceOrderHom]
  | add x y hx hy => rw [reduce_finsupp_add, map_add, hx, hy, map_add, reduce_finsupp_add]
  | single l c =>
    rw [reduce_finsupp_single, ← smul_single_one, map_smul, reduce_end_apply_single_one, ← smul_single_one _ c, map_smul,
      reduce_finsupp_smul]

theorem reduce_finsupp_end_one : reduceFinsuppEnd φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, reduce_finsupp_single]

theorem reduce_finsupp_end_mul (f f' : Module.End R (ℕ →₀ R)) : reduceFinsuppEnd φ (f * f') = reduceFinsuppEnd φ f * reduceFinsuppEnd φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, reduce_end_apply_reduce_vector]

theorem reduce_finsupp_end_comp_eq_id {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    reduceFinsuppEnd φ f ∘ₗ reduceFinsuppEnd φ f' = LinearMap.id :=
  (reduce_finsupp_end_mul φ f f').symm.trans (by rw [show f * f' = 1 from h, reduce_finsupp_end_one]; rfl)

/-- Reduces the coefficients of a finitely supported linear automorphism and its inverse along a ring homomorphism. -/
def reduceFinsuppLinearEquiv (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (reduceFinsuppEnd φ g.toLinearMap) (reduceFinsuppEnd φ g.symm.toLinearMap)
    (reduce_finsupp_end_comp_eq_id φ g.comp_symm) (reduce_finsupp_end_comp_eq_id φ g.symm_comp)


/-- Packages a normalized section of a reduction homomorphism and a nilpotent element dividing every kernel element. -/
structure ReductionLiftData where
  sec : K → R
  section_maps_zero : sec 0 = 0
  section_maps_one : sec 1 = 1
  reduce_section_eq : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : ReductionLiftData φ)

def ReductionLiftData.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.section_maps_zero

theorem ReductionLiftData.reduce_lift_finsupp (a : ℕ →₀ K) : localSubspaceOrderHom φ (T.lift a) = a := by
  ext; simp [localSubspaceOrderHom, ReductionLiftData.lift, T.reduce_section_eq]

theorem ReductionLiftData.lift_finsupp_single_one (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [ReductionLiftData.lift, T.section_maps_one]

theorem ReductionLiftData.lift_finsupp_support_subset (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem ReductionLiftData.exists_smul_of_reduction_eq_zero {a : ℕ →₀ R} (h : localSubspaceOrderHom φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [localSubspaceOrderHom] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem ReductionLiftData.is_unit_of_reduction_eq_one {f : Module.End R (ℕ →₀ R)} (h : reduceFinsuppEnd φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.exists_smul_of_reduction_eq_zero (a := (f - 1) a) <| by
    have e := reduce_end_apply_reduce_vector φ f a; rw [h] at e; ext n; simpa [localSubspaceOrderHom, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  have hnil : IsNilpotent (f - 1) := by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)
  have hcancel : f - 1 + 1 = f := sub_add_cancel f 1
  exact hcancel ▸ IsNilpotent.isUnit_add_one (R := Module.End R (ℕ →₀ R)) hnil

include T in
/-- A reduced automorphism lifts to an automorphism with prescribed lifts of its basis images. -/
theorem ReductionLiftData.exists_linear_equiv_lift_with_basis (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (statusFlagWeight : ∀ l, localSubspaceOrderHom φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), reduceFinsuppLinearEquiv φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : reduceFinsuppEnd φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, F, statusFlagWeight]
  have hG : reduceFinsuppEnd φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, G, T.reduce_lift_finsupp]
  have u1 := T.is_unit_of_reduction_eq_one (f := G * F) (by rw [reduce_finsupp_end_mul, hG, hF]; ext; simp)
  have hSecondComponentWitness := T.is_unit_of_reduction_eq_one (f := F * G) (by rw [reduce_finsupp_end_mul, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 hSecondComponentWitness
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) hSecondComponentWitness.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem sum_extend_basis_apply_inl {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

/-- A finite independent family can be realized as the image of selected basis vectors under an automorphism fixing all sufficiently large basis indices. -/
theorem exists_finitary_linear_equiv_of_indep {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  have equivOfIndependent {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (A B : σ → V) (hA : LinearIndependent K A) (hB : LinearIndependent K B) :
      ∃ f : V ≃ₗ[K] V, ∀ l, f (B l) = A l := by
    let ιA := Module.Basis.sumExtendIndex (K := K) (V := V) (v := A) hA
    let ιB := Module.Basis.sumExtendIndex (K := K) (V := V) (v := B) hB
    let firstExtendedBasis : Module.Basis (σ ⊕ ιA) K V :=
      Module.Basis.sumExtend (K := K) (V := V) (v := A) hA
    let secondExtendedBasis : Module.Basis (σ ⊕ ιB) K V :=
      Module.Basis.sumExtend (K := K) (V := V) (v := B) hB
    have : Finite (σ ⊕ ιA) := Module.Finite.finite_basis firstExtendedBasis
    have : Finite (σ ⊕ ιB) := Module.Finite.finite_basis secondExtendedBasis
    have : Finite ιA := Finite.sum_right σ
    have : Finite ιB := Finite.sum_right σ
    have hc : Nat.card ιB = Nat.card ιA := by
      simpa only [Nat.card_sum, Nat.add_left_cancel_iff] using
        Nat.card_congr (secondExtendedBasis.indexEquiv firstExtendedBasis)
    obtain ⟨τ⟩ := Finite.card_eq.1 hc
    let e := (Equiv.refl σ).sumCongr τ
    let f := secondExtendedBasis.equiv firstExtendedBasis e
    refine ⟨f, fun l => ?_⟩
    calc
      f (B l) = f (secondExtendedBasis (Sum.inl l)) :=
        congrArg (fun x : V => f x) (sum_extend_basis_apply_inl hB l).symm
      _ = firstExtendedBasis (Sum.inl l) :=
        Module.Basis.equiv_apply secondExtendedBasis (Sum.inl l) firstExtendedBasis e
      _ = A l := sum_extend_basis_apply_inl hA l
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  obtain ⟨f, hf⟩ := equivOfIndependent (V := W) A B hA hB
  let P := W.prodEquivOfIsCompl U hWU
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e : P.symm (single (i l) 1) = (B l, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    simp only [LinearEquiv.trans_apply] at e ⊢
    rw [e]
    change _ = (A l : ℕ →₀ K)
    simp only [LinearEquiv.prodCongr_apply, Prod.fst, Prod.snd, hf l, LinearEquiv.refl_apply,
      P, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]

end Shukta.DigitFiltrations.LinearDigitRenamings
