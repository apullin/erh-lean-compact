module

public import Shukta.DigitFiltration.Profiles.HyperplaneModels

/-! Constructs single-digit filtration systems over dense prime fibers and realizes weighted lines and hyperplanes on uniform frames. -/

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space SpecialFiberModel

variable {p : ℕ} [Fact p.Prime]

/-- This packages a common digit measure, equivariant single-digit filtrations, and compatible line and hyperplane models for every embedding. -/
structure SingleDigitFiltrationSystem (W : PrimeFiberFilteredSystem p) where
  specialFiberSingleDigitFiltration : (ℝ → ℝ≥0) → (DigitSampleSpace → ZMod p) → W.M.F
  eqv : ∀ γ, IsDigitWeight p γ → Eqv (specialFiberSingleDigitFiltration γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → DigitFiltrationModel p W.M
  model_measure_eq : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, IsDigitWeight p γ → d ≠ 0 → (B ι).F γ d = specialFiberSingleDigitFiltration γ (constraintProjection p ι d)
  one : ∀ e, IsLocallyUniform e → specialFiberSingleDigitFiltration 1 e = kernelPartitionFiltration W e
  H_one_eq_initial_kernel_box_complement : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = kernelPartitionFiltration W (initialKernelEvaluation ι i φ) ⊞₂ digitSupportComplement W (prefixDigitCoordinates p ι i)

variable {W : PrimeFiberFilteredSystem p}

open Finsupp DigitProbabilityLemmas

private theorem exists_action_of_uniform_base_digit {E : DigitSampleSpace → ZMod p} (hE : IsLocallyUniform E) :
    ∃ g : DigitRenamingGroup, renameDigits g (constraintProjection p (.refl ℕ) (e p 0)) = E := by
  have hu := uniform_linear_digit_of_ne_zero (ι := .refl ℕ) (digit_basis_vector_ne_zero (p := p) 0)
  exact conj' hu.1 hE.1 (same_law_of_locally_uniform hu hE)

private theorem single_digit_eq_moved_model_F (D : SingleDigitFiltrationSystem W) {γ} (hγ : IsDigitWeight p γ)
    {ι : ℕ ↪ ℕ} {d : DigitVector p} (hd : d ≠ 0) {g : DigitRenamingGroup} {E}
    (hE : renameDigits g (constraintProjection p ι d) = E) :
    ((D.B ι).move g).F γ d = D.specialFiberSingleDigitFiltration γ E := by
  rw [← hE, DigitFiltrationModel.stepFiltration_move_eq, D.link ι γ d hγ hd,
    D.eqv γ hγ g _ (uniform_linear_digit_of_ne_zero hd)]

private theorem digit_orthogonal_of_disjoint_embedding [FilteredSubspaceSystem.IsDense W] (D : SingleDigitFiltrationSystem W) {ι : ℕ ↪ ℕ} {I : Finset RichIndex}
    (hι : ∀ l, digitCoordinate p (ι l) ∉ I) {y : W.M.F} (hy : IsFixedOffCoordinates I y) : (D.B ι).IsDigitOrthogonal y := by
  have hdis {s : Finset ℕ} := digit_support_disjoint_of_not_mem (s := s) (fun l _ ↦ hι l)
  refine (D.B ι).digit_orthogonal_of_pairing_nonneg ?_ ?_
  · intro d hd
    rw [D.link ι 1 d isDigitWeight_one hd, D.one _ (uniform_linear_digit_of_ne_zero hd), cone_pairing_comm]
    exact (pairing_eq_zero_of_disjoint_support hdis
      (partitionFiltration_replication_bound (linear_digit_variable_local d)) (linear_digit_partition_supported subset_rfl) hy).ge
  · intro φ hφ
    rcases eventually_atTop.1 hφ.2 with ⟨i, hi⟩
    rw [D.H_one_eq_initial_kernel_box_complement ι φ i hi hφ.1, cone_pairing_comm]
    exact (pairing_eq_zero_of_disjoint_support hdis
      (hyperplane_realization_replication_bound (Finset.range i) φ) (finite_hyperplane_filtration_supported _ _) hy).ge

private theorem model_of_uniform_digit (D : SingleDigitFiltrationSystem W)
    {E : DigitSampleSpace → ZMod p} (hE : IsLocallyUniform E) :
    ∃ A : DigitFiltrationModel p W.M, A.m = D.m ∧
      ∀ {w}, IsDigitWeight p w → D.specialFiberSingleDigitFiltration w E = A.F w (e p 0) := by
  obtain ⟨g, hg⟩ := exists_action_of_uniform_base_digit hE
  exact ⟨(D.B (.refl ℕ)).move g, D.model_measure_eq _, fun hw ↦
    (single_digit_eq_moved_model_F D hw (digit_basis_vector_ne_zero 0) hg).symm⟩

private theorem digit_orthogonal_of_global_fixed [W.IsDense] (D : SingleDigitFiltrationSystem W)
    {y} (hy : IsGloballyDigitFixed y) : (D.B (.refl ℕ)).IsDigitOrthogonal y :=
  digit_orthogonal_of_disjoint_embedding D (I := ∅) (by simp) fun g _ _ _ ↦ hy g

/-- A dense prime-fiber system admits the compatible single-digit filtrations and common measure. -/
theorem exists_uniform_digit_model [W.IsDense] : Nonempty (SingleDigitFiltrationSystem W) := by
  let i := Function.Embedding.refl ℕ
  let B := profile_representation W i
  let d := e p 0
  have hd := digit_basis_vector_ne_zero (p := p) 0
  have hu := uniform_linear_digit_of_ne_zero (ι := i) hd
  have fix γ (hγ : IsDigitWeight p γ) := model_F_fixed_by_digit_stabilizer (W := W) (ι := i) hγ hd
  refine ⟨⟨fun γ ↦ extendOnVariableOrbit (constraintProjection p i d) (B.F γ d),
    fun γ hγ ↦ (orbit_extension_equivariant_of_uniform hu (fix γ hγ)).1, B.m,
    profile_representation W, fun j ↦ digitModel_measure_eq_of_embeddings W j i,
    fun j _ _ hγ ↦ F_eq_transport_from_base_digit hγ i j, ?_,
    fun _ _ _ hφ h ↦ model_H_one_eq_finite_hyperplane h (dual_supported_range_iff_tail_zero.2 hφ)⟩⟩
  intro E hE
  rcases exists_action_of_uniform_base_digit hE with ⟨g, rfl⟩
  erw [orbit_extension_apply_on_orbit (fix 1 isDigitWeight_one), model_F_one_eq_digit_partition hd, smul_partitionFiltration g hu.1]

namespace SingleDigitFiltrationSystem

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')
  {e e' : DigitSampleSpace → ZMod p}

include hγ

theorem smul (he : IsLocallyUniform e) (c : ℝ≥0) : D.specialFiberSingleDigitFiltration (c • γ) e = c • D.specialFiberSingleDigitFiltration γ e := by
  obtain ⟨A, _, S⟩ := model_of_uniform_digit D he
  rw [S (hγ.smul c), S hγ, A.vector_smul_invariant hγ c (digit_basis_vector_ne_zero 0)]

section Two

include hγ'

theorem add (he : IsLocallyUniform e) : D.specialFiberSingleDigitFiltration (γ + γ') e = D.specialFiberSingleDigitFiltration γ e ⊞₂ D.specialFiberSingleDigitFiltration γ' e := by
  obtain ⟨A, _, S⟩ := model_of_uniform_digit D he
  rw [S (hγ.add hγ'), S hγ, S hγ',
    A.F_add_weight_eq_box hγ hγ' (digit_basis_vector_ne_zero 0)]

theorem cone_pairing_eq_joint_moment (he : IsLocallyUniform e) : conePairing (D.specialFiberSingleDigitFiltration γ e) (D.specialFiberSingleDigitFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨A, hm, S⟩ := model_of_uniform_digit D he
  rw [S hγ, S hγ', A.vector_pairing_eq_basis_pairing hγ hγ' (digit_basis_vector_ne_zero 0), hm]

theorem congr (he : IsLocallyUniform e) (h : γ =ᵐ[D.m] γ') : D.specialFiberSingleDigitFiltration γ e = D.specialFiberSingleDigitFiltration γ' e := by
  obtain ⟨A, hm, S⟩ := model_of_uniform_digit D he
  rw [S hγ, S hγ',
    A.F_congr_on_measure_support hγ hγ' (hm.symm ▸ h) (digit_basis_vector_ne_zero 0)]

end Two

omit hγ

theorem inducedConstruction (he : IsLocallyUniform e) : D.specialFiberSingleDigitFiltration 0 e = 0 := by
  simpa only [zero_smul, zero_smul'] using D.smul isDigitWeight_one he 0

/-- The digit measure is finite, supported on the prime interval, and has real mass equal to the logarithm of the prime. -/
theorem digit_measure_finite_support_mass : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have hm := D.model_measure_eq (.refl ℕ)
  refine ⟨hm ▸ inferInstance, hm ▸ (D.B _).measure_compl_digit_interval, ?_⟩
  have hU := uniform_linear_digit_of_ne_zero (ι := .refl ℕ) (digit_basis_vector_ne_zero (p := p) 0)
  simpa [D.one _ hU, cone_pairing_self, norm_sq_partitionFiltration hU.1, hU.H, integral_const] using
    (D.cone_pairing_eq_joint_moment isDigitWeight_one isDigitWeight_one hU).symm

include hγ

theorem is_equivariant_replication_family : IsEquivariantReplicationFamily (D.specialFiberSingleDigitFiltration γ) := by
  refine ⟨D.eqv γ hγ, ?_⟩
  intro E hE
  obtain ⟨g, rfl⟩ := exists_action_of_uniform_base_digit hE
  have hd := digit_basis_vector_ne_zero (p := p) 0
  rw [← D.eqv γ hγ g _ (uniform_linear_digit_of_ne_zero hd), ← D.link _ γ _ hγ hd]
  apply IsNonpositiveOnFixedPoints.g
  intro y hy
  rw [cone_pairing_comm, ((digit_orthogonal_of_global_fixed D hy).filtrationEntropyProfile hγ).1 _ hd]

theorem toActionUnit (he : IsLocallyUniform e) {c : ZMod p} (hc : c ≠ 0) : D.specialFiberSingleDigitFiltration γ (fun ω => c * e ω) = D.specialFiberSingleDigitFiltration γ e := by
  rcases exists_action_of_uniform_base_digit he with ⟨g, rfl⟩
  have hd := digit_basis_vector_ne_zero (p := p) 0
  exact (single_digit_eq_moved_model_F D hγ (smul_ne_zero hc hd)
    (congrArg (renameDigits g) (digit_linear_form_smul (.refl ℕ) c _))).symm.trans
    ((DigitFiltrationModel.F_smul_vector_of_ne_zero _ hγ hc _).trans
      (single_digit_eq_moved_model_F D hγ hd rfl))

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.specialFiberSingleDigitFiltration γ) (D.specialFiberSingleDigitFiltration γ') := by
  let P := constraintProjection p (.refl ℕ)
  let a := DigitFiltrations.e p 0
  let b := DigitFiltrations.e p 1
  have hLI := linearIndependent_digit_basis_pair (p := p)
  have hab : a + b ≠ 0 := (LinearIndependent.pair_add_left_iff.2 hLI).ne_zero (0 : Fin 2)
  have hadd : P (a + b) = fun ω ↦ P a ω + P b ω := hom_eval_add _ _ _
  have hu := joint_uniform_of_independent_vectors (ι := .refl ℕ) hLI
  obtain ⟨ua, ub, hi⟩ := locally_uniform_pair_iff.1 hu
  have hf := D.is_equivariant_replication_family hγ
  intro A B hAB
  obtain ⟨g, rfl, rfl⟩ := exists_rename_pair_of_same_law hu.1 hAB.1 (same_law_of_locally_uniform hu hAB)
  have hg : renameDigits g (P (a + b)) = fun ω ↦ renameDigits g (P a) ω + renameDigits g (P b) ω :=
    congrArg (renameDigits g) hadd
  rw [← hg, ← hf.eqv g _ (uniform_linear_digit_of_ne_zero hab), ← hf.eqv g _ ua, ← D.eqv _ hγ' g _ ub,
    ← smul_box_eq, ← smul_box_eq]
  congr 1
  have hr := hγ'.subtractProfiles hγ.1
  have assoc {E} (u : IsLocallyUniform E) (i : Indep E (P b)) :=
    (box_dist_assoc_of_indep i (hf.replication_bound _ u) (hf.eqv.idempotent_fixes_image u)
      (hf.eqv.idempotent_fixes_image ub) ((D.eqv _ hr).idempotent_fixes_image ub)).2
  have hu' := StabilizerProjection.shift ua hi id
  rw [← D.congr (hγ.add hr) hγ' ub
    ((ProjectiveDigit.ae_mem_fundamental_interval D.digit_measure_finite_support_mass.2.1).mono
      fun μ hm ↦ add_tsub_cancel_of_le (h μ hm)), D.add hγ hr ub]
  dsimp [P, a, b] at hadd assoc hu' ⊢
  rw [hadd, assoc hu'.1 hu'.2, assoc ua hi, ← hadd]
  congr 1
  have hF d hd := D.link (.refl ℕ) γ d hγ hd
  rw [← hF _ hab, ← hF _ (digit_basis_vector_ne_zero 0), ← hF _ (digit_basis_vector_ne_zero 1)]
  exact (D.B _).vector_basis_shear_box hγ hLI

end Two

theorem le_scaled_partition_of_weight_le {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.specialFiberSingleDigitFiltration γ) fun e => ϱ • kernelPartitionFiltration W e := by
  intro A B hAB
  have hb := (locally_uniform_pair_iff.1 hAB).2.1
  simpa only [D.smul isDigitWeight_one hb, D.one _ hb] using
    D.le hγ (isDigitWeight_one.smul ϱ) (fun μ hm ↦ by simp_all) _ _ hAB

omit hγ

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧ (∀ γ α, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsDigitWeight p (γ α)) ∧ x = finsetBoxFold Finset.univ fun α => D.specialFiberSingleDigitFiltration (γ α) (E α) := by
  rcases locally_uniform_pi_iff.1 hE with ⟨hu, hi⟩
  obtain ⟨hm, hs, -⟩ := D.digit_measure_finite_support_mass
  let F i w := D.specialFiberSingleDigitFiltration w (E i)
  have hz i := D.inducedConstruction (hu i)
  let v (w : σ → _) i := F i (w i)
  let S w := finsetBoxFold .univ (v w)
  let P (w : σ → _) := ∀ i, IsDigitWeight p (w i)
  let C i := {x | ∃ w, IsDigitWeight p w ∧ x = F i w}
  have hc i : IsBoxCone (C i) :=
    ⟨⟨0, IsDigitWeight.const 0, (hz i).symm⟩,
      by rintro c _ ⟨w, hw, rfl⟩
         exact ⟨_, hw.smul c, (D.smul hw (hu i) c).symm⟩,
      by rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
         exact ⟨_, hw.add hw', (D.add hw hw' (hu i)).symm⟩⟩
  have prod {w w'} (hw : P w) (hw' : P w') := by
    obtain ⟨hn, -, hp, hb⟩ := finset_box_independent_cones hi (DigitProbability.indep_const_of_local hE.1) hc
      (by
        rintro i _ ⟨w, hw, rfl⟩
        have h := D.is_equivariant_replication_family hw
        exact ⟨h.replication_bound _ (hu i), h.eqv.idempotent_fixes_image (hu i)⟩)
      (x := v w) (x' := v w') (fun i ↦ ⟨_, hw i, rfl⟩) (fun i ↦ ⟨_, hw' i, rfl⟩) (y := 0) (y' := 0)
      (fun g _ ↦ digit_smul_zero g) fun g _ ↦ digit_smul_zero g
    have h : _ = S (w + w') :=
      hb.trans (congrArg _ (funext fun i ↦ (D.add (hw i) (hw' i) (hu i)).symm))
    exact And.intro hn (And.intro (by simpa using hp) h)
  refine ⟨{x | ∃ w, P w ∧ x = S w}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun _ h ↦ h⟩
  · exact ⟨0, fun _ ↦ .const 0, (finset_box_fold_eq_zero fun i _ ↦ hz i).symm⟩
  · rintro c _ ⟨w, hw, rfl⟩
    exact ⟨c • w, fun i ↦ (hw i).smul c, (smul_box_fold_finset ..).trans
      (congrArg _ (funext fun i ↦ (D.smul (hw i) (hu i) c).symm))⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    exact ⟨w + w', fun i ↦ (hw i).add (hw' i), (prod hw hw').2.2⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ _ ⟨z, hz, rfl⟩
    have ha : P (w + w') := fun i ↦ (hw i).add (hw' i)
    rw [(prod hw hw').2.2, (prod hz ha).2.1, (prod hz hw).2.1, (prod hz hw').2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have H {f} (h : IsDigitWeight p f) := D.cone_pairing_eq_joint_moment (hz i) h (hu i)
    dsimp [v]
    rw [H ((hw i).add (hw' i)), H (hw i), H (hw' i)]
    simpa [mul_add] using
      (integral_add (ProjectiveDigit.integrable_slope_product (hz i) (hw i) hs)
        (ProjectiveDigit.integrable_slope_product (hz i) (hw' i) hs))
  · intro γ a hγ
    let w i := if i = a then γ else 0
    refine ⟨w, fun i ↦ by dsimp [w]; split_ifs; exacts [hγ, .const 0], ?_⟩
    have h := (two_generator_cone_is_additive (v w a) 0).finset_box_fold_eq_of_unique_nonzero
      (Finset.mem_univ a) ⟨1, 0, by simp⟩
      (fun i _ hi ↦ show v w i = 0 by simp [v, w, hi, F, hz i])
    simpa [v, w, S] using h.symm
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨(prod hw hw).1, (fixed_over_variable_is_closed_cone _).1.finsetBoxFold
      (fun i _ ↦ ((D.eqv _ (hw i)).idempotent_fixes_image (hu i)).mono fun _ _ h ↦ congrFun h i)⟩

/-- A uniform finite frame has a model realizing its weighted lines and unit-weight hyperplanes, with weighted hyperplanes supported and replication bounded. -/
theorem exists_digitModel_of_uniform_frame {n : ℕ} {B : DigitBlock} {E : Fin n → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : DigitFiltrationModel p W.M, B'.m = D.m ∧
      (∀ γ (d : DigitVector p), IsDigitWeight p γ → d ≠ 0 → HasInitialDigitSupport p n d → B'.F γ d = D.specialFiberSingleDigitFiltration γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : DigitCovector p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        kernelPartitionFiltration W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.negateInput W) ∧
      ∀ γ (φ : DigitCovector p), IsDigitWeight p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        IsNonpositiveOnFixedPoints (B'.H γ φ) ∧ B.IsFinitelySupportedSubspace (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := exists_action_align_digit_frame (W := W) (.refl ℕ) hE hB
  let A := D.B (.refl ℕ)
  let B' := A.move g
  let J ω i := E i ω
  let Q (φ : DigitCovector p) (z : Fin n → ZMod p)
      (a : {a : Fin n → ZMod p // ∑ i, a i * φ (single i 1) = 0}) := ∑ i, a.1 i * z i
  have hF γ d (hw : IsDigitWeight p γ) hd hs := single_digit_eq_moved_model_F D hw hd (hg d hs)
  have hH φ hn h0 := calc
    B'.H 1 φ = g • finiteHyperplaneFiltration W (.refl ℕ) (Finset.range n) φ :=
      (A.move_digitModel_H g _ _).trans (congrArg (g • ·) (D.H_one_eq_initial_kernel_box_complement _ φ n hn h0))
    _ = kernelPartitionFiltration W (Q φ ∘ J) ⊞₂ B.negateInput W := by
      rw [smul_hyperplane_realization, hneg]
      congr 1
      have he {d} (hd : HasInitialDigitSupport p n d) : φ d = ∑ i : Fin n, d i * φ (single i 1) := by
        conv_lhs => rw [← sum_single d]
        rw [map_finsuppSum, sum_of_support_subset d hd _ (by simp), Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_single_one, map_smul, smul_eq_mul]
      apply partitionFiltration_eq_of_mutual_factor <;> intro ω ω' h <;> funext d
      · have e := congrFun (hg d.1 d.2.1)
        exact (e ω).trans ((congrFun h ⟨fun i ↦ d.1 i, (he d.2.1).symm.trans d.2.2⟩).trans (e ω').symm)
      · let v := (equivFunOnFinite.symm d.1).embDomain Fin.valEmbedding
        have hv : ∀ i : Fin n, v i = d.1 i := fun _ ↦ embDomain_apply_self ..
        have hs : HasInitialDigitSupport p n v := by
          simp [HasInitialDigitSupport, v, support_embDomain, Finset.map_subset_iff_subset_preimage]
        have e := congrFun (hg v hs)
        simpa only [Q, J, Function.comp_apply, hv] using (e ω).symm.trans ((congrFun h ⟨v, hs, (by aesop)⟩).trans (e ω'))
  refine ⟨B', D.model_measure_eq _, hF, hH, ?_⟩
  intro γ φ hw hn h0
  have hp := (dual_supported_range_iff_tail_zero.2 hn).valid_of_supported_dual_ne_zero h0
  constructor
  · rw [A.move_digitModel_H]
    apply IsNonpositiveOnFixedPoints.g
    intro y hy
    rw [cone_pairing_comm, ((digit_orthogonal_of_global_fixed D hy).filtrationEntropyProfile hw).2.1 φ hp]
  · obtain ⟨ϱ, hϱ⟩ := hw.2
    rcases hp.finite_norm_of_nonzero_representation with ⟨l, hl⟩
    let d := DigitFiltrations.e p l
    have hdn : d ≠ 0 := digit_basis_vector_ne_zero _
    have hs : HasInitialDigitSupport p n d := support_single_subset.trans
      (by simpa using lt_of_not_ge (hl ∘ hn l))
    let r := (fun _ : ℝ ↦ ϱ) - γ
    have hr : IsDigitWeight p r := (IsDigitWeight.const ϱ).subtractProfiles hw.1
    have hwr := hw.add hr
    have hscale : B'.H (γ + r) φ = ϱ • B'.H 1 φ := by
      simp [DigitFiltrationModel.H, dite_eq_left hwr, dite_eq_left isDigitWeight_one, ← RankedSubspaceSystem.map_filtration_smul]
      exact congrArg _ ((B'.B.profile_image_eqv_of_eq_smul_on (γ := ⟨1, isDigitWeight_one⟩) (γ' := ⟨_, hwr⟩)
        fun μ hm ↦ by simp [r, add_tsub_cancel_of_le (hϱ ⟨μ, hm, rfl⟩)]).H hp)
    have hsplit : ValuedFiltration.IsSplitAlongFiltration (B'.F r d) (B'.H r φ) (B'.H γ φ) := by
      simpa [DigitFiltrationModel.F, DigitFiltrationModel.H, hr, hw, isometric_hom_preserves_convolution] using
        (B'.B.compat_of_isDominated ⟨γ, hw⟩ ⟨r, hr⟩).dual_parallel_of_kernel_or_line hp hl hp (.inr ⟨1, by simp⟩)
    rw [← (B'.opposite_pairs hr hp hl).symm.box_box_opposite_cancel hsplit.symm,
      ← B'.H_add_weight_eq_box hw hr hp, hscale, hH φ hn h0, hF _ d hr hdn hs]
    have hc := (block_fixed_set_is_closed_cone (X := W.M.F) B).1
    have hQ := determined_by_of_comp J (Q φ)
    have hL := determined_by_of_comp J (fun z ↦ ∑ i : Fin n, d i * z i)
    refine hc.box _ (hc.smul _ _ (hc.box _ ?_ _ B.finitely_supported_top.2)) _ ?_
    · exact ((partitionFiltration_fixed_by_stabilizer (hE.1.comp (Q φ))).mono hQ).on hB.ge
    · exact (((D.eqv _ hr).idempotent_fixes_image
        (hg d hs ▸ (uniform_linear_digit_of_ne_zero hdn).renameDigits g)).mono hL).on hB.ge

theorem fiber_line_box_eq_box_fibers {Δ : Type} {Z : DigitSampleSpace → Δ} (he : IsLocallyUniform (commonRefinement e e')) (integerNodeProjectiveConv : Indep (commonRefinement e e') Z) {γ} (hγ : IsDigitWeight p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s) :
    realPlaceFourierKernel p N (fun v => D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) ⊞₂ y v) s =
      realPlaceFourierKernel p N (fun v => D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) s ⊞₂ realPlaceFourierKernel p N y s := by
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_digit_coord_not_mem (.refl ℕ) I)
  let ι := addRightEmbedding k
  let P := constraintProjection p ι
  let a := DigitFiltrations.e p 0
  let b := DigitFiltrations.e p 1
  let A := commonRefinement (P a) (P b)
  have hι l : digitCoordinate p (ι l) ∉ I := hk _ (Nat.le_add_left k l)
  have hs j (hj : j ∈ ({0, 1} : Finset ℕ)) := linear_digit_dependsOn_support (ι := ι)
    ((support_single_subset (b := (1 : ZMod p))).trans (Finset.singleton_subset_iff.2 hj))
  have hA : DependsOn A (replicatedSupport p ι {0, 1} : Set RichIndex) :=
    depends_on_pair_same_set (hs 0 (by simp)) (hs 1 (by simp))
  have hAZ := indep_of_disjoint_coordinate_support hA hI (digit_support_disjoint_of_not_mem fun l _ ↦ hι l)
  have u : IsLocallyUniform A := joint_uniform_of_independent_vectors linearIndependent_digit_basis_pair
  obtain ⟨g, hg, hz⟩ :=
    StabilizerProjection.exists_renaming_of_fiber_card_eq u he hAZ integerNodeProjectiveConv
  have hF v := single_digit_eq_moved_model_F D hγ (ι := ι) (g := g)
    (d := projectiveLineVector p a b v) (E := projectiveLinearDigit e e' v) (projective_vector_ne_zero v) (by
      refine Eq.trans ?_ (congrArg (fun A ↦ projectiveLinearDigit (Prod.fst ∘ A) (Prod.snd ∘ A) v) hg)
      cases v <;> simp only [projectiveLineVector, projectiveLinearDigit, hom_eval_add,
        digit_linear_form_smul, ZMod.natCast_zmod_val] <;> rfl)
  have hO v (hv : v ∈ N) : ((D.B ι).move g).IsDigitOrthogonal (y v) := by
    intro d φ hφ hd
    rw [DigitFiltrationModel.stepFiltration_move_eq, DigitFiltrationModel.move_digitModel_H, ← hy v hv g hz]
    exact opposite_compatible_smul_action g (digit_orthogonal_of_disjoint_embedding D hι ((hy v hv).fixed_off_of_depends_on hI) d φ hφ hd)
  simpa only [← hF, a, b] using (DigitFiltrationModel.fiber_line_box_eq_box_fibers ((D.B ι).move g) linearIndependent_digit_basis_pair hγ N y hO s).1

end SingleDigitFiltrationSystem

end Shukta.DigitFiltrations
