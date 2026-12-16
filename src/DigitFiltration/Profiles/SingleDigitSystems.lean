module

public import DigitFiltration.Profiles.HyperplaneModels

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

private theorem exists_action_of_uniform_base_digit {E : DigitSampleSpace → ZMod p} (hE : IsLocallyUniform E) :
    ∃ g : DigitRenamingGroup, renameDigits g (constraintProjection p (.refl ℕ) (e p 0)) = E := by
  have hu := uniform_linear_digit_of_ne_zero (ι := .refl ℕ) (digit_basis_vector_ne_zero (p := p) 0)
  exact conj' hu.1 hE.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hu hE)

private theorem single_digit_eq_moved_model_F (D : SingleDigitFiltrationSystem W) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (ι : ℕ ↪ ℕ) {d : DigitVector p}
    (hd : d ≠ 0) (g : DigitRenamingGroup) :
    D.specialFiberSingleDigitFiltration γ (renameDigits g (constraintProjection p ι d)) = ((D.B ι).move g).F γ d := by
  rw [DigitFiltrationModel.stepFiltration_move_eq, D.link ι γ d hγ hd, D.eqv γ hγ g _ (uniform_linear_digit_of_ne_zero hd)]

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

namespace SingleDigitFiltrationSystem

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')
  {e e' : DigitSampleSpace → ZMod p}

include hγ

theorem smul (he : IsLocallyUniform e) (c : ℝ≥0) : D.specialFiberSingleDigitFiltration (c • γ) e = c • D.specialFiberSingleDigitFiltration γ e := by
  rcases exists_action_of_uniform_base_digit he with ⟨g, rfl⟩
  have S {w} (hw : IsDigitWeight p w) := single_digit_eq_moved_model_F D hw (.refl ℕ) (digit_basis_vector_ne_zero (p := p) 0) g
  rw [S (hγ.smul c), S hγ, DigitFiltrationModel.vector_smul_invariant _ hγ c (digit_basis_vector_ne_zero 0)]

section Two

include hγ'

theorem add (he : IsLocallyUniform e) : D.specialFiberSingleDigitFiltration (γ + γ') e = D.specialFiberSingleDigitFiltration γ e ⊞₂ D.specialFiberSingleDigitFiltration γ' e := by
  rcases exists_action_of_uniform_base_digit he with ⟨g, rfl⟩
  have S {w} (hw : IsDigitWeight p w) := single_digit_eq_moved_model_F D hw (.refl ℕ) (digit_basis_vector_ne_zero (p := p) 0) g
  rw [S (hγ.add hγ'), S hγ, S hγ',
    DigitFiltrationModel.F_add_weight_eq_box _ hγ hγ' (digit_basis_vector_ne_zero 0)]

theorem cone_pairing_eq_joint_moment (he : IsLocallyUniform e) : conePairing (D.specialFiberSingleDigitFiltration γ e) (D.specialFiberSingleDigitFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  rcases exists_action_of_uniform_base_digit he with ⟨g, rfl⟩
  have S {w} (hw : IsDigitWeight p w) := single_digit_eq_moved_model_F D hw (.refl ℕ) (digit_basis_vector_ne_zero (p := p) 0) g
  rw [S hγ, S hγ', DigitFiltrationModel.vector_pairing_eq_basis_pairing _ hγ hγ' (digit_basis_vector_ne_zero 0)]
  erw [D.model_measure_eq]

theorem congr (he : IsLocallyUniform e) (h : γ =ᵐ[D.m] γ') : D.specialFiberSingleDigitFiltration γ e = D.specialFiberSingleDigitFiltration γ' e := by
  rcases exists_action_of_uniform_base_digit he with ⟨g, rfl⟩
  have S {w} (hw : IsDigitWeight p w) := single_digit_eq_moved_model_F D hw (.refl ℕ) (digit_basis_vector_ne_zero (p := p) 0) g
  rw [S hγ, S hγ',
    DigitFiltrationModel.F_congr_on_measure_support _ hγ hγ' ((D.model_measure_eq (.refl ℕ)).symm ▸ h) (digit_basis_vector_ne_zero 0)]

end Two

omit hγ

theorem inducedConstruction (he : IsLocallyUniform e) : D.specialFiberSingleDigitFiltration 0 e = 0 := by
  simpa only [zero_smul, zero_smul'] using D.smul isDigitWeight_one he 0

end SingleDigitFiltrationSystem

/-- A dense prime-fiber system admits the compatible single-digit filtrations and common measure. -/
theorem exists_uniform_digit_model [W.IsDense] : Nonempty (SingleDigitFiltrationSystem W) := by
  let i := Function.Embedding.refl ℕ
  let B := profile_representation W i
  let d := e p 0
  have hd : d ≠ 0 := digit_basis_vector_ne_zero 0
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

theorem is_equivariant_replication_family : IsEquivariantReplicationFamily (D.specialFiberSingleDigitFiltration γ) := by
  refine ⟨D.eqv γ hγ, ?_⟩
  intro E hE
  rcases exists_action_of_uniform_base_digit hE with ⟨g, rfl⟩
  rw [single_digit_eq_moved_model_F D hγ _ (digit_basis_vector_ne_zero 0), DigitFiltrationModel.stepFiltration_move_eq]
  apply IsNonpositiveOnFixedPoints.g
  intro y hy
  have ho := digit_orthogonal_of_disjoint_embedding D (ι := .refl ℕ) (I := ∅) (by simp) fun g _ _ _ ↦ hy g
  rw [cone_pairing_comm, (ho.filtrationEntropyProfile hγ).1 _ (digit_basis_vector_ne_zero 0)]

theorem toActionUnit (he : IsLocallyUniform e) {c : ZMod p} (hc : c ≠ 0) : D.specialFiberSingleDigitFiltration γ (fun ω => c * e ω) = D.specialFiberSingleDigitFiltration γ e := by
  rcases exists_action_of_uniform_base_digit he with ⟨g, rfl⟩
  have hd := digit_basis_vector_ne_zero (p := p) 0
  convert (single_digit_eq_moved_model_F D hγ _ (smul_ne_zero hc hd) g).trans
    ((DigitFiltrationModel.F_smul_vector_of_ne_zero _ hγ hc _).trans
      (single_digit_eq_moved_model_F D hγ _ hd g).symm) using 2
  exact funext fun _ ↦ (map_smul (Finsupp.linearCombination _ _) c _).symm

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.specialFiberSingleDigitFiltration γ) (D.specialFiberSingleDigitFiltration γ') := open DigitProbabilityLemmas in by
  let P := constraintProjection p (.refl ℕ)
  let a := DigitFiltrations.e p 0
  let b := DigitFiltrations.e p 1
  let X := D.specialFiberSingleDigitFiltration γ
  let y := D.specialFiberSingleDigitFiltration γ' (P b)
  have hab : a + b ≠ 0 := Finsupp.ne_iff.2 ⟨0, by simp [a, b, DigitFiltrations.e]⟩
  have hadd : P (a + b) = fun ω ↦ P a ω + P b ω :=
    funext fun _ ↦ map_add (Finsupp.linearCombination _ _) a b
  have hu := joint_uniform_of_independent_vectors (ι := .refl ℕ) (linearIndependent_digit_basis_pair (p := p))
  rcases locally_uniform_pair_iff.1 hu with ⟨ua, ub, hi⟩
  have hf := D.eqv γ hγ
  have hfix := hf.idempotent_fixes_image ub
  have hs : HasApproxShiftInvariance 0 X (P b) id (X (P b)) :=
    approx_shift_of_one_uniform_witness hf hfix ua hi (by
      dsimp [X, P, a, b] at hadd ⊢
      rw [← hadd, ← D.link _ _ _ hγ hab, ← D.link _ _ _ hγ (digit_basis_vector_ne_zero 0), ← D.link _ _ _ hγ (digit_basis_vector_ne_zero 1),
        DigitFiltrationModel.vector_basis_shear_box _ hγ linearIndependent_digit_basis_pair, dist_self])
  have hr := hγ'.subtractProfiles hγ.1
  have he : X (P (a + b)) ⊞₂ y = X (P a) ⊞₂ y := by
    dsimp only [y]
    rw [← D.congr (hγ.add hr) hγ' ub
      ((ProjectiveDigit.ae_mem_fundamental_interval (D.model_measure_eq (.refl ℕ) ▸ (D.B (.refl ℕ)).measure_compl_digit_interval)).mono
        fun μ hm ↦ add_tsub_cancel_of_le (h μ hm)), D.add hγ hr ub, hadd]
    exact dist_le_zero.1 (hs.box (D.is_equivariant_replication_family hγ)
      hfix ((D.eqv _ hr).idempotent_fixes_image ub) _ ua hi)
  intro A B hAB
  rcases exists_rename_pair_of_same_law hu.1 hAB.1
    (same_law_of_locally_uniform hu hAB) with ⟨g, rfl, rfl⟩
  have hsum : renameDigits g (P (a + b)) = fun ω ↦ renameDigits g (P a) ω + renameDigits g (P b) ω :=
    congrArg (renameDigits g) hadd
  rw [← hsum, ← hf g _ (uniform_linear_digit_of_ne_zero hab), ← hf g _ ua, ← D.eqv _ hγ' g _ ub,
    ← smul_box_eq, ← smul_box_eq, he]

end Two

theorem le_scaled_partition_of_weight_le {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.specialFiberSingleDigitFiltration γ) fun e => ϱ • kernelPartitionFiltration W e := by
  intro A B hAB
  have hb := (locally_uniform_pair_iff.1 hAB).2.1
  simpa only [D.smul isDigitWeight_one hb, D.one _ hb] using
    D.le hγ (isDigitWeight_one.smul ϱ) (fun μ hm ↦ by simpa using h μ hm) _ _ hAB

omit hγ

/-- The digit measure is finite, supported on the prime interval, and has real mass equal to the logarithm of the prime. -/
theorem digit_measure_finite_support_mass : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  refine ⟨D.model_measure_eq (.refl ℕ) ▸ inferInstance,
    D.model_measure_eq (.refl ℕ) ▸ (D.B (.refl ℕ)).measure_compl_digit_interval, ?_⟩
  have hU := uniform_linear_digit_of_ne_zero (ι := .refl ℕ) (digit_basis_vector_ne_zero (p := p) 0)
  simpa [D.one _ hU, cone_pairing_self, norm_sq_partitionFiltration hU.1, hU.H, ZMod.card, integral_const, smul_eq_mul] using
    (D.cone_pairing_eq_joint_moment isDigitWeight_one isDigitWeight_one hU).symm

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧ (∀ γ α, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsDigitWeight p (γ α)) ∧ x = finsetBoxFold Finset.univ fun α => D.specialFiberSingleDigitFiltration (γ α) (E α) := by
  rcases locally_uniform_pi_iff.1 hE with ⟨hu, hi⟩
  rcases D.digit_measure_finite_support_mass with ⟨hm, hs, -⟩
  let F i w := D.specialFiberSingleDigitFiltration w (E i)
  let v (w : σ → _) i := F i (w i)
  let S w := finsetBoxFold .univ (v w)
  let P (w : σ → _) := ∀ i, IsDigitWeight p (w i)
  let C i := {x | ∃ w, IsDigitWeight p w ∧ x = F i w}
  have hc i : IsBoxCone (C i) :=
    ⟨⟨0, IsDigitWeight.const 0, (D.inducedConstruction (hu i)).symm⟩,
      by rintro c _ ⟨w, hw, rfl⟩; exact ⟨_, hw.smul c, (D.smul hw (hu i) c).symm⟩,
      by rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩; exact ⟨_, hw.add hw', (D.add hw hw' (hu i)).symm⟩⟩
  have prod {w w'} (hw : P w) (hw' : P w') := by
    obtain ⟨hn, -, hp, hb⟩ := finset_box_independent_cones hi (DigitProbability.indep_const_of_local hE.1) hc
      (by
        rintro i _ ⟨w, hw, rfl⟩
        have h := D.is_equivariant_replication_family hw
        exact ⟨h.replication_bound _ (hu i), h.eqv.idempotent_fixes_image (hu i)⟩)
      (x := v w) (x' := v w') (fun i ↦ ⟨_, hw i, rfl⟩) (fun i ↦ ⟨_, hw' i, rfl⟩) (y := 0) (y' := 0)
      (fun g _ ↦ digit_smul_zero g) fun g _ ↦ digit_smul_zero g
    simp only [box_zero_right, cone_pairing_zero_right, add_zero] at hp
    have h : _ = finsetBoxFold .univ (v (w + w')) :=
      hb.trans (congrArg _ (funext fun i ↦ (D.add (hw i) (hw' i) (hu i)).symm))
    exact And.intro hn (And.intro hp h)
  refine ⟨{x | ∃ w, P w ∧ x = S w}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun _ h ↦ h⟩
  · exact ⟨0, fun _ ↦ .const 0, (finset_box_fold_eq_zero fun i _ ↦ D.inducedConstruction (hu i)).symm⟩
  · rintro c _ ⟨w, hw, rfl⟩
    exact ⟨c • w, fun i ↦ (hw i).smul c, (smul_box_fold_finset ..).trans
      (congrArg _ (funext fun i ↦ (D.smul (hw i) (hu i) c).symm))⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    exact ⟨w + w', fun i ↦ (hw i).add (hw' i), (prod hw hw').2.2⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ _ ⟨z, hz, rfl⟩
    have ha : P (w + w') := fun i ↦ (hw i).add (hw' i)
    dsimp only [S]
    rw [(prod hw hw').2.2, (prod hz ha).2.1, (prod hz hw).2.1, (prod hz hw').2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have H {f} (h : IsDigitWeight p f) := D.cone_pairing_eq_joint_moment (hz i) h (hu i)
    dsimp [v, F]
    rw [H ((hw i).add (hw' i)), H (hw i), H (hw' i)]
    simpa [mul_add] using
      (integral_add (ProjectiveDigit.integrable_slope_product (hz i) (hw i) hs)
        (ProjectiveDigit.integrable_slope_product (hz i) (hw' i) hs))
  · intro γ a hγ
    let w i := if i = a then γ else 0
    refine ⟨w, fun i ↦ by dsimp [w]; split_ifs; exacts [hγ, IsDigitWeight.const 0], ?_⟩
    have h0 i (h : i ≠ a) : v w i = 0 := by simp [v, w, F, h, D.inducedConstruction (hu i)]
    have k (l : List σ) (hl : l.Nodup) :
        (l.map (v w)).foldr box 0 = if a ∈ l then v w a else 0 := by
      induction l with
      | nil => simp
      | cons i l ih =>
        by_cases h : a = i
        · subst i; simp_all [List.nodup_cons, box_zero_right]
        · simp [h, h0 i (Ne.symm h), ih (List.nodup_cons.1 hl).2, box_zero_left]
    simpa [S, v, w, F, finsetBoxFold] using (k _ Finset.univ.nodup_toList).symm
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
  rcases exists_action_align_digit_frame (W := W) (.refl ℕ) hE hB with ⟨g, hg, hneg⟩
  let A := D.B (.refl ℕ)
  let B' := A.move g
  let J ω := fun i ↦ E i ω
  let K (φ : DigitCovector p) := {a : Fin n → ZMod p // ∑ i, a i * φ (Finsupp.single i 1) = 0}
  let Q φ ω (a : K φ) :=
    ∑ i, a.1 i * E i ω
  have hF γ d hw hd hs := (single_digit_eq_moved_model_F D hw _ hd g).symm.trans (congrArg (D.specialFiberSingleDigitFiltration γ) (hg d hs))
  have hH φ hn h0 := calc
    B'.H 1 φ = g • finiteHyperplaneFiltration W (.refl ℕ) (Finset.range n) φ :=
      (A.move_digitModel_H g _ _).trans (congrArg (g • ·) (D.H_one_eq_initial_kernel_box_complement _ φ n hn h0))
    _ = kernelPartitionFiltration W (Q φ) ⊞₂ B.negateInput W := by
      rw [smul_hyperplane_realization, hneg]
      congr 1
      have he {d} (hd : HasInitialDigitSupport p n d) : φ d = ∑ i : Fin n, d i * φ (Finsupp.single i 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ d i * φ (Finsupp.single i 1)) n]
        conv_lhs => rw [← Finsupp.sum_single d]
        rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
      refine partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ funext fun d ↦ ?_) (fun ω ω' h ↦ funext fun a ↦ ?_)
      · have e := congrFun (hg d.1 d.2.1)
        exact (e ω).trans ((congrFun h ⟨fun i ↦ d.1 i, (he d.2.1).symm.trans d.2.2⟩).trans (e ω').symm)
      · let v := (Finsupp.equivFunOnFinite.symm a.1).embDomain Fin.valEmbedding
        have hv : ∀ i : Fin n, v i = a.1 i := fun _ ↦ Finsupp.embDomain_apply_self ..
        have hs : HasInitialDigitSupport p n v := by
          rw [HasInitialDigitSupport, Finsupp.support_embDomain, Finset.map_subset_iff_subset_preimage]
          simp [Finset.subset_iff]
        have hz : φ v = 0 := by simpa only [he hs, hv] using a.2
        have e := congrFun (hg v hs)
        simpa only [Q, hv] using (e ω).symm.trans ((congrFun h ⟨v, hs, hz⟩).trans (e ω'))
  refine ⟨B', D.model_measure_eq _, hF, hH, ?_⟩
  intro γ φ hw hn h0
  have hp := (dual_supported_range_iff_tail_zero.2 hn).valid_of_supported_dual_ne_zero h0
  constructor
  · rw [A.move_digitModel_H]
    apply IsNonpositiveOnFixedPoints.g
    intro y hy
    have ho := digit_orthogonal_of_disjoint_embedding D (ι := .refl ℕ) (I := ∅) (by simp) fun g _ _ _ ↦ hy g
    rw [cone_pairing_comm, (ho.filtrationEntropyProfile hw).2.1 φ hp]
  · obtain ⟨ϱ, hϱ⟩ := hw.2
    rcases hp.finite_norm_of_nonzero_representation with ⟨l, hl⟩
    let d := Finsupp.single l (φ (DigitFiltrations.e p l))⁻¹
    have hd : φ d = 1 := by
      dsimp [d]
      rw [← Finsupp.smul_single_one, map_smul]
      exact inv_mul_cancel₀ hl
    have hdn : d ≠ 0 := Finsupp.single_ne_zero.2 (inv_ne_zero hl)
    have hs : HasInitialDigitSupport p n d := Finsupp.support_single_subset.trans
      (by simpa using lt_of_not_ge fun h ↦ hl (hn l h))
    let r := (fun _ : ℝ ↦ ϱ) - γ
    have hr : IsDigitWeight p r := (IsDigitWeight.const ϱ).subtractProfiles hw.1
    have hwr := hw.add hr
    have hscale : B'.H (γ + r) φ = ϱ • B'.H 1 φ := by
      simp only [DigitFiltrationModel.H, dite_eq_left hwr, dite_eq_left isDigitWeight_one, ← RankedSubspaceSystem.map_filtration_smul]
      exact congrArg _ ((B'.B.profile_image_eqv_of_eq_smul_on (γ := ⟨1, isDigitWeight_one⟩) (γ' := ⟨_, hwr⟩)
        fun μ hm ↦ by simp [r, add_tsub_cancel_of_le (hϱ ⟨μ, hm, rfl⟩)]).H hp)
    rcases B'.flat_reindex_sumSumSumComm (fun _ : Unit ↦ d) (fun _ ↦ φ) (fun _ ↦ hp)
      (fun _ _ ↦ by simpa using hd) with ⟨_, -, hm, hpar⟩
    have hbox : B'.H γ φ = ϱ • B'.H 1 φ ⊞₂ B'.F r d := by
      rw [← hscale, B'.H_add_weight_eq_box hw hr hp]
      exact ((B'.opposite_pairs hr hp (by simp [hd])).symm.box_box_opposite_cancel
        (hpar r () hr _ (hm γ () hw).2).symm).symm
    rw [hbox, hH φ hn h0, hF _ d hr hdn hs]
    have hc := (block_fixed_set_is_closed_cone (X := W.M.F) B).1
    have hQ := DigitProbabilityLemmas.determined_by_of_comp J (fun z (a : K φ) ↦ ∑ i, a.1 i * z i)
    have hL := DigitProbabilityLemmas.determined_by_of_comp J (fun z ↦ ∑ i : Fin n, d i * z i)
    refine hc.box _ (hc.smul _ _ (hc.box _ ?_ _ B.finitely_supported_top.2)) _ ?_
    · exact (partitionFiltration_fixed_by_stabilizer (hE.1.local_of_determined_by hQ)).on (hB.ge.trans (ker_le_of_factors_through hQ))
    · exact ((D.eqv _ hr).idempotent_fixes_image (hg d hs ▸ (uniform_linear_digit_of_ne_zero hdn).renameDigits g)).on
        (hB.ge.trans (ker_le_of_factors_through hL))

theorem fiber_line_box_eq_box_fibers {Δ : Type} {Z : DigitSampleSpace → Δ} (he : IsLocallyUniform (commonRefinement e e')) (integerNodeProjectiveConv : Indep (commonRefinement e e') Z) {γ} (hγ : IsDigitWeight p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s) :
    realPlaceFourierKernel p N (fun v => D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) ⊞₂ y v) s =
      realPlaceFourierKernel p N (fun v => D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) s ⊞₂ realPlaceFourierKernel p N y s := open DigitProbabilityLemmas in by
  rcases integerNodeProjectiveConv.2.1 with ⟨I, hI⟩
  rcases eventually_atTop.1 (eventually_digit_coord_not_mem (.refl ℕ) I) with ⟨k, hk⟩
  let ι := addRightEmbedding k
  let P := constraintProjection p ι
  let a := DigitFiltrations.e p 0
  let b := DigitFiltrations.e p 1
  let A := commonRefinement (P a) (P b)
  have hι l : digitCoordinate p (ι l) ∉ I := hk _ (Nat.le_add_left k l)
  have hs j (hj : j ∈ ({0, 1} : Finset ℕ)) := linear_digit_dependsOn_support (ι := ι)
    ((Finsupp.support_single_subset (b := (1 : ZMod p))).trans (Finset.singleton_subset_iff.2 hj))
  have hA : DependsOn A (replicatedSupport p ι {0, 1} : Set RichIndex) :=
    depends_on_pair_same_set (hs 0 (by simp)) (hs 1 (by simp))
  have hAZ := indep_of_disjoint_coordinate_support hA hI (digit_support_disjoint_of_not_mem fun l _ ↦ hι l)
  have u : IsLocallyUniform A := joint_uniform_of_independent_vectors linearIndependent_digit_basis_pair
  obtain ⟨g, hg, hz⟩ := exists_rename_pair_of_same_law
    (u.1.commonRefinement integerNodeProjectiveConv.2.1) (he.1.commonRefinement integerNodeProjectiveConv.2.1)
    (same_law_pair_of_indep hAZ integerNodeProjectiveConv
      (same_law_of_locally_uniform u he) fun _ ↦ rfl)
  have hF v : ((D.B ι).move g).F γ (projectiveLineVector p (DigitFiltrations.e p 0) (DigitFiltrations.e p 1) v) =
      D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) := by
    have hv : projectiveLineVector p a b v ≠ 0 := projective_vector_ne_zero v
    rw [← single_digit_eq_moved_model_F D hγ ι hv]
    congr 1
    funext ω
    let L := Finsupp.linearCombination (ZMod p) (fun j ↦ tensorFunctional p (ι j) (g.1.symm ω))
    have ha : L a = e ω := congrArg Prod.fst (congrFun hg ω)
    have hb : L b = e' ω := congrArg Prod.snd (congrFun hg ω)
    cases v with
    | infty => exact hb
    | coe c =>
      change L (a + c • b) = _
      simp only [map_add, map_smul, smul_eq_mul, ha, hb, projectiveLinearDigit, ZMod.natCast_zmod_val]
  have hO v (hv : v ∈ N) : ((D.B ι).move g).IsDigitOrthogonal (y v) := by
    intro d φ hφ hd
    rw [DigitFiltrationModel.stepFiltration_move_eq, DigitFiltrationModel.move_digitModel_H, ← hy v hv g hz]
    exact opposite_compatible_smul_action g (digit_orthogonal_of_disjoint_embedding D hι ((hy v hv).fixed_off_of_depends_on hI) d φ hφ hd)
  simpa only [hF] using (DigitFiltrationModel.fiber_line_box_eq_box_fibers ((D.B ι).move g) linearIndependent_digit_basis_pair hγ N y hO s).1

end SingleDigitFiltrationSystem

end Shukta.DigitFiltrations
