module

public import DigitFiltration.Shears.MatchedEmbeddings
public import DigitFiltration.Lifts.ProjectivePairEstimates
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Shears.CarrylessComparison

/-! Compares lifted plane convolutions with weighted special-fiber models and gives explicit window distance and interpolation bounds. -/

section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveLiftEstimates
open MetricCone CompleteCAT0Space DigitProbabilityLemmas
section
variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {η l : ℝ}

theorem window_indicator_eq_one_of_mem {μ : ℝ} (hμ : μ ∈ truncateAtLevel η l) : windowIndicator η l μ = 1 := by simp [windowIndicator, hμ]

theorem window_indicator_eq_zero_of_not_mem {μ : ℝ} (hμ : μ ∉ truncateAtLevel η l) : windowIndicator η l μ = 0 := by simp [windowIndicator, hμ]

omit [Fact p.Prime] in
theorem lower_endpoint_pos_and_le_upper (h : FlatLocus p η l) : 0 < lo η l := mul_pos (by linarith [h.scale_at_least_one]) (by linarith [h.width_lt_one_quarter])

omit [Fact p.Prime] in
theorem window_hi_eq_lo_mul_exp_mass (h : FlatLocus p η l) : windowUpperEndpoint η l = lo η l * Real.exp (windowLogWidth η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.width_lt_one_quarter]
  rw [windowLogWidth, Real.exp_log (div_pos (by linarith [h.width_pos]) h1), lo, windowUpperEndpoint, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section
variable (B : DigitFiltrationModel p M) (hm : B.m = logDigitMeasure p) (h : FlatLocus p η l) {d : DigitVector p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : IsDigitWeight p a) (ha' : IsDigitWeight p a')
private theorem ae_mem_fundamental_interval : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.measure_compl_digit_interval

private theorem window_indicator_real_sq (μ : ℝ) : (windowIndicator η l μ : ℝ) ^ 2 = windowIndicator η l μ := by
  by_cases w : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, w]

private theorem integrable_abs_pow_single_digit (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (windowIndicator η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : truncateAtLevel η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (truncateAtLevel η l))) using 1
  · funext μ; by_cases w : μ ∈ truncateAtLevel η l <;> simp_all [windowIndicator, truncateAtLevel]
  · infer_instance

include hm h in
private theorem integrable_sq_of_flat_rep (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * windowIndicator η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * windowLogWidth η + 2 * A * b * (windowUpperEndpoint η l - lo η l) + b ^ 2 * ((windowUpperEndpoint η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.integrals_window_indicator_moments
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (windowIndicator η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * windowIndicator η l μ) + b ^ 2 * (μ ^ 2 * windowIndicator η l μ) ∂B.m :=
    integral_congr_ae ((ae_mem_fundamental_interval B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, window_indicator_real_sq]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact integrable_abs_pow_single_digit B _ _ | exact (integrable_abs_pow_single_digit B _ _).add (integrable_abs_pow_single_digit B _ _)

include hm h hd ha ha'
omit ha' in
/-- An affine weight restricted to the window gives an explicit quadratic formula for the squared norm of the realized line. -/
theorem affine_window_line_norm_sq (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * windowIndicator η l μ) :
    radialNorm (B.F a d) ^ 2 =
      A ^ 2 * windowLogWidth η + 2 * A * b * (windowUpperEndpoint η l - lo η l) + b ^ 2 * ((windowUpperEndpoint η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← cone_pairing_self, B.vector_pairing_eq_basis_pairing ha ha hd, ← integrable_sq_of_flat_rep B hm h _ A b e]
  simp only [sq]

theorem realization_dist_le_inf_stat {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(windowLogWidth η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * windowLogWidth η := by
    rw [dist_lifted_realization B ha ha' hd, ← h.integrals_window_indicator_moments.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using integrable_abs_pow_single_digit (η := η) (l := l) B 0 (c ^ 2))
      ((ae_mem_fundamental_interval B).mono fun μ hμ => ?_)
    dsimp only
    rw [← window_indicator_real_sq, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end

/-- Subtracts the nonnegative slope from the natural number multiple of the weight using truncated subtraction. -/
def scaledWeightSubSlope (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
/-- Returns the nonnegative slope where the weight is nonzero and zero elsewhere. -/
def slopeOnWeightSupport (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal

end
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

private theorem lowest_digit_eq_reduction (x : ZMod (p ^ (j + 1))) :
    zmodBaseDigit p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem two_le_succ_prime_power (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem reduce_residue_vector_add (a b : PrimePowerCoordinateModule p j) : reduceFinsuppModPrime (a + b) = reduceFinsuppModPrime a + reduceFinsuppModPrime b :=
  Finsupp.ext fun _ => lowest_digit_add _ _

theorem reduce_residue_vector_smul (s : ZMod p) (a : PrimePowerCoordinateModule p j) :
    reduceFinsuppModPrime ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduceFinsuppModPrime a :=
  Finsupp.ext fun _ => (lowest_digit_mul _ _).trans (by rw [lowest_digit_eq_reduction, map_natCast, ZMod.natCast_zmod_val]; rfl)

theorem reduce_residue_basis_vector (i : ℕ) : reduceFinsuppModPrime (residueBasisVector i : PrimePowerCoordinateModule p j) = Finsupp.single i 1 := by
  ext m; simp [reduceFinsuppModPrime, residueBasisVector, Finsupp.single_apply, lowest_digit_eq_reduction]

private theorem reduced_aut_basis_coordinate (g : PrimePowerFinitaryAut p j) (l : ℕ) :
    ((exists_surjective_finitary_mod_prime (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = reduceFinsuppModPrime (basisImage g l) := by
  rw [← reduce_residue_basis_vector]; exact (exists_surjective_finitary_mod_prime (p := p) (n := j)).choose_spec.2.1 g _

theorem basis_coordinates_independent (g : PrimePowerFinitaryAut p j) : LinearIndependent (ZMod p) ![reduceFinsuppModPrime (basisImage g 0), reduceFinsuppModPrime (basisImage g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((exists_surjective_finitary_mod_prime (p := p) (n := j)).choose g).1.toLinearMap
    ((exists_surjective_finitary_mod_prime (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (reduced_aut_basis_coordinate g _).symm

def otherProjectivePoint : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem projective_direction_ne_complement (s : OnePoint (ZMod p)) : s ≠ otherProjectivePoint s := by
  induction s using OnePoint.rec <;> simp [otherProjectivePoint]

theorem projective_line_complement_independent {d d' : DigitVector p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![projectiveLineVector p d d' s, projectiveLineVector p d d' (otherProjectivePoint s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [projectiveLineVector, otherProjectivePoint] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

abbrev line_form_degree_bound (g : PrimePowerFinitaryAut p j) (s : OnePoint (ZMod p)) : DigitVector p := projectiveLineVector p (reduceFinsuppModPrime (basisImage g 0)) (reduceFinsuppModPrime (basisImage g 1)) s

/-- Every projective direction admits a basis change with the specified residue lines and prime power coordinate evaluations. -/
theorem exists_projective_basis_change (g : PrimePowerFinitaryAut p j) (s : OnePoint (ZMod p)) :
    ∃ g', evalEvenResidueVector (basisImage g' 0) = projectiveLinearDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) s ∧
    evalEvenResidueVector (basisImage g' 1) = projectiveComplementDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) s ∧
    reduceFinsuppModPrime (basisImage g' 0) = line_form_degree_bound g s ∧
    reduceFinsuppModPrime (basisImage g' 1) = line_form_degree_bound g (otherProjectivePoint s) ∧
    Submodule.span (ZMod (p ^ (j + 1))) (basisImage g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' ({0, 1} : Finset ℕ)) := by
  have h := basis_coordinates_independent g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := exists_finitary_map_standard_frame ![basisImage g 1, basisImage g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : basisImage g' 0 = basisImage g 1 := hg 0
    have e₁ : basisImage g' 1 = basisImage g 0 := hg 1
    refine ⟨g', congrArg evalEvenResidueVector e₀, congrArg evalEvenResidueVector e₁, congrArg reduceFinsuppModPrime e₀, by simp [e₁, line_form_degree_bound, projectiveLineVector, otherProjectivePoint], ?_⟩
    simp [e₀, e₁, Set.pair_comm]
  | coe s =>
    have localSubspaceOrderHom : reduceFinsuppModPrime (basisImage g 0 + (s.val : ZMod (p ^ (j + 1))) • basisImage g 1) =
        reduceFinsuppModPrime (basisImage g 0) + s • reduceFinsuppModPrime (basisImage g 1) := by
      rw [reduce_residue_vector_add, reduce_residue_vector_smul]
    obtain ⟨g', hg⟩ := exists_finitary_map_standard_frame ![basisImage g 0 + (s.val : ZMod (p ^ (j + 1))) • basisImage g 1, basisImage g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact localSubspaceOrderHom
        · rfl)
      Fin.valEmbedding
    have e₀ : basisImage g' 0 = basisImage g 0 + (s.val : ZMod (p ^ (j + 1))) • basisImage g 1 := hg 0
    have e₁ : basisImage g' 1 = basisImage g 1 := hg 1
    refine ⟨g', ?_, congrArg evalEvenResidueVector e₁, (congrArg reduceFinsuppModPrime e₀).trans localSubspaceOrderHom, congrArg reduceFinsuppModPrime e₁, ?_⟩
    · rw [e₀, evalEvenResidueVector, hom_eval_add, digit_linear_form_smul]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -(s.val : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem identity_basis_image (i : ℕ) : evalEvenResidueVector (basisImage 1 i) = tensorFunctional (p ^ (j + 1)) (evenIndexEmbedding i) :=
  digit_linear_form_single_one evenIndexEmbedding i

theorem even_basis_first_pair_uniform (g : PrimePowerFinitaryAut p j) : IsLocallyUniform (commonRefinement (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) :=
  locally_uniform_comp_equiv (uniform_digit_forms_of_indep_reduction evenIndexEmbedding ![basisImage g 0, basisImage g 1] (by
    convert basis_coordinates_independent g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem exists_renaming_of_fiber_card_eq {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    ∃ σ : DigitRenamingGroup, renameDigits σ E₁ = evalEvenResidueVector (basisImage 1 0) ∧ renameDigits σ E₂ = evalEvenResidueVector (basisImage 1 1) :=
  exists_rename_pair_of_same_law hE.1 (even_basis_first_pair_uniform 1).1
    (same_law_of_locally_uniform hE (even_basis_first_pair_uniform 1))

private theorem coordinate_dependsOn_singleton (q l : ℕ) : DependsOn (tensorFunctional q l) ({digitCoordinate q l} : Finset RichIndex) :=
  fun ω ω' h => by simp only [tensorFunctional, h (digitCoordinate q l) (by simp)]

/-- A uniform pair can be renamed to the standard even pair while moving a jointly independent input off the current residue coordinates. -/
theorem exists_pair_renaming_indep_off_residue {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) :
    ∃ σ : DigitRenamingGroup, renameDigits σ E₁ = evalEvenResidueVector (basisImage 1 0) ∧ renameDigits σ E₂ = evalEvenResidueVector (basisImage 1 1) ∧
      DependsOffResidueCoordinates p j (renameDigits σ Z) := by
  have hq := two_le_succ_prime_power p j
  obtain ⟨I₁, hI₁⟩ := integerNodeProjectiveConv.2.1
  set J := insert (digitCoordinate (p ^ (j + 1) + 1) 0) I₁
  obtain ⟨k', hk'⟩ := Infinite.exists_notMem_finset (J.image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card (FiniteDigitAssignments J) := by
    simp only [FiniteDigitAssignments, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ AlphabetFamily.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set N := Fintype.card (FiniteDigitAssignments J)
  have hn : digitCoordinate N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (FiniteDigitAssignments {digitCoordinate N k'}) = N :=
    card_single_digit_assignments (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have hEncodedCoordinateBlock : (DigitBlock.replicatedSupport {digitCoordinate N k'}).Is fun ω => e (restrictDigitCoordinates {digitCoordinate N k'} ω) :=
    realizes_base_block_iff_ker_eq.2 (by rw [← ker_restrict_digit_coordinates {digitCoordinate N k'}]; ext ω ω'; exact e.injective.eq_iff)
  obtain ⟨g, hRankProjPreimage, -⟩ := exists_rename_uniform_coordinate_blocks (Finset.disjoint_singleton_left.2 hn)
    hEncodedCoordinateBlock (realizes_base_block_iff_ker_eq.2 (ker_restrict_digit_coordinates J)) (uniform_of_realizes_block_of_card hEncodedCoordinateBlock hcard) (locally_uniform_restrict_digits J)
  have hRenamedVariableEq : DependsOn (renameDigits g Z) ↑({digitCoordinate N k'} : Finset RichIndex) := by
    refine depends_on_of_determined_by (depends_on_of_realizes_base_block hEncodedCoordinateBlock) ?_
    rw [← hRankProjPreimage]
    have hJ' : DependsOn Z (J : Set RichIndex) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : IsDeterminedBy Z (restrictDigitCoordinates J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (restrictDigitCoordinates J)) ω ω' := e
      rw [ker_restrict_digit_coordinates] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have hRenamedCoordinateSupport : ∀ l, DependsOn (evalEvenResidueVector (basisImage (1 : PrimePowerFinitaryAut p j) l)) ↑({digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding l)} : Finset RichIndex) :=
    fun l => by rw [identity_basis_image]; exact coordinate_dependsOn_singleton _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have hU := even_basis_first_pair_uniform (1 : PrimePowerFinitaryAut p j)
  obtain ⟨h, hJointRenamingFormula, hSecondRenamingFixesVariable⟩ := exists_rename_pair_of_same_law (Loc.commonRefinement (IsLocallyUniform.renameDigits hE g).1 ⟨_, hRenamedVariableEq⟩)
      (Loc.commonRefinement hU.1 ⟨_, hRenamedVariableEq⟩)
    (same_law_pair_of_indep (Indep.renameDigits integerNodeProjectiveConv g) (indep_of_disjoint_coordinate_support (depends_on_pair_union (hRenamedCoordinateSupport 0) (hRenamedCoordinateSupport 1)) hRenamedVariableEq
      (Finset.disjoint_singleton_right.2 fun h => by rcases Finset.mem_union.1 h with h | h <;> exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))))
        (same_law_of_locally_uniform (IsLocallyUniform.renameDigits hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_⟩
  simp only [rename_digits_mul]
  exact ⟨congrArg (fun F ω => (F ω).1) hJointRenamingFormula, congrArg (fun F ω => (F ω).2) hJointRenamingFormula, {digitCoordinate N k'}, hSecondRenamingFixesVariable.symm ▸ hRenamedVariableEq, fun l hl => hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm⟩

theorem renaming_preserves_filtration_norm (σ : DigitRenamingGroup) (x : W.M.F) : radialNorm (σ • x) = radialNorm x :=
  (congrArg (dist _) (digit_smul_zero σ).symm).trans (dist_smul σ x 0)

theorem rename_projective_filtration_pair {q y : PrimePowerFiltration W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (σ : DigitRenamingGroup) (s) : σ • indexedStep q y E₁ E₂ s = indexedStep q y (renameDigits σ E₁)
        (renameDigits σ E₂) s := by
  have hl := projective_pair_uniform_and_equivalent hE s
  rw [indexedStep, indexedStep, smul_box_eq, hq σ _ (locally_uniform_fst_of_pair hl.1),
    hy σ _ (locally_uniform_snd_of_pair hl.1)]
  induction s using OnePoint.rec <;> rfl

/-- The finitely supported vector with the same prescribed weight at the first two coordinates and zero elsewhere. -/
abbrev twoCoordinateWeights (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev projectiveBasisFiltrationPair (q y : PrimePowerFiltration W (j + 1)) (g : PrimePowerFinitaryAut p j) : OnePoint (ZMod p) → W.M.F :=
  indexedStep q y (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))

theorem reduced_projective_basis_line_ne_zero (g : PrimePowerFinitaryAut p j) (s) : line_form_degree_bound g s ≠ 0 := (projective_line_complement_independent (basis_coordinates_independent g) s).ne_zero 0

section
variable [W.IsDense]

theorem other_basis_family_outside_block {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) (g : PrimePowerFinitaryAut p j) : (transformedCoordinateBlock evenIndexEmbedding g 0).IsOffDivisor W
    (x (evalEvenResidueVector (basisImage g 1))) := by
  have statusFlagWeight : renameDigits (asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g)⁻¹ (evalEvenResidueVector (basisImage g 1)) = evalEvenResidueVector (basisImage 1 1) := by
    rw [← map_inv, evalEvenResidueVector, finitary_rename_digit_linear_form evenIndexEmbedding (two_le_succ_prime_power p j)]
    congr 1
    show (g⁻¹ * g).1 (residueBasisVector 1) = residueBasisVector 1
    rw [inv_mul_cancel]
    rfl
  change IsGeneratedAwayFiltration W {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding 0)} ((asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g)⁻¹ • x (evalEvenResidueVector (basisImage g 1)))
  rw [hx _ _ (locally_uniform_pair_iff.1 (even_basis_first_pair_uniform g)).2.1, statusFlagWeight]
  have hl : IsFixedOffCoordinates {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding 1)} (x (evalEvenResidueVector (basisImage 1 1))) :=
    IsFixedOverVariable.fixed_off_of_depends_on (Eqv.idempotent_fixes_image hx (locally_uniform_pair_iff.1 (even_basis_first_pair_uniform 1)).2.1)
      (by rw [identity_basis_image]; exact coordinate_dependsOn_singleton _ _)
  refine IsFixedOffCoordinates.complCoordPartition hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem HasSupportOffResidueCoordinates.complCoordPartition {y : W.M.F} (hy : HasSupportOffResidueCoordinates p j y) (i : ℕ) : (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).IsOffDivisor W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change IsGeneratedAwayFiltration W {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i)} ((asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact IsFixedOffCoordinates.complCoordPartition hI (Finset.disjoint_singleton_left.2 (hA _))

variable (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)

abbrev V' (g : PrimePowerFinitaryAut p j) : O.T.N.F := O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)

abbrev IsWeightStable (g : PrimePowerFinitaryAut p j) : O.T.N.F → Prop :=
  IsCompatibleWithBothPairs (O.G' (basisImage g 0)) (O.erasedBasisLimit g 0) (O.G' (basisImage g 1)) (O.erasedBasisLimit g 1)

include h hG

theorem up_filtration_equivariant : Eqv (G.up (j + 1)) := (IsDiscriminantCoprimePrime.up_filtration_properties h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem pairInput (g : PrimePowerFinitaryAut p j) : CompatibleOppositePairs (O.G' (basisImage g 0)) (O.erasedBasisLimit g 0) (O.G' (basisImage g 1)) (O.erasedBasisLimit g 1) :=
  ⟨O.lifted_basis_erased_limit_opposite h hG g 0, O.lifted_basis_erased_limit_opposite h hG g 1,
    (O.lifted_basis_erased_limit_opposite h hG g 0).is_split_along_iff_flat_locus.1 ((O.erased_limit_opposite_with_outside h hG g 0).2 _ (other_basis_family_outside_block (up_filtration_equivariant h hG) g)).1⟩

theorem weighted_line_compatible_with_basis_pair (g : PrimePowerFinitaryAut p j) {γ} (hγ : IsDigitWeight p γ) {d : DigitVector p} (hd : d ≠ 0) :
    IsWeightStable O g (O.Z.F γ d) :=
  ⟨(O.lifted_basis_erased_limit_opposite h hG g 0).is_split_along_iff_flat_locus.1 (O.weighted_line_compatible_with_erase h hG hγ g 0 hd).1,
    (O.lifted_basis_erased_limit_opposite h hG g 1).is_split_along_iff_flat_locus.1 (O.weighted_line_compatible_with_erase h hG hγ g 1 hd).1⟩

theorem two_lifted_basis_norm_sq (g : PrimePowerFinitaryAut p j) : radialNorm (V' O g) ^ 2 = 2 * (j * windowLogWidth η) := by
  rw [V', radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self, O.embedded_lift_self_pairing h hG g 0, O.embedded_lift_self_pairing h hG g 1]
  change _ + 2 * conePairing (O.G' (basisImage g 0)) (O.gradedTarget _) = _
  rw [((O.erased_limit_opposite_with_outside h hG g 0).2 _ (other_basis_family_outside_block (up_filtration_equivariant h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltration W (j + 1)}

abbrev fiberField (O : SuccessorFiltrationRealization D η l G) (γ : ℝ → ℝ≥0) (g : PrimePowerFinitaryAut p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := realPlaceFourierKernel p C fun v => O.Z.F γ (line_form_degree_bound g v)

theorem weighted_plane_compatible_with_pair (hγ : IsDigitWeight p γ) (g : PrimePowerFinitaryAut p j) (C) (s) : IsWeightStable O g (fiberField O γ g C s) :=
  (pairInput O h hG g).joint_opposite_compatible_plane_conv (fun v _ => weighted_line_compatible_with_basis_pair O h hG g hγ (reduced_projective_basis_line_ne_zero g v)) s

private theorem two_coord_shift_norm_sq_of_orthogonal (g : PrimePowerFinitaryAut p j) {x : O.T.N.F} (hx : IsWeightStable O g x)
    (hi : ∀ i, conePairing x (O.G' (basisImage g i)) = 0) (c : ℝ≥0) :
    radialNorm (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * windowLogWidth η) + radialNorm x ^ 2 := by
  rw [radial_norm_sq_box, radial_norm_smul, mul_pow, two_lifted_basis_norm_sq O h hG g, cone_pairing_smul_right,
    (pairInput O h hG g).line_pairing_direction_and_compat hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem weighted_projective_line_pairing_up_zero (g : PrimePowerFinitaryAut p j) (i : ℕ) (s) : conePairing (O.Z.F γ (line_form_degree_bound g s)) (O.G' (basisImage g i)) = 0 := by
  have k := O.weighted_line_compatible_with_erase h hG hq.filtrationEntropyProfile g i (reduced_projective_basis_line_ne_zero g s)
  have e : conePairing _ (O.G' (basisImage g i)) + conePairing _ (O.erasedBasisLimit g i) = 0 := (O.lifted_basis_erased_limit_opposite h hG g i).is_split_along_iff_flat_locus.1 k.1
  rw [cone_pairing_comm _ (O.erasedBasisLimit g i), k.2] at e; linarith

/-- Two projective lifts are shear matched, and their image is the convolution of the two weighted lines with the scaled base. -/
theorem two_lifts_projective_pair_formula (hq' : O.Lift ϱ γ' q') (g : PrimePowerFinitaryAut p j) (s) :
    IsEventuallyShearMatched G g (twoCoordinateWeights ϱ) (projectiveBasisFiltrationPair q q' g s) ∧
    O.gradedTarget (projectiveBasisFiltrationPair q q' g s) = O.Z.F γ (line_form_degree_bound g s) ⊞₂ O.Z.F γ' (line_form_degree_bound g (otherProjectivePoint s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hl, hc, hlr, hcr, hs⟩ := exists_projective_basis_change g s
  have node_prime_approx : projectiveBasisFiltrationPair q q' g s = q (evalEvenResidueVector (basisImage g' 0)) ⊞₂ q' (evalEvenResidueVector (basisImage g' 1)) := by
    simp only [projectiveBasisFiltrationPair, indexedStep, hl, hc]
  have hd₀ : reduceFinsuppModPrime (basisImage g' 0) ≠ 0 := hlr ▸ reduced_projective_basis_line_ne_zero g s
  have hd₁ : reduceFinsuppModPrime (basisImage g' 1) ≠ 0 := hcr ▸ reduced_projective_basis_line_ne_zero g (otherProjectivePoint s)
  have hWitnessMembership := hq.lift_eventually_shear_matched h hG g' 0
  have hu₁ := hq'.lift_eventually_shear_matched h hG g' 1
  refine ⟨node_prime_approx ▸ IsEventuallyShearMatched.congr h hG (hWitnessMembership.box h hG hu₁)
    (constant_weight_models_eq_of_span_eq h hG g' g {0, 1} {0, 1} hs ϱ _ _ (fun i => by rcases i with _ | _ | i <;> simp) fun i => by rcases i with _ | _ | i <;> simp), ?_⟩
  rw [node_prime_approx, O.embedding_box_on_matched_closure h hG hWitnessMembership.stepBoxUnion_mem_sublattice hu₁.stepBoxUnion_mem_sublattice, hq.embed_lift_eval_eq_up_box_line h hG hd₀, hq'.embed_lift_eval_eq_up_box_line h hG hd₁,
    (pairInput O h hG g').box_interchange_of_pairing_representers (weighted_line_compatible_with_basis_pair O h hG g' hq.filtrationEntropyProfile hd₀) (weighted_line_compatible_with_basis_pair O h hG g' hq'.filtrationEntropyProfile hd₁),
    hlr, hcr]
  congr 2
  simp only [V']
  have u := fun (g : PrimePowerFinitaryAut p j) i => (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g i).stepBoxUnion_mem_sublattice
  rw [← O.embedding_box_on_matched_closure h hG (u g' 0) (u g' 1), ← O.embedding_box_on_matched_closure h hG (u g 0) (u g 1),
    hl, hc]
  have key := Le.closed_under_nsmul (up_filtration_equivariant h hG) (up_filtration_equivariant h hG)
    (IsDiscriminantCoprimePrime.up_filtration_properties h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [projectiveLinearDigit, projectiveComplementDigit]; rw [cone_box_comm]
  | coe s =>
    simp only [projectiveLinearDigit, projectiveComplementDigit]
    simpa only [nsmul_eq_mul] using congrArg O.gradedTarget (key s.val (even_basis_first_pair_uniform g))

/-- The lift paired with a base complement is shear matched, and its image splits into a weighted line and the scaled two coordinate base. -/
theorem lift_with_base_projective_pair_formula (g : PrimePowerFinitaryAut p j) (s) :
    IsEventuallyShearMatched G g (twoCoordinateWeights ϱ) (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.gradedTarget (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (line_form_degree_bound g s) ⊞₂ ϱ • V' O g := by
  have key := two_lifts_projective_pair_formula h hG hq (O.scaled_up_is_zero_weight_lift h hG ϱ) g s
  rwa [realization_zero_test_function O.Z (reduced_projective_basis_line_ne_zero g _), box_zero_right] at key

/-- The lifted plane convolution belongs to the matched closure, and its embedded image splits into the weighted plane and a scaled basis term. -/
theorem lift_plane_mem_and_embedding_formula (g : PrimePowerFinitaryAut p j) (C : Finset (OnePoint (ZMod p))) (s) :
    realPlaceFourierKernel p C (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g) s ∈ shearMatchedClosure G g ∧
    O.gradedTarget (realPlaceFourierKernel p C (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g) s) =
      fiberField O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (lift_with_base_projective_pair_formula h hG hq g v).1
  refine ⟨(IsEventuallyShearMatched.evaluationFiber h hG C mem s).stepBoxUnion_mem_sublattice, ?_⟩
  show O.T.gradedTarget.actOnFiltration2 (realPlaceFourierKernel p C _ s) = _
  rw [embedding_preserves_plane_convolution h hG O.T C mem s, fiber_congr_on_finset C s (fun v _ => (lift_with_base_projective_pair_formula h hG hq g v).2)]
  exact (pairInput O h hG g).plane_convolution_shift_by_two_pairs (fun v _ => weighted_line_compatible_with_basis_pair O h hG g hq.filtrationEntropyProfile (reduced_projective_basis_line_ne_zero g v)) _ s

/-- The squared norm of the projective pair with a scaled base complement splits into twice the scaled base mass and the weighted line norm. -/
theorem lift_projective_pair_norm_sq (g : PrimePowerFinitaryAut p j) (s) :
    radialNorm (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * windowLogWidth η) + radialNorm (O.Z.F γ (line_form_degree_bound g s)) ^ 2 := by
  rw [← O.embedding_preserves_filtration_norm, (lift_with_base_projective_pair_formula h hG hq g s).2]
  exact two_coord_shift_norm_sq_of_orthogonal h hG g (weighted_line_compatible_with_basis_pair O h hG g hq.filtrationEntropyProfile (reduced_projective_basis_line_ne_zero g s))
    (weighted_projective_line_pairing_up_zero h hG hq g · s) ϱ

theorem norm_projective_conv_eq_energy (g : PrimePowerFinitaryAut p j) (C : Finset (OnePoint (ZMod p))) (s) :
    radialNorm (realPlaceFourierKernel p C (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * windowLogWidth η) + radialNorm (fiberField O γ g C s) ^ 2 := by
  rw [← O.embedding_preserves_filtration_norm, (lift_plane_mem_and_embedding_formula h hG hq g C s).2, two_coord_shift_norm_sq_of_orthogonal h hG g (weighted_plane_compatible_with_pair h hG hq.filtrationEntropyProfile g C s) fun i =>
    plane_pairing_zero_of_opposite_orthogonal (O.lifted_basis_erased_limit_opposite h hG g i) (fun v _ =>
      ⟨weighted_projective_line_pairing_up_zero h hG hq g i v, (cone_pairing_comm _ _).trans (O.weighted_line_compatible_with_erase h hG hq.filtrationEntropyProfile g i (reduced_projective_basis_line_ne_zero g v)).2⟩) s]
  push_cast; ring

/-- The distance from a lifted plane convolution to the scaled directional lift equals the corresponding special fiber distance. -/
theorem lift_plane_dist_eq_special_fiber_dist (g : PrimePowerFinitaryAut p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (realPlaceFourierKernel p C (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (fiberField O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (line_form_degree_bound g s)) := by
  rw [← O.embedding_dist_eq_on_matched_closure h hG (lift_plane_mem_and_embedding_formula h hG hq g C s).1
      ((shear_matched_closure_is_closed_cone h hG g).1.smul _ _ (lift_with_base_projective_pair_formula h hG hq g s).1.stepBoxUnion_mem_sublattice), (lift_plane_mem_and_embedding_formula h hG hq g C s).2,
    O.embedding_preserves_nnreal_smul, (lift_with_base_projective_pair_formula h hG hq g s).2, smul_box_distrib (C.card : ℝ≥0), smul_smul,
    ← O.Z.vector_smul_invariant hq.filtrationEntropyProfile _ (reduced_projective_basis_line_ne_zero g s)]
  exact (pairInput O h hG g).dist_box_le_sum_dist (weighted_plane_compatible_with_pair h hG hq.filtrationEntropyProfile g C s)
    (weighted_line_compatible_with_basis_pair O h hG g (hq.smul h hG (C.card : ℝ≥0)).filtrationEntropyProfile (reduced_projective_basis_line_ne_zero g s)) _

end

/-- Interpolates between the base lift and a successor filtration by convolution with complementary coefficients. -/
abbrev interpolateSuccessorFiltration (G : PrimePowerFiltration W j) (G' : PrimePowerFiltration W (j + 1)) (α : ℝ≥0) : PrimePowerFiltration W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
/-- A scaled window weight satisfies the two line split inequalities and gives explicit formulas for the component weights. -/
private theorem scaled_window_weight_split_values (h : FlatLocus p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (windowLogWidth η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (scaledWeightSubSlope k γ μ : ℝ) = (k * α * lo η l - μ) * windowIndicator η l μ ∧
      (slopeOnWeightSupport γ μ : ℝ) = μ * windowIndicator η l μ := by
  have hWindowLowerEndpointPos := lower_endpoint_pos_and_le_upper h
  by_cases hw : μ ∈ truncateAtLevel η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (windowLogWidth η) := window_hi_eq_lo_mul_exp_mass h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk hWindowLowerEndpointPos.le]
    have h0 := hWindowLowerEndpointPos.trans hw.1
    have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
    rw [show (scaledWeightSubSlope k γ μ : ℝ) = k * γ μ - μ by simp [scaledWeightSubSlope, NNReal.coe_sub le, h0.le],
      show (slopeOnWeightSupport γ μ : ℝ) = μ by simp [slopeOnWeightSupport, h0.le, show γ μ ≠ 0 from fun e => by simp [e] at two; linarith], hγ, window_indicator_eq_one_of_mem hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [window_indicator_eq_zero_of_not_mem hw] using e μ
    simp [z, scaledWeightSubSlope, slopeOnWeightSupport, window_indicator_eq_zero_of_not_mem hw]

private theorem normalized_window_slope_error_le (h : FlatLocus p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * windowIndicator η l μ| ≤ η / k * windowIndicator η l μ := by
  by_cases hw : μ ∈ truncateAtLevel η l
  · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one]
    have hWindowLowerEndpointPos := lower_endpoint_pos_and_le_upper h
    have up : μ ≤ (1 + η) * lo η l := by
      refine hw.2.le.trans ?_
      rw [window_hi_eq_lo_mul_exp_mass h, mul_comm (1 + η)]
      exact mul_le_mul_of_nonneg_left h.window_log_width_bounds.2.2 hWindowLowerEndpointPos.le
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div hWindowLowerEndpointPos).2 hw.1.le, h.width_pos],
      by linarith [(div_le_iff₀ hWindowLowerEndpointPos).2 up]⟩) hk.le
  · simp [window_indicator_eq_zero_of_not_mem hw]

variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem interpolated_filtration_is_window_lift {G' : PrimePowerFiltration W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) (interpolateSuccessorFiltration G G' α) := by
  have hb := ((O.up_is_zero_weight_lift h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

end Shukta.DigitFiltrations.ProjectiveLiftEstimates
namespace Shukta.DigitFiltrations.SuccessorFiltrationRealization
open MetricCone CompleteCAT0Space ProjectiveLiftEstimates
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)

variable {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltration W (j + 1)}

include h hG

/-- The projective lift pair matches the two coordinate model and embeds as the weighted line convolved with the scaled basis pair. -/
theorem Lift.lift_projective_pair_matched_and_split (hq : O.Lift ϱ γ q) (g : PrimePowerFinitaryAut p j) (s) :
    IsEventuallyShearMatched G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (indexedStep q (fun E => ϱ • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) s) ∧
    O.gradedTarget (indexedStep q (fun E => ϱ • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) s) =
      O.Z.F γ (projectiveLineVector p (reduceFinsuppModPrime (basisImage g 0)) (reduceFinsuppModPrime (basisImage g 1)) s) ⊞₂
        ϱ • (O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)) :=
  lift_with_base_projective_pair_formula h hG hq g s

theorem Lift.embedding_preserves_plane_convolution (hq : O.Lift ϱ γ q) (g : PrimePowerFinitaryAut p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.gradedTarget (realPlaceFourierKernel p C (indexedStep q (fun E => ϱ • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)) ⊞₂
        realPlaceFourierKernel p C (fun v => O.Z.F γ (projectiveLineVector p (reduceFinsuppModPrime (basisImage g 0)) (reduceFinsuppModPrime (basisImage g 1)) v)) s := by
  rw [cone_box_comm]
  exact (lift_plane_mem_and_embedding_formula h hG hq g C s).2

variable {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem rename_lift_pair_eq_standard (hq : O.Lift ϱ γ q) {σ : DigitRenamingGroup} (h1 : renameDigits σ E₁ = evalEvenResidueVector (basisImage 1 0))
    (h2 : renameDigits σ E₂ = evalEvenResidueVector (basisImage 1 1)) (v) :
    σ • indexedStep q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [rename_projective_filtration_pair hq.is_equivariant_replication_family.eqv (scaled_up_is_zero_weight_lift h hG O ϱ).is_equivariant_replication_family.eqv hE σ v, h1, h2]

/-- Projective convolution distributes over a lifted plane family and filtrations fixed by an input independent of the underlying pair. -/
theorem Lift.lift_plane_convolution_box_indep (hq : O.Lift ϱ γ q) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, IsFixedOverVariable Z (y v)) (s) :
    realPlaceFourierKernel p C (fun v => indexedStep q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      realPlaceFourierKernel p C (indexedStep q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ realPlaceFourierKernel p C y s := by
  obtain ⟨σ, h1, h2, I, hI, hRenamedInputOffResidue⟩ := exists_pair_renaming_indep_off_residue hE integerNodeProjectiveConv
  have hoff : ∀ v ∈ C, HasSupportOffResidueCoordinates p j (σ • y v) := fun v statusFlagWeight =>
    ⟨I, IsFixedOverVariable.fixed_off_of_depends_on (IsFixedOverVariable.smul (hy v statusFlagWeight) σ) hI, hRenamedInputOffResidue⟩
  apply MulAction.injective σ
  dsimp only
  rw [smul_fiber_eq_fiber_smul, smul_box_eq, smul_fiber_eq_fiber_smul, smul_fiber_eq_fiber_smul]
  simp only [smul_box_eq, rename_lift_pair_eq_standard h hG hE hq h1 h2]
  have T := pairInput O h hG 1
  have hVectorComponentCompatibility := fun v => weighted_line_compatible_with_basis_pair O h hG 1 hq.filtrationEntropyProfile (reduced_projective_basis_line_ne_zero (1 : PrimePowerFinitaryAut p j) v)
  have hFiltrationCompatibility : ∀ v ∈ C, IsWeightStable O 1 (O.gradedTarget (σ • y v)) := fun v hv =>
    ⟨(O.lifted_basis_erased_limit_opposite h hG 1 0).is_split_along_iff_flat_locus.1 ((O.erased_limit_opposite_with_outside h hG 1 0).2 _ (HasSupportOffResidueCoordinates.complCoordPartition (hoff v hv) 0)).1,
      (O.lifted_basis_erased_limit_opposite h hG 1 1).is_split_along_iff_flat_locus.1 ((O.erased_limit_opposite_with_outside h hG 1 1).2 _ (HasSupportOffResidueCoordinates.complCoordPartition (hoff v hv) 1)).1⟩
  have hParallelToSecondPair := fun v (_ : v ∈ C) => (lift_with_base_projective_pair_formula h hG hq 1 v).1
  have my := fun v statusFlagWeight => eventually_shear_matched_off_residue h hG 1 (hoff v statusFlagWeight)
  have hPointwiseBoxMatched := fun v statusFlagWeight => (hParallelToSecondPair v statusFlagWeight).box h hG (my v statusFlagWeight)
  have e : ∀ v ∈ C, O.gradedTarget (projectiveBasisFiltrationPair q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ (σ • y v)) =
      (O.Z.F γ (line_form_degree_bound 1 v) ⊞₂ O.gradedTarget ((σ • y v))) ⊞₂ ϱ • V' O 1 := fun v statusFlagWeight => by
    rw [O.embedding_box_on_matched_closure h hG (hParallelToSecondPair v statusFlagWeight).stepBoxUnion_mem_sublattice (my v statusFlagWeight).stepBoxUnion_mem_sublattice, (lift_with_base_projective_pair_formula h hG hq 1 v).2,
      cone_box_comm _ (O.gradedTarget ((σ • y v))), ← T.box_assoc_on_compatible_points (hFiltrationCompatibility v statusFlagWeight) (hVectorComponentCompatibility v), cone_box_comm (O.gradedTarget ((σ • y v)))]
  have fx := IsEventuallyShearMatched.evaluationFiber h hG C hParallelToSecondPair s
  have hLeftFiltrationGenerated := IsEventuallyShearMatched.evaluationFiber h hG C my s
  refine O.embedding_inj_on_matched_closure h hG (IsEventuallyShearMatched.evaluationFiber h hG C hPointwiseBoxMatched s).stepBoxUnion_mem_sublattice (fx.box h hG hLeftFiltrationGenerated).stepBoxUnion_mem_sublattice ?_
  rw [O.embedding_box_on_matched_closure h hG fx.stepBoxUnion_mem_sublattice hLeftFiltrationGenerated.stepBoxUnion_mem_sublattice, (lift_plane_mem_and_embedding_formula h hG hq 1 C s).2]
  change O.T.gradedTarget.actOnFiltration2 _ = _ ⊞₂ O.T.gradedTarget.actOnFiltration2 _
  rw [DigitFiltrations.embedding_preserves_plane_convolution h hG O.T C hPointwiseBoxMatched s, DigitFiltrations.embedding_preserves_plane_convolution h hG O.T C my s, ProjectiveLiftEstimates.fiber_congr_on_finset C s e]
  show _ = _ ⊞₂ realPlaceFourierKernel p C (fun v => O.gradedTarget ((σ • y v))) s
  rw [T.plane_convolution_shift_by_two_pairs (z := fun v => O.Z.F γ (line_form_degree_bound 1 v) ⊞₂ O.gradedTarget ((σ • y v)))
      (fun v statusFlagWeight => T.joint_opposite_compatible_box (hVectorComponentCompatibility v) (hFiltrationCompatibility v statusFlagWeight)),
    (O.Z.fiber_line_box_eq_box_fibers (basis_coordinates_independent 1) hq.filtrationEntropyProfile C _ (fun v statusFlagWeight => O.embedded_off_residue_is_negligible h hG (hoff v statusFlagWeight)) s).1]
  exact ((congrArg (· ⊞₂ _) (cone_box_comm _ _)).trans
    (T.box_assoc_on_compatible_points (T.joint_opposite_compatible_plane_conv hFiltrationCompatibility s) (weighted_plane_compatible_with_pair h hG hq.filtrationEntropyProfile 1 C s) _)).trans (cone_box_comm _ _)

/-- A plane with at least three directions omitting the evaluation point is equivalent to the weighted endpoint model and remains nonnegative under truncation shifts. -/
theorem Lift.lift_plane_equiv_endpoint_model (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    IsReductionCompatible (frameTruncationSum W (j + 1) ![E₁, E₂]) (realPlaceFourierKernel p C (indexedStep q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • pairWindowBaseFiltration D η l j E₁ E₂ ⊞₂
        endpointDigitPlaneConvolution D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, IsNonpositiveOnFixedPoints (realPlaceFourierKernel p C (indexedStep q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • frameTruncationSum W (j + 1) ![E₁, E₂]) := by
  have hy := scaled_up_is_zero_weight_lift h hG O ϱ
  refine (plane_norm_bound_and_equality_case h hq.filtrationEntropyProfile hq.is_equivariant_replication_family.eqv hy.is_equivariant_replication_family.eqv hq.tendsto_of_approximation hy.tendsto_of_approximation hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := ProjectiveLiftEstimates.exists_renaming_of_fiber_card_eq hE
  have hc := (exists_fiber_norm_density C).choose_spec.2.2 _ O.Z _ _
    (basis_coordinates_independent (1 : PrimePowerFinitaryAut p j)) γ hq.filtrationEntropyProfile s
  rw [slopeMeasure O h hG] at hc
  rw [← renaming_preserves_filtration_norm σ, smul_fiber_eq_fiber_smul, funext (rename_lift_pair_eq_standard h hG hE hq h1 h2),
    norm_projective_conv_eq_energy h hG hq 1 C s]
  congr 1
  exact hc.symm

/-- The interpolated window lift satisfies the plane estimate when the interpolation weight times the number of directions exceeds the prescribed threshold. -/
theorem Lift.interpolated_window_lift_plane_bound {G' : PrimePowerFiltration W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (windowLogWidth η) ≤ C.card * α) (s) :
    let interpolateSuccessorFiltration : ℝ≥0 → PrimePowerFiltration W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • indexedStep (interpolateSuccessorFiltration α) (G.up (j + 1)) E₁ E₂ v
    radialNorm (realPlaceFourierKernel p C x s) ^ 2 =
      C.card ^ 2 * radialNorm (x s) ^ 2 - 2 * C.card * α * lo η l * (windowUpperEndpoint η l - lo η l) +
      (windowUpperEndpoint η l ^ 2 - lo η l ^ 2) ∧
    dist (realPlaceFourierKernel p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = windowUpperEndpoint η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • realPlaceFourierKernel p C x s)
      (indexedStep (interpolateSuccessorFiltration (α - (C.card : ℝ≥0)⁻¹)) (interpolateSuccessorFiltration (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowLogWidth η) / C.card := by
  intro interpolateSuccessorFiltration c x
  obtain ⟨σ, h1, h2⟩ := ProjectiveLiftEstimates.exists_renaming_of_fiber_card_eq (j := j) hE
  have hq : O.Lift c (c • α • windowIndicator η l) fun E => c • ProjectiveLiftEstimates.interpolateSuccessorFiltration G G' α E := by
    simpa using (interpolated_filtration_is_window_lift h hG hG' hα).smul h hG c
  have hx : ∀ v, σ • x v = projectiveBasisFiltrationPair (fun E => c • ProjectiveLiftEstimates.interpolateSuccessorFiltration G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    rw [projectiveBasisFiltrationPair, ← h1, ← h2, ← rename_projective_filtration_pair hq.is_equivariant_replication_family.eqv (scaled_up_is_zero_weight_lift h hG O c).is_equivariant_replication_family.eqv hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, indexedStep, smul_box_distrib, interpolateSuccessorFiltration]
  have hH : σ • realPlaceFourierKernel p C x s = realPlaceFourierKernel p C (projectiveBasisFiltrationPair (fun E => c • ProjectiveLiftEstimates.interpolateSuccessorFiltration G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [smul_fiber_eq_fiber_smul, funext hx]
  have hWindowLowerEndpointPos := lower_endpoint_pos_and_le_upper h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ hWindowLowerEndpointPos.le
  have law := O.slopeMeasure h hG
  have d₀ := reduced_projective_basis_line_ne_zero (j := j) 1 s
  have d₁ := reduced_projective_basis_line_ne_zero (j := j) 1 (otherProjectivePoint s)
  have ind := projective_line_complement_independent (basis_coordinates_independent (j := j) 1) s
  set γ := c • α • windowIndicator η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have filtrationEntropyProfile := scaled_window_weight_split_values h hα hk eγ
  have hon : IsDigitWeight p (scaledWeightSubSlope C.card γ) := ((IsDigitWeight.const (C.card : ℝ≥0)).mul hq.filtrationEntropyProfile).subtractProfiles measurable_real_toNNReal
  have hoff : IsDigitWeight p (slopeOnWeightSupport γ) := IsDigitWeight.identityHom.nonneg_memLp_indicator (hq.filtrationEntropyProfile.1 (measurableSet_singleton 0).compl)
  have projectiveConvolution : fiberField O γ 1 C s = O.Z.F (scaledWeightSubSlope C.card γ) (line_form_degree_bound 1 s) ⊞₂ O.Z.F (slopeOnWeightSupport γ) (line_form_degree_bound 1 (otherProjectivePoint s)) := O.Z.fiber_eq_two_lines_of_weight_range (basis_coordinates_independent 1) hq.filtrationEntropyProfile C (fun μ _ => (filtrationEntropyProfile μ).1) (projective_direction_ne_complement s)
  have hComplementLineNormSq := affine_window_line_norm_sq O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(filtrationEntropyProfile μ).2.2]; ring
  have weightOffset : 0 ≤ windowLogWidth η := by linarith [h.window_log_width_bounds.1, h.width_pos]
  have hIntersectionComparison : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (windowLogWidth η)]
  have hZeroIndexInstance : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' hZeroIndexInstance]
    exact hIntersectionComparison
  have l₀ := interpolated_filtration_is_window_lift h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := interpolated_filtration_is_window_lift h hG hG' (inv.trans hα)
  refine ⟨?_, ?_, ?_⟩
  · rw [← renaming_preserves_filtration_norm σ (realPlaceFourierKernel p C x s), hH, ← renaming_preserves_filtration_norm σ (x s), hx, norm_projective_conv_eq_energy h hG hq, lift_projective_pair_norm_sq h hG hq, projectiveConvolution, radial_norm_sq_box, O.Z.pairing_F_F_eq_zero_of_independent hon hoff ind, hComplementLineNormSq,
      affine_window_line_norm_sq O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(filtrationEntropyProfile μ).2.1]; ring,
      affine_window_line_norm_sq O.Z law h d₀ hq.filtrationEntropyProfile (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [← dist_smul σ, smul_comm σ, hH, hx, lift_plane_dist_eq_special_fiber_dist h hG hq, projectiveConvolution, ← box_zero_right (O.Z.F ((C.card : ℝ≥0) • γ) (line_form_degree_bound 1 s)),
      ← realization_zero_test_function O.Z d₁, indep_line_box_dist_sq_add O.Z ind hon hoff (hq.filtrationEntropyProfile.smul _) isDigitWeight_zero, realization_zero_test_function O.Z d₁,
      ← radialNorm, hComplementLineNormSq, (dist_lifted_realization O.Z hon (hq.filtrationEntropyProfile.smul _) d₀).trans (integrable_sq_of_flat_rep O.Z law h _ 0 (-1) fun μ _ => by
        simp [(filtrationEntropyProfile μ).2.1, eγ]; ring)]
    ring
  rw [← dist_smul σ, smul_comm σ _ (realPlaceFourierKernel p C x s), hH,
    rename_projective_filtration_pair l₀.is_equivariant_replication_family.eqv l₁.is_equivariant_replication_family.eqv hE σ s, h1, h2]
  have hCellwiseCompatibility : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos hZeroIndexInstance hWindowLowerEndpointPos).ne'
  obtain ⟨mem, gradedTarget⟩ := lift_plane_mem_and_embedding_formula h hG hq 1 C s
  obtain ⟨mem', hTwoLiftImageFormula⟩ := two_lifts_projective_pair_formula h hG l₀ l₁ 1 s
  have T := pairInput O h hG 1
  rw [← (embedding_preserves_matched_geometry h hG O.T ((shear_matched_closure_is_closed_cone h hG 1).1.smul _ _ mem) mem'.stepBoxUnion_mem_sublattice).1, O.T.embedding_preserves_nnreal_smul,
    ← SuccessorFiltrationRealization.gradedTarget, ← SuccessorFiltrationRealization.gradedTarget, gradedTarget, hTwoLiftImageFormula, smul_box_distrib _ (fiberField O γ 1 C s), smul_smul,
    inv_mul_cancel₀ hCellwiseCompatibility, projectiveConvolution, smul_box_distrib, ← O.Z.vector_smul_invariant hon _ d₀, ← O.Z.vector_smul_invariant hoff _ d₁,
    T.dist_box_le_sum_dist (T.joint_opposite_compatible_box (weighted_line_compatible_with_basis_pair O h hG 1 (hon.smul _) d₀) (weighted_line_compatible_with_basis_pair O h hG 1 (hoff.smul _) d₁))
      (T.joint_opposite_compatible_box (weighted_line_compatible_with_basis_pair O h hG 1 l₀.filtrationEntropyProfile d₀) (weighted_line_compatible_with_basis_pair O h hG 1 l₁.filtrationEntropyProfile d₁))]
  have hNormalizedWidthNonnegative : 0 ≤ η / C.card := div_nonneg h.width_pos.le hZeroIndexInstance.le
  have b₀ := realization_dist_le_inf_stat O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.filtrationEntropyProfile hNormalizedWidthNonnegative fun μ _ => by
    refine (normalized_window_slope_error_le h hZeroIndexInstance μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (filtrationEntropyProfile μ).2.1]
    field_simp
    ring
  have b₁ := realization_dist_le_inf_stat O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.filtrationEntropyProfile hNormalizedWidthNonnegative fun μ _ => by
    refine (normalized_window_slope_error_le h hZeroIndexInstance μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (filtrationEntropyProfile μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.width_pos.le (Real.sqrt_nonneg _)) hZeroIndexInstance.le)).1 ?_
  rw [indep_line_box_dist_sq_add O.Z ind (hon.smul _) (hoff.smul _) l₀.filtrationEntropyProfile l₁.filtrationEntropyProfile]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt weightOffset, Real.sq_sqrt (by linarith)]
  ring

end Shukta.DigitFiltrations.SuccessorFiltrationRealization
namespace Shukta.DigitFiltrations.FiniteDigitModels

open MetricCone CompleteCAT0Space DigitProbabilityLemmas

section

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type}

private theorem fold_box_eq_of_single_support [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.nodup_cons, List.map_cons, List.foldr_cons, List.mem_cons] at hl ⊢
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · simp [hu b List.mem_cons_self hb, Ne.symm hb]

theorem finset_box_fold_congr_on {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    finsetBoxFold s u = finsetBoxFold s v := by
  unfold finsetBoxFold
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem convolution_pair_of_ne [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    finsetBoxFold {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold finsetBoxFold
  match ({a, b} : Finset σ).toList, hlen, ({a, b} : Finset σ).nodup_toList, hmem with
  | [x, y], _, hnd, hmem =>
    rcases (hmem x).1 (by simp) with rfl | rfl <;> rcases (hmem y).1 (by simp) with rfl | rfl <;> simp_all [cone_box_comm]

theorem finset_box_fold_split_two (u : Fin 2 → X) : finsetBoxFold Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact convolution_pair_of_ne (by decide) u

theorem filtration_convolution_eq_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : finsetBoxFold s u = 0 := by
  rw [finset_box_fold_congr_on (v := fun _ => 0) h, finsetBoxFold]
  induction s.toList <;> simp_all [box_zero_right]

theorem finset_box_fold_eq_of_unique_nonzero {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : finsetBoxFold s u = u a := by
  classical
  rw [finsetBoxFold, fold_box_eq_of_single_support s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem IsFlatSubcone.flat_box_interchange {𝒦 : Set X} (h : IsFlatSubcone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.box_assoc_on_compatible_points ha hb (h.box c hc d hd), ← h.box_assoc_on_compatible_points hb hc hd, cone_box_comm b c,
    h.box_assoc_on_compatible_points hc hb hd, ← h.box_assoc_on_compatible_points ha hc (h.box b hb d hd)]

theorem finset_box_fold_pointwise_box {𝒦 : Set X} (h : IsFlatSubcone 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (statusFlagWeight : ∀ i ∈ s, v i ∈ 𝒦) :
    finsetBoxFold s u ⊞₂ finsetBoxFold s v = finsetBoxFold s fun i => u i ⊞₂ v i := by
  classical
  have hc : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [finsetBoxFold, box_zero_right]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [finset_box_fold_insert_of_mem_cone h ha hu, finset_box_fold_insert_of_mem_cone h ha statusFlagWeight,
      finset_box_fold_insert_of_mem_cone h ha fun i hi => h.box _ (hu i hi) _ (statusFlagWeight i hi),
      IsFlatSubcone.flat_box_interchange h (hu a ha') (hc.finsetBoxFold (hs hu)) (statusFlagWeight a ha') (hc.finsetBoxFold (hs statusFlagWeight)),
      ih (hs hu) (hs statusFlagWeight)]

theorem pairing_left_box (ξ x : X) : conePairing ξ (x ⊞₂ ξ) = conePairing ξ x + radialNorm ξ ^ 2 := by
  rw [cone_box_comm, conePairing, radial_norm_sq_box, dist_left_box_eq_radial_norm]
  ring

theorem box_orthogonal_to_opposite_pair {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : conePairing x n = 0 ∧ conePairing x n' = 0)
    (hy : conePairing y n = 0 ∧ conePairing y n' = 0) : conePairing (x ⊞₂ y) n = 0 ∧ conePairing (x ⊞₂ y) n' = 0 := by
  have e1 := pairing_sum_le_pairing_box n x y; have e2 := pairing_sum_le_pairing_box n' x y; have hFirstDerivedBound := pairing_sum_le_pairing_box (x ⊞₂ y) n n'
  rw [h, cone_pairing_zero_right] at hFirstDerivedBound
  simp only [cone_pairing_comm n, cone_pairing_comm n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem average_norm_mul_count_le_iterated_box (u : ℕ → X) (N : ℕ) : (N + 1) * radialNorm (localSubspaceOrderHom u N) ≤ radialNorm (iteratedBoxSum u (N + 1)) := by
  have self := (weighted_barycenter_pairing_bounds _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * conePairing (u i) (localSubspaceOrderHom u N) = radialNorm (localSubspaceOrderHom u N) ^ 2 at self
  have up := (sum_pairing_le_iterated_box_pairing (localSubspaceOrderHom u N) u (N + 1)).trans ((le_abs_self _).trans (abs_cone_pairing_le_mul_norm _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [cone_pairing_comm (localSubspaceOrderHom u N), self] at up
  nlinarith [radial_norm_nonneg (iteratedBoxSum u (N + 1)), radial_norm_nonneg (localSubspaceOrderHom u N)]

/-- Averaging equally normed pairwise orthogonal shifts gives the stated bounds on the average squared norm and its squared distance to the center. -/
theorem orthogonal_shift_average_bounds {ξ : X} {P N : ℕ → X} (opposite_pairs : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, conePairing ξ (N i) = 0 ∧ conePairing ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → conePairing (N i') (N i) = 0 ∧ conePairing (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, radialNorm (N i) ^ 2 = C) (n : ℕ) :
    radialNorm (localSubspaceOrderHom (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ radialNorm ξ ^ 2 + C / (n + 1) ∧
      dist (localSubspaceOrderHom (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, conePairing x (N i) = 0 ∧ conePairing x (P i) = 0 → MetricCone.FlatLocus (N i) (P i) x := fun hx => by
    simp [MetricCone.FlatLocus, hx]
  have step : ∀ m, (∀ i, m ≤ i → conePairing (iteratedBoxSum w m) (N i) = 0 ∧ conePairing (iteratedBoxSum w m) (P i) = 0) ∧
      conePairing ξ (iteratedBoxSum w m) = m * radialNorm ξ ^ 2 ∧ radialNorm (iteratedBoxSum w m) ^ 2 = m ^ 2 * radialNorm ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [iteratedBoxSum]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := box_orthogonal_to_opposite_pair (opposite_pairs m) (o m le_rfl) (hξ m)
      have e : iteratedBoxSum w (m + 1) = iteratedBoxSum w m ⊞₂ ξ ⊞₂ N m := by
        rw [iteratedBoxSum, hw, FlatLocus.box_assoc_on_compatible_points (opposite_pairs m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact box_orthogonal_to_opposite_pair (opposite_pairs i) (box_orthogonal_to_opposite_pair (opposite_pairs i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, FlatLocus.pairing_sum_le_pairing_box (opposite_pairs m) (par q) (par (hξ m)), pairing_left_box, (hξ m).1, radial_norm_sq_box,
        radial_norm_sq_box, q.1, hC, cone_pairing_comm _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : radialNorm (localSubspaceOrderHom w n) ^ 2 ≤ radialNorm ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (radial_norm_nonneg _)) (average_norm_mul_count_le_iterated_box w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (uniform_barycenter_properties w n).1 ξ
  have hPointwiseSpecializationBound : ∀ i, conePairing (w i) ξ = radialNorm ξ ^ 2 := fun i => by
    show conePairing (ξ ⊞₂ N i) ξ = _
    rw [cone_pairing_comm, cone_box_comm, pairing_left_box, (hξ i).1, zero_add]
  simp only [hPointwiseSpecializationBound, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [dist_sq_eq_norm_sq_sub_pairing]; linarith⟩

theorem filtration_average_congr_prefix {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : localSubspaceOrderHom u N = localSubspaceOrderHom v N := by
  have := (uniform_barycenter_properties u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end

section

variable {K : Type} [Field K] {M M' : RankedSubspaceSystem.{0} K}

theorem compatible_of_opposite_pair_member {a a' x : M.F} (h : ValuedFiltration.IsOppositeFiltration a a') (hx : ValuedFiltration.IsSplitAlongFiltration a a' x) :
    MetricCone.FlatLocus a a' x :=
  h.is_split_along_iff_flat_locus.1 hx

theorem opposite_compatible_set_is_cone {a a' : M.F} (h : ValuedFiltration.IsOppositeFiltration a a') : IsBoxCone {x | ValuedFiltration.IsSplitAlongFiltration a a' x} :=
  ⟨by simpa using h.is_split_along_smul h.is_split_along_opposite_left 0, fun c x hx => h.is_split_along_smul hx c,
    fun x hx y hy => h.is_split_along_box hx hy⟩

theorem relative_equiv_refl (Ξ x : M.F) : IsReductionCompatible Ξ x x :=
  ray_equiv_of_common_shift_eq (t := 0) rfl

theorem relative_equiv_symm {Ξ x y : M.F} (h : IsReductionCompatible Ξ x y) : IsReductionCompatible Ξ y x :=
  (ray_dist_comm Ξ y x).trans h

theorem relative_equiv_trans {Ξ x y z : M.F} (h : IsReductionCompatible Ξ x y) (h' : IsReductionCompatible Ξ y z) : IsReductionCompatible Ξ x z := by
  unfold IsReductionCompatible at *; linarith [ray_dist_triangle Ξ x y z, ray_dist_nonneg Ξ x z]

theorem relative_equiv_nnreal_smul {Ξ x y : M.F} (h : IsReductionCompatible Ξ x y) (c : ℝ≥0) : IsReductionCompatible Ξ (c • x) (c • y) := by
  unfold IsReductionCompatible at *; simp [ray_dist_smul, h]

theorem relative_dist_le_of_shifted_dist_le {Ξ x y : M.F} {oppositeFiltration x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • oppositeFiltration) (y' ⊞₂ t • oppositeFiltration)) :
    commonRayDistance Ξ x y ≤ commonRayDistance oppositeFiltration x' y' := by
  unfold commonRayDistance
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

variable {W : FilteredSubspaceSystem K} {Γ Δ : Type}

theorem standard_block_on_iff_supported {I : Finset RichIndex} {y : W.M.F} : (DigitBlock.replicatedSupport I).IsFinitelySupportedSubspace y ↔ IsFixedOffCoordinates I y := by
  simp [DigitBlock.IsFinitelySupportedSubspace, DigitBlock.replicatedSupport]

theorem standard_block_outside_iff {I : Finset RichIndex} {y : W.M.F} : (DigitBlock.replicatedSupport I).IsOffDivisor W y ↔ IsGeneratedAwayFiltration W I y := by
  simp [DigitBlock.IsOffDivisor, DigitBlock.replicatedSupport]

theorem standard_block_neg_eq_coord_complement (I : Finset RichIndex) : (DigitBlock.replicatedSupport I).negateInput W = digitSupportComplement W I := by
  simp [DigitBlock.negateInput, DigitBlock.replicatedSupport]

theorem disjoint_renamed_subblocks (g : DigitRenamingGroup) {I J : Finset RichIndex} (h : Disjoint I J) :
    (DigitBlock.mk g (I ∪ J)).IsSplitCodimOne ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smul_eq_self_of_block_fiber_preserving {X : Type} [MulAction DigitRenamingGroup X] {B : DigitBlock} {y : X} (hy : B.IsFinitelySupportedSubspace y) {γ : DigitRenamingGroup}
    (h₁ : ∀ ω, B.quadraticEnergyBound (γ.1 ω) ω) (h₂ : ∀ a b, B.offBlockSetoid a b → B.offBlockSetoid (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := (B.g⁻¹ * γ * B.g).2
  have reindexSubspace : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (shift_scale_tendsto_atTop.1 ω) ⟨n.1, fun shift_scale_tendsto_atTop => n.2 (Finset.mem_sdiff.2 ⟨shift_scale_tendsto_atTop, hn⟩)⟩
    · obtain ⟨hIndexInMovedBlock, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : DigitSampleSpace := fun m => if m ∈ B.I then ω' m else ω m
      exact (congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩).trans (congrFun (shift_scale_tendsto_atTop.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, hIndexInMovedBlock⟩)
  have := hy _ _ reindexSubspace Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

theorem uniform_comp_bijective [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    IsLocallyUniform (f ∘ E) :=
  h.comp (equal_fiber_sizes_of_equiv (Equiv.ofBijective f hf))
theorem determined_by_of_comp (Z : DigitSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (f ∘ Z) Z :=
  DigitProbabilityLemmas.determined_by_of_comp Z f
theorem determined_by_pair_left (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z (commonRefinement Z Z') :=
  DigitProbabilityLemmas.determined_by_pair_left Z Z'
theorem determined_by_pair_right (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z' (commonRefinement Z Z') :=
  DigitProbabilityLemmas.determined_by_pair_right Z Z'
theorem block_support_of_input_fixed {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) {y : W.M.F} (hy : IsFixedOverVariable Z y) : B.IsFinitelySupportedSubspace y :=
  hy.on h.ge
structure DigitFiltrationRelations [Fintype Γ] (I : Finset RichIndex) (e : DigitSampleSpace → Γ) : Prop where
  unitIntervalMeasure : IsLocallyUniform e
  is : (DigitBlock.replicatedSupport I).Is e

namespace DigitFiltrationRelations
variable [Fintype Γ] [Fintype Δ] {I J : Finset RichIndex} {e : DigitSampleSpace → Γ} {w : DigitSampleSpace → Δ}
theorem dependsOn_of_digit_relation (h : DigitFiltrationRelations I e) : DependsOn e (I : Set RichIndex) :=
  depends_on_of_realizes_base_block h.is
theorem indep_generated_of_disjoint_supports (h : DigitFiltrationRelations I e) (h' : DigitFiltrationRelations J w) (hd : Disjoint I J) : Indep e w :=
  indep_of_disjoint_coordinate_support h.dependsOn_of_digit_relation h'.dependsOn_of_digit_relation hd
theorem commonRefinement (h : DigitFiltrationRelations I e) (h' : DigitFiltrationRelations J w) (hd : Disjoint I J) : DigitFiltrationRelations (I ∪ J) (commonRefinement e w) :=
  ⟨locally_uniform_pair_iff.2 ⟨h.unitIntervalMeasure, h'.unitIntervalMeasure, h.indep_generated_of_disjoint_supports h' hd⟩, by
    rw [realizes_base_block_iff_ker_eq, ker_joint_eq_inf, realizes_base_block_iff_ker_eq.1 h.is,
      realizes_base_block_iff_ker_eq.1 h'.is, coordinate_setoid_union_eq_inf]⟩
theorem digit_relation_comp_bijective (h : DigitFiltrationRelations I e) {f : Γ → Δ} (hf : Function.Bijective f) : DigitFiltrationRelations I (f ∘ e) :=
  ⟨uniform_comp_bijective h.unitIntervalMeasure hf, by rw [DigitBlock.Is, ← h.is]; exact Setoid.ext fun _ _ => hf.injective.eq_iff⟩
theorem fixed_off_of_depends_on (h : DigitFiltrationRelations I e) {y : W.M.F} (hy : IsFixedOverVariable e y) : IsFixedOffCoordinates I y :=
  hy.fixed_off_of_depends_on h.dependsOn_of_digit_relation
theorem complement_eq_partition_box_union (h' : DigitFiltrationRelations J w) (hd : Disjoint I J) : digitSupportComplement W I = kernelPartitionFiltration W w ⊞₂ digitSupportComplement W (I ∪ J) := by
  rw [Shukta.DigitFiltrations.complement_eq_partition_box_union hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [realizes_base_block_iff_ker_eq.1 h'.is]
  rfl
end DigitFiltrationRelations

private theorem block_realizes_of_rename_input_fixed {S : Finset RichIndex} {z : DigitSampleSpace → Γ} (hz : (DigitBlock.replicatedSupport S).Is z) {g : DigitRenamingGroup}
    (hg : renameDigits g z = z) : (DigitBlock.mk g S).Is z := by
  show Setoid.ker z = ConstraintTerm.move g.1 (coordPartition S)
  rw [← realizes_base_block_iff_ker_eq.1 hz, ← ker_rename_digits, hg]

/-- The complement of a renamed subblock splits into the full filtration of the transported complementary input and the original block complement. -/
private theorem renamed_subblock_complement_split [Fintype Δ] {S₁ S₂ S : Finset RichIndex} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : DigitRenamingGroup} (hg : Renaming g.1 S) {z : DigitSampleSpace → Δ} (hz : DigitFiltrationRelations S₂ z) :
    (DigitBlock.mk g S₁).negateInput W = kernelPartitionFiltration W (renameDigits g z) ⊞₂ digitSupportComplement W S := by
  have hn : g • digitSupportComplement W S = digitSupportComplement W S :=
    (DigitBlock.block_complement_eq_of_support_eq (B := ⟨g, S⟩) (B' := DigitBlock.replicatedSupport S) hg.renaming_fixes_coord_and_compl.2).trans (one_smul _ _)
  show g • digitSupportComplement W S₁ = _
  rw [hz.complement_eq_partition_box_union hd, hS, smul_box_eq, smul_partitionFiltration g hz.unitIntervalMeasure.1, hn]

private theorem substitutionPullback [Fintype Δ] {S : Finset RichIndex} {Z : DigitSampleSpace → Δ} (h : DigitFiltrationRelations S Z) (F : Δ ≃ Δ) :
    ∃ g : DigitRenamingGroup, Renaming g.1 S ∧ renameDigits g Z = F ∘ Z :=
  DigitFiltrations.conj h.dependsOn_of_digit_relation (depends_on_of_determined_by h.dependsOn_of_digit_relation (DigitProbabilityLemmas.determined_by_of_comp Z F))
    (same_law_of_locally_uniform h.unitIntervalMeasure (h.unitIntervalMeasure.comp (equal_fiber_sizes_of_equiv F)))


variable [W.IsDense]

theorem partition_compatible_of_disjoint {B : DigitBlock} {y : W.M.F} (h : B.IsFinitelySupportedSubspace y) : MetricCone.FlatLocus (B.top W) (B.negateInput W) y :=
  (DigitBlock.opposite_pairs B).is_split_along_iff_flat_locus.1 (DigitBlock.compatible_of_block_supported h)

omit [W.IsDense] in
theorem block_complement_box_top_zero (B : DigitBlock) : B.negateInput W ⊞₂ B.top W = 0 :=
  (cone_box_comm _ _).trans (DigitBlock.opposite_pairs B)

theorem indep_box_pairing_eq_right {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : IsNonpositiveOnFixedPoints x)
    (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z' y) (hu : IsFixedOverVariable Z' u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  obtain ⟨B, hB, hB'⟩ := h.exists_lift_of_slice_tuple_mem_up
  simpa using (orthogonal_cone_box_product_formulas (show IsBoxCone (Set.range fun c : ℝ≥0 => c • x) from ⟨⟨0, zero_smul_cone_point x⟩,
    by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul_same a b x).symm⟩⟩) (DigitBlock.is_closed_cone_away_from_block B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [cone_pairing_smul_left, pairing_block_away_eq_zero hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.complCoordPartition hB') (hu.complCoordPartition hB')).2.1

theorem relative_dist_unchanged_by_disjoint_box {I J : Finset RichIndex} (hd : Disjoint J I) {Ξ disjointShiftFiltration x y : W.M.F} (hN : IsNonpositiveOnFixedPoints disjointShiftFiltration)
    (h₂ : IsFixedOffCoordinates J disjointShiftFiltration) (hOppositeFiltrations : IsFixedOffCoordinates I Ξ) (hx : IsFixedOffCoordinates I x) (hy : IsFixedOffCoordinates I y) :
    commonRayDistance (Ξ ⊞₂ disjointShiftFiltration) x y = commonRayDistance Ξ x y := by
  unfold commonRayDistance
  refine iInf_congr fun t => ?_
  have s := (fixed_off_is_closed_cone I).1.smul t _ hOppositeFiltrations
  have c := fun {z w : W.M.F} (hz : IsFixedOffCoordinates I z) (hw : IsFixedOffCoordinates I w) =>
    box_dist_assoc_of_away (B := DigitBlock.replicatedSupport J) (hN.smul t) (standard_block_on_iff_supported.2 ((fixed_off_is_closed_cone J).1.smul t _ h₂))
      (standard_block_outside_iff.2 (hz.complCoordPartition hd)) (standard_block_outside_iff.2 (hw.complCoordPartition hd))
  have key : ∀ z, IsFixedOffCoordinates I z → z ⊞₂ t • (Ξ ⊞₂ disjointShiftFiltration) = t • disjointShiftFiltration ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_box_distrib, cone_box_comm z, cone_box_comm (t • Ξ), ← (c s hz).2, cone_box_comm z]
  rw [key x hx, key y hy]; exact (c ((fixed_off_is_closed_cone I).1.box _ hx _ s) ((fixed_off_is_closed_cone I).1.box _ hy _ s)).1

theorem box_scaled_block_complement_assoc {B : DigitBlock} {x y : W.M.F} (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsFinitelySupportedSubspace y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.negateInput W) = (x ⊞₂ θ • y) ⊞₂ θ • B.negateInput W := by
  rw [smul_box_distrib]
  exact (FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero (block_complement_box_top_zero B) θ) ((partition_compatible_of_disjoint hx).symm.flat_locus_smul_directions θ)
    (((partition_compatible_of_disjoint hy).symm.smul θ).flat_locus_smul_directions θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
/-- Two regular assignments form a complementary pair when they convolve to the scaled full filtration and the first satisfies the bound and negation invariance. -/
structure IsComplementaryUniformFiltrationPair (θ : ℝ≥0) (M P : (DigitSampleSpace → Γ) → W.M.F) : Prop where
  first_assignment_regular : IsEquivariantReplicationFamily M
  scalePrimeWeight : IsEquivariantReplicationFamily P
  sum : ∀ e, IsLocallyUniform e → P e ⊞₂ M e = θ • kernelPartitionFiltration W e
  le : Le M fun e => θ • kernelPartitionFiltration W e
  neg : ∀ e, IsLocallyUniform e → M (fun ω => -e ω) = M e

/-- Convolves the full filtration of the sum input with the complement of the specified coordinate block. -/
def sumInputComplement (W : FilteredSubspaceSystem K) (I : Finset RichIndex) (e w : DigitSampleSpace → Γ) : W.M.F :=
  kernelPartitionFiltration W (fun ω => e ω + w ω) ⊞₂ digitSupportComplement W I

variable {θ : ℝ≥0} {M P : (DigitSampleSpace → Γ) → W.M.F} {I J J' : Finset RichIndex} {e w w' : DigitSampleSpace → Γ}

omit [W.IsDense] in
private theorem sum_full_supported_on_union (he : DigitFiltrationRelations I e) (hw : DigitFiltrationRelations J w) (hd : Disjoint I J) :
    IsFixedOffCoordinates (I ∪ J) (kernelPartitionFiltration W fun ω => e ω + w ω) :=
  have f := DigitProbabilityLemmas.determined_by_of_comp (commonRefinement e w) fun p : Γ × Γ => p.1 + p.2
  (he.commonRefinement hw hd).fixed_off_of_depends_on ((partitionFiltration_fixed_by_stabilizer ((he.commonRefinement hw hd).unitIntervalMeasure.1.local_of_determined_by f)).mono f)

/-- A renaming supported on three disjoint blocks and acting by the prescribed shear gives the required sum complement. -/
private theorem renamed_block_complement_eq_sum_shift (he : DigitFiltrationRelations I e) (hw : DigitFiltrationRelations J w) (hw' : DigitFiltrationRelations J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (shift_scale_tendsto_atTop : Disjoint J J') {g : DigitRenamingGroup} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : renameDigits g e = fun ω => e ω + w ω + w' ω) (hRenamingFixesThirdInput : renameDigits g w' = w') :
    (DigitBlock.mk g J).negateInput W = sumInputComplement W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', shift_scale_tendsto_atTop⟩
  rw [renamed_subblock_complement_split (Finset.disjoint_union_right.2 ⟨hd.symm, shift_scale_tendsto_atTop⟩) (by ext; simp; tauto) hg
    (he.commonRefinement hw' hd')]
  show kernelPartitionFiltration W (commonRefinement (renameDigits g e) (renameDigits g w')) ⊞₂ _ = _
  rw [ge, hRenamingFixesThirdInput, sumInputComplement, hw'.complement_eq_partition_box_union h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← FlatLocus.box_assoc_on_compatible_points (partition_and_support_complement_opposite _).symm
      (compatible_of_opposite_pair_member (partition_and_support_complement_opposite _) ((sum_full_supported_on_union he hw hd).mono ?_).pairwise_split).symm
      (compatible_of_opposite_pair_member (partition_and_support_complement_opposite _) ((hw'.fixed_off_of_depends_on (partitionFiltration_fixed_by_stabilizer hw'.unitIntervalMeasure.1)).mono ?_).pairwise_split).symm,
    ← (partition_joint_eq_box_of_indep (((he.commonRefinement hw hd).indep_generated_of_disjoint_supports hw' h₂).mono
      (DigitProbabilityLemmas.determined_by_of_comp _ fun p : Γ × Γ => p.1 + p.2) (determined_by_refl _))).1]
  · congr 1
    exact partitionFiltration_eq_of_mutual_factor (DigitProbabilityLemmas.determined_by_of_comp (commonRefinement _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [commonRefinement, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
/-- A uniform input on the first block admits a realizing block with the prescribed complement associated with an independent second input. -/
private theorem exists_sum_complement_block (he : DigitFiltrationRelations I e) (hw : DigitFiltrationRelations J w) (hd : Disjoint I J) :
    ∃ B : DigitBlock, B.Is e ∧ B.negateInput W = sumInputComplement W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := substitutionPullback (he.commonRefinement hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, block_realizes_of_rename_input_fixed he.is (congrArg (Prod.fst ∘ ·) h),
    (renamed_subblock_complement_split hd rfl hg hw).trans
      (congrArg (kernelPartitionFiltration W · ⊞₂ digitSupportComplement W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
/-- Inputs on disjoint coordinate blocks admit separate realizing blocks with the same sum complement. -/
theorem exists_common_sum_complement_blocks (he : DigitFiltrationRelations I e) (hw : DigitFiltrationRelations J w) (hd : Disjoint I J) :
    (∃ B : DigitBlock, B.Is e ∧ B.negateInput W = sumInputComplement W (I ∪ J) e w) ∧
      ∃ B : DigitBlock, B.Is w ∧ B.negateInput W = sumInputComplement W (I ∪ J) e w := by
  refine ⟨exists_sum_complement_block he hw hd, ?_⟩
  simpa only [sumInputComplement, add_comm (w _), Finset.union_comm J I] using exists_sum_complement_block (W := W) hw he hd.symm
omit [W.IsDense] in
theorem sum_complement_supported_on_union (he : DigitFiltrationRelations I e) (hw : DigitFiltrationRelations J w) (hd : Disjoint I J) :
    IsFixedOffCoordinates (I ∪ J) (sumInputComplement W (I ∪ J) e w) :=
  (fixed_off_is_closed_cone (I ∪ J)).1.box _ (sum_full_supported_on_union he hw hd) _ (realization_supported_of_input_support (IndexedPartitionFiltration.isSupported_negUnitStep le_top))
theorem IsComplementaryUniformFiltrationPair.swap (h : IsComplementaryUniformFiltrationPair θ M P) (he : DigitFiltrationRelations I e) (hw : DigitFiltrationRelations J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • sumInputComplement W (I ∪ J) e w = M w ⊞₂ θ • sumInputComplement W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.commonRefinement hw hd).unitIntervalMeasure.comp
    (equal_fiber_sizes_of_equiv (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.unitIntervalMeasure] at k
  unfold sumInputComplement
  rw [← standard_block_neg_eq_coord_complement, box_scaled_block_complement_assoc
    (standard_block_on_iff_supported.2 ((he.fixed_off_of_depends_on (h.first_assignment_regular.eqv.idempotent_fixes_image he.unitIntervalMeasure)).mono Finset.subset_union_left))
    (standard_block_on_iff_supported.2 (sum_full_supported_on_union he hw hd)), box_scaled_block_complement_assoc
    (standard_block_on_iff_supported.2 ((hw.fixed_off_of_depends_on (h.first_assignment_regular.eqv.idempotent_fixes_image hw.unitIntervalMeasure)).mono Finset.subset_union_right))
    (standard_block_on_iff_supported.2 (sum_full_supported_on_union he hw hd)), ← k]
theorem IsComplementaryUniformFiltrationPair.opposite_pairs (h : IsComplementaryUniformFiltrationPair θ M P) (hw : IsLocallyUniform w) {B : DigitBlock} (hB : B.Is w) :
    (M w ⊞₂ θ • B.negateInput W) ⊞₂ P w = 0 ∧ IsNonpositiveOnFixedPoints (M w ⊞₂ θ • B.negateInput W) ∧ B.IsFinitelySupportedSubspace (M w ⊞₂ θ • B.negateInput W) := by
  have hInducedComparison := smul_box_eq_zero_of_box_eq_zero (block_complement_box_top_zero (W := W) B) θ
  have hFirstSummandOnBlock := (h.first_assignment_regular.eqv.idempotent_fixes_image hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.negateInput W) ⊞₂ P w = 0 := by
    rw [cone_box_comm _ (P w), ← FlatLocus.box_assoc_on_compatible_points hInducedComparison
      ((partition_compatible_of_disjoint ((h.scalePrimeWeight.eqv.idempotent_fixes_image hw).on hB.ge)).symm.flat_locus_smul_directions θ) ((partition_compatible_of_disjoint hFirstSummandOnBlock).symm.flat_locus_smul_directions θ),
      h.sum w hw, ← hB.top (W := W), cone_box_comm, hInducedComparison]
  refine ⟨h₀, fun p hp => ?_,
    (block_fixed_set_is_closed_cone B).1.box _ hFirstSummandOnBlock _ ((block_fixed_set_is_closed_cone B).1.smul θ _ (DigitBlock.finitely_supported_top B).2)⟩
  simpa [h₀, cone_pairing_comm p, (h.scalePrimeWeight.replication_bound w hw).pairing_invariant_eq_zero ((h.scalePrimeWeight.eqv.idempotent_fixes_image hw).finite_support_of_local_fixedness hw.1) hp] using
    pairing_sum_le_pairing_box p (M w ⊞₂ θ • B.negateInput W) (P w)
theorem IsComplementaryUniformFiltrationPair.localSubspaceOrderHom (h : IsComplementaryUniformFiltrationPair θ M P) (he : DigitFiltrationRelations I e) {J : ℕ → Finset RichIndex} {w : ℕ → DigitSampleSpace → Γ}
    (hw : ∀ i, DigitFiltrationRelations (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (shift_scale_tendsto_atTop : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : IsFixedOverVariable e ξ) (hip : θ * conePairing ξ (kernelPartitionFiltration W e) ≤ conePairing ξ (M e)) (n : ℕ) :
    radialNorm (localSubspaceOrderHom (fun i => (ξ ⊞₂ M e) ⊞₂ θ • sumInputComplement W (I ∪ J i) e (w i)) n) ^ 2 ≤
            radialNorm ξ ^ 2 + radialNorm (P e) ^ 2 / (n + 1) ∧
      dist (localSubspaceOrderHom (fun i => (ξ ⊞₂ M e) ⊞₂ θ • sumInputComplement W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        radialNorm (P e) ^ 2 / (n + 1) := by
  have hPreservedCondition : ∀ i, (M e ⊞₂ θ • sumInputComplement W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (exists_common_sum_complement_blocks (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.opposite_pairs (hw i).unitIntervalMeasure hB).1
  have hP : ∀ i, conePairing ξ (P (w i)) = 0 := fun i => (cone_pairing_comm _ _).trans (pairing_eq_zero_of_indep
    (he.indep_generated_of_disjoint_supports (hw i) (hd i)).symm (h.scalePrimeWeight.replication_bound _ (hw i).unitIntervalMeasure) (h.scalePrimeWeight.eqv.idempotent_fixes_image (hw i).unitIntervalMeasure) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • sumInputComplement W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • sumInputComplement W (I ∪ J i) e (w i)) ∧
        0 ≤ conePairing ξ (M e ⊞₂ θ • sumInputComplement W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := exists_sum_complement_block (W := W) he (hw i) (hd i)
    have hInducedComparison := smul_box_eq_zero_of_box_eq_zero (block_complement_box_top_zero (W := W) B) θ
    have hTestCompatibleScaledComplement := (partition_compatible_of_disjoint (hξ.on hB.ge)).symm.flat_locus_smul_directions θ
    have pM := (partition_compatible_of_disjoint ((h.first_assignment_regular.eqv.idempotent_fixes_image he.unitIntervalMeasure).on hB.ge)).symm.flat_locus_smul_directions θ
    have e₁ := hTestCompatibleScaledComplement.symm
    rw [MetricCone.FlatLocus, cone_pairing_smul_right, hB.top] at e₁
    rw [← hn, FlatLocus.pairing_sum_le_pairing_box hInducedComparison pM hTestCompatibleScaledComplement]
    exact ⟨FlatLocus.box_assoc_on_compatible_points hInducedComparison hTestCompatibleScaledComplement pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine orthogonal_shift_average_bounds (P := fun i => P (w i)) hPreservedCondition (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' hi => by
      have a := hw i; have b := hw i'; have c := hd i; have d := hd i'; have s := shift_scale_tendsto_atTop i i' hi.symm
      obtain ⟨g, hg, hc⟩ := substitutionPullback ((a.commonRefinement b s).commonRefinement he (Finset.disjoint_union_left.2
        ⟨c.symm, d.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
          (Equiv.addRight p.1).trans (Equiv.addRight p.2))
      have ge : renameDigits g e = fun ω => e ω + w i ω + w i' ω := congrArg (Prod.snd ∘ ·) hc
      have r : renameDigits g (w i) = w i := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
      have r' : renameDigits g (w i') = w i' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
      rw [h.swap he a c, h.swap he b d, ← renamed_block_complement_eq_sum_shift he a b c d s hg ge r',
        ← renamed_block_complement_eq_sum_shift he b a d c s.symm (Finset.union_comm (J i) (J i') ▸ hg)
          (ge.trans (funext fun ω => add_right_comm _ _ _)) r]
      have o := h.opposite_pairs a.unitIntervalMeasure (block_realizes_of_rename_input_fixed a.is r)
      have o' := h.opposite_pairs b.unitIntervalMeasure (block_realizes_of_rename_input_fixed b.is r')
      have sp := (disjoint_renamed_subblocks g s).symm
      exact ⟨pairing_block_away_eq_zero o'.2.1 o'.2.2 (sp.generated_away_of_split_other_block o.2.2),
        pairing_block_away_eq_zero o'.2.1 o'.2.2 (sp.generated_away_of_split_other_block ((h.scalePrimeWeight.eqv.idempotent_fixes_image a.unitIntervalMeasure).on (block_realizes_of_rename_input_fixed a.is r).ge))⟩)
    (fun i => ?_) n
  · simpa [hPreservedCondition i, hP i] using pairing_sum_le_pairing_box ξ (M e ⊞₂ θ • sumInputComplement W (I ∪ J i) e (w i)) (P (w i))
  · obtain ⟨g, hg⟩ := conj' he.unitIntervalMeasure.1 (hw i).unitIntervalMeasure.1
      (same_law_of_locally_uniform he.unitIntervalMeasure (hw i).unitIntervalMeasure)
    rw [← (opposite_box_norm_pairing_dist (hPreservedCondition i)).1, ← hg, ← h.scalePrimeWeight.eqv g e he.unitIntervalMeasure, radialNorm, radialNorm,
      ← dist_smul g (P e) 0, digit_smul_zero]
end

section

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def subspaceTensorBox (x : (DigitSampleSpace → Γ) → W.M.F) (y : (DigitSampleSpace → Δ) → W.M.F) (e : DigitSampleSpace → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem uniform_product_marginals_indep {e : DigitSampleSpace → Γ × Δ} (he : IsLocallyUniform e) :
    IsLocallyUniform (Prod.fst ∘ e) ∧ IsLocallyUniform (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  locally_uniform_pair_iff.1 he

variable [W.IsDense]

theorem product_filtration_nonnegative {x : (DigitSampleSpace → Γ) → W.M.F} {y : (DigitSampleSpace → Δ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y)
    {e : DigitSampleSpace → Γ} {e' : DigitSampleSpace → Δ} (he : IsLocallyUniform (commonRefinement e e')) : IsNonpositiveOnFixedPoints (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 he
  (invariant_part_box_of_indep ind (hx.replication_bound e u) (hx.eqv.idempotent_fixes_image u) (hy.eqv.idempotent_fixes_image u')).2 (hy.replication_bound e' u')

omit [W.IsDense] in
theorem product_filtration_fixed_by_pair {x : (DigitSampleSpace → Γ) → W.M.F} {y : (DigitSampleSpace → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : DigitSampleSpace → Γ} {e' : DigitSampleSpace → Δ} (he : IsLocallyUniform (commonRefinement e e')) :
    IsFixedOverVariable (commonRefinement e e') (x e ⊞₂ y e') := fun g hg => by
  rw [smul_box_eq, hx.idempotent_fixes_image (locally_uniform_pair_iff.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.idempotent_fixes_image (locally_uniform_pair_iff.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem product_filtration_regular {x : (DigitSampleSpace → Γ) → W.M.F} {y : (DigitSampleSpace → Δ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) :
    IsEquivariantReplicationFamily (subspaceTensorBox x y) :=
  ⟨fun g E hE => by
    rw [subspaceTensorBox, subspaceTensorBox, smul_box_eq, hx.eqv g _ (uniform_product_marginals_indep hE).1, hy.eqv g _ (uniform_product_marginals_indep hE).2.1]; rfl,
    fun E hE => product_filtration_nonnegative hx hy hE⟩

omit [W.IsDense] in
theorem regular_filtration_nnreal_smul {x : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (c : ℝ≥0) : IsEquivariantReplicationFamily fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.replication_bound E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem uniform_pair_add_first {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ}
    (h : IsLocallyUniform (commonRefinement E E')) : IsLocallyUniform (commonRefinement (fun ω => E ω + E' ω) E') :=
  uniform_comp_bijective h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem product_filtration_mono {x x' : (DigitSampleSpace → Γ) → W.M.F} {y y' : (DigitSampleSpace → Δ) → W.M.F} (hx : IsEquivariantReplicationFamily x)
    (hx' : IsEquivariantReplicationFamily x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (subspaceTensorBox x y) (subspaceTensorBox x' y') := by
  intro E E' hE
  have all : IsLocallyUniform (commonRefinement (commonRefinement (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (commonRefinement (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (equal_fiber_sizes_of_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 all
  have prod := fun {a : DigitSampleSpace → Γ} {c : DigitSampleSpace → Δ} (ha : IsLocallyUniform (commonRefinement a (Prod.fst ∘ E')))
      (hc : IsLocallyUniform (commonRefinement c (Prod.snd ∘ E'))) (fa : IsDeterminedBy a (commonRefinement (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (hTestCont : IsDeterminedBy c (commonRefinement (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (box_product_identities_of_indep ind (hx.replication_bound _ (locally_uniform_pair_iff.1 ha).1) (hx'.replication_bound _ (locally_uniform_pair_iff.1 u).2.1)
      (product_filtration_nonnegative hx hx' ha) ((hx.eqv.idempotent_fixes_image (locally_uniform_pair_iff.1 ha).1).mono fa)
      ((hx'.eqv.idempotent_fixes_image (locally_uniform_pair_iff.1 u).2.1).mono (determined_by_pair_right _ _))
      ((hy.idempotent_fixes_image (locally_uniform_pair_iff.1 hc).1).mono hTestCont)
      ((hy'.idempotent_fixes_image (locally_uniform_pair_iff.1 u').2.1).mono (determined_by_pair_right _ _))).2.2
  have l := prod (uniform_pair_add_first u) (uniform_pair_add_first u')
    (determined_by_of_comp _ fun c : Γ × Γ => c.1 + c.2) (determined_by_of_comp _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (determined_by_pair_left _ _) (determined_by_pair_left _ _)
  simp only [subspaceTensorBox] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem IsComplementaryUniformFiltrationPair.subspaceTensorBox {θ : ℝ≥0} {M P : (DigitSampleSpace → Γ) → W.M.F} {M' P' : (DigitSampleSpace → Δ) → W.M.F}
    (h : IsComplementaryUniformFiltrationPair θ M P) (h' : IsComplementaryUniformFiltrationPair θ M' P') : IsComplementaryUniformFiltrationPair θ (subspaceTensorBox M M') (subspaceTensorBox P P') := by
  have hRightFiltrationGenerated : ∀ e : DigitSampleSpace → Γ × Δ, IsLocallyUniform e →
      FiniteDigitModels.subspaceTensorBox (fun e => θ • kernelPartitionFiltration W e) (fun e => θ • kernelPartitionFiltration W e) e = θ • kernelPartitionFiltration W e :=
    fun e he => by
    rw [FiniteDigitModels.subspaceTensorBox, ← smul_box_distrib, ← (partition_joint_eq_box_of_indep (uniform_product_marginals_indep he).2.2).1]; rfl
  refine ⟨product_filtration_regular h.first_assignment_regular h'.first_assignment_regular, product_filtration_regular h.scalePrimeWeight h'.scalePrimeWeight, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := uniform_product_marginals_indep he
    rw [← hRightFiltrationGenerated e he, FiniteDigitModels.subspaceTensorBox, FiniteDigitModels.subspaceTensorBox, FiniteDigitModels.subspaceTensorBox, (box_product_identities_of_indep ind (h.scalePrimeWeight.replication_bound _ u)
      (h.first_assignment_regular.replication_bound _ u) (h.sum _ u ▸ (partitionFiltration_replication_bound u.1).smul θ) (h.scalePrimeWeight.eqv.idempotent_fixes_image u) (h.first_assignment_regular.eqv.idempotent_fixes_image u)
      (h'.scalePrimeWeight.eqv.idempotent_fixes_image u') (h'.first_assignment_regular.eqv.idempotent_fixes_image u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (locally_uniform_pair_iff.1 hE).2.1
    show _ ⊞₂ θ • kernelPartitionFiltration W E' = _ ⊞₂ θ • kernelPartitionFiltration W E'
    rw [← hRightFiltrationGenerated _ u', product_filtration_mono h.first_assignment_regular (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family θ) h'.first_assignment_regular.eqv (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family θ).eqv h.le h'.le
      E E' hE, hRightFiltrationGenerated _ u']
  · exact congrArg₂ (· ⊞₂ ·) (h.neg _ (uniform_product_marginals_indep he).1) (h'.neg _ (uniform_product_marginals_indep he).2.1)

end

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

def restrictZModDigitCoordinates (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (bijective_prime_power_digit_expansion n)

/-- Combines two prime power inputs digitwise using residue field coefficients and reassembles the output. -/
def carrylessLinearPairCombination (c c' : ZMod p) (L L' : DigitSampleSpace → ZMod (p ^ n)) : DigitSampleSpace → ZMod (p ^ n) := fun ω =>
  (restrictZModDigitCoordinates p n).symm (c • restrictZModDigitCoordinates p n (L ω) + c' • restrictZModDigitCoordinates p n (L' ω))

theorem digit_of_inverse_digit_equiv (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    zmodBaseDigit p i ((restrictZModDigitCoordinates p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((restrictZModDigitCoordinates p n).apply_symm_apply v) ⟨i, hi⟩

theorem digit_carryless_linear_pair_combination (c c' : ZMod p) (L L' : DigitSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmodBaseDigit p i ∘ carrylessLinearPairCombination c c' L L' = fun ω => c * zmodBaseDigit p i (L ω) + c' * zmodBaseDigit p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, carrylessLinearPairCombination, digit_of_inverse_digit_equiv _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem carryless_linear_pair_uniform_of_ne {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (h : IsLocallyUniform (commonRefinement L L')) : IsLocallyUniform (commonRefinement (carrylessLinearPairCombination c c' L L') L') := by
  refine uniform_comp_bijective (f := fun x => ((restrictZModDigitCoordinates p n).symm (c • restrictZModDigitCoordinates p n x.1 + c' • restrictZModDigitCoordinates p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((restrictZModDigitCoordinates p n).injective (smul_right_injective _ hc
    (add_right_cancel ((restrictZModDigitCoordinates p n).symm.injective e)))) rfl

theorem joint_uniform_swap {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : DigitSampleSpace → Γ} {e' : DigitSampleSpace → Δ}
    (h : IsLocallyUniform (commonRefinement e e')) : IsLocallyUniform (commonRefinement e' e) :=
  let ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 h
  locally_uniform_pair_iff.2 ⟨u', u, ind.symm⟩

theorem uniform_digit_of_lt_length {L L' : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement L L')) {i : ℕ} (hi : i < n) :
    IsLocallyUniform (commonRefinement (zmodBaseDigit p i ∘ L) (zmodBaseDigit p i ∘ L')) :=
  let ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 h
  locally_uniform_pair_iff.2 ⟨u.comp (equal_fiber_sizes_base_digit hi), u'.comp (equal_fiber_sizes_base_digit hi),
    ind.mono (determined_by_of_comp _ _) (determined_by_of_comp _ _)⟩

theorem uniform_two_component_function {Γ : Type} [Fintype Γ] {e e' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement e e')) :
    IsLocallyUniform fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert uniform_comp_bijective h (piFinTwoEquiv fun _ => Γ).symm.bijective using 1
  funext ω α; fin_cases α <;> rfl

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}

/-- Two jointly uniform inputs have all their admissibly weighted single digit filtrations in one flat of nonnegative filtrations. -/
private theorem exists_common_flat_of_two_digit_families (h : IsLocallyUniform (commonRefinement L L')) :
    ∃ K : Set W.M.F, IsFlatSubcone K ∧ (∀ γ, IsDigitWeight p γ → ∀ i < n,
      D.specialFiberSingleDigitFiltration γ (zmodBaseDigit p i ∘ L) ∈ K ∧ D.specialFiberSingleDigitFiltration γ (zmodBaseDigit p i ∘ L') ∈ K) := by
  obtain ⟨K, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => zmodBaseDigit p i (L ω)) (fun i : Fin n => zmodBaseDigit p i (L' ω)) α) (uniform_comp_bijective h
      (((restrictZModDigitCoordinates p n).prodCongr (restrictZModDigitCoordinates p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩⟩

theorem weighted_digit_pair_box_eq_digit_sum (hγ : ∀ i, IsDigitWeight p (γ i)) (hγ' : ∀ i, IsDigitWeight p (γ' i))
    (h : IsLocallyUniform (commonRefinement L L')) : weightedDigitFiltration D n γ L ⊞₂ weightedDigitFiltration D n γ' L' = finsetBoxFold (Finset.range n)
      fun i => D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ L) ⊞₂ D.specialFiberSingleDigitFiltration (γ' i) (zmodBaseDigit p i ∘ L') := by
  obtain ⟨K, flat, mem⟩ := exists_common_flat_of_two_digit_families D h
  exact finset_box_fold_pointwise_box flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

/-- Pointwise ordered digit weights make convolution invariant under the indicated carryless shear with nonzero first coefficient. -/
theorem weighted_digits_box_carryless_shear (hγ : ∀ i, IsDigitWeight p (γ i)) (hγ' : ∀ i, IsDigitWeight p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : IsLocallyUniform (commonRefinement L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    weightedDigitFiltration D n γ (carrylessLinearPairCombination c c' L L') ⊞₂ weightedDigitFiltration D n γ' L' = weightedDigitFiltration D n γ L ⊞₂ weightedDigitFiltration D n γ' L' := by
  rw [weighted_digit_pair_box_eq_digit_sum D hγ hγ' (carryless_linear_pair_uniform_of_ne hc c' h), weighted_digit_pair_box_eq_digit_sum D hγ hγ' h]
  refine finset_box_fold_congr_on fun i hi => ?_
  have he := uniform_digit_of_lt_length h (Finset.mem_range.1 hi)
  obtain ⟨u, u', -⟩ := locally_uniform_pair_iff.1 he
  rw [digit_carryless_linear_pair_combination c c' L L' (Finset.mem_range.1 hi)]
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero, Function.comp_apply] using congrArg (· ⊞₂ D.specialFiberSingleDigitFiltration (γ' i) (zmodBaseDigit p i ∘ L')) (D.toActionUnit (hγ i) u hc)
  have := D.le (hγ i) (hγ' i) (hle i) _ _ (uniform_comp_bijective (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.toActionUnit (hγ' i) u' hc', D.toActionUnit (hγ i) u hc] at this

theorem weighted_digits_eq_of_eq_on_interval (hγ : ∀ i, IsDigitWeight p (γ i)) (hγ' : ∀ i, IsDigitWeight p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : IsLocallyUniform L) :
    weightedDigitFiltration D n γ L = weightedDigitFiltration D n γ' L :=
  finset_box_fold_congr_on fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (equal_fiber_sizes_base_digit (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.digit_measure_finite_support_mass.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem weighted_digits_single_weight {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : IsLocallyUniform L) :
    weightedDigitFiltration D n (fun i => if i = m then a else 0) L = D.specialFiberSingleDigitFiltration a (zmodBaseDigit p m ∘ L) := by
  unfold weightedDigitFiltration
  rw [finset_box_fold_eq_of_unique_nonzero (Finset.mem_range.2 hm) fun i hi hSideCondition => ?_]
  · exact congrArg (D.specialFiberSingleDigitFiltration · _) (by simp)
  · simpa only [hSideCondition, ↓reduceIte] using D.inducedConstruction (hL.comp (equal_fiber_sizes_base_digit (Finset.mem_range.1 hi)))

theorem weighted_digit_filtration_zero (hL : IsLocallyUniform L) : weightedDigitFiltration D n 0 L = 0 :=
  filtration_convolution_eq_zero fun i hi => D.inducedConstruction (hL.comp (equal_fiber_sizes_base_digit (Finset.mem_range.1 hi)))

theorem weighted_digits_const_eq_smul_full (θ : ℝ≥0) (hL : IsLocallyUniform L) : weightedDigitFiltration D n (fun _ _ => θ) L = θ • kernelPartitionFiltration W L := by
  rw [show (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) by funext _ _; simp, (weighted_digits_add_smul_pairing (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, weighted_digits_one_eq_full hL]

/-- For a uniform input pair, additions of the respective digit weights separate under convolution and their pairings add coordinatewise. -/
theorem weighted_pair_add_box_and_pairing (hγ : ∀ i, IsDigitWeight p (γ i)) (hγ' : ∀ i, IsDigitWeight p (γ' i)) (hδ : ∀ i, IsDigitWeight p (δ i))
    (base_error_le_comparison_error : ∀ i, IsDigitWeight p (δ' i)) (h : IsLocallyUniform (commonRefinement L L')) :
    weightedDigitFiltration D n (γ + δ) L ⊞₂ weightedDigitFiltration D n (γ' + δ') L' =
      (weightedDigitFiltration D n γ L ⊞₂ weightedDigitFiltration D n γ' L') ⊞₂ (weightedDigitFiltration D n δ L ⊞₂ weightedDigitFiltration D n δ' L') ∧
    conePairing (weightedDigitFiltration D n γ L ⊞₂ weightedDigitFiltration D n γ' L') (weightedDigitFiltration D n δ L ⊞₂ weightedDigitFiltration D n δ' L') =
      conePairing (weightedDigitFiltration D n γ L) (weightedDigitFiltration D n δ L) + conePairing (weightedDigitFiltration D n γ' L') (weightedDigitFiltration D n δ' L') := by
  obtain ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 h
  obtain ⟨K, flat, mem⟩ := exists_common_flat_of_two_digit_families D h
  have cone : IsBoxCone K := ⟨flat.zero, flat.smul, flat.box⟩
  have hWeightedPairMemFlat : ∀ γ, (∀ i, IsDigitWeight p (γ i)) → weightedDigitFiltration D n γ L ∈ K ∧ weightedDigitFiltration D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.finsetBoxFold fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.finsetBoxFold fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (hWeightedPairMemFlat γ hγ).1
  have hb := (hWeightedPairMemFlat δ hδ).1
  have hc := (hWeightedPairMemFlat γ' hγ').2
  have hd := (hWeightedPairMemFlat δ' base_error_le_comparison_error).2
  rw [(weighted_digits_add_smul_pairing hγ hδ 1 u).1, (weighted_digits_add_smul_pairing hγ' base_error_le_comparison_error 1 u').1]
  refine ⟨IsFlatSubcone.flat_box_interchange flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), cone_pairing_comm _ (weightedDigitFiltration D n δ L),
    cone_pairing_comm _ (weightedDigitFiltration D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    pairing_eq_zero_of_indep ind ((weighted_digit_filtration_regular hδ).replication_bound _ u) ((weighted_digit_filtration_regular hδ).eqv.idempotent_fixes_image u) ((weighted_digit_filtration_regular hγ').eqv.idempotent_fixes_image u'),
    pairing_eq_zero_of_indep ind.symm ((weighted_digit_filtration_regular base_error_le_comparison_error).replication_bound _ u') ((weighted_digit_filtration_regular base_error_le_comparison_error).eqv.idempotent_fixes_image u')
      ((weighted_digit_filtration_regular hγ).eqv.idempotent_fixes_image u), cone_pairing_comm (weightedDigitFiltration D n δ L), cone_pairing_comm (weightedDigitFiltration D n δ' L')]
  ring

/-- Reassembles a tuple of digit inputs into a residue input and applies the weighted digit filtration. -/
def digitTupleWeightedFiltration (D : SingleDigitFiltrationSystem W) (γ : ℕ → ℝ → ℝ≥0) (e : DigitSampleSpace → Fin n → ZMod p) : W.M.F :=
  weightedDigitFiltration D n γ ((restrictZModDigitCoordinates p n).symm ∘ e)

theorem digit_tuple_filtration_regular (hγ : ∀ i, IsDigitWeight p (γ i)) : IsEquivariantReplicationFamily (digitTupleWeightedFiltration (n := n) D γ) :=
  ⟨(weighted_digit_filtration_regular (D := D) hγ).eqv.comp (equal_fiber_sizes_of_equiv (restrictZModDigitCoordinates p n).symm),
    fun E hE => (weighted_digit_filtration_regular (D := D) hγ).replication_bound _ (hE.comp (equal_fiber_sizes_of_equiv (restrictZModDigitCoordinates p n).symm))⟩

/-- Admissible digit tuple weights and their complementary weights form a complementary filtration pair under the stated bounds. -/
theorem digit_tuple_weights_complementary (hγ : ∀ i, IsDigitWeight p (γ i)) (θ : ℝ≥0) :
    IsComplementaryUniformFiltrationPair θ (digitTupleWeightedFiltration (n := n) D (γ ⊓ fun _ _ => θ)) (digitTupleWeightedFiltration D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, IsDigitWeight p ((γ ⊓ fun _ _ => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, IsDigitWeight p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (IsDigitWeight.const θ).subtractProfiles (hγ i).1
  have hRightFiltrationGenerated : ∀ e : DigitSampleSpace → Fin n → ZMod p, kernelPartitionFiltration W e = kernelPartitionFiltration W ((restrictZModDigitCoordinates p n).symm ∘ e) := fun e =>
    partitionFiltration_eq_of_mutual_factor (fun a b h => (restrictZModDigitCoordinates p n).symm.injective h) (determined_by_of_comp _ _)
  refine ⟨digit_tuple_filtration_regular D hM, digit_tuple_filtration_regular D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [digitTupleWeightedFiltration, digitTupleWeightedFiltration, ← (weighted_digits_add_smul_pairing hP hM 1 (uniform_comp_bijective he (restrictZModDigitCoordinates p n).symm.bijective)).1, hRightFiltrationGenerated, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun _ _ => θ) = fun _ _ => θ by
      funext i μ; simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply, min_comm, tsub_add_min], weighted_digits_const_eq_smul_full D θ (uniform_comp_bijective he (restrictZModDigitCoordinates p n).symm.bijective)]
  · have hL : IsLocallyUniform (commonRefinement ((restrictZModDigitCoordinates p n).symm ∘ E) ((restrictZModDigitCoordinates p n).symm ∘ E')) :=
      hE.comp (equal_fiber_sizes_of_equiv ((restrictZModDigitCoordinates p n).symm.prodCongr (restrictZModDigitCoordinates p n).symm))
    simp only [digitTupleWeightedFiltration]
    rw [show (restrictZModDigitCoordinates p n).symm ∘ (fun ω => E ω + E' ω) =
        carrylessLinearPairCombination 1 1 ((restrictZModDigitCoordinates p n).symm ∘ E) ((restrictZModDigitCoordinates p n).symm ∘ E') from funext fun ω => by simp [carrylessLinearPairCombination],
      hRightFiltrationGenerated, ← weighted_digits_const_eq_smul_full D θ (locally_uniform_pair_iff.1 hL).2.1]
    exact weighted_digits_box_carryless_shear D hM (fun _ => IsDigitWeight.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine finset_box_fold_congr_on fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    exact (congrArg _ (funext fun ω => by simp [digit_of_inverse_digit_equiv _ hi])).trans (D.toActionUnit (hM i) ((uniform_comp_bijective he (restrictZModDigitCoordinates p n).symm.bijective).comp (equal_fiber_sizes_base_digit hi)) (neg_ne_zero.2 one_ne_zero))

end Shukta.DigitFiltrations.FiniteDigitModels
end
end
end
