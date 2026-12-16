module

public import DigitFiltration.Profiles.WeightedLines
public import DigitFiltration.Projective.SlicesAndFlats
public import Filtration.Valued.OppositePairings
import Filtration.Partition.EntropyInputs
public import PolynomialFiltration.GradedSaturation

/-! Expands projective fiber convolution for bounded measurable digit weights by approximation with disjoint simple weights and introduces flat digit windows. -/

section
@[expose] public section

open Filter

open scoped NNReal

noncomputable section

namespace Shukta.DigitFiltrations.ProjectiveDigit

open MetricCone

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

/-- This precomposes the model morphism with the action of a finitary linear automorphism on the source. -/
private noncomputable def reindexDigitModel (B : DigitFiltrationModel p M) (g : finitaryDigitAutomorphisms p) : DigitFiltrationModel p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    subspaceRank := fun ι _ S => (B.subspaceRank ι _).trans (B.a.subspaceRank g ι S) }



/-- This constructs the fiber output from its normalized base and directional coefficients. -/
def fiberField (γ : ℝ → ℝ≥0) : M.F := field B (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ

/-- This selects the projective output direction at each coordinate using the normalized weight there. -/
def fiberDirection (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := uniformLimitMap N (γ μ / μ.toNNReal) s

theorem admissible_field_of_agree_on_support (hγ : IsDigitWeight p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    IsAdmissiblePartitionPair (fiberDirection N s γ') (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ := by
  refine ⟨(zero_lipschitz_base_coefficient N).isDigitWeight_hom hγ,
    fun t ↦ (zero_lipschitz_direction_coefficient N s t).isDigitWeight_hom hγ, fun t μ hm ↦ ?_⟩
  obtain ⟨h0, ht⟩ := direction_of_hom_residual_ne_zero N s t hm
  simpa only [fiberDirection, ← h μ h0] using ht

theorem admissible_fiber_field (hγ : IsDigitWeight p γ) : IsAdmissiblePartitionPair (fiberDirection N s γ) (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ := admissible_field_of_agree_on_support N s hγ fun _ _ ↦ rfl

/-- Pointwise disjoint weights yield two admissible field descriptions using the direction function of their sum. -/
theorem admissible_fields_of_disjoint_weights (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    IsAdmissiblePartitionPair (fiberDirection N s (γ + γ')) (hom (baseTower N) γ) (fun t => hom (scaledMidpointDistance N s t) γ) ∧
      IsAdmissiblePartitionPair (fiberDirection N s (γ + γ')) (hom (baseTower N) γ') fun t => hom (scaledMidpointDistance N s t) γ' := by
  constructor <;> apply admissible_field_of_agree_on_support <;> try assumption
  all_goals
    intro μ hm
    rcases mul_eq_zero.mp (h0 μ) with h | h <;> simp_all

/-- For pointwise disjoint digit weights the fiber field of the sum is the convolution of their fiber fields. -/
theorem fiber_field_add_of_disjoint (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    fiberField B N s (γ + γ') = fiberField B N s γ ⊞₂ fiberField B N s γ' := by
  obtain ⟨h1, h2⟩ := admissible_fields_of_disjoint_weights N s hγ hγ' h0
  simp only [fiberField, ← h1.field_add_weights_eq_box B h2, (zero_lipschitz_base_coefficient N).hom_add_of_pointwise_disjoint h0]
  congr 1
  exact funext fun t ↦ (zero_lipschitz_direction_coefficient N s t).hom_add_of_pointwise_disjoint h0

/-- A weight proportional to a coordinate indicator yields an explicit fiber field with one plane term and one residual line term. -/
theorem fiber_field_smul_coordinate_indicator {I : Set ℝ} (hγ : IsDigitWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    fiberField B N s (ω • γ) = baseTower N ω • V B γ ⊞₂ uniformLimitScore N ω • windowLogLinearForm B γ (uniformLimitMap N ω s) := by
  subst hI
  rw [fiberField, (admissible_fiber_field N s (hγ.smul ω)).field_eq_plane_box_line_of_support B (s := uniformLimitMap N ω s) ?_]
  · simp [hom_smul_indicator_coordinate _ (zero_lipschitz_base_coefficient N).zero,
      hom_smul_indicator_coordinate _ (zero_lipschitz_direction_coefficient N s _).zero,
      scaledMidpointDistance, span_configuration_smul B hγ, windowLogLinearForm, B.vector_smul_invariant hγ, projective_vector_ne_zero]
  · intro u hu μ _
    simp [hom_smul_indicator_coordinate _ (zero_lipschitz_direction_coefficient N s u).zero, scaledMidpointDistance, hu.symm]

/-- A uniform weight error controls the distance between fiber fields by the input cardinality, projective cardinality, and square root of measure mass. -/
theorem dist_fiber_field_le_uniform_error (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (fiberField B N s γ) (fiberField B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key f (hf : IsZeroLipschitz N.card f) μ (hm : μ ∈ Set.Ico 1 (p : ℝ)) :
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    (hf.abs_sub_hom_le (zero_lt_one.trans_le hm.1)).trans
      (by simpa using mul_le_mul_of_nonneg_left (h μ hm) (Nat.cast_nonneg _))
  exact (admissible_fiber_field N s hγ).dist_field_le_uniform_weight_error B (admissible_fiber_field N s hγ') (by positivity)
    (key _ (zero_lipschitz_base_coefficient N)) fun t ↦ key _ (zero_lipschitz_direction_coefficient N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.IsDigitOrthogonal (y v))

/-- The fiber of the perturbed projective lines equals the convolution of the coefficient field with the fiber of the perturbations. -/
def HasFiberFieldExpansion (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  realPlaceFourierKernel p N (fun v => windowLogLinearForm B γ v ⊞₂ y v) s = fiberField B N s γ ⊞₂ realPlaceFourierKernel p N y s

theorem has_fiber_field_expansion_zero : HasFiberFieldExpansion B N s y 0 := by
  have h : fiberField B N s 0 = 0 := by
    simpa [(zero_lipschitz_base_coefficient N).zero, residual_zero_weight, zero_smul_cone_point, box_zero_right] using
      fiber_field_smul_coordinate_indicator B N s (IsDigitWeight.const 0) (Set.indicator_empty _).symm 0
  have hz v := F_eq_zero_of_eq_zero_on_interval B (show IsDigitWeight p 0 from .const 0) (projective_vector_ne_zero v) fun _ _ ↦ rfl
  simp only [HasFiberFieldExpansion, windowLogLinearForm, hz, box_zero_left, h]

include hy

/-- The fiber field expansion extends across addition of a scaled coordinate indicator disjoint from a weight with an existing expansion. -/
theorem HasFiberFieldExpansion.fiber_expansion_add_disjoint_indicator {I : Set ℝ} (hγ : IsDigitWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : IsDigitWeight p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : HasFiberFieldExpansion B N s y γ') : HasFiberFieldExpansion B N s y (ω • γ + γ') := by
  have hw := hγ.smul ω
  have hd μ : (ω • γ) μ * γ' μ = 0 := by simp [mul_assoc, mul_comm (γ μ), h0 μ]
  obtain ⟨ha, hb⟩ := admissible_fields_of_disjoint_weights N s hw hγ' hd
  let u v := windowLogLinearForm B γ' v ⊞₂ y v
  let z v := ω • projectivePointFiltration B γ v ⊞₂ u v
  let f w := realPlaceFourierKernel (M := M) p N w s
  have hn := plane_filtrations_are_opposite B hγ
  have hp c v := (compatible_plane_pair B hγ hγ v).1.smul c
  have hu v hv :=
    (projective_nonneg_of_disjoint_weights hγ' hγ h0 v).box (projective_nonneg_of_digit_orthogonal hγ (hy v hv))
  have hc v hv := (hu v hv).compatible_plane_pair hγ
  have hs (c : NNReal) v := congrArg (c • ·) (point_box_half_plane_eq_components B hγ v).1
  simp only [smul_box_distrib, smul_smul, mul_one_div] at hs
  have hf v (hv : v ∈ N) : windowLogLinearForm B (ω • γ + γ') v ⊞₂ y v = z v ⊞₂ (ω / 2) • V B γ := by
    have hl {w} (h : IsDigitWeight p w) :=
      (field_pairs_are_opposite B (fun _ ↦ v)).stepBoxUnion_mem_sublattice
        (Or.inr ⟨w, v, h, fun _ _ ↦ rfl, rfl⟩)
    rw [← box_smul_opposite_right_comm hn (hp ω v) (hc v hv), hs]
    simp only [windowLogLinearForm, B.F_add_weight_eq_box hw hγ' (projective_vector_ne_zero v),
      ← B.vector_smul_invariant hγ ω (projective_vector_ne_zero v)]
    exact oppositeFamilyFlat.box_assoc_on_compatible_points (hl hw) (oppositeFamilyFlat.pairCompatibility (hl hγ'))
      (field_pairs_compatible_of_orthogonal (hy v hv) _)
  let E := primePointEmbedding (K := PrimeFieldClosure p) p
  have hshift := projective_conv_box_smul_common p (N.map E) (z ∘ Function.invFun E) (E s) hn
    (fun v hv ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
      simpa [E] using hn.is_split_along_iff_flat_locus.mpr ((hp ω a).box hn (hc a ha))) (fun _ ↦ ω / 2)
  simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul] at hshift
  change f (fun v ↦ z v ⊞₂ (ω / 2) • V B γ) = f z ⊞₂ _ at hshift
  have hm := conv_smul_line_box_eq p (total_valuation_eq_one B) (is_projective_family hγ hI) N
    (u ∘ Function.invFun E) (fun v hv ↦ by simpa [E] using (hu v hv).midpoint_family_compatible hγ)
    (fun _ ↦ ω) (fun _ ↦ ω) (fun _ _ ↦ rfl) s
  simp only [Function.comp_apply, E, invFun_prime_field_point_apply] at hm
  change f z = _ ⊞₂ f u at hm
  change f u = _ ⊞₂ f y at h
  change f _ = _
  rw [show f _ = f _ from fiber_congr_on_finset N s hf, hshift, hm,
    fiber_field_add_of_disjoint B N s hw hγ' hd,
    oppositeFamilyFlat.box_assoc_on_compatible_points (x := fiberField B N s (ω • γ)) (y := fiberField B N s γ') (z := f y)
      (ha.stepBoxUnion_mem_sublattice B) (oppositeFamilyFlat.pairCompatibility (hb.stepBoxUnion_mem_sublattice B))
      (field_pairs_compatible_of_orthogonal (B.is_fiber_cone_digit_orthogonal.fib N y s hy) _),
    ← h, fiber_field_smul_coordinate_indicator B N s hγ hI ω, ← hs,
    cone_box_comm (baseTower N ω • V B γ), (FlatLocus.box_smul_opposite_cancel hn (hp _ _) _ _).1,
    ← box_smul_opposite_right_comm hn (hp _ _) (fiber_compatible_of_entries N s hn hc),
    baseTower, tsub_div, add_tsub_cancel_of_le (div_le_div_of_nonneg_right (residual_le_card_mul_weight N ω) (by positivity)), mul_div_assoc]

/-- A finite measurable step function times the coordinate is a digit weight and satisfies the fiber field expansion. -/
theorem fiber_expansion_truncated_simple_weight {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    IsDigitWeight p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      HasFiberFieldExpansion B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact ⟨IsDigitWeight.const 0, has_fiber_field_expansion_zero B N s⟩
  | succ n ih =>
    have h : (fun μ ↦ if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ ↦ if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      simp only [Nat.lt_succ_iff_lt_or_eq]
      by_cases he : κ μ = n <;> simp [he]
    rw [h]
    have hb := IsDigitWeight.identityHom.nonneg_memLp_indicator (p := p) (hκ (measurableSet_singleton n))
    exact ⟨(hb.smul _).add ih.1, ih.2.fiber_expansion_add_disjoint_indicator B N s hy hb rfl _ ih.1
      (fun μ ↦ by by_cases hm : κ μ = n <;> simp [hm])⟩

omit hy [Fact p.Prime] in
/-- A digit weight on the prime interval admits a finite measurable integer quantization after division by the coordinate, with uniform error bounded by mesh times prime. -/
theorem exists_quantized_digit_weight (hγ : IsDigitWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have := hγ.1.coe_nnreal_real
  refine ⟨fun μ ↦ ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    by fun_prop, fun μ hm ↦ ?_⟩
  have hp : 0 < (δ : ℝ) * μ := mul_pos hδ (zero_lt_one.trans_le hm.1)
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · gcongr
    · exact NNReal.coe_le_coe.mpr (hC ⟨μ, hm, rfl⟩)
    · exact le_mul_of_one_le_right (by positivity) hm.1
  · rw [mul_assoc, natCast_floor_eq_intCast_floor (by positivity), abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ hp)]
    exact (Int.sub_floor_div_mul_lt _ hp).le.trans (mul_le_mul_of_nonneg_left hm.2.le (by positivity))

/-- Every digit weight has the fiber field expansion when all perturbations are digit orthogonal. -/
theorem has_fiber_field_expansion (hγ : IsDigitWeight p γ) : HasFiberFieldExpansion B N s y γ := by
  let F w := realPlaceFourierKernel p N (fun v ↦ windowLogLinearForm B w v ⊞₂ y v) s
  let G w := fiberField B N s w ⊞₂ realPlaceFourierKernel p N y s
  change F γ = G γ
  refine eq_of_forall_dist_le fun ε he ↦ ?_
  let R := √(B.m.real Set.univ)
  obtain ⟨d, hd, hb⟩ := exists_pos_mul_lt he (((3 : ℝ) + Fintype.card (OnePoint (ZMod p))) * N.card * p * R)
  let δ := d.toNNReal
  obtain ⟨κ, n, hκ, hk⟩ := exists_quantized_digit_weight hγ (δ := δ) (Real.toNNReal_pos.mpr hd)
  let w μ := if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
  obtain ⟨hw, hf⟩ : IsDigitWeight p w ∧ F w = G w :=
    fiber_expansion_truncated_simple_weight B N s hy hκ (fun j ↦ (j : NNReal) * δ) n
  have h μ (hm : μ ∈ Set.Ico 1 (p : ℝ)) : |(γ μ : ℝ) - w μ| ≤ δ * p := by
    obtain ⟨hl, hb⟩ := hk μ hm
    simpa [w, hl, Real.coe_toNNReal _ (zero_le_one.trans hm.1)] using hb
  have db (a b c : M.F) : dist (a ⊞₂ c) (b ⊞₂ c) ≤ dist a b := by
    simpa using dist_box_le_sum_dist a c b c
  have hl : dist (F γ) (F w) ≤ N.card * (δ * p * R) :=
    (dist_fiber_le_sum_dist N s).trans (by
      simpa only [nsmul_eq_mul] using N.sum_le_card_nsmul _ _ fun v _ ↦
        (db _ _ _).trans (realization_dist_le_inf_stat B hγ hw (projective_vector_ne_zero v) (by positivity) h))
  have hr : dist (G w) (G γ) ≤ _ :=
    (db _ _ _).trans ((dist_comm (fiberField B N s w) _).le.trans (dist_fiber_field_le_uniform_error B N s hγ hw (by positivity) h))
  rw [← hf] at hr
  refine ((dist_triangle _ (F w) _).trans (add_le_add hl hr)).trans (le_trans (le_of_eq ?_) hb.le)
  dsimp only [δ]
  rw [Real.coe_toNNReal _ hd.le]
  ring

omit hy in
theorem fiber_projective_lines_eq_field (hγ : IsDigitWeight p γ) : realPlaceFourierKernel p N (windowLogLinearForm B γ) s = fiberField B N s γ := by
  simpa only [HasFiberFieldExpansion, box_zero_right, fiber_zero_family] using
    has_fiber_field_expansion B N s (y := fun _ ↦ 0) (fun _ _ ↦ B.is_fiber_cone_digit_orthogonal.cone.zero) hγ

omit hy in
theorem exists_measure_of_antitone_slices {d d' : DigitVector p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : DigitFiltrationModel p M, B'.m = B.m ∧
    (∀ y, B.IsDigitOrthogonal y → B'.IsDigitOrthogonal y) ∧ ∀ γ, IsDigitWeight p γ → ∀ v, B.F γ (projectiveLineVector p d d' v) = windowLogLinearForm B' γ v := by
  obtain ⟨φ, hf, hφ⟩ := exists_finite_biorthogonal_covectors ![d, d'] hd
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame _ φ hf hφ
  let C := reindexDigitModel B g
  have hF γ {v} (hv : v ≠ 0) : C.F γ v = B.F γ (g.1 v) := by
    unfold DigitFiltrationModel.F
    split_ifs with h
    · exact congrArg (mapDigitModel B) ((B.B.filtrationEntropyProfile ⟨γ, h⟩).vector_equivariant g v hv)
    · rfl
  refine ⟨C, rfl, fun y hy v ψ hψ hv ↦ ?_, fun γ _ v ↦ ?_⟩
  · have hH : C.H 1 ψ = B.H 1 (contragredientAction g ψ) := by
      unfold DigitFiltrationModel.H
      split_ifs with h
      · exact congrArg (mapDigitModel B) ((B.B.filtrationEntropyProfile ⟨1, h⟩).covector_equivariant g ψ hψ)
      · rfl
    rw [hF 1 (fun h ↦ hv (by rw [h, map_zero])), hH]
    exact hy _ _ (hψ.contragredientAction g) (by simpa using hv)
  · have h0 : g.1 (e p 0) = d := (hg 0).1
    have h1 : g.1 (e p 1) = d' := (hg 1).1
    change _ = C.F γ (projectiveDigitVector v)
    rw [hF γ (projective_vector_ne_zero v)]
    congr 1
    cases v <;> simp [projectiveDigitVector, projectiveLineVector, h0, h1]

end Shukta.DigitFiltrations.ProjectiveDigit
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone Real Set NNReal
open intervalIntegral hiding integral_indicator

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

/-- This gives the upper endpoint of the digit window at the specified width and scale. -/
def windowUpperEndpoint (η l : ℝ) : ℝ := l * (1 + η / 2)

/-- This is the logarithm of the ratio of the window's upper and lower scaling factors. -/
def windowLogWidth (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def truncateAtLevel (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (windowUpperEndpoint η l)

def thetaSeries (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

/-- This is the upper endpoint of the digit window viewed as a nonnegative real. -/
def windowUpperNNReal (η l : ℝ) : ℝ≥0 := (windowUpperEndpoint η l).toNNReal

/-- This nonnegative tent function is the positive part of the minimum of two affine distances from the window endpoints. -/
def windowBump (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (windowUpperEndpoint η l - μ) (2 * μ - 2 * lo η l)).toNNReal

/-- This is the nonnegative indicator of the open digit window. -/
def windowIndicator (η l : ℝ) : ℝ → ℝ≥0 := (truncateAtLevel η l).indicator 1

structure FlatLocus (p : ℕ) (η l : ℝ) : Prop where
  seven_le_prime : 7 ≤ p
  width_pos : 0 < η
  width_lt_one_quarter : η < 1 / 4
  one_le_window_lower : 1 ≤ lo η l
  hip : windowUpperEndpoint η l ≤ p

/-- The digit window constraints imply that its central scale is at least one. -/
theorem FlatLocus.scale_at_least_one {p : ℕ} {η l : ℝ} (h : FlatLocus p η l) : 1 ≤ l := by
  cases h
  unfold lo at *
  nlinarith


variable {p : ℕ} [Fact p.Prime]

theorem FlatLocus.window_subset_digit_interval {η l : ℝ} (h : FlatLocus p η l) : truncateAtLevel η l ⊆ Set.Ico 1 (p : ℝ) := by
  cases h
  unfold truncateAtLevel
  grind

private theorem FlatLocus.lower_endpoint_pos_and_le_upper {η l : ℝ} (h : FlatLocus p η l) : 0 < lo η l ∧ lo η l ≤ windowUpperEndpoint η l := by
  cases h
  unfold lo windowUpperEndpoint at *
  constructor <;> nlinarith

theorem isDigitWeight_windowIndicator (η l : ℝ) : IsDigitWeight p (windowIndicator η l) := (IsDigitWeight.const 1).nonneg_memLp_indicator measurableSet_Ioo

theorem isDigitWeight_windowBump (η l : ℝ) : IsDigitWeight p (windowBump η l) := by
  have h : Continuous (windowBump η l) := by fun_prop [windowBump]
  exact ⟨h.measurable, (isCompact_Icc.bddAbove_image h.continuousOn).mono
    (image_mono Ico_subset_Icc_self)⟩

private theorem integral_window_log_measure_eq {η l : ℝ} (h : FlatLocus p η l) (f : ℝ → ℝ) :
    ∫ μ, (truncateAtLevel η l).indicator f μ ∂logDigitMeasure p = ∫ μ in lo η l..windowUpperEndpoint η l, μ⁻¹ * f μ := by
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  erw [truncateAtLevel, integral_indicator measurableSet_Ioo,
    logDigitMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (by simp) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr h.window_subset_digit_interval,
    integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (ha.trans hx.1).le)]

/-- The zeroth, first, and second window moments under the logarithmic measure have explicit endpoint formulas. -/
theorem FlatLocus.integrals_window_indicator_moments {η l : ℝ} (h : FlatLocus p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = windowLogWidth η ∧
    ∫ μ, μ * (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = windowUpperEndpoint η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = (windowUpperEndpoint η l ^ 2 - lo η l ^ 2) / 2 := by
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  have hw (f : ℝ → ℝ) : (fun x ↦ f x * windowIndicator η l x) =
      (truncateAtLevel η l).indicator f := by
    ext
    simp [windowIndicator, indicator, apply_ite toReal]
  refine ⟨?_, ?_, ?_⟩
  · have e := integral_window_log_measure_eq h 1
    simp [← hw, integral_inv_of_pos ha (ha.trans_le hab)] at e
    rw [e, lo, windowUpperEndpoint, mul_div_mul_left _ _ (by linarith [h.scale_at_least_one])]
    rfl
  erw [hw id, integral_window_log_measure_eq h, ← integral_one]
  swap
  rw [hw (· ^ 2), integral_window_log_measure_eq h, ← integral_id]
  all_goals
    apply integral_congr
    intro x hx
    have := ha.trans_le (uIcc_of_le hab ▸ hx).1
    dsimp
    field_simp

/-- The bump is at most half the width times the scale and is positive exactly inside the open window. -/
theorem FlatLocus.bump_le_and_pos_iff_mem {η l : ℝ} (h : FlatLocus p η l) (μ : ℝ) :
    (windowBump η l μ : ℝ) ≤ η * l / 2 ∧ (0 < windowBump η l μ ↔ μ ∈ truncateAtLevel η l) := by
  have := mul_pos h.width_pos (zero_lt_one.trans_le h.scale_at_least_one)
  simp [windowBump, truncateAtLevel, toNNReal_pos, lo, windowUpperEndpoint]
  grind

/-- The logarithmic width lies between half the width parameter and the parameter itself, and its exponential is at most one plus that parameter. -/
theorem FlatLocus.window_log_width_bounds {η l : ℝ} (h : FlatLocus p η l) : η / 2 ≤ windowLogWidth η ∧ windowLogWidth η ≤ η ∧ Real.exp
    (windowLogWidth η) ≤ 1 + η := by
  cases h
  have hd : 0 < 1 - η / 4 := by linarith
  have hx := div_pos (show 0 < 1 + η / 2 by positivity) hd
  have hu := (div_le_iff₀ hd).2 (show 1 + η / 2 ≤ (1 + η) * _ by nlinarith)
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos hx),
    (log_le_sub_one_of_pos hx).trans (by linarith), (exp_log hx).le.trans hu⟩
  field_simp
  nlinarith

/-- The squared positive shortfall from the scaled window bump has logarithmic integral at most the squared scale divided by the multiplier. -/
theorem FlatLocus.integral_bump_shortfall_sq_le {η l : ℝ} (h : FlatLocus p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in truncateAtLevel η l, (max (l - ρ * windowBump η l μ) 0) ^ 2 ∂logDigitMeasure p ≤ l ^ 2 / ρ := by
  have hl := h.scale_at_least_one
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  set a := lo η l
  set b := windowUpperEndpoint η l
  let c := 2 * ρ / l
  erw [← integral_indicator measurableSet_Ioo, integral_window_log_measure_eq h]
  -- Bound the squared shortfall by one exponential from each endpoint.
  trans ∫ x in a..b, a⁻¹ * l ^ 2 * (exp (2 * c * a - 2 * c * x) + exp (c * x - c * b))
  · apply integral_mono_on hab
    · apply ContinuousOn.intervalIntegrable_of_Icc hab
      apply ContinuousOn.mul
      · fun_prop (disch := grind)
      · apply Continuous.continuousOn
        fun_prop [windowBump]
    · apply Continuous.intervalIntegrable; fun_prop
    rintro x ⟨hx, -⟩
    rw [mul_assoc]
    gcongr
    set t := (windowBump η l x).toReal
    trans (l * exp (-(c * t) / 2)) ^ 2
    · gcongr
      apply max_le _ (by positivity)
      have := add_one_le_exp (-(c * t) / 2)
      unfold c at this ⊢
      field_simp at this ⊢
      linarith
    rw [mul_pow, ← exp_nat_mul]
    gcongr
    apply le_trans _ (max_le_add_of_nonneg (by positivity) (by positivity))
    rw [← exp_monotone.map_max, exp_le_exp]
    simp (disch := positivity) [t, windowBump, mul_max_of_nonneg, mul_min_of_nonneg]
    grind
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · simp (disch := positivity)
      trans a⁻¹ * l ^ 2 * (c⁻¹ * 2⁻¹ * 1 + c⁻¹ * 1)
      · gcongr <;> (simp; positivity)
      unfold c
      field_simp
      unfold a lo
      nlinarith [h.width_lt_one_quarter]
    all_goals apply Continuous.intervalIntegrable; fun_prop

open ProjectiveDigit
open ProjectiveDigit.IsAdmissiblePartitionPair hiding scaledMidpointDistance

namespace DigitFiltrationModel

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {d d' : DigitVector p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)

include hd hγ

/-- Compatible perturbations pass through the weighted projective fiber as convolution with their own fiber. -/
theorem fiber_line_box_eq_box_fibers (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.IsDigitOrthogonal (y v)) (s) :
    realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v) ⊞₂ y v) s = realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s
        ⊞₂ realPlaceFourierKernel p N y s ∧
    conePairing (realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s) (realPlaceFourierKernel p N y s) = 0 := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, horth, hF⟩
  have hy' v hv := horth _ (hy v hv)
  simp [*]
  rw [fiber_projective_lines_eq_field B' N s hγ, cone_pairing_comm]
  exact ⟨has_fiber_field_expansion B' N s hy' hγ,
    pairing_field_eq_zero_of_orthogonal B' (admissible_fiber_field _ _ hγ)
      (B'.is_fiber_cone_digit_orthogonal.fib N y s hy')⟩

/-- The projective fiber of a sum of disjoint digit weights is the convolution of the two corresponding fibers. -/
theorem fiber_projective_add_of_disjoint {γ' : ℝ → ℝ≥0} (hγ' : IsDigitWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    realPlaceFourierKernel p N (fun v => B.F (γ + γ') (projectiveLineVector p d d' v)) s =
      realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s ⊞₂ realPlaceFourierKernel p N
          (fun v => B.F γ' (projectiveLineVector p d d' v)) s := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
  have := hγ.add hγ'
  simp [fiber_projective_lines_eq_field, *]
  exact fiber_field_add_of_disjoint B' N s hγ hγ' h0

/-- In the specified pointwise range the fiber splits into a residual line at its coordinate and a support-weighted line at any other coordinate. -/
theorem fiber_eq_two_lines_of_weight_range (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (projectiveLineVector p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (projectiveLineVector p d d' t) := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
  have ha := admissible_fiber_field N s hγ
  have hk := (hγ.smul N.card).subtractProfiles measurable_real_toNNReal
  have hi := IsDigitWeight.identityHom.nonneg_memLp_indicator (p := p) (measurableSet_support hγ.1)
  simp [*]
  erw [fiber_projective_lines_eq_field B' N s hγ, fiberField,
    field_eq_two_lines_of_support B' ha hst, hF _ hk s, hF _ hi t]
  congr 1
  all_goals
    first
    | refine ProjectiveDigit.F_congr_on_measure_support B'
        (ha.base.add (ha.scaledMidpointDistance _)) (by assumption) (projective_vector_ne_zero _) ?_
    | intro v hv _
    intro x hx
    by_cases hz : γ x = 0
    · simp [hom, hz, baseTower, scaledMidpointDistance, residual_zero_weight]
    rcases (h x hx).resolve_left hz with ⟨a, b⟩
    have u := zero_lt_one.trans_le hx.1
    simp [hom]
    set w := γ x / x.toNNReal
    have hw : x * ↑w = γ x := by simp (disch := positivity) [w, mul_div_cancel₀]
    obtain ⟨hd, hf⟩ := uniform_limit_lower_and_map N w
      (by apply le_of_mul_le_mul_left _ u; rwa [mul_left_comm, hw, mul_comm])
      (by rw [← coe_le_coe]; norm_num; nlinarith)
    rcases direction_coeff_eq_residual_or_zero N s s fun h ↦ congrFun (hf h) s with ⟨hs, ht⟩
    rw [← coe_inj]
    simp [hst.symm, *, coe_base_coefficient, coe_sub_def, max_eq_left u.le]
  grind

end DigitFiltrationModel

/-- There is an integrable pointwise kernel computing the squared norm of every weighted projective fiber, independently of its coordinate and model. -/
theorem exists_fiber_norm_density (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, IsDigitWeight p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsDigitWeight p γ → ∀ s, radialNorm (realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ ↦ fieldNormDensity (hom (baseTower N) (fun _ ↦ τ) μ)
    (fun t ↦ hom (scaledMidpointDistance N .infty t) (fun _ ↦ τ) μ), ?_,
    fun _ hg _ _ ↦ integrable_field_norm_density (admissible_fiber_field N _ hg), ?_⟩
  · simp [fieldNormDensity, hom, baseTower, scaledMidpointDistance, residual_zero_weight]
  · intro M B d d' hd γ g s
    rcases exists_measure_of_antitone_slices B hd with ⟨B', hm, -, hF⟩
    simp [*]
    erw [fiber_projective_lines_eq_field B' N s g,
      norm_sq_field_eq_integral B' (admissible_fiber_field N s g), hm]
    classical
    simp [fieldNormDensity, hom, scaledMidpointDistance, apply_ite toReal, Finset.sum_add_distrib]

/-- Two admissible weights with the prescribed sum and bump relations realize the localized three-point fiber as a convolution of two lines. -/
theorem exists_three_point_window_weights {η l : ℝ} (h : FlatLocus p η l) : ∃ mainLineWeight otherLineWeight : ℝ → ℝ≥0, IsDigitWeight p mainLineWeight
    ∧ IsDigitWeight p otherLineWeight ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, otherLineWeight μ ≤ thetaSeries η l ∧ mainLineWeight μ - thetaSeries η l = windowBump η l μ ∧
        (mainLineWeight μ + otherLineWeight μ : ℝ) = 3 * l) ∧
    ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        realPlaceFourierKernel p (projectiveTestNodes p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projectiveLineVector p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator mainLineWeight) (projectiveLineVector p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator otherLineWeight)
              (projectiveLineVector p d d' (2 : ZMod p)) := by
  have hl := h.scale_at_least_one
  rcases h with ⟨hp, hu, ht, hj, hk⟩
  let N := projectiveTestNodes p
  have hb := zero_lipschitz_base_coefficient N
  have hg := zero_lipschitz_direction_coefficient N (.some 6)
  have hc := @IsDigitWeight.const p _ l.toNNReal
  have hw u := (hb.isDigitWeight_hom hc).add ((hg u).isDigitWeight_hom hc)
  refine ⟨_, _, hw (.some 6), hw (.some 2), ?_, ?_⟩
  · rintro x ⟨a, b⟩
    have hm := zero_lt_one.trans_le a
    have he : η * l ≤ l := by nlinarith
    simp only [N, Pi.add_apply, ← coe_le_coe, ← coe_inj, coe_sub_def,
      NNReal.coe_add, coe_hom_of_nonneg hm.le, coe_base_coefficient, three_point_card hp,
      Nat.cast_ofNat, thetaSeries, windowBump, coe_toNNReal', windowUpperEndpoint, lo]
    rw [max_eq_left (by linarith)]
    set w := l.toNNReal / x.toNNReal
    have hw : x * ↑w = l := by
      simp (disch := positivity) [w, mul_div_cancel₀]
    have hs' := congrArg (fun z ↦ x * toReal z) (three_point_split_directions hp w).1
    rw [NNReal.coe_add, mul_add] at hs'
    refine and_assoc.mp ⟨?_, by linarith⟩
    have hn u := mul_nonneg hm.le (scaledMidpointDistance N (.some 6) u w).coe_nonneg
    have ha := hn (.some 6)
    have hb := hn (.some 2)
    by_cases m : 2 < 3 * w.toReal ∧ 3 * w.toReal < 4
    · rcases middle_regime_residual hp m.1 m.2 (.some 6) with ⟨hr, hd⟩
      erw [(direction_coeff_eq_residual_or_zero _ _ _ fun _ ↦ hd).1] at ha hs' ⊢
      apply_fun (x * ·) at hr
      rw [mul_min_of_nonneg _ _ hm.le] at hr
      grind
    · let S (v : NNReal) := (uniformLimitScore N v).toReal ≤ v * (1 - η)
      suffices S w by
        have hr := mul_le_mul_of_nonneg_left this hm.le
        rw [← mul_assoc, hw] at hr
        have := mt (And.imp (lt_of_mul_lt_mul_left · hm.le) (lt_of_mul_lt_mul_left · hm.le)) m
        grind
      have H : (7 : ℝ) ≤ p := by exact_mod_cast hp
      -- Multiplication by p preserves the bound in both directions.
      have scale (v : NNReal) : S (p * v) ↔ S v := by
        unfold S uniformLimitScore
        rw [(limit_score_and_map_prime_mul _ (fun _ ↦ v)).1]
        push_cast
        rw [mul_assoc, mul_le_mul_iff_right₀ (by positivity)]
      have bound (v : NNReal) (i : 2 < p * v.toReal) (j : 2 * v.toReal ≤ p)
          (z : v = w ∨ v * (1 + η / 2) ≤ 1 ∨ 1 ≤ v * (1 - η / 4)) : S v := by
        unfold S N
        by_cases n : 2 < 3 * v.toReal ∧ 3 * v.toReal < 4
        · rw [(middle_regime_residual hp n.1 n.2 .infty).1]
          clear * - z n m
          grind
        nlinarith only [ht, five_residual_le_of_outside_middle hp i j n, v.coe_nonneg]
      have ⟨u, r⟩ : ↑w ≤ l ∧ l ≤ p * w.toReal := by
        constructor <;> nlinarith only [a, b, hw, w.coe_nonneg]
      by_cases i : 2 < p * w.toReal
      · by_cases j : 2 * w.toReal ≤ p
        · exact bound w i j (.inl rfl)
        unfold windowUpperEndpoint at hk
        rw [← mul_div_cancel₀ w (by positivity : (p : NNReal) ≠ 0), scale]
        apply bound <;> push_cast
        rotate_left 2
        right; left
        all_goals field_simp; nlinarith only [H, hl, hu, hk, u, j]
      rw [← scale]
      apply bound <;> push_cast
      rotate_left 2
      right; right
      all_goals unfold lo at hj; nlinarith only [r, ht, hj, hl, H, i]
  · intro M B d d' hd S hS
    rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
    have hi := hc.nonneg_memLp_indicator hS
    simp [*, hF _ ((hw _).nonneg_memLp_indicator hS)]
    rw [fiber_projective_lines_eq_field B' _ _ hi, fiberField, field_eq_two_lines_of_support B'
      (admissible_fiber_field _ _ hi) (six_ne_two_projective hp) fun u ha hb μ _ ↦ by
        simp [hom, (three_point_split_directions hp _).2 u ha hb]]
    unfold N at *
    simp [hb.hom_indicator_eq_indicator_hom, (hg _).hom_indicator_eq_indicator_hom, indicator_add']

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

theorem Loc.exists_support_of_generated_subspace {Z : DigitSampleSpace → Γ} (h : Loc Z) : ∃ I, ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I :=
  h.imp fun _ => depends_on_iff_kernel_support.mp

theorem ker_le_of_factors_through {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem ker_joint_eq_inf (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :
    Setoid.ker (commonRefinement Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem entropy_kernel_eq_of_support {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I) :
    partitionEntropy I (Setoid.ker Z) = H Z := (entropy_eq_kernel_partition_entropy (depends_on_iff_kernel_support.mpr h)).symm

theorem smul_realization_eq_realization_move (g : DigitRenamingGroup) {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : g • W.F x = W.F (x.move g.1) :=
  FilteredSubspaceSystem.act_on_realized_test_function _ g h

theorem kernel_partition_admissible_of_local {Z : DigitSampleSpace → Γ} (h : Loc Z) : (IndexedPartitionFiltration.F (Setoid.ker Z)).HasFiniteFiltrationSupport :=
  (Loc.exists_support_of_generated_subspace h).imp fun _ => IndexedPartitionFiltration.isSupported_stepFiltration

theorem smul_partitionFiltration (g : DigitRenamingGroup) {Z : DigitSampleSpace → Γ} (h : Loc Z) : g • kernelPartitionFiltration W Z = kernelPartitionFiltration W (renameDigits g Z) := by
  rw [kernelPartitionFiltration, kernelPartitionFiltration, smul_realization_eq_realization_move g (kernel_partition_admissible_of_local h), IndexedPartitionFiltration.stepFiltration_move_eq, ker_rename_digits]

theorem partitionFiltration_eq_of_mutual_factor {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) :
    kernelPartitionFiltration W Z = kernelPartitionFiltration W Z' := by rw [kernelPartitionFiltration, kernelPartitionFiltration, le_antisymm (ker_le_of_factors_through h') (ker_le_of_factors_through h)]

theorem partitionFiltration_fixed_by_stabilizer {Z : DigitSampleSpace → Γ} (h : Loc Z) : IsFixedOverVariable Z (kernelPartitionFiltration W Z) := fun g hg => by rw [smul_partitionFiltration g h, hg]

theorem partitionFiltration_equivariant [Fintype Γ] : Eqv (kernelPartitionFiltration W : (DigitSampleSpace → Γ) → W.M.F) := fun g _ hE => smul_partitionFiltration g hE.1

theorem partitionFiltration_const (c : Γ) : kernelPartitionFiltration W (fun _ => c) = 0 := by
  rw [kernelPartitionFiltration, show Setoid.ker (fun _ : DigitSampleSpace => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.realization_zero_test_function

/-- When a second variable factors through a local variable, their partition filtrations pair to the entropy of the second variable. -/
theorem pairing_partition_of_factors_through {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) :
    conePairing (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.exists_support_of_generated_subspace h
  obtain ⟨hc, hi⟩ := IndexedPartitionFiltration.chainCompatible_and_innerProd_step hI (ker_le_of_factors_through h')
  rw [kernelPartitionFiltration, kernelPartitionFiltration, W.realization_inner_eq_support_pairing hc, hi, entropy_kernel_eq_of_support (le_trans hI (ker_le_of_factors_through h'))]

theorem norm_sq_partitionFiltration {Z : DigitSampleSpace → Γ} (h : Loc Z) : radialNorm (kernelPartitionFiltration W Z) ^ 2 = H Z :=
  (MetricCone.cone_pairing_self _).symm.trans (pairing_partition_of_factors_through h fun _ _ e => e)

private theorem pair_input_supp {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I ∧ ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z') I ∧
      ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker (commonRefinement Z Z')) I :=
  (Loc.exists_support_of_generated_subspace (h.commonRefinement h')).imp fun _ hI =>
    ⟨le_trans hI (ker_le_of_factors_through (DigitProbabilityLemmas.determined_by_pair_left Z Z')),
      le_trans hI (ker_le_of_factors_through (DigitProbabilityLemmas.determined_by_pair_right Z Z')), hI⟩

/-- The slope law of a local partition filtration is centered Gaussian with variance equal to its entropy. -/
theorem law_partitionFiltration_gaussian {Z : DigitSampleSpace → Γ} (h : Loc Z) :
    (kernelPartitionFiltration W Z).slopeMeasure = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine ValuedFiltration.slope_measure_eq_of_real_Ici _ fun a => ?_
  show _ = RankedSubspaceSystem.subspaceRank _
  rw [← norm_sq_partitionFiltration (W := W) h, kernelPartitionFiltration, (W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local h)).2, W.realization_step_rank_eq_gaussian (kernel_partition_admissible_of_local h), gaussianTailProb,
    show {z : ℝ | a ≤ (IndexedPartitionFiltration.F (Setoid.ker Z)).norm * z} =
      ((IndexedPartitionFiltration.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]


/-- The distance between two local partition filtrations is bounded by the sum of square roots of their two conditional entropies. -/
theorem dist_partition_le_joint_entropy {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ √(H (commonRefinement Z Z') - H Z') + √(H (commonRefinement Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := pair_input_supp h h'
  have e := W.realization_dist_le_inf_stat h₁ h₂
  rwa [← ker_joint_eq_inf, entropy_kernel_eq_of_support h₁, entropy_kernel_eq_of_support h₂, entropy_kernel_eq_of_support h₃] at e

/-- Independent variables have orthogonal partition filtrations whose convolution is the joint partition filtration. -/
theorem partition_joint_eq_box_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') :
    kernelPartitionFiltration W (commonRefinement Z Z') = kernelPartitionFiltration W Z ⊞₂ kernelPartitionFiltration W Z' ∧ conePairing (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') = 0 := by
  have hp := h.1.commonRefinement h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := pair_input_supp h.1 h.2.1
  have hs := W.realization_dist_sq_eq_inf_stat h₁ h₂
  rw [← ker_joint_eq_inf, entropy_kernel_eq_of_support h₁, entropy_kernel_eq_of_support h₂, entropy_kernel_eq_of_support h₃, h.H] at hs
  have hOrthogonalPairings : MetricCone.conePairing (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') = 0 := by
    unfold MetricCone.conePairing; rw [norm_sq_partitionFiltration h.1, norm_sq_partitionFiltration h.2.1, kernelPartitionFiltration, kernelPartitionFiltration, hs (Or.inr (Or.inr rfl))]; ring
  have hb := MetricCone.radial_norm_sq_box (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z')
  rw [hOrthogonalPairings, norm_sq_partitionFiltration h.1, norm_sq_partitionFiltration h.2.1] at hb
  refine ⟨MetricCone.eq_box_of_norm_and_pairing_bounds ((sq_le_sq₀ (MetricCone.radial_norm_nonneg _) (MetricCone.radial_norm_nonneg _)).1
    (by rw [norm_sq_partitionFiltration hp, h.H, hb]; linarith)) ?_, hOrthogonalPairings⟩
  rw [hb, pairing_partition_of_factors_through hp (DigitProbabilityLemmas.determined_by_pair_left Z Z'),
    pairing_partition_of_factors_through hp (DigitProbabilityLemmas.determined_by_pair_right Z Z')]
  linarith

theorem law_mean_invariant_under_action (g : DigitRenamingGroup) (y : W.M.F) : (g • y).slopeMeasure = y.slopeMeasure ∧ (g • y).slopeMoment = y.slopeMoment :=
  ⟨RankedSubspaceSystem.map_filtration_slope_measure _ (W.subspace_action_preserves_rank g Unit) y, W.filtration_action_preserves_mean g y⟩

theorem opposite_compatible_smul_action (g : DigitRenamingGroup) {n n' y : W.M.F} (h : ValuedFiltration.IsSplitAlongFiltration n n' y) :
    ValuedFiltration.IsSplitAlongFiltration (g • n) (g • n') (g • y) := fun a => by
  have e : g • ValuedFiltration.unitStep (y.step a) = ValuedFiltration.unitStep ((g • y).step a) :=
    (ValuedFiltration.map_valuation_preserving_unit_step _ _ _ _ : RankedSubspaceSystem.mapFiltration (W.act.hom g) (W.subspace_action_preserves_rank g Unit) (ValuedFiltration.unitStep (y.step a)) = _)
  have conePairing : ∀ x z : W.M.F, MetricCone.conePairing (g • x) (g • z) = MetricCone.conePairing x z := W.filtration_action_preserves_inner g
  simpa only [ValuedFiltration.IsSplitElement, ← e, conePairing] using h a

theorem opposite_smul_action (g : DigitRenamingGroup) {n n' : W.M.F} (h : ValuedFiltration.IsOppositeFiltration n n') : ValuedFiltration.IsOppositeFiltration (g • n) (g • n') :=
  RankedSubspaceSystem.opposite_map_filtration _ (W.subspace_action_preserves_rank g Unit) h

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

private theorem setoid_sup_of_rel_chain {r s : Setoid (ConfigSpace RichIndex)} {ω μ ω' : ConfigSpace RichIndex} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem agreeOn_sdiff_eq_sup (A I : Finset RichIndex) : coordPartition (A \ I) = coordPartition A ⊔ complCoordPartition I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (HasSpliceSupportBounds.coordPartition_anti Finset.sdiff_subset) HasSpliceSupportBounds.complCoordPartition_le_diff)
  simp only [HasSpliceSupportBounds.coordPartition_iff, Finset.mem_sdiff] at h
  exact setoid_sup_of_rel_chain (μ := fun n => if n ∈ I then ω n else ω' n)
    (HasSpliceSupportBounds.coordPartition_iff.2 fun _ _ => by grind) (HasSpliceSupportBounds.complCoordPartition_iff.2 fun _ _ => by grind)

theorem off_block_sdiff_setoid_eq_inf (A I : Finset RichIndex) : complCoordPartition (A \ I) = coordPartition I ⊓ complCoordPartition A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, HasSpliceSupportBounds.coordPartition_iff, HasSpliceSupportBounds.complCoordPartition_iff, Finset.mem_sdiff]; grind

theorem coordinate_setoid_union_eq_inf (I J : Finset RichIndex) : coordPartition (I ∪ J) = coordPartition I ⊓ coordPartition J :=
  DigitProbabilityLemmas.coordinate_setoid_union_eq_inf I J

theorem agreeOutside_union_eq_sup (I J : Finset RichIndex) : complCoordPartition (I ∪ J) = complCoordPartition I ⊔ complCoordPartition J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (HasSpliceSupportBounds.complCoordPartition_mono Finset.subset_union_left) (HasSpliceSupportBounds.complCoordPartition_mono Finset.subset_union_right))
  simp only [HasSpliceSupportBounds.complCoordPartition_iff, Finset.mem_union, not_or] at h
  exact setoid_sup_of_rel_chain (μ := fun n => if n ∈ I then ω' n else ω n)
    (HasSpliceSupportBounds.complCoordPartition_iff.2 fun _ _ => by grind) (HasSpliceSupportBounds.complCoordPartition_iff.2 fun _ _ => by grind)

theorem complCoord_move_disjoint {g : DigitRenamingGroup} {I I' : Finset RichIndex} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (complCoordPartition I).move g.1 = complCoordPartition I := by
  rw [DigitProbabilityLemmas.off_block_setoid_eq_inf_of_disjoint hd, ConstraintTerm.partition_move_inf, hg.renaming_fixes_coord_and_compl.1,
    (hg.mono Finset.subset_union_right).renaming_fixes_coord_and_compl.2]

theorem step_smul_action (g : DigitRenamingGroup) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

/-- An action that transports both support relations sends the corresponding generating steps into the transported support family. -/
theorem map_generated_steps_of_move {g : DigitRenamingGroup} {J J' : Finset RichIndex} (h₁ : (coordPartition J).move g.1 = coordPartition J')
    (h₂ : (complCoordPartition J).move g.1 = complCoordPartition J') {U : W.M.Sub Unit} (hU : U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J) :
    (W.act.hom g).app Unit U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.realization_step_equivariant g x a ⟨_, hx⟩⟩

theorem generating_steps_mono_support {I J : Finset RichIndex} (h : I ⊆ J) :
    supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I ⊆ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, HasSpliceSupportBounds.isSupportedFiltration_mono hx h, e⟩

theorem action_fixes_steps_of_disjoint_support {g : DigitRenamingGroup} {I J : Finset RichIndex} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.realization_step_equivariant g x a hx, hxJ.move_eq_self_of_disjoint hg hd]

theorem IsGeneratedAwaySubspace.move {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h₁ : (coordPartition I').move g.1 = coordPartition I)
    (h₂ : (complCoordPartition I').move g.1 = complCoordPartition I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : IsGeneratedAwaySubspace W I' S) :
    IsGeneratedAwaySubspace W I ((W.act.hom g).app ι S) := by
  refine RankedSubspaceSystem.hom_app_mem_generated_closure (W.subspace_action_preserves_rank g ι) (fun U hU => ?_) h
  obtain ⟨J, shift_scale_tendsto_atTop, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, hComplementMoveFormula⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).renaming_fixes_coord_and_compl
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, shift_scale_tendsto_atTop.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, map_generated_steps_of_move ?_ ?_ (generating_steps_mono_support hJ' hU)⟩
  · rw [agreeOn_sdiff_eq_sup, ConstraintTerm.partition_move_sup, hfB, h₂, ← agreeOn_sdiff_eq_sup]
  · rw [off_block_sdiff_setoid_eq_inf, ConstraintTerm.partition_move_inf, h₁, hComplementMoveFormula, ← off_block_sdiff_setoid_eq_inf]

theorem IsGeneratedAwayFiltration.move {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h₁ : (coordPartition I').move g.1 = coordPartition I)
    (h₂ : (complCoordPartition I').move g.1 = complCoordPartition I) {y : W.M.F} (h : IsGeneratedAwayFiltration W I' y) :
    IsGeneratedAwayFiltration W I (g • y) := fun t => IsGeneratedAwaySubspace.move h₁ h₂ (h t)

theorem is_closed_lattice_generated_unit (𝒰 : Set (W.M.Sub Unit)) : IsClosedValuedSublattice (W.M.generatedSubspaceClosure 𝒰 Unit) where
  top := by
    rw [← SubspaceSystem.Sub.subspace_pullback_zero (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact RankedSubspaceSystem.generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.comap 0 (SubspaceSystem.IsGeneratedSubspace.bot Unit))
  bot := RankedSubspaceSystem.generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.bot Unit)
  sup := (RankedSubspaceSystem.isClosedFamily_generatedClosure 𝒰).sup
  inf := (RankedSubspaceSystem.isClosedFamily_generatedClosure 𝒰).inf
  lim := fun _ => RankedSubspaceSystem.mem_generated_closure_of_approx

/-- The filtrations generated away from a finite support form a closed cone. -/
theorem is_closed_cone_generated_away (I : Finset RichIndex) :
    IsBoxCone {y | IsGeneratedAwayFiltration W I y} ∧ IsClosed {y | IsGeneratedAwayFiltration W I y} :=
  have h := is_closed_lattice_generated_unit (W := W) (generatorsAwayFrom W I)
  ⟨⟨h.zero_filtration_step, fun c _ => h.smul_filtration_step c, fun _ hx _ => h.filtration_box_step hx⟩, h.isClosed_step_range_in_sublattice⟩

theorem IsGeneratedAwayFiltration.mono {I J : Finset RichIndex} {y : W.M.F} (h : IsGeneratedAwayFiltration W I y)
    (shift_scale_tendsto_atTop : J ⊆ I) : IsGeneratedAwayFiltration W J y :=
  fun t => RankedSubspaceSystem.generated_subspace_closure_mono (𝒰 := generatorsAwayFrom W I) (𝒰' := generatorsAwayFrom W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left shift_scale_tendsto_atTop, hU⟩) (h t)

theorem IsGeneratedAwayFiltration.g {I I' : Finset RichIndex} {y : W.M.F} (h : IsGeneratedAwayFiltration W I y) {g : DigitRenamingGroup}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : IsGeneratedAwayFiltration W I (g • y) := by
  refine h.move ?_ (complCoord_move_disjoint hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, agreeOn_sdiff_eq_sup, ConstraintTerm.partition_move_sup,
    (hg.mono Finset.subset_union_right).renaming_fixes_coord_and_compl.1, hg.renaming_fixes_coord_and_compl.2]

/-- A filtration is supported on a finite coordinate set if each step lies in the closure of the system generated from that set. -/
theorem supported_filtration_of_steps {I : Finset RichIndex} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.generatedSubspaceClosure (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) Unit) : IsFixedOffCoordinates I y :=
  fun g _ hg hd => ValuedFiltration.ext (funext fun t => by
    rw [step_smul_action]
    exact RankedSubspaceSystem.hom_app_eq_self_on_generated_closure (W.subspace_action_preserves_rank g Unit)
        (fun _ => action_fixes_steps_of_disjoint_support hg hd.symm) (h t))

theorem realization_supported_of_input_support {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) : IsFixedOffCoordinates I (W.F x) :=
  supported_filtration_of_steps fun t => RankedSubspaceSystem.generated_mem_generated_closure (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

/-- Every subspace generated by filtration steps is already generated by steps from some finite coordinate set. -/
theorem exists_finite_support_of_generated {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubspaceSystem.IsGeneratedSubspace W.generatingFiltrationSteps ι S) :
    ∃ I, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, shift_scale_tendsto_atTop⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (generating_steps_mono_support Finset.subset_union_left hU);
        exact shift_scale_tendsto_atTop.mono fun _ hU => .gen (generating_steps_mono_support Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

/-- In a dense filtered system, every finite-arity subspace admits generated subspaces arbitrarily close in rank distance. -/
theorem exists_generated_subspace_dist_lt {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, SubspaceSystem.IsGeneratedSubspace W.generatingFiltrationSteps ι T ∧ ContinuousValuedLattice.valuationDistance S T < ε :=
  (show S ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι by rw [FilteredSubspaceSystem.IsDense.dense]; trivial) ε hε

/-- Every filtration in a dense system admits an approximation with finitely many distinct steps generated from a single finite support. -/
theorem exists_finite_step_support_approx (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset RichIndex) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, supportSubspaceClass⟩ := Metric.dense_iff.1
    (ValuedFiltration.dense_finite_range_steps_in_dense_set (𝒟 := {S | SubspaceSystem.IsGeneratedSubspace W.generatingFiltrationSteps Unit S}) (.gen W.top_mem_generating_filtration_steps) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => exists_generated_subspace_dist_lt a) y ε hε
  have := fin.fintype
  choose names hFiniteApproximationData using fun S : Set.range z.step => exists_finite_support_of_generated (S.2.choose_spec ▸ supportSubspaceClass _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (hFiniteApproximationData ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (generating_steps_mono_support (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

/-- An involutive coordinate permutation transports the agreement and complement agreement relations back from the image support. -/
private theorem move_support_relations_involutive {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (permuteDigitIndex τ))
    (A : Finset RichIndex) : ConstraintTerm.move (digitCoordinatePermutation τ) (coordPartition (A.image (permuteDigitIndex τ))) = coordPartition A ∧
      ConstraintTerm.move (digitCoordinatePermutation τ) (complCoordPartition (A.image (permuteDigitIndex τ))) = complCoordPartition A := by
  have point (ω : DigitSampleSpace) (m : RichIndex) : digitCoordinatePermutation τ ω (permuteDigitIndex τ m) = ω m := by
    simp only [digitCoordinatePermutation, permuteDigitIndex, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [ConstraintTerm.move, DigitProbabilityLemmas.coordinate_permutation_symm_eq_self inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, HasSpliceSupportBounds.coordPartition_iff, HasSpliceSupportBounds.complCoordPartition_iff]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem IsFixedOffCoordinates.complCoordPartition {I I' : Finset RichIndex} {y : W.M.F} (h : IsFixedOffCoordinates I y) (hd : Disjoint I' I) :
    IsGeneratedAwayFiltration W I' y := by
  refine (is_closed_cone_generated_away I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, supportSubspaceClass⟩ := exists_finite_step_support_approx y (half_pos hε)
  obtain ⟨g, I'', of_filtration_steps, ex⟩ := exists_fresh_digit_block_swap I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at of_filtration_steps
  have fix : g • y = y := h g _ (IsDigitBlockSwap.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, of_filtration_steps.2.1.symm⟩)
  obtain ⟨τ, hg, inv, integerMatrixSubspaceImage, -⟩ := ex
  obtain ⟨hMoveInsideRelation, hMoveOutsideRelation⟩ := move_support_relations_involutive inv I'
  rw [← hg, integerMatrixSubspaceImage] at hMoveInsideRelation hMoveOutsideRelation
  refine ⟨g • z, IsGeneratedAwayFiltration.move hMoveInsideRelation hMoveOutsideRelation fun t => RankedSubspaceSystem.generated_mem_generated_closure
    (SubspaceSystem.IsGeneratedSubspace.mono (𝒱 := generatorsAwayFrom W I'') (fun _ hU => .gen ⟨J, of_filtration_steps.2.2, hU⟩) (supportSubspaceClass t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end Shukta.DigitFiltrations
end
end
end
