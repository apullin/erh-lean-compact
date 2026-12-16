module

public import TensorValuation.Transfer.DeterministicProducts
public import TensorValuation.Transfer.MatrixUltralimits
public import TensorValuation.Gaussian.OrderedMatrixValues
public import TensorValuation.Gaussian.PartitionMatrixLaws
public import TensorValuation.Transfer.WeightedTensors
import TensorValuation.Convex.ParameterizedValuations
public import TensorValuation.Gaussian.DirectionalLaws

/-! Constructs fixed-support transfer limits and evaluates product-coordinate copy pairings through four-point place measures. -/

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.TensorValuations.PartitionChainModels

/-- Convergence transfers between two functions when each is eventually bounded by every factor greater than one times the other. -/
theorem tendsto_of_eventual_mul_comparison {S : Type} {𝒰 : Filter S} {P Q : S → ℝ} {L : ℝ} (hP : Tendsto P 𝒰 (𝓝 L))
    (h : ∀ η : ℝ, 1 < η → ∀ᶠ j in 𝒰, P j ≤ η * Q j ∧ Q j ≤ η * P j) : Tendsto Q 𝒰 (𝓝 L) := by
  have key (x y : ℝ) (hxy : x < y) : ∃ η : ℝ, 1 < η ∧ η * x < y := by
    have h1 : ∀ᶠ η in 𝓝[>] (1 : ℝ), η * x < y := nhdsWithin_le_nhds <|
      ((continuous_id.mul continuous_const).tendsto' 1 x (one_mul x)).eventually (gt_mem_nhds hxy)
    exact (h1.and self_mem_nhdsWithin).exists.imp fun η h => ⟨h.2, h.1⟩
  rw [tendsto_order] at hP ⊢
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hab, hbL⟩ := exists_between ha
    obtain ⟨η, hη, hForwardMultiplicativeBound⟩ := key a b hab
    filter_upwards [hP.1 b hbL, h η hη] with j hj h'
    nlinarith [h'.1]
  · obtain ⟨b, hIntermediateAboveLowerBound, hba⟩ := exists_between ha
    obtain ⟨η, hη, hReverseMultiplicativeBound⟩ := key b a hba
    filter_upwards [hP.2 b hIntermediateAboveLowerBound, h η hη] with j hj h'
    nlinarith [h'.2]

end Shukta.TensorValuations.PartitionChainModels
namespace Shukta.TensorValuations.FiltrationTransferApproximation
open HeckeAnalyticTransfer

variable {I I' J : Finset BinaryIndex} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BinaryIndex) (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (projectiveLineRepresentative 1 (fun k => (filtrationTransfer I j (b k).c).up (-(b k).h)) (fun i => (filtrationTransfer I j (a i).c).up (a i).h)
    m).ex F 1

private theorem filtration_transfer_approximation {A B : Type} (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [mul, up]; congr 1; ring

private theorem tendsto_matrix_pairing_with_zero_factor (I' : Finset BinaryIndex) {b : κ → Tag (IndexedPartitionFiltration BinaryIndex)}
    {a : ι → Tag (IndexedPartitionFiltration BinaryIndex)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) natHyperfilter (𝓝 v)) :
    Tendsto (fun j => (projectiveLineRepresentative 1
      (fun k : κ × Unit => ((filtrationTransfer I j (b k.1).c).mul (filtrationTransfer I' j .inducedConstruction)).up (-(b k.1).h))
      (fun i : ι × Unit => ((filtrationTransfer I j (a i.1).c).mul (filtrationTransfer I' j .inducedConstruction)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) natHyperfilter (𝓝 v) := by
  have s0 : ∀ j, 0 ≤ ∑ k, (filtrationTransfer I j (b k).c).placeRadius := fun j => sum_nonneg fun _ _ => place_radius_nonneg _
  have s1 : ∀ j, 0 ≤ ∑ i, (filtrationTransfer I j (a i).c).placeRadius := fun j => sum_nonneg fun _ _ => place_radius_nonneg _
  have hR := ((tendsto_finsetSum univ fun k _ => tendsto_filtration_transfer_place_radius I (b k).c).add
    (tendsto_finsetSum univ fun i _ => tendsto_filtration_transfer_place_radius I (a i).c)).mono_left Nat.hyperfilter_le_atTop
  have hUniformUpperOrConvexity : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (filtrationTransfer I j (b k).c).placeRadius +
      ∑ i, (filtrationTransfer I j (a i).c).placeRadius) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) natHyperfilter (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const _).div_const 1))
  simp only [filtration_transfer_approximation]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hUniformUpperOrConvexity ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono Nat.hyperfilter_le_atTop] with j hj
    have := BalancedWindowWord.nonempty_of_construction (le_of_max_le_left hj)
    have := BalancedWindowWord.nonempty_of_construction (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := exp_kronecker_two_sided_bounds F one_pos (fun k => (filtrationTransfer I j (b k).c).up (-(b k).h))
      (fun i => (filtrationTransfer I j (a i).c).up (a i).h) m (fun _ : Unit => sumCopyFamily (BalancedWindowWord I' j))
      (fun _ => sumCopyFamily _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (filtrationTransfer I j (b k).c).placeRadius) (fun k _ => place_radius_nonneg _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (filtrationTransfer I j (a i).c).placeRadius) (fun i _ => place_radius_nonneg _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (copy_family_place_radius_zero _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (copy_family_place_radius_zero _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [exp_unit_matrix_pairing, exp_copy_pairing_self F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (fun k => (IsTensorReducible.reductionChain_refl _).mul zero_filtration_copy_equivalent.2)
        (fun i => (IsTensorReducible.reductionChain_refl _).mul zero_filtration_copy_equivalent.2) _) one_pos)
    | exact (WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (fun k => (IsTensorReducible.reductionChain_refl _).mul zero_filtration_copy_equivalent.1)
        (fun i => (IsTensorReducible.reductionChain_refl _).mul zero_filtration_copy_equivalent.1) _) one_pos).trans h2

set_option warn.classDefReducibility false in
open Classical in
/-- Returns the input filtration if it is admissible on the support and the zero filtration otherwise. -/
def supportedTruncation (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : IndexedPartitionFiltration BinaryIndex := if IsSupportedValidFiltration I x then x else .inducedConstruction

theorem supported_truncation_admissible (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : IsSupportedValidFiltration I (supportedTruncation I x) := by
  unfold supportedTruncation; split_ifs with h
  exacts [h, zero_filtration_supported_valid I]

theorem supported_truncation_eq_self {x : IndexedPartitionFiltration BinaryIndex} (h : IsSupportedValidFiltration I x) : supportedTruncation I x = x := by
  simp [supportedTruncation, h]

/-- The supported truncations of tagged inputs give matrix pairings converging to the proposed rank on a fixed support. -/
structure IsFixedSupportTransferLimit (F : Flat) (I : Finset BinaryIndex) (r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (supportedTruncation I) ∘ b) (Tag.map (supportedTruncation I) ∘ a) m) natHyperfilter (𝓝 (r.N b a m))

/-- Every fixed support admits a matrix transfer limit compatible with scalar shifts. -/
theorem exists_fixed_support_transfer_limit (F : Flat) (I : Finset BinaryIndex) : ∃ r, IsFixedSupportTransferLimit F I r ∧ r.IsScalarShiftCompat := by
  obtain ⟨r, hr, hs⟩ := exists_matrix_transfer_ultralimit F natHyperfilter one_pos (fun c j => filtrationTransfer I j (supportedTruncation I c))
    (fun c j => filtrationTransfer I j (supportedTruncation I c)) (fun c => (tendsto_filtration_transfer_place_radius I _).mono_left Nat.hyperfilter_le_atTop)
    (fun c => (tendsto_filtration_transfer_place_radius I _).mono_left Nat.hyperfilter_le_atTop)
    fun c r => (eventually_bounded_filtration_pairing F (supported_truncation_admissible I c) (supported_truncation_admissible I r) one_pos).imp fun B hB => Nat.hyperfilter_le_atTop hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem tag_supported_truncation_eq_self {a : ι → Tag (IndexedPartitionFiltration BinaryIndex)} (ha : ∀ i, IsSupportedValidFiltration I (a i).c) :
    Tag.map (supportedTruncation I) ∘ a = a :=
  funext fun i => Tag.ext (supported_truncation_eq_self (ha i)) rfl

theorem IsFixedSupportTransferLimit.tendsto_defect_sequence {r} (h : IsFixedSupportTransferLimit F I r) {b : κ → Tag (IndexedPartitionFiltration BinaryIndex)} {a : ι → Tag (IndexedPartitionFiltration BinaryIndex)}
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c) (ha : ∀ i, IsSupportedValidFiltration I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) natHyperfilter (𝓝 (r.N b a m)) := by
  simpa only [tag_supported_truncation_eq_self hb, tag_supported_truncation_eq_self ha] using h.lim b a m

theorem IsFixedSupportTransferLimit.tendsto_fixed_support_of_subset {r} (h : IsFixedSupportTransferLimit F J r) (shift_scale_tendsto_atTop : I ⊆ J) {b : κ → Tag (IndexedPartitionFiltration BinaryIndex)}
    {a : ι → Tag (IndexedPartitionFiltration BinaryIndex)} (hb : ∀ k, IsSupportedValidFiltration I (b k).c) (ha : ∀ i, IsSupportedValidFiltration I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) natHyperfilter (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := exists_fixed_support_transfer_limit F I
  have hu := h.tendsto_defect_sequence (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono shift_scale_tendsto_atTop) (fun i => (ha i.1).mono shift_scale_tendsto_atTop)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset shift_scale_tendsto_atTop] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact OrderedMatrixValue.of_reindexing r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  have hc := fun {η : ℝ} (hη : 1 < η) => eventually_disjoint_add_product_compare F (disjoint_sdiff (s := I) (t := J))
    (fun k : κ × Unit => ⟨((b k.1).c, .inducedConstruction), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .inducedConstruction), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, zero_filtration_supported_valid _⟩) (fun i => ⟨ha i.1, zero_filtration_supported_valid _⟩) hη
  simp only [(add_zeroFiltration_right _).1] at hc
  rw [← e, tendsto_nhds_unique hu (PartitionChainModels.tendsto_of_eventual_mul_comparison (tendsto_matrix_pairing_with_zero_factor _ (h'.tendsto_defect_sequence hb ha m))
    fun η hη => ((hc hη).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => hj.symm)]
  exact h'.tendsto_defect_sequence hb ha m

/-- For each filtration, supported truncation is constant on all sufficiently large supports and the resulting filtration is admissible there. -/
private theorem exists_eventually_fixed_truncation (x : IndexedPartitionFiltration BinaryIndex) :
    ∃ I x', IsSupportedValidFiltration I x' ∧ ∀ J, I ⊆ J → supportedTruncation J x = x' := by
  by_cases h : ∃ I, IsSupportedValidFiltration I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J hJ => supported_truncation_eq_self (hI.mono hJ)⟩
  · exact ⟨∅, _, zero_filtration_supported_valid ∅, fun J _ => if_neg fun hJ => h ⟨J, hJ⟩⟩

private theorem eventually_constant_support_rank {r : Finset BinaryIndex → TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)}
    (h : ∀ J, IsFixedSupportTransferLimit F J (r J)) (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose rowSupportSets encodedStatusWeight hb hSecondWitness using fun k => exists_eventually_fixed_truncation (b k).c
  choose Ia xa ha hExpLogEquality using fun i => exists_eventually_fixed_truncation (a i).c
  let I₀ := univ.biUnion rowSupportSets ∪ univ.biUnion Ia
  have hRightStepsInClass : ∀ k, rowSupportSets k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem rowSupportSets (mem_univ k)).trans subset_union_left
  have hLeftStepsInClass : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (IndexedPartitionFiltration BinaryIndex) := fun k => ⟨encodedStatusWeight k, (b k).h⟩
  let a' : ι → Tag (IndexedPartitionFiltration BinaryIndex) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, IsSupportedValidFiltration I₀ (b' k).c := fun k => (hb k).mono (hRightStepsInClass k)
  have ha' : ∀ i, IsSupportedValidFiltration I₀ (a' i).c := fun i => (ha i).mono (hLeftStepsInClass i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J shift_scale_tendsto_atTop => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (supportedTruncation J) ∘ b = b' from funext fun k => Tag.ext (hSecondWitness k J ((hRightStepsInClass k).trans shift_scale_tendsto_atTop)) rfl,
    show Tag.map (supportedTruncation J) ∘ a = a' from
      funext fun i => Tag.ext (hExpLogEquality i J ((hLeftStepsInClass i).trans shift_scale_tendsto_atTop)) rfl] at l1
  have scaled_q_le_row_capacity := (h J).tendsto_defect_sequence (fun k => (hb' k).mono shift_scale_tendsto_atTop)
    (fun i => (ha' i).mono shift_scale_tendsto_atTop) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 scaled_q_le_row_capacity).trans
    (tendsto_nhds_unique ((h J).tendsto_fixed_support_of_subset shift_scale_tendsto_atTop hb' ha' m) ((h I₀).tendsto_defect_sequence hb' ha' m)))

end Shukta.TensorValuations.FiltrationTransferApproximation
open scoped ENNReal
namespace Shukta.TensorValuations

variable {I I' : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {j : ℕ}

theorem essential_levels_present_finite_support (hx : x.HasFiniteFiltrationSupport) : HasFiltrationBreakpoints x (essentialLevels x) :=
  FiltrationTransferApproximation.essential_levels_present_finite_support hx
theorem essential_levels_subset {E : Finset ℝ} (h : HasFiltrationBreakpoints x E) : essentialLevels x ⊆ E :=
  FiltrationTransferApproximation.essential_levels_subset h
theorem zero_filtration_copy_equivalent : (filtrationTransfer I j IndexedPartitionFiltration.inducedConstruction).IsCopyFamilyEquivalent :=
  FiltrationTransferApproximation.zero_filtration_copy_equivalent
theorem filtration_transfer_scale_equivalent (hx : x.HasFiniteFiltrationSupport) {y : ℝ} (hy : 0 ≤ y) :
    (filtrationTransfer I j (scaleFiltrationRay x y)).Eqv ((filtrationTransfer I j x).scaleFiltration y) :=
  FiltrationTransferApproximation.filtration_transfer_scale_equivalent hx hy
theorem filtration_transfer_mirror_equivalent : (filtrationTransfer I j x).transpose_of_mirror.Eqv (filtrationTransfer I j x) :=
  FiltrationTransferApproximation.filtration_transfer_mirror_equivalent
theorem tendsto_filtration_transfer_place_radius (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) :
    Tendsto (fun j => (filtrationTransfer I j x).placeRadius) atTop (𝓝 0) :=
  FiltrationTransferApproximation.tendsto_filtration_transfer_place_radius I x
theorem eventually_bounded_filtration_pairing (F : Flat) {x y : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) (hy : IsSupportedValidFiltration I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (commonRefinement s (filtrationTransfer I j y) (filtrationTransfer I j x)).ex F s ≤ B :=
  FiltrationTransferApproximation.eventually_bounded_filtration_pairing F hx hy hs

theorem eventually_disjoint_add_product_compare (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c.1 ∧ IsSupportedValidFiltration I' (b k).c.2)
    (ha : ∀ i, IsSupportedValidFiltration I (a i).c.1 ∧ IsSupportedValidFiltration I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (projectiveLineRepresentative 1 (fun k => (filtrationTransfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (filtrationTransfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (projectiveLineRepresentative 1 (fun k => ((filtrationTransfer I j (b k).c.1).mul (filtrationTransfer I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((filtrationTransfer I j (a i).c.1).mul (filtrationTransfer I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  FiltrationTransferApproximation.eventually_disjoint_add_product_compare F hd b a m hb ha hη

theorem exists_filtration_transfer_limit (F : Flat) : ∃ r, IsFiltrationTransferLimit F r ∧ r.IsScalarShiftCompat := by
  choose r hr hs using FiltrationTransferApproximation.exists_fixed_support_transfer_limit F
  let U := Ultrafilter.of (atTop : Filter (Finset BinaryIndex))
  have hU : (U : Filter (Finset BinaryIndex)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := OrderedMatrixValue.exists_ultralimit_of_bounded_dist U r fun b a => by
    obtain ⟨v, statusFlagWeight⟩ := FiltrationTransferApproximation.eventually_constant_support_rank hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (statusFlagWeight.filter_mono hU).mono fun J shift_scale_tendsto_atTop => by simp [OrderedMatrixValue.trivialObject, shift_scale_tendsto_atTop]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] b a (m : Matrix κ ι ℚ), ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, statusFlagWeight⟩ := FiltrationTransferApproximation.eventually_constant_support_rank hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((statusFlagWeight.filter_mono hU).mono fun J shift_scale_tendsto_atTop => shift_scale_tendsto_atTop.symm))
    exact (statusFlagWeight.filter_mono hU).mono fun J shift_scale_tendsto_atTop => shift_scale_tendsto_atTop.trans e.symm
  refine ⟨r', ?_, ?_, ?_⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, shift_scale_tendsto_atTop, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).tendsto_fixed_support_of_subset shift_scale_tendsto_atTop hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c


theorem IsFiltrationTransferLimit.transpose_of_mirror {F F' : Flat} (hm : AreMirrorFlatValuations F F') {r} (h : IsFiltrationTransferLimit F r) :
    IsFiltrationTransferLimit F' r.transpose_of_mirror := by
  intro I ι κ _ _ b a m hb ha
  rw [OrderedMatrixValue.transpose_mirror_matrix_value]
  refine (h I (Tag.negateInput ∘ a) (Tag.negateInput ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [exp_matrix_pairing_mirror_transpose hm]
  have hLiftFixedByCoordinates : ∀ (e : HeckeAnalyticTransfer (BalancedWindowWord I j)) c, (e.up c).transpose_of_mirror = e.transpose_of_mirror.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.negateInput, neg_neg, hLiftFixedByCoordinates]
  exact le_antisymm
    (WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (fun i => filtration_transfer_mirror_equivalent.2.up le_rfl) (fun k => filtration_transfer_mirror_equivalent.2.up le_rfl) _)
      one_pos)
    (WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (fun i => filtration_transfer_mirror_equivalent.1.up le_rfl) (fun k => filtration_transfer_mirror_equivalent.1.up le_rfl) _)
      one_pos)


end Shukta.TensorValuations
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat (halfSupportIntegral)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : WeightedTensor} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

/-- The tensor is a finite sum of assignment indicators with the specified coefficients. -/
def HasWeightedTensorExpansion (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

/-- The label is determined by the restrictions of the selected assignments to a single place. -/
def IsDeterminedAtPlace (a : WeightedTensor) (φ : S → ∀ v, a.X v) (p : EuclideanPlane) {M : Type} (indexedStep : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → indexedStep s = indexedStep s'

theorem HasWeightedTensorExpansion.exists_index_of_breakpoint_mem (h : HasWeightedTensorExpansion a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra! hSideCondition
  exact hx <| (h x).trans <| sum_eq_zero fun s _ => ite_eq_right (hSideCondition s)

theorem has_expansion_of_injective_support (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : HasWeightedTensorExpansion a μ φ := by
  intro x
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [h1, sum_eq_single s (fun t _ ht => ite_eq_right fun e => ht (hφ e).symm) (by simp),
      ite_eq_left rfl]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun e => hx ⟨s, e⟩]
    by_contra h2
    exact hx (h0 x h2)

theorem HasWeightedTensorExpansion.up (h : HasWeightedTensorExpansion a μ φ) (c : ℝ) : HasWeightedTensorExpansion (a.up c) μ φ :=
  h

theorem HasWeightedTensorExpansion.of_reindexing {S' : Type} [Fintype S'] (h : HasWeightedTensorExpansion a μ φ) (e : S' ≃ S) :
    HasWeightedTensorExpansion a (μ ∘ e) (φ ∘ e) :=
  fun x => (h x).trans (e.sum_comp _).symm

theorem HasWeightedTensorExpansion.approx_profile_restrict_finset {S' : Type} [Fintype S'] {ν : S' → ℚ} (h : HasWeightedTensorExpansion a μ φ) {f : S' → S}
    (hf : Function.Injective f) (h0 : ∀ s ∉ Set.range f, μ s = 0) (hν : ∀ s, μ (f s) = ν s) : HasWeightedTensorExpansion a ν (φ ∘ f) :=
  fun x => (h x).trans
    (Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [h0 s hs]) fun s => by simp [hν]).symm


theorem total_weight_up (a : WeightedTensor) (c : ℝ) (x) : (a.up c).integratedStepPenalty x = a.integratedStepPenalty x + c :=
  (add_assoc _ _ _).symm

open Classical in
/-- Builds placewise indicators of source and target assignments arising from a common expansion index. -/
def matchedAssignmentKernel (a b : WeightedTensor) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : PlacewiseTensorKernel ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset EuclideanPlane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl <;>
      exact forall_congr' fun v => forall_congr' fun e => by first | rw [h v (Subtype.ext e)] | rw [h' v (Subtype.ext e)]

theorem eq_assignment_of_matched_factors (hk : ∀ v, IsDeterminedAtPlace b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (matchedAssignmentKernel a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have := h ((matchedAssignmentKernel a b φ ψ).p v)
  simp [matchedAssignmentKernel] at this
  obtain ⟨t, hx, hψ⟩ := this
  rw [hx v rfl]
  exact hk v t s fun u hu => (hψ u hu).symm

open Classical in
theorem prod_matched_kernel_eq_indicator (hk : ∀ v, IsDeterminedAtPlace b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (matchedAssignmentKernel a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hxs
  · subst hxs
    exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [prod_eq_zero_iff]
    by_contra! hSideCondition
    exact hxs (eq_assignment_of_matched_factors hk fun z => hSideCondition z (mem_univ z))

theorem HasWeightedTensorExpansion.integerMatrixSubspaceImage (ha : HasWeightedTensorExpansion a μ φ) (hb : HasWeightedTensorExpansion b μ ψ)
    (hk : ∀ v, IsDeterminedAtPlace b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.integratedStepPenalty (φ s) ≤ b.integratedStepPenalty (ψ s)) : a.IsTensorReducible b := by
  have hb' : ∀ x, b.T x = _ := hb
  refine WeightedTensor.IsGridStep.integerMatrixSubspaceImage ⟨matchedAssignmentKernel a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp_rw [ha x, hb', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hx' => by simp [hx']) (by simp),
      ite_eq_left rfl, prod_matched_kernel_eq_indicator hk]
    split_ifs <;> simp
  · obtain ⟨s, rfl⟩ := hb.exists_index_of_breakpoint_mem hx'
    exact eq_assignment_of_matched_factors hk hA ▸ hw s

theorem HasWeightedTensorExpansion.exp_valuation_le (ha : HasWeightedTensorExpansion a μ φ) (hb : HasWeightedTensorExpansion b μ ψ)
    (hk : ∀ v, IsDeterminedAtPlace b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.integratedStepPenalty (φ s) ≤ b.integratedStepPenalty (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← WeightedTensor.exp_channel_up F b c]
  exact (ha.integerMatrixSubspaceImage (hb.up c) hk fun s => (hw s).trans_eq (total_weight_up b c _).symm).exp_valuation_le F hG

private theorem exp_eq_of_mutual_place_determination (F : Flat) (ha : HasWeightedTensorExpansion a μ φ) (hb : HasWeightedTensorExpansion b μ ψ)
    (hab : ∀ v, IsDeterminedAtPlace b ψ (a.y v) fun s => φ s v) (hba : ∀ v, IsDeterminedAtPlace a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.integratedStepPenalty (φ s) = b.integratedStepPenalty (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.exp_valuation_le hb hab (c := 0) (by simp [hw]) F hG)
    (by simpa using hb.exp_valuation_le ha hba (c := 0) (by simp [hw]) F hG)

def productBranchAssignment {S' : Type} (a b : WeightedTensor) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') :
    ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem HasWeightedTensorExpansion.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : HasWeightedTensorExpansion a μ φ)
    (hb : HasWeightedTensorExpansion b ν ψ) : HasWeightedTensorExpansion (a.mul b) (fun s => μ s.1 * ν s.2) (productBranchAssignment a b φ ψ) := by
  intro x
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [ite_zero_mul_ite_zero]
  congr 1
  exact propext ⟨fun ⟨h1, h2⟩ => funext <| Sum.rec (congrFun h1) (congrFun h2), by rintro rfl; exact ⟨rfl, rfl⟩⟩

theorem action_unit_has_tensor_expansion {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M]
    (y : V → EuclideanPlane) :
    HasWeightedTensorExpansion (WeightedTensor.toActionUnit M y) (fun _ : M => 1) fun m _ => m := by
  refine has_expansion_of_injective_support (fun m m' h => congrFun h (Classical.arbitrary V))
    (fun m => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  have : ∀ u v, x u = x v := by_contra fun h => hx (ite_eq_right h)
  exact ⟨x (Classical.arbitrary V), funext fun u => this _ _⟩

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (indexedStep : S → M) (q : Q → EuclideanPlane) : WeightedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  fiberFintype := Sum.rec a.fiberFintype fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => indexedStep s)
    if x = Sum.rec (φ s) (fun _ => indexedStep s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  weightOffset := a.weightOffset

/-- Extends an assignment in the tensor expansion by the label associated with its expansion index. -/
def appendExpansionLabel (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (indexedStep : S → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (ext a μ φ indexedStep q).X v := Sum.rec (φ s) fun _ => indexedStep s

theorem has_expansion_of_label_extension (indexedStep : S → M) (q : Q → EuclideanPlane) : HasWeightedTensorExpansion (ext a μ φ indexedStep q) μ (appendExpansionLabel a μ φ indexedStep q) :=
  fun _ => rfl

theorem total_weight_extension_assignment (indexedStep : S → M) (q : Q → EuclideanPlane) (s : S) :
    (ext a μ φ indexedStep q).integratedStepPenalty (appendExpansionLabel a μ φ indexedStep q s) = a.integratedStepPenalty (φ s) := by
  erw [WeightedTensor.integratedStepPenalty, Fintype.sum_sum_type]
  simp [WeightedTensor.integratedStepPenalty, ext, appendExpansionLabel]

theorem IsDeterminedAtPlace.ext {p : EuclideanPlane} {N : Type} {l : S → N} (h : IsDeterminedAtPlace a φ p l) (indexedStep : S → M)
    (q : Q → EuclideanPlane) :
    IsDeterminedAtPlace (ext a μ φ indexedStep q) (appendExpansionLabel a μ φ indexedStep q) p l :=
  fun s s' hs => h s s' fun v statusFlagWeight => hs (.inl v) statusFlagWeight

theorem added_label_determined_at_place (indexedStep : S → M) (q : Q → EuclideanPlane) (p : Q) :
    IsDeterminedAtPlace (ext a μ φ indexedStep q) (appendExpansionLabel a μ φ indexedStep q) (q p) indexedStep :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem coordinate_determined_at_its_place (v : a.V) : IsDeterminedAtPlace a φ (a.y v) fun s => φ s v :=
  fun _ _ hs => hs v rfl


/-- Copies the chosen coordinate label into each new place of an expansion assignment. -/
def copyExpansionAssignment (a : WeightedTensor) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (a.copyLabelWithEquality v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem HasWeightedTensorExpansion.copyLabelWithEquality (h : HasWeightedTensorExpansion a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HasWeightedTensorExpansion (a.copyLabelWithEquality v₀ c q) μ (copyExpansionAssignment a φ v₀ c q) := by
  classical
  intro z
  dsimp only [WeightedTensor.copyLabelWithEquality]
  split_ifs with hz
  · refine (h _).trans <| sum_congr rfl fun s _ =>
      if_congr ⟨fun e => funext <| Sum.rec (congrFun e) fun p => (hz p).trans (congrArg c (congrFun e v₀)), fun e => ?_⟩ rfl rfl
    subst e
    rfl
  · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
    rintro rfl
    exact hz fun _ => rfl

omit [Fintype S] in
theorem total_weight_copy_label (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    (a.copyLabelWithEquality v₀ c q).integratedStepPenalty (copyExpansionAssignment a φ v₀ c q s) = a.integratedStepPenalty (φ s) := by
  erw [WeightedTensor.integratedStepPenalty, Fintype.sum_sum_type]
  simp [WeightedTensor.integratedStepPenalty, WeightedTensor.copyLabelWithEquality, copyExpansionAssignment]

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.EuclideanTransferModels
open HeckeAnalyticTransfer

variable {A B ι κ : Type}

/-- The transfer coefficient is the indicator that the input equals its designated assignment for the parameter. -/
def HasDeterministicAssignments (e : HeckeAnalyticTransfer A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem deterministic_of_one_and_support {e : HeckeAnalyticTransfer A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1)
    (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) : HasDeterministicAssignments e ψ := by
  intro ω z
  split_ifs with hz
  · exact hz ▸ h1 ω
  · exact not_not.1 fun h => hz (h0 ω z h)

theorem HasDeterministicAssignments.trivialObject {e : HeckeAnalyticTransfer A} {ψ : A → ∀ l, e.X l} (h : HasDeterministicAssignments e ψ) (ω : A) : e.T ω (ψ ω) = 1 := by
  rw [h, ite_eq_left rfl]

theorem HasDeterministicAssignments.eq {e : HeckeAnalyticTransfer A} {ψ : A → ∀ l, e.X l} (h : HasDeterministicAssignments e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) :
    z = ψ ω :=
  not_not.1 fun hSideCondition => hz (by rw [h, ite_eq_right hSideCondition])

section tell
variable {e : HeckeAnalyticTransfer A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type)
  [∀ p, Fintype (M p)] (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane)

/-- Augments a deterministic assignment by the new labels for its parameter. -/
def appendDeterministicLabels (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.appendFiberLabels M indexedStep q).X l :=
  Sum.rec (ψ ω) fun p => indexedStep p ω

theorem HasDeterministicAssignments.appendFiberLabels (h : HasDeterministicAssignments e ψ) : HasDeterministicAssignments (e.appendFiberLabels M indexedStep q) (appendDeterministicLabels M indexedStep q ψ) := by
  refine deterministic_of_one_and_support (fun ω => (ite_eq_left fun _ => rfl).trans (h.trivialObject ω)) fun ω z hz => ?_
  by_cases hp : ∀ p, z (.inr p) = indexedStep p ω
  · exact funext <| Sum.rec (congrFun (h.eq ((ite_eq_left hp).symm.trans_ne hz))) hp
  · exact absurd (ite_eq_right hp) hz

theorem total_weight_append_fiber_labels (ω : A) : (e.appendFiberLabels M indexedStep q).integratedStepPenalty (appendDeterministicLabels M indexedStep q ψ ω) = e.integratedStepPenalty (ψ ω) := by
  simp only [integratedStepPenalty]
  erw [Fintype.sum_sum_type]
  simp [appendFiberLabels, appendDeterministicLabels]
end tell

section unitPaddedProduct
variable [Fintype ι] {a : ι → HeckeAnalyticTransfer A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
/-- Stores the branch tag and pads the distinguished assignment with empty entries in every other branch. -/
def paddedDeterministicAssignment (a : ι → HeckeAnalyticTransfer A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (unitPaddedProduct a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem padded_deterministic_same_branch (i : ι) (ω : A) (l : (a i).L) :
    paddedDeterministicAssignment a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem padded_deterministic_other_branch {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) :
    paddedDeterministicAssignment a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem padded_product_deterministic (h : ∀ i, HasDeterministicAssignments (a i) (ψ i)) : HasDeterministicAssignments (unitPaddedProduct a) (paddedDeterministicAssignment a ψ) := by
  refine deterministic_of_one_and_support (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans <| (ite_eq_left fun j l hj => padded_deterministic_other_branch hj ω l).trans <|
      (sum_eq_single (ψ i ω) ?_ (by simp)).trans <|
      (ite_eq_left fun l => padded_deterministic_same_branch i ω l).trans ((h i).trivialObject ω)
    refine fun x _ hx => ite_eq_right fun hl => hx (funext fun l => ?_)
    exact (Option.some.inj ((padded_deterministic_same_branch i ω l).symm.trans (hl l))).symm
  · simp only [unitPaddedProduct, WeightedTensor.applySpecializationData] at hz
    split_ifs at hz with h1 h2
    · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun h3 => hx (ite_eq_right h3)
      obtain rfl := (h i).eq ((ite_eq_left h3).symm.trans_ne hx)
      funext o
      rcases o with _ | ⟨j, l⟩
      · exact h1
      · by_cases hj : j = i
        · subst hj
          rw [h3 l, padded_deterministic_same_branch]
        · rw [h2 j l hj, padded_deterministic_other_branch hj]
    all_goals exact absurd rfl hz

theorem total_weight_padded_deterministic (i : ι) (ω : A) : (unitPaddedProduct a).integratedStepPenalty (paddedDeterministicAssignment a ψ (i, ω)) = (a i).integratedStepPenalty (ψ i ω) := by
  simp only [integratedStepPenalty]
  erw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i]
  · simp [unitPaddedProduct, paddedDeterministicAssignment, add_comm]
  · intro j _ hj
    simp [unitPaddedProduct, padded_deterministic_other_branch hj]
  · simp

theorem padded_assignment_eq_imp_index {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : paddedDeterministicAssignment a ψ (i, ω) (some ⟨i, l⟩) = paddedDeterministicAssignment a ψ s' (some ⟨i, l⟩)) :
    i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  by_cases hi : i = j
  · subst hi
    simp_all [padded_deterministic_same_branch]
    exact Option.some.inj h
  · simp [padded_deterministic_same_branch, padded_deterministic_other_branch hi] at h

end unitPaddedProduct

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : HeckeAnalyticTransfer B} {u : HeckeAnalyticTransfer A} {χ : B → ∀ l, t.X l}
  {ψ : A → ∀ l, u.X l}

/-- Joins the designated row and column assignments into an assignment for their contraction. -/
def contractAssignment (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) :
    ∀ v, (contractTransfers s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem contract_has_weighted_expansion (k : B → A → ℚ) (ht : HasDeterministicAssignments t χ) (hu : HasDeterministicAssignments u ψ) :
    HasWeightedTensorExpansion (contractTransfers s t u k) (fun σ => k σ.1 σ.2) (contractAssignment s k χ ψ) := by
  intro z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  refine (congrArg₂ (fun x y => k β α * x * y) (ht β _) (hu α _)).trans ?_
  rw [mul_assoc, ite_zero_mul_ite_zero, mul_ite, mul_one, mul_one, mul_zero]
  congr 1
  exact propext ⟨fun ⟨h1, h2⟩ => funext <| Sum.rec (congrFun h1) (congrFun h2), by rintro rfl; exact ⟨rfl, rfl⟩⟩

theorem total_weight_contract_transfers (k : B → A → ℚ) (σ : B × A) :
    (contractTransfers s t u k).integratedStepPenalty (contractAssignment s k χ ψ σ) = t.integratedStepPenalty (χ σ.1) + u.integratedStepPenalty (ψ σ.2) := by
  simp only [WeightedTensor.integratedStepPenalty, integratedStepPenalty]
  erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _
end link

section pair
variable [Fintype A] (s : ℝ) {t u : HeckeAnalyticTransfer A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

/-- Joins the designated assignments of two transfers at the same alphabet value. -/
def diagonalPairingAssignment (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (commonRefinement s t u).X v :=
  Sum.rec (χ ω) (ψ ω)

open Classical in
theorem pairing_has_diagonal_expansion (ht : HasDeterministicAssignments t χ) (hu : HasDeterministicAssignments u ψ) :
    HasWeightedTensorExpansion (commonRefinement s t u) (fun _ => 1) (diagonalPairingAssignment s χ ψ) := by
  refine HasWeightedTensorExpansion.up ?_ _
  exact (contract_has_weighted_expansion s (fun β α => if β = α then 1 else 0) ht hu).approx_profile_restrict_finset
    (f := fun ω : A => (ω, ω)) (fun _ _ e => congrArg Prod.fst e)
    (fun σ hσ => ite_eq_right fun e => hσ ⟨σ.1, Prod.ext rfl e⟩) fun _ => ite_eq_left rfl

theorem total_weight_diagonal_assignment (ω : A) :
    (commonRefinement s t u).integratedStepPenalty (diagonalPairingAssignment s χ ψ ω) =
      t.integratedStepPenalty (χ ω) + u.integratedStepPenalty (ψ ω) - s * Real.log (Fintype.card A) := by
  refine (total_weight_up _ _ _).trans ?_
  rw [sub_eq_add_neg]
  exact congrArg (· + _) (total_weight_contract_transfers s _ (ω, ω))
end pair

section projectiveLineRepresentative
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → HeckeAnalyticTransfer A} {a : ι → HeckeAnalyticTransfer A}
  (m : Matrix κ ι ℚ) {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

/-- Joins the padded row and column assignments for a row index, column index, and common alphabet value. -/
def matrixPairingAssignment (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (projectiveLineRepresentative s b a m).X v := Sum.rec (paddedDeterministicAssignment b χ (σ.1.1, σ.2)) (paddedDeterministicAssignment a ψ (σ.1.2, σ.2))

open Classical in
theorem matrix_pairing_has_tensor_expansion (hb : ∀ k, HasDeterministicAssignments (b k) (χ k)) (ha : ∀ i, HasDeterministicAssignments (a i) (ψ i)) :
    HasWeightedTensorExpansion (projectiveLineRepresentative s b a m) (fun σ => m σ.1.1 σ.1.2) (matrixPairingAssignment s m χ ψ) := by
  refine HasWeightedTensorExpansion.up ?_ _
  have h := (contract_has_weighted_expansion s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (padded_product_deterministic hb)
    (padded_product_deterministic ha)).approx_profile_restrict_finset (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ e => by simp_all [Prod.ext_iff])
    (fun σ hσ => ite_eq_right fun e => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl e)⟩) (ν := fun σ => m σ.1.1 σ.1.2) fun _ => ite_eq_left rfl
  exact h

theorem total_weight_matrix_pairing (σ : (κ × ι) × A) : (projectiveLineRepresentative s b a m).integratedStepPenalty (matrixPairingAssignment s m χ ψ σ) =
    (b σ.1.1).integratedStepPenalty (χ _ σ.2) + (a σ.1.2).integratedStepPenalty (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  refine (total_weight_up _ _ _).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg (· + _) ((total_weight_contract_transfers s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))).trans ?_)
  rw [total_weight_padded_deterministic, total_weight_padded_deterministic]


end projectiveLineRepresentative

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.EuclideanTransferModels
open WeightedTensor
open Flat (halfSupportIntegral)

variable (F : Flat) {q : ℕ}

/-- Describes a finite product of coordinate alphabets or a chain presentation that identifies configurations with such a product. -/
abbrev FiniteProductCoordinates (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_fin_product {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (FiniteProductCoordinates n)) = ∑ r, Real.log (n r) := by
  simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

open Classical in
/-- Copies a product alphabet both at a base place and in its individual coordinate alphabets at the prescribed places. -/
def productCopyTransfer (n : Fin q → ℕ) (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : HeckeAnalyticTransfer (FiniteProductCoordinates n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  fiberFintype := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  weightOffset := c

variable {n : Fin q → ℕ}

/-- Records the full alphabet value at the base coordinate and each projection at its own coordinate. -/
def productCopyAssignment (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (ω : FiniteProductCoordinates n) : ∀ l, (productCopyTransfer n p₀ p c).X l :=
  Option.rec ω ω

theorem product_copy_deterministic (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : HasDeterministicAssignments (productCopyTransfer n p₀ p c) (productCopyAssignment p₀ p c) := by
  refine deterministic_of_one_and_support (fun ω => by simp [productCopyTransfer, productCopyAssignment]) fun ω z h => ?_
  simp only [productCopyTransfer] at h
  split_ifs at h with hz
  · exact funext <| Option.rec hz.1 hz.2
  · exact absurd rfl h

theorem total_weight_product_copy (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (x) : (productCopyTransfer n p₀ p c).integratedStepPenalty x = c := by
  simp [HeckeAnalyticTransfer.integratedStepPenalty, productCopyTransfer]

/-- Two equally weighted expansions have equal exponential values if each assignment is recoverable at its places from the other. -/

private theorem total_weight_eq_zero_of_zero_parts {a : WeightedTensor} (hw : ∀ v x, a.wt v x = 0) (h0 : a.weightOffset = 0) (x) : a.integratedStepPenalty x = 0 := by
  simp [integratedStepPenalty, hw, h0]

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def finiteTensorProduct (n : Fin q → ℕ) (y : Fin q → U → EuclideanPlane) : WeightedTensor where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : FiniteProductCoordinates n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  weightOffset := 0

theorem replicated_product_copy_has_expansion (y : Fin q → U → EuclideanPlane) :
    HasWeightedTensorExpansion (finiteTensorProduct n y) (fun _ : FiniteProductCoordinates n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl


theorem exp_action_unit_eq_place_measure [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → EuclideanPlane) (G : ℝ) :
    (toActionUnit M y).ex F G = Real.exp (halfSupportIntegral y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (toActionUnit M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [toActionUnit] at this
    exact one_ne_zero this
  rw [exp_channel_eq_of_tensor_ne_zero F G hT, channel_action_unit_eq_log_card]


/-- The exponential of a replicated product copy tensor factors into contributions from the place measure and cardinality of each alphabet. -/
theorem exp_replicated_product_copy_eq [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (finiteTensorProduct n y).ex F G = Real.exp ((∑ r, halfSupportIntegral (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero =>
    rw [exp_eq_of_mutual_place_determination F (replicated_product_copy_has_expansion y) ((action_unit_has_tensor_expansion Unit fun _ : Unit => (0 : EuclideanPlane)).of_reindexing (Equiv.ofUnique (FiniteProductCoordinates n) Unit)) ?_ ?_
      (fun _ => (total_weight_eq_zero_of_zero_parts (fun _ _ => rfl) rfl _).trans (total_weight_eq_zero_of_zero_parts (fun _ _ => rfl) rfl _).symm) hG,
      exp_action_unit_eq_place_measure]
    · simp
    all_goals exact fun _ s s' _ => by rw [Subsingleton.elim s s']
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hb := (action_unit_has_tensor_expansion (Fin (n 0)) (y 0)).mul (replicated_product_copy_has_expansion (n := Fin.tail n) (Fin.tail y))
    simp only [mul_one] at hb
    rw [exp_eq_of_mutual_place_determination F ((replicated_product_copy_has_expansion (n := n) y).of_reindexing (Fin.consEquiv fun r => Fin (n r))) hb ?_ ?_
      (fun _ => (total_weight_eq_zero_of_zero_parts (fun _ _ => rfl) rfl _).trans
        (total_weight_eq_zero_of_zero_parts (by rintro (v | v) x <;> rfl) (by simp [mul, toActionUnit, finiteTensorProduct]) _).symm) hG,
      exp_channel_mul, exp_action_unit_eq_place_measure, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    · rfl
    · rintro ⟨r, u⟩
      cases r using Fin.cases with
      | zero => exact fun s s' hs => hs (.inl u) rfl
      | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
    · rintro (u | ⟨r, u⟩) s s' hs
      · exact hs (0, u) rfl
      · exact hs (r.succ, u) rfl
end units

/-- The exponential pairing of product copy transfers is given by a sum of four-point place measures weighted by logarithmic coordinate sizes. -/
theorem exp_product_copy_pairing_eq (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlane) (p p' : Fin q → EuclideanPlane) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (commonRefinement s (productCopyTransfer n p₀' p' c') (productCopyTransfer n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (halfSupportIntegral ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  rw [exp_eq_of_mutual_place_determination F (pairing_has_diagonal_expansion s (product_copy_deterministic (n := n) p₀' p' c') (product_copy_deterministic p₀ p c))
    ((replicated_product_copy_has_expansion (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (FiniteProductCoordinates n)))) ?_ ?_ ?_ hG, exp_channel_up, exp_replicated_product_copy_eq F hn _ hG, log_card_fin_product hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [total_weight_diagonal_assignment, total_weight_product_copy, total_weight_product_copy]
    simp [integratedStepPenalty, up, finiteTensorProduct]

/-- Interpolating the places and offsets of product copy transfers gives a log-convex exponential matrix pairing. -/
theorem exp_product_copy_matrix_log_convex {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : EuclideanPlane) (p p' : ι → Fin q → EuclideanPlane) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlane) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (projectiveLineRepresentative s (fun k => productCopyTransfer n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => productCopyTransfer n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (projectiveLineRepresentative s (fun k => productCopyTransfer n p₀ (t k) (d k)) (fun i => productCopyTransfer n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (projectiveLineRepresentative s (fun k => productCopyTransfer n p₀ (t' k) (d' k)) (fun i => productCopyTransfer n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := projectiveLineRepresentative s (fun k => productCopyTransfer n p₀ (t k) (d k)) (fun i => productCopyTransfer n p₀ (p i) (c i)) m
  let P' := projectiveLineRepresentative s (fun k => productCopyTransfer n p₀ (t' k) (d' k)) (fun i => productCopyTransfer n p₀ (p' i) (c' i)) m
  convert exp_channel_log_convex F P P.y P'.y P.wt P'.wt P.weightOffset P'.weightOffset hθ hG using 3
  · simp only [P, P', projectiveLineRepresentative, contractTransfers, up, replacePlacesAndWeights]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp [HeckeAnalyticTransfer.unitPaddedProduct, productCopyTransfer] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by simp : (0 : ℝ) = _ * 0 + _ * 0)
    · simp [HeckeAnalyticTransfer.unitPaddedProduct]
      ring
  all_goals rfl

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat (halfSupportIntegral)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : WeightedTensor}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

/-- An expansion extension by locally readable labels increases its exponential value by at most the geometric copying factor. -/
theorem HasWeightedTensorExpansion.exp_extension_le_of_local_label_readers [Nonempty M] (ha : HasWeightedTensorExpansion a μ φ) (indexedStep : S → M) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (y0 : U → EuclideanPlane) (hk : ∀ u, IsDeterminedAtPlace a φ (y0 u) indexedStep) (q : Q → EuclideanPlane)
    (hG : 0 < G) :
    (ext a μ φ indexedStep q).ex F G ≤
      a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim y0 q) - halfSupportIntegral y0) * Real.log (Fintype.card M) / G) := by
  inhabit U
  have hp := has_expansion_of_label_extension (μ := μ) (φ := φ) indexedStep y0
  have h1 := (hp.integerMatrixSubspaceImage ha (by rintro (w | u); exacts [coordinate_determined_at_its_place w, hk u])
    fun s => (total_weight_extension_assignment indexedStep y0 s).le).exp_valuation_le F hG
  let c : ∀ v, (ext a μ φ indexedStep y0).X v → M :=
    fun | .inl _, _ => Classical.arbitrary M | .inr _, m => m
  have hc : (ext a μ φ indexedStep y0).HasAgreeingLabels (univ.map .inr) c := by
    intro x hx u hu v hv
    obtain ⟨s, rfl⟩ := hp.exists_index_of_breakpoint_mem hx
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    obtain ⟨v, -, rfl⟩ := mem_map.1 hv
    rfl
  have hr : Set.range (fun v : (univ.map .inr : Finset (ext a μ φ indexedStep y0).V) =>
      (ext a μ φ indexedStep y0).y v) = Set.range y0 := by
    ext; constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩; obtain ⟨u, -, rfl⟩ := mem_map.1 hv; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨_, mem_map_of_mem _ (mem_univ u)⟩, rfl⟩
  have h2 := WeightedTensor.exp_label_copy_le_mul F _ _ c hc (v₀ := .inr default) (mem_map_of_mem _ (mem_univ _)) q hG
  rw [family_perimeter_eq_of_range_eq _ _ hr, family_perimeter_eq_of_range_eq _ (Sum.elim y0 q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (has_expansion_of_label_extension (μ := μ) (φ := φ) indexedStep q).integerMatrixSubspaceImage (hp.copyLabelWithEquality (.inr default) (c (.inr default)) q)
    (by rintro (w | p) s s' h; exacts [h (.inl (.inl w)) rfl, h (.inr p) rfl])
    fun s => ((total_weight_extension_assignment (μ := μ) (φ := φ) indexedStep q s).trans
      ((total_weight_extension_assignment (μ := μ) (φ := φ) indexedStep y0 s).symm.trans
        (total_weight_copy_label (φ := appendExpansionLabel a μ φ indexedStep y0) _ _ _ s).symm)).le
  exact (h3.exp_valuation_le F hG).trans (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
/-- An action preserving the fibers of a map induces permutations on its image and acts trivially elsewhere. -/
theorem exists_perm_action_of_fiber_stability {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X,
      (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act (g : Γ) (x : X) : X := if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have hact (g : Γ) (s) : act g (f s) = f (s.1, g • s.2) :=
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    (dif_pos h).trans (hf g _ _ h.choose_spec.symm)
  have hout (g : Γ) (x) (h : ¬ ∃ s, x = f s) : act g x = x := dif_neg h
  let _ : MulAction Γ X :=
    { smul := act
      one_smul x := by
        rcases em (∃ s, x = f s) with ⟨s, rfl⟩ | h
        exacts [(hact 1 s).trans (by rw [one_smul]), hout 1 x h]
      mul_smul g h x := by
        change act _ _ = act _ (act _ _)
        rcases em (∃ s, x = f s) with ⟨s, rfl⟩ | hx
        · rw [hact, hact, hact, mul_smul]
        simp only [hout _ _ hx] }
  exact ⟨MulAction.toPermHom Γ X, hact, fun g x hx => hout g x fun ⟨s, hs⟩ => hx s hs⟩

/-- A transitive action compatible with the weighted expansion gives a lower bound for the exponential increase under label extension. -/
theorem HasWeightedTensorExpansion.mul_exp_le_extension_of_transitive [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ}
    {φ : I × M → ∀ v, a.X v}
    (ha : HasWeightedTensorExpansion a (fun s => μ s.1) φ)
    (hf : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v0 : a.V)
    (hk : IsDeterminedAtPlace a φ (a.y v0) Prod.snd) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  have hp := has_expansion_of_label_extension (μ := fun s : I × M => μ s.1) (φ := φ) Prod.snd fun _ : Unit => a.y v0
  have h1 :=
    (ha.integerMatrixSubspaceImage hp (fun v => (coordinate_determined_at_its_place v).ext _ _) fun s => (total_weight_extension_assignment _ _ s).ge).exp_valuation_le F hG
  choose r hr0 hr1 using fun w => exists_perm_action_of_fiber_stability (φ · w) (hf w)
  let r1 : ∀ v, Γ →* Equiv.Perm ((ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v0).X v) :=
    Sum.rec r fun _ => MulAction.toPermHom Γ M
  have key (g : Γ) (s) : (fun v => r1 v g (appendExpansionLabel a _ φ Prod.snd _ s v)) =
      appendExpansionLabel a _ φ Prod.snd _ (s.1, g • s.2) := by
    funext v; cases v; exacts [hr0 _ g s, rfl]
  let c : (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v0).X (Sum.inr ()) → M := id
  have h2 := WeightedTensor.mul_exp_le_label_copy_of_transitive (Γ := Γ) (M := M) F _ r1 (fun g x => by
      have hq := hp; unfold HasWeightedTensorExpansion at hq; rw [hq, hq]; symm
      refine Fintype.sum_equiv ((Equiv.refl I).prodCongr (MulAction.toPerm g : Equiv.Perm M)) _ _
        fun s => ?_
      congr 1
      exact propext ⟨fun h => by subst h; exact key g s, fun h =>
        funext fun v => (r1 v g).injective (congrFun (h.trans (key g s).symm) v)⟩)
    (by
      rintro (w | _) g x
      · rcases em (∃ s, x = φ s w) with ⟨s, rfl⟩ | h
        exacts [(congrArg (a.wt w) (hr0 w g s)).trans (hw w g s), congrArg (a.wt w) (hr1 w g x fun s hs => h ⟨s, hs⟩)]
      rfl) (Sum.inr ()) c (by intros; rfl) q hG
  have hr :
      Set.range (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v0).y = Set.range a.y := by
    change Set.range (Sum.elim a.y _) = _
    simp
  rw [family_perimeter_eq_of_range_eq _ _ hr, family_perimeter_eq_of_range_eq _ (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (hp.copyLabelWithEquality (.inr ()) c q).integerMatrixSubspaceImage
    (has_expansion_of_label_extension (μ := fun s => μ s.1) (φ := φ) Prod.snd q)
    (by rintro ((w | _) | p); exacts [(coordinate_determined_at_its_place w).ext _ _, hk.ext _ _, added_label_determined_at_place _ _ p])
    fun s => (((total_weight_copy_label (φ := appendExpansionLabel a _ φ Prod.snd fun _ : Unit => a.y v0) (.inr ()) c q s).trans
      (total_weight_extension_assignment _ _ s)).trans
        (total_weight_extension_assignment (μ := fun s => μ s.1) (φ := φ) Prod.snd q s).symm).le
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans (h3.exp_valuation_le F hG))

end action
end Shukta.TensorValuations.EuclideanTransferModels
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat PlanarSupport Sum Real Prod Function Set Matrix WeightedTensor HeckeAnalyticTransfer

/-- Places a real displacement on the negative horizontal axis. -/
def negativeHorizontalPoint (δ : ℝ) : EuclideanPlane := !₂[-δ, 0]

/-- Returns the endpoints of the unit vertical segment translated by a negative horizontal displacement. -/
def translatedVerticalEndpoints (δ : ℝ) : Fin 2 → EuclideanPlane := ![negativeHorizontalPoint δ, negativeHorizontalPoint δ + !₂[0, 1]]

/-- Returns the two endpoints of the unit vertical segment. -/
def unitVerticalEndpoints : Fin 2 → EuclideanPlane := ![0, 0 + !₂[0, 1]]

private theorem place_measure_vertical_pair_increment {δ : ℝ} (hd : 0 ≤ δ) : halfSupportIntegral (Sum.elim unitVerticalEndpoints (translatedVerticalEndpoints δ)) - halfSupportIntegral unitVerticalEndpoints = δ := by
  have h := semiperimeter_minkowski_add (is_bounded_finite_point_range unitVerticalEndpoints)
    (is_bounded_finite_point_range ![0, negativeHorizontalPoint δ]) (range_nonempty _) (range_nonempty _)
  simp_rw [← family_perimeter_eq_semiperimeter, family_perimeter_two_points, dist_zero_left, plane_norm_eq_sqrt_sum_sq] at h
  simp [negativeHorizontalPoint, sqrt_sq hd] at h
  rw [family_perimeter_eq_semiperimeter, sub_eq_iff_eq_add, add_comm, ← h]
  congr 1
  ext
  simp [Sum.elim_range, unitVerticalEndpoints, translatedVerticalEndpoints, range_cons, negativeHorizontalPoint, mem_add, add_comm]
  grind

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

/-- Maps each coordinate value to the horizontal axis. -/
def horizontalCoordinatePlace (x : Fin q → ℝ) (r : Fin q) : EuclideanPlane := !₂[x r, 0]

/-- Forms a matrix pairing of product copy transfers with horizontal coordinate places and a common base place. -/
abbrev horizontalProductMatrixPairing (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  projectiveLineRepresentative 1 (fun k => productCopyTransfer n p (horizontalCoordinatePlace (z k)) (d k)) (fun i => productCopyTransfer n p (horizontalCoordinatePlace (x i)) (c i)) m

/-- Constructs the distinguished assignment for the horizontal product matrix pairing. -/
abbrev horizontalPairingAssignment (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × FiniteProductCoordinates n → ∀ v, (horizontalProductMatrixPairing n m p z d x c).X v :=
  matrixPairingAssignment 1 m (fun k => productCopyAssignment p (horizontalCoordinatePlace (z k)) (d k)) fun i => productCopyAssignment p (horizontalCoordinatePlace (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem horizontal_pairing_has_expansion (p : EuclideanPlane) : HasWeightedTensorExpansion (horizontalProductMatrixPairing n m p z d x c) (fun σ => m σ.1.1 σ.1.2) (horizontalPairingAssignment n m p
    z d x c) := by
  apply matrix_pairing_has_tensor_expansion <;> intro <;> apply product_copy_deterministic

/-- Extends the horizontal pairing by copying its alphabet labels at the translated unit endpoints. -/
abbrev extendHorizontalPairingWithEndpoints (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  ext (horizontalProductMatrixPairing n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (horizontalPairingAssignment n m 0 z d x c) Prod.snd (translatedVerticalEndpoints δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (FiniteProductCoordinates n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

/-- Extending the horizontal pairing at translated unit endpoints raises its exponential value by at least the alphabet factor. -/
theorem mul_exp_le_extended_horizontal_pairing {δ : ℝ} (hd : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (horizontalProductMatrixPairing n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (FiniteProductCoordinates n)) / G) ≤
      (extendHorizontalPairingWithEndpoints n m δ z d x c).ex F G := by
  refine' le_trans (mul_le_mul_of_nonneg_left _ (exp_channel_nonneg ..))
    ((horizontal_pairing_has_expansion m z d x c 0).mul_exp_le_extension_of_transitive
      (μ := uncurry m) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) _ _ (inr none) _ _ hG)
  · gcongr
    let a := horizontalProductMatrixPairing n m 0 z d x c
    have : Nonempty a.V := ⟨inl none⟩
    apply (place_measure_vertical_pair_increment hd).symm.trans_le
    simp_rw [family_perimeter_eq_semiperimeter]
    apply semiperimeter_sub_le_of_support
    any_goals apply is_bounded_finite_point_range
    intro θ
    have h := projection_le_support_range (Sum.elim a.y (translatedVerticalEndpoints δ))
    have h0 := sub_nonneg.mpr (support_range_le_of_forall (y := a.y) fun i ↦ h (inl i) θ)
    rw [sub_le_iff_le_add]
    apply support_range_le_of_forall
    rintro (i | i)
    · exact le_add_of_nonneg_of_le h0 (projection_le_support_range _ i θ)
    rcases le_total 0 (cos θ) with hc | hc
    · refine' le_add_of_nonneg_of_le h0 (le_trans _ (projection_le_support_range _ i θ))
      fin_cases i <;> simp [unitVerticalEndpoints, translatedVerticalEndpoints,
        negativeHorizontalPoint, directionalProjection, mul_nonneg hd hc]
    · rw [← sub_le_iff_le_add, unitVerticalEndpoints, zero_add, support_two_points_eq_max]
      refine' sub_le_sub (h (inr i) θ) (support_range_le_of_forall _)
      rintro (v | v) <;> rcases v with _ | ⟨_, _ | _⟩ <;>
        simp [horizontalProductMatrixPairing, projectiveLineRepresentative, contractTransfers, unitPaddedProduct,
          productCopyTransfer, horizontalCoordinatePlace, WeightedTensor.up, directionalProjection]
      all_goals grind [mul_nonpos_of_nonneg_of_nonpos]
  · rintro (v | v) <;> rcases v with _ | ⟨_, _ | _⟩ <;>
      grind [matrixPairingAssignment, paddedDeterministicAssignment, productCopyAssignment, Pi.smul_apply']
  · rintro ((_ | _) | (_ | _)) g s <;>
      simp [matrixPairingAssignment, paddedDeterministicAssignment] <;> split_ifs <;> simp [*] <;> rfl
  · intro s _ h
    specialize h (inr $ some ⟨s.1.2, none⟩) rfl
    simp [matrixPairingAssignment] at h
    exact (padded_assignment_eq_imp_index h).2

/-- The exponential of the extended horizontal pairing is bounded by the original value times the alphabet factor. -/
theorem exp_extended_horizontal_pairing_le [Nonempty (FiniteProductCoordinates n)] {δ : ℝ} (hd : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (extendHorizontalPairingWithEndpoints n m δ z d x c).ex F G ≤
      (horizontalProductMatrixPairing n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (FiniteProductCoordinates n)) / G) := by
  nth_rw 2 [← place_measure_vertical_pair_increment hd]
  refine' (horizontal_pairing_has_expansion m z d x c 0).exp_extension_le_of_local_label_readers F _ _ _ _ hG
  intro i s t h
  fin_cases i <;> [specialize h (inr $ some ⟨s.1.2, none⟩) rfl; specialize h (inl $ some ⟨s.1.1, none⟩) rfl] <;>
    simp [matrixPairingAssignment] at h <;> exact (padded_assignment_eq_imp_index h).2

/-- Appends the individual alphabet coordinates at the origin to a product copy transfer with shifted base. -/
abbrev originLabeledProductTransfer (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : HeckeAnalyticTransfer (FiniteProductCoordinates n) :=
  (productCopyTransfer n (negativeHorizontalPoint δ) (horizontalCoordinatePlace x) c).appendFiberLabels (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0


theorem origin_labels_reduce_by_convexity [Nonempty (FiniteProductCoordinates n)] {δ : ℝ} (hd : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (originLabeledProductTransfer n δ x c).ReducesWithConvexLabels (productCopyTransfer n (negativeHorizontalPoint δ) (horizontalCoordinatePlace x) c) := by
  refine' ⟨_, _, _, _, _, _, .refl, fun r ↦ ⟨{none, some r},
    Option.rec (· r) fun i y ↦ update (Classical.arbitrary (FiniteProductCoordinates n)) i y r,
    _, fun ω y hy l hl ↦ _⟩⟩
  · erw [image_pair, convexHull_pair]
    specialize hx r
    refine' ⟨x r / (x r + δ), δ / (x r + δ), by positivity, by positivity, by field_simp, _⟩
    ext i; fin_cases i <;> simp [productCopyTransfer, horizontalCoordinatePlace, negativeHorizontalPoint]; ring
  · rcases hl with rfl | rfl <;> simp_all [productCopyTransfer]

theorem exp_extension_le_shifted_base_pairing [Nonempty (FiniteProductCoordinates n)] {δ : ℝ} (hd : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (extendHorizontalPairingWithEndpoints n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (horizontalProductMatrixPairing n m (negativeHorizontalPoint δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exp_matrix_pairing_le_of_convex_labels F hG (fun k ↦ origin_labels_reduce_by_convexity hd (hz k) _)
      (fun i ↦ origin_labels_reduce_by_convexity hd (hx i) _) m) (by positivity))
  refine' (has_expansion_of_label_extension _ _).exp_valuation_le (matrix_pairing_has_tensor_expansion _ _ _ _) _ _ F hG
  any_goals (intro; apply HasDeterministicAssignments.appendFiberLabels; apply product_copy_deterministic)
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j) ⟨⟨a, b⟩, s⟩ ⟨⟨⟩, t⟩ h <;>
      [exact h (inl none) rfl;
       (cases h (inl none) rfl; suffices s = t by cases this; rfl
        funext r
        specialize h (inl $ some ⟨a, inr r⟩) rfl);
       exact h (inl $ some ⟨k, inl $ some r⟩) rfl;
       exact h (inr none) rfl;
       (cases h (inr none) rfl; suffices s = t by cases this; rfl
        funext r
        specialize h (inr $ some ⟨b, inr r⟩) rfl);
       exact h (inr $ some ⟨i, inl $ some r⟩) rfl;
       fin_cases j <;>
         [specialize h (inr $ some ⟨b, inl none⟩) rfl; specialize h (inl $ some ⟨a, inl none⟩) rfl]] <;>
      simp [matrixPairingAssignment] at h <;> exact (padded_assignment_eq_imp_index h).2
  · intro s
    simp_rw [total_weight_extension_assignment, total_weight_matrix_pairing,
      total_weight_append_fiber_labels, total_weight_product_copy]
    linarith

theorem exp_shifted_base_le_endpoint_extension {δ : ℝ} (hd : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (horizontalProductMatrixPairing n m (negativeHorizontalPoint δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((extendHorizontalPairingWithEndpoints n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let p := negativeHorizontalPoint δ
  let C := @const EuclideanPlane Unit
  have shift x : halfSupportIntegral (Sum.elim (C x) (C (p + x))) - halfSupportIntegral (C x) = δ := by
    unfold C const
    rw [family_perimeter_eq_of_range_eq _ ![x, p + x] (by simp [Sum.elim_range, range_cons, union_comm]),
      family_perimeter_two_points, family_perimeter_const, add_comm, dist_self_add_right, plane_norm_eq_sqrt_sum_sq]
    simp [p, negativeHorizontalPoint, sqrt_sq hd]
  nth_rw 3 [← shift 0, ← shift !₂[0, 1]]
  rw [add_zero]
  refine' le_trans _ (mul_le_mul_of_nonneg_left (le_trans
    ((has_expansion_of_label_extension _ _).exp_extension_le_of_local_label_readers
      F (some ∘ fst ∘ fst) _ _ _ hG)
    (mul_le_mul_of_nonneg_right
      ((has_expansion_of_label_extension _ _).exp_extension_le_of_local_label_readers F
        (some ∘ snd ∘ fst) _ _ _ hG)
      (by positivity))) (by positivity))
  · refine' (horizontal_pairing_has_expansion _ _ _ _ _ _).exp_valuation_le (has_expansion_of_label_extension _ _) _ _ F hG
    · rintro v ⟨⟨⟩⟩ ⟨⟨⟩⟩ h
      have d := h (inl $ inl $ inl v)
      rcases v with (_ | ⟨_, _ | _⟩) | (_ | ⟨_, _ | _⟩)
      any_goals exact d rfl
      · cases h (inr ()) rfl
        cases h (inl $ inl $ inr 1) rfl
        rfl
      · cases h (inl $ inr ()) rfl
        cases h (inl $ inl $ inr 0) rfl
        rfl
    · intro s
      simp_rw [total_weight_extension_assignment, total_weight_matrix_pairing, total_weight_product_copy]
      linarith
  · exact fun _ _ _ h ↦ congrArg some (h (inl $ inl $ inl none) (zero_add _))
  · exact fun _ _ _ h ↦ congrArg some (h (inl $ inr none) rfl)

/-- Shifting the base of the horizontal product pairing gives the stated two-sided comparison with the endpoint extension. -/
theorem exp_shifted_base_pairing_bounds [Nonempty (FiniteProductCoordinates n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (FiniteProductCoordinates n))
    let L := (horizontalProductMatrixPairing n m (negativeHorizontalPoint δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (horizontalProductMatrixPairing n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have h := (mul_exp_le_extended_horizontal_pairing F m z d x c hδ.le hz hx one_pos).trans
    (exp_extension_le_shifted_base_pairing (n := n) F m z d x c hδ hz hx e one_pos)
  have h3 := exp_extended_horizontal_pairing_le (n := n) F m z d x c hδ.le one_pos
  have h4 := exp_shifted_base_le_endpoint_extension (n := n) F m z d x c hδ.le e one_pos
  simp only [e, div_one, ← mul_assoc (2 : ℝ), mul_div_cancel₀ δ two_ne_zero] at *
  refine' ⟨le_of_mul_le_mul_right (h.trans_eq (mul_comm _ _)) (exp_pos _), _⟩
  rw [mul_add, exp_neg, mul_inv_le_iff₀ (exp_pos _), exp_add]
  apply h4.trans
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), ← mul_assoc, mul_comm _ H, ← mul_assoc]
  gcongr

end Shukta.TensorValuations.EuclideanTransferModels
open Finset Filter Topology
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat (halfSupportIntegral)
open FiltrationTransferApproximation

def complCoordPartition (j : ℕ) : ℝ := √(windowLogWidth j)

theorem base_displacement_pos (j : ℕ) : 0 < complCoordPartition j := Real.sqrt_pos.2 (scale_parameter_pos j)

theorem tendsto_base_displacement : Tendsto complCoordPartition atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_window_width_zero.sqrt

theorem eventually_base_le_horizontal_coordinate (x : ℝ) : ∀ᶠ j in atTop, -complCoordPartition j ≤ x * windowLogWidth j := by
  have h : Tendsto (fun j => x * complCoordPartition j) atTop (𝓝 0) := by simpa using tendsto_base_displacement.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : complCoordPartition j * complCoordPartition j = windowLogWidth j := Real.mul_self_sqrt (scale_parameter_pos j).le
  rw [← hsq]
  nlinarith [base_displacement_pos j]

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

/-- Scales a Euclidean coordinate by the window width divided by the square root of its entropy. -/
def normalizedHorizontalCoordinate (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * windowLogWidth j

def windowLogLinearForm (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := windowLogWidth j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

/-- Builds a product transfer with normalized Euclidean coordinate places, a shifted base, and compensating logarithmic offsets. -/
def euclideanProductTransfer (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : HeckeAnalyticTransfer (FiniteProductCoordinates (n j)) :=
  productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j)) (horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ)) (-windowLogLinearForm n e j ξ - complCoordPartition j / 2 * Real.log (Fintype.card (FiniteProductCoordinates (n j))))

theorem euclidean_transfer_up_eq (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (euclideanProductTransfer n e ξ j).up h =
    productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j)) (horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ))
      (-windowLogLinearForm n e j ξ + h - complCoordPartition j / 2 * Real.log (Fintype.card (FiniteProductCoordinates (n j)))) :=
  congrArg (productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j)) (horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem euclidean_transfer_has_vanishing_radius : HasVanishingPlaceRadius natHyperfilter (euclideanProductTransfer n e) := fun ξ => by
  have hlim : Tendsto (fun j => complCoordPartition j + (∑ r, |ξ r / √(e r)|) * windowLogWidth j) atTop (𝓝 0) := by
    simpa using tendsto_base_displacement.add (tendsto_window_width_zero.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => HeckeAnalyticTransfer.place_radius_nonneg _) (fun j => ?_) (hlim.mono_left Nat.hyperfilter_le_atTop)
  have : Nonempty (euclideanProductTransfer n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * windowLogWidth j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (scale_parameter_pos j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (norm_horizontal_point _).trans_le ?_
    rw [abs_neg, abs_of_pos (base_displacement_pos j)]
    linarith
  · refine (norm_horizontal_point _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (scale_parameter_pos j).le
    rw [normalizedHorizontalCoordinate, abs_mul, abs_of_pos (scale_parameter_pos j)]
    linarith [base_displacement_pos j]

theorem normalized_coordinate_places_affine (j : ℕ) (ξ scaleFactorAlt : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ((1 - θ) • ξ + θ • scaleFactorAlt)) = (1 - θ) • horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ) + θ • horizontalCoordinatePlace (normalizedHorizontalCoordinate e j scaleFactorAlt) := by
  funext r
  ext i
  fin_cases i
  · simp [horizontalCoordinatePlace, normalizedHorizontalCoordinate]
    ring
  · simp [horizontalCoordinatePlace]

theorem coordinate_offset_affine (j : ℕ) (ξ scaleFactorAlt : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    windowLogLinearForm n e j ((1 - θ) • ξ + θ • scaleFactorAlt) = (1 - θ) * windowLogLinearForm n e j ξ + θ * windowLogLinearForm n e j scaleFactorAlt := by
  simp only [windowLogLinearForm, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem euclidean_transfer_interpolate_up (j : ℕ) (ξ scaleFactorAlt : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (euclideanProductTransfer n e ((1 - θ) • ξ + θ • scaleFactorAlt) j).up ((1 - θ) * h + θ * h') =
      productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j)) ((1 - θ) • horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ) + θ • horizontalCoordinatePlace (normalizedHorizontalCoordinate e j scaleFactorAlt))
        ((1 - θ) * ((euclideanProductTransfer n e ξ j).up h).weightOffset + θ * ((euclideanProductTransfer n e scaleFactorAlt j).up h').weightOffset) := by
  rw [euclidean_transfer_up_eq, euclidean_transfer_up_eq, euclidean_transfer_up_eq, normalized_coordinate_places_affine, coordinate_offset_affine]
  congr 1
  simp only [productCopyTransfer]
  ring

/-- A tag interpolates two tags when its label coordinates and height are their affine combinations. -/
def IsTagInterpolation (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem tag_interpolation_self (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : IsTagInterpolation θ a a a :=
  Tag.ext (by module) (by ring)

/-- The matrix transfer limit at interpolated tags is bounded by the weighted geometric mean of its endpoint values. -/
theorem limit_rank_log_convex_of_interpolation {r : TaggedMatrixValue _ _} (hr : IsMatrixTransferLimit F natHyperfilter 1 (euclideanProductTransfer n e) (euclideanProductTransfer n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' scaledComparisonTerm : κ → Tag _} {a a' interpolatedColumnTags : ι → Tag _} (hb : ∀ k, IsTagInterpolation θ (b k) (b' k) (scaledComparisonTerm k))
    (ha : ∀ i, IsTagInterpolation θ (a i) (a' i) (interpolatedColumnTags i)) :
    (r.N scaledComparisonTerm interpolatedColumnTags m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr scaledComparisonTerm interpolatedColumnTags m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have hCoordinateFormula := funext fun k => (congrArg₂ (fun ζ h => (euclideanProductTransfer n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (scaledComparisonTerm k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (euclidean_transfer_interpolate_up n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (euclideanProductTransfer n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (interpolatedColumnTags i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (euclidean_transfer_interpolate_up n e j _ _ _ _ θ)
  rw [hCoordinateFormula, hcol]
  exact exp_product_copy_matrix_log_convex F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem eventually_coordinate_sizes_pos : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  exact eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj

omit he in
/-- The square-root increment times half the log alphabet size tends to half the squared displacement times the limiting entropy. -/
theorem tendsto_sqrt_increment_log_count (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * windowLogWidth j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have hScaleIdentity : Tendsto (fun j => √(1 ^ 2 + (d * windowLogWidth j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_window_width_zero.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div hScaleIdentity two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * windowLogWidth j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * windowLogWidth j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * windowLogWidth j) ^ 2) = s at hsq
  rw [mul_pow, scale_parameter_sq] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

/-- The normalized Euclidean transfer pairing converges to the exponential of half the squared distance. -/
theorem tendsto_pairing_exp_norm_sq (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (commonRefinement 1 (euclideanProductTransfer n e ζ j) (euclideanProductTransfer n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_sqrt_increment_log_count hn r (ξ r / √(e r) - ζ r / √(e r))
  have rayClassCharacterData : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [rayClassCharacterData] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [eventually_coordinate_sizes_pos he hn, eventually_all.2 fun r => eventually_base_le_horizontal_coordinate (ξ r / √(e r)),
    eventually_all.2 fun r => eventually_base_le_horizontal_coordinate (ζ r / √(e r))] with j hpos hξ hζ
  have hUniformUpperOrConvexity : ∀ x : ℝ, (!₂[x, 0] : EuclideanPlane) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have hFourPointPlaceMeasure : ∀ r, halfSupportIntegral ![negativeHorizontalPoint (complCoordPartition j), horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ) r, negativeHorizontalPoint (complCoordPartition j) + !₂[0, 1], horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ζ) r + !₂[0, 1]] =
      (normalizedHorizontalCoordinate e j ξ r + normalizedHorizontalCoordinate e j ζ r + 2 * complCoordPartition j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * windowLogWidth j) ^ 2)) / 2 := fun r => by
    rw [negativeHorizontalPoint, horizontalCoordinatePlace, horizontalCoordinatePlace, hUniformUpperOrConvexity, hUniformUpperOrConvexity, normalizedHorizontalCoordinate, normalizedHorizontalCoordinate, family_perimeter_trapezoid_eq (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [euclideanProductTransfer, euclideanProductTransfer, exp_product_copy_pairing_eq F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_card_fin_product hpos]
  simp only [hFourPointPlaceMeasure, windowLogLinearForm, normalizedHorizontalCoordinate, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

/-- A Euclidean transfer limit determines the limit of the nonnegative horizontal product pairings after coordinate rescaling. -/
theorem tendsto_product_copy_pairing_of_limit {r : TaggedMatrixValue _ _} (hr : IsMatrixTransferLimit F natHyperfilter 1 (euclideanProductTransfer n e) (euclideanProductTransfer n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (projectiveLineRepresentative 1 (fun k => (productAlphabetTransfer (n j) j (b k).c).up (-(b k).h))
      (fun i => (productAlphabetTransfer (n j) j (a i).c).up (a i).h) m).ex F 1) natHyperfilter
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have productAlphabetTransfer : ∀ (ξ : Fin q → ℝ) j h, (euclideanProductTransfer n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j)) (horizontalCoordinatePlace fun i => ξ i * windowLogWidth j) (-(windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        complCoordPartition j / 2 * Real.log (Fintype.card (FiniteProductCoordinates (n j)))) := fun ξ j h => by
    have hDistAfterCommonBox : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [euclidean_transfer_up_eq]
    unfold normalizedHorizontalCoordinate windowLogLinearForm
    simp only [hDistAfterCommonBox]
  simp only [one_mul, Function.comp_apply, Tag.map, productAlphabetTransfer] at hL
  have hAdelicStarBound : Tendsto (fun j => Real.exp (-(complCoordPartition j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) natHyperfilter (𝓝 1) := by
    have h := ((tendsto_base_displacement.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    simpa using h.mono_left Nat.hyperfilter_le_atTop
  have hleft := ((eventually_coordinate_sizes_pos he hn).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj =>
    haveI : Nonempty (FiniteProductCoordinates (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    exp_shifted_base_pairing_bounds F (n := n j) m (fun k i => (b k).c i * windowLogWidth j)
      (fun k => -(windowLogWidth j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * windowLogWidth j)
      (fun k => -(windowLogWidth j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (base_displacement_pos j)
      (fun k i => mul_nonneg (hb k i) (scale_parameter_pos j).le) fun k i => mul_nonneg (ha k i) (scale_parameter_pos j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul hAdelicStarBound) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.PartitionChainModels
open FiltrationTransferApproximation
variable {A B : Type}

private theorem unweighted_append [Fintype A] {e : HeckeAnalyticTransfer A} {φ} (h : IsUnweightedDeterministicTransfer e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    IsUnweightedDeterministicTransfer (e.appendFiberLabels M indexedStep q) fun ω => Sum.rec (φ ω) fun p => indexedStep p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = indexedStep p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

private theorem product_alphabet_unweighted_deterministic {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    IsUnweightedDeterministicTransfer (productAlphabetTransfer n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def HasRealizationCorrespondence [Fintype A] (e e' : HeckeAnalyticTransfer A) : Prop := e.ReducesWithConvexLabels e' ∧ e'.ReducesWithConvexLabels e

theorem HasRealizationCorrespondence.up [Fintype A] {e e' : HeckeAnalyticTransfer A} (h : HasRealizationCorrespondence e e') (c : ℝ) :
    HasRealizationCorrespondence (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

/-- Mutual convex label reductions of all rows and columns preserve the exponential matrix value. -/
theorem exp_matrix_pairing_eq_of_convex_equiv [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → HeckeAnalyticTransfer A} {a a' : ι → HeckeAnalyticTransfer A} (hb : ∀ k, HasRealizationCorrespondence (b k) (b' k))
    (ha : ∀ i, HasRealizationCorrespondence (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s b a m).ex F G = (projectiveLineRepresentative s b' a' m).ex F G :=
  le_antisymm (exp_matrix_pairing_le_of_convex_labels F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (exp_matrix_pairing_le_of_convex_labels F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end Shukta.TensorValuations.PartitionChainModels
open MeasureTheory
namespace Shukta.TensorValuations.PartitionChainModels
open FiltrationTransferApproximation
variable {I : Finset BinaryIndex} {j : ℕ}

structure FiniteProductCoordinates (c : FinitePartitionChain I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : BalancedWindowWord I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = partitionWordLogCount (c.Y i.castSucc) I j - partitionWordLogCount (c.Y i.succ) I j
  indexedStep : ∀ m ω ω', ω.indexedStep (c.Y m) = ω'.indexedStep (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

/-- The log partition counts divided by the configuration length converge to the partition entropy. -/
theorem tendsto_partition_log_count_entropy (I : Finset BinaryIndex) (Y : ConstraintTerm BinaryIndex) :
    Tendsto (fun j => partitionWordLogCount Y I j / 2 ^ j) atTop (𝓝 (partitionEntropy I Y)) := by
  obtain ⟨C, hC⟩ := partition_word_log_count_error I
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).add (tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two)).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : partitionWordLogCount Y I j / 2 ^ j - partitionEntropy I Y = (partitionWordLogCount Y I j - 2 ^ j * partitionEntropy I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem exists_filtration_setoid_frame (c : FinitePartitionChain I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (FiniteProductCoordinates c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (FiniteProductCoordinates c j n) := fun j hj =>
    let ⟨n, e, hl, he⟩ := exists_finitary_map_standard_frame hj c.Y c.mono.monotone c.bot.le c.top
    ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((tendsto_partition_log_count_entropy I (c.Y i.castSucc)).sub (tendsto_partition_log_count_entropy I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem zero_coordinate_point_eq_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlane) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem horizontal_mem_convex_hull {S : Set EuclideanPlane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with hWitnessSecondCondition | hWitnessSecondCondition
  · obtain rfl : a = 0 := le_antisymm (hWitnessSecondCondition ▸ hab) ha
    rw [zero_coordinate_point_eq_zero rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha hWitnessSecondCondition.le, div_le_one_of_le₀ hab hWitnessSecondCondition.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace FiniteProductCoordinates
variable {c : FinitePartitionChain I} {n : Fin c.q → ℕ} (R : FiniteProductCoordinates c j n) {x : IndexedPartitionFiltration BinaryIndex} {ξ : Fin c.q → ℝ}
include R

theorem log_partition_count_eq_tail_sum (m : Fin (c.q + 1)) :
    partitionWordLogCount (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, partition_word_log_count_top]
    exact (sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show partitionWordLogCount (c.Y k.castSucc) I j = partitionWordLogCount (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem integrated_profile_eq_rescaled_integral (h : c.IsAdmissibleReindexing x ξ) : integratedWordEntropy x I j = windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      partitionWordLogCount (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.log_partition_count_eq_tail_sum]
    exact sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [integratedWordEntropy, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem chain_product_reduces_to_filtration (h : c.IsAdmissibleReindexing x ξ) (hx : x.HasFiniteFiltrationSupport) : ((productAlphabetTransfer n j ξ).pullbackTensorValuation R.e).IsTensorReducible (filtrationTransfer I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ essentialLevels x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.positive_chain_coordinate_mem_levels (essential_levels_present_finite_support hx))
  refine deterministic_reduction_of_local_reader ((product_alphabet_unweighted_deterministic n j ξ).pullbackTensorValuation R.e) (filtration_levels_unweighted_deterministic I j x (essentialLevels x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (zero_coordinate_point_eq_zero h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (zero_coordinate_point_eq_zero h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((essential_levels_present_finite_support hx).1 _ hm)
        refine (R.indexedStep m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e
  · show -(windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -integratedWordEntropy x I j
    rw [R.integrated_profile_eq_rescaled_integral h]

theorem filtration_reduces_to_chain_product (h : c.IsAdmissibleReindexing x ξ) : (filtrationTransfer I j x).ReducesWithConvexLabels ((productAlphabetTransfer n j ξ).pullbackTensorValuation R.e) := by
  classical
  have hb := essential_levels_subset h.positive_coordinate_levels_present
  let M : essentialLevels x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let indexedStep : ∀ p, BalancedWindowWord I j → M p := fun p ω => some (R.e ω p.2)
  let q : essentialLevels x × Fin c.q → EuclideanPlane := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * windowLogWidth j, 0]
  refine ⟨essentialLevels x × Fin c.q, inferInstance, M, inferInstance, indexedStep, q, ?_, fun p => ?_⟩
  · refine deterministic_reduction_of_local_reader (filtration_levels_unweighted_deterministic I j x (essentialLevels x)) (unweighted_append ((product_alphabet_unweighted_deterministic n j ξ).pullbackTensorValuation R.e) M indexedStep q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * windowLogWidth j, 0] : EuclideanPlane) = !₂[ξ i * windowLogWidth j, 0]
        rw [min_self]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (mem_filter.1 (hb ht)).2
        show ω.indexedStep (x t) = ω'.indexedStep (x t)
        rw [hm, R.indexedStep]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * windowLogWidth j, 0] : EuclideanPlane) = !₂[t * windowLogWidth j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
    · show -integratedWordEntropy x I j ≤ -(windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.integrated_profile_eq_rescaled_integral h]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact horizontal_mem_convex_hull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((product_alphabet_unweighted_deterministic n j ξ).pullbackTensorValuation R.e).eq_assignment_of_deterministic_support hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem eq_of_matching_invariants (h : c.IsAdmissibleReindexing x ξ) (hx : x.HasFiniteFiltrationSupport) : HasRealizationCorrespondence (filtrationTransfer I j x) ((productAlphabetTransfer n j ξ).pullbackTensorValuation R.e) := by
  exact ⟨R.filtration_reduces_to_chain_product h, (R.chain_product_reduces_to_filtration h hx).convex_label_reduction_of_chain⟩

end FiniteProductCoordinates

section glue
variable {q q' : ℕ}

def exists_tensor_power_slice_ge {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem glue_fin_families_apply {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    exists_tensor_power_slice_ge f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [exists_tensor_power_slice_ge]

theorem smul_glue_fin_families (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • exists_tensor_power_slice_ge f g = exists_tensor_power_slice_ge (y • f) (y • g) := by
  funext i
  simp only [exists_tensor_power_slice_ge, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem sum_fin_add_split (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def sumInputEquiv : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (exists_tensor_power_slice_ge n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem product_coordinate_equiv_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    sumInputEquiv n n' ω i = sumInputEquiv n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem product_alphabet_mul_equivalent_glue (j : ℕ) (ξ : Fin q → ℝ) (scaleFactorAlt : Fin q' → ℝ) :
    ((productAlphabetTransfer n j ξ).mul (productAlphabetTransfer n' j scaleFactorAlt)).Eqv
      ((productAlphabetTransfer (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation (sumInputEquiv n n')) := by
  have hd := (product_alphabet_unweighted_deterministic n j ξ).mul (product_alphabet_unweighted_deterministic n' j scaleFactorAlt)
  have hg := (product_alphabet_unweighted_deterministic (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation (sumInputEquiv n n')
  have weightOffset : ((productAlphabetTransfer n j ξ).mul (productAlphabetTransfer n' j scaleFactorAlt)).weightOffset =
      ((productAlphabetTransfer (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation (sumInputEquiv n n')).weightOffset := by
    simp only [productAlphabetTransfer, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation, sum_fin_add_split, glue_fin_families_apply, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[exists_tensor_power_slice_ge ξ scaleFactorAlt (finSumFinEquiv p) * windowLogWidth j, 0] : EuclideanPlane) =
      !₂[Sum.elim ξ scaleFactorAlt p * windowLogWidth j, 0] := fun p => by rw [glue_fin_families_apply]
  have g : ∀ p ω ω', sumInputEquiv n n' ω (finSumFinEquiv p) = sumInputEquiv n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [product_coordinate_equiv_eq_iff, Equiv.symm_apply_apply]
  refine ⟨deterministic_reduction_of_local_reader hd hg ?_ ?_ weightOffset.le, deterministic_reduction_of_local_reader hg hd ?_ ?_ weightOffset.ge⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((sumInputEquiv n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((sumInputEquiv n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (sumInputEquiv n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

/-- Two filtrations with chain coordinates have a product transfer model equivalent through convex label reductions to the concatenated coordinate model. -/
theorem FiniteProductCoordinates.exists_product_transfer_chain_model {I' : Finset BinaryIndex} {c : FinitePartitionChain I} {c' : FinitePartitionChain I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : FiniteProductCoordinates c j n) (R' : FiniteProductCoordinates c' j n') {x x' : IndexedPartitionFiltration BinaryIndex} {ξ : Fin c.q → ℝ} {scaleFactorAlt : Fin c'.q → ℝ}
    (h : c.IsAdmissibleReindexing x ξ) (h' : c'.IsAdmissibleReindexing x' scaleFactorAlt) (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    ∃ e, HasRealizationCorrespondence ((filtrationTransfer I j x).mul (filtrationTransfer I' j x')) e ∧
      HasRealizationCorrespondence e ((productAlphabetTransfer (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation
        ((R.e.prodCongr R'.e).trans (sumInputEquiv n n'))) := by
  have H := product_alphabet_mul_equivalent_glue n n' j ξ scaleFactorAlt
  have A := R.eq_of_matching_invariants h hx
  have B := R'.eq_of_matching_invariants h' hx'
  exact ⟨_, ⟨A.1.mul B.1, A.2.mul B.2⟩, (H.1.pullbackTensorValuation (Prod.map R.e R'.e)).convex_label_reduction_of_chain, (H.2.pullbackTensorValuation (Prod.map R.e R'.e)).convex_label_reduction_of_chain⟩

open scoped NNReal
open EuclideanTransferModels

/-- Finite product-coordinate approximations with the prescribed entropy-weighted Gram matrix yield Gaussian paths in the limit rank. -/
theorem gaussian_paths_of_coordinate_limits (F : Flat) {C R J : Type} {r : TaggedMatrixValue C R} {pc : J → ℝ → C} {pr : J → ℝ → R}
    {G : J → J → ℝ} {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) (ξ : J → Fin q → ℝ)
    (hξ : ∀ c i, 0 ≤ ξ c i) (hG : ∀ c c', ∑ i, ξ c i * ξ c' i * e i = G c c')
    (hlim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ)
      (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      Tendsto (fun j => (projectiveLineRepresentative 1
          (fun k => (productAlphabetTransfer (n j) j (((b k).2.1 : ℝ) • ξ (b k).1)).up (-(b k).2.2))
          (fun i => (productAlphabetTransfer (n j) j (((a i).2.1 : ℝ) • ξ (a i).1)).up (a i).2.2) m).ex F 1) natHyperfilter
        (𝓝 (r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
          (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m))) :
    HasGaussianRayModel r pc pr G := by
  obtain ⟨r', hr, hs⟩ := exists_matrix_transfer_ultralimit F natHyperfilter one_pos (euclideanProductTransfer n e) (euclideanProductTransfer n e) (euclidean_transfer_has_vanishing_radius n e) (euclidean_transfer_has_vanishing_radius n e) fun c k =>
      ⟨_, ((tendsto_pairing_exp_norm_sq F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono Nat.hyperfilter_le_atTop⟩
  refine ⟨q, fun c => WithLp.toLp 2 fun i => ξ c i * √(e i), r', ⟨hs, fun b a m ξ scaleFactorAlt β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩, fun c c' => ?_, ?_⟩
  · exact limit_rank_log_convex_of_interpolation F n e hr m hθ (fun k => tag_interpolation_self θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact tag_interpolation_self θ _)
  · exact limit_rank_log_convex_of_interpolation F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact tag_interpolation_self θ _)
      fun i => tag_interpolation_self θ (a i)
  · exact tendsto_nhds_unique (IsMatrixTransferLimit.trivialObject F hr ξ ζ) ((tendsto_pairing_exp_norm_sq F he hn ξ ζ).mono_left Nat.hyperfilter_le_atTop)
  · rw [← hG, PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp only [RCLike.inner_apply, conj_trivial]; linear_combination (ξ c i * ξ c' i) * Real.mul_self_sqrt (he i).le
  intro ι κ _ _ b a m
  let tg : J × ℝ≥0 × ℝ → Tag (Fin q → ℝ) := fun x => ⟨(x.2.1 : ℝ) • ξ x.1, x.2.2⟩
  have hnn : ∀ x i, 0 ≤ (tg x).c i := fun x i => mul_nonneg x.2.1.2 (hξ _ _)
  have := tendsto_nhds_unique (hlim b a m)
    (tendsto_product_copy_pairing_of_limit F he hn hr (tg ∘ b) (tg ∘ a) m (fun k => hnn _) (fun k => hnn _))
  rw [NNReal.coe_inj] at this
  convert this using 3 <;> ext <;> simp [tg, Tag.map, mul_assoc]

end Shukta.TensorValuations.PartitionChainModels
end
end
end
