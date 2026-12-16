module

public import Filtration.Geometry.CatZeroSpaces
public import Mathlib

/-! Constructs valued filtrations, their reindexings, and joint slope measures from the valuations of intersecting steps. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.FiltrationConstructions

variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem exists_step_eq_top_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨c, rfl⟩, hmax⟩ := hx.exists_maximal (range_nonempty x.step)
  exact ⟨c, top_unique (x.top ▸ iSup_le fun a ↦ (le_total a c).elim (hmax ⟨a, rfl⟩ <| x.anti ·) (x.anti ·))⟩

end Shukta.FiltrationConstructions
namespace Shukta

namespace ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ContinuousValuedLattice L]

theorem valuation_mono_of_order {a b : L} (h : a ≤ b) : val a ≤ val b := val_le_val_of_le h

theorem valuation_distance_eq_add_sub_inf (a b : L) : valuationDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  unfold valuationDistance
  linarith [val_sup_add_val_inf a b]

/-- Joining and meeting both arguments with a fixed element gives two valuation distances whose sum is bounded by the original distance. -/
theorem valuation_dist_sup_add_inf_le (a b c : L) : valuationDistance (a ⊔ c) (b ⊔ c) + valuationDistance (a ⊓ c) (b ⊓ c) ≤ valuationDistance a b := by
  unfold valuationDistance
  rw [← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith [val_sup_add_val_inf (a ⊔ b) c, val_sup_add_val_inf (a ⊓ b) c,
    val_le_val_of_le (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) : _ ≤ (a ⊔ c) ⊓ (b ⊔ c)),
    val_le_val_of_le (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) : _ ≤ (a ⊔ b) ⊓ c)]

/-- The sum of the distances of the joins and of the meets is bounded by the sum of the two input distances. -/
theorem valuation_dist_sup_inf_le_add (a b a' b' : L) :
    valuationDistance (a ⊔ a') (b ⊔ b') + valuationDistance (a ⊓ a') (b ⊓ b') ≤ valuationDistance a b + valuationDistance a' b' := by
  have h2 := valuation_dist_sup_add_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  linarith [valuation_dist_sup_add_inf_le a b a', valuation_distance_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'),
    valuation_distance_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')]


theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  linarith [val_le_val_of_le (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) : _ ≤ u ⊓ (a ⊔ b))]

theorem val_inf_increment_le (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := val_sup_add_val_inf (u ⊓ b) a
  rw [inf_assoc, inf_eq_right.2 h] at h1
  linarith [val_le_val_of_le (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)]

end ContinuousValuedLattice

namespace NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem eq_bot_of_nonpos_valuation {a : L} (h : val a ≤ 0) : a = ⊥ := eq_bot_of_val_nonpos h

theorem eq_top_of_val_ge_total {a : L} (h : totalValuation L ≤ val a) : a = ⊤ := eq_top_of_total_valuation_le_val h

end NormalizedCompleteValuedLattice
end Shukta
namespace Shukta.FiltrationMeasureTheory

/-- Uses Lebesgue measure restricted to the open unit interval as the uniform reference measure. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsFiniteMeasure unitIntervalMeasure := ⟨by simp [unitIntervalMeasure]⟩

theorem unit_interval_measure_below {c : ℝ≥0∞} (hc : c ≤ 1) : unitIntervalMeasure {u | ENNReal.ofReal u < c} = c := by
  lift c to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hc
  rw [unitIntervalMeasure, Measure.restrict_apply' measurableSet_Ioo,
    show {u : ℝ | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 (c : ℝ) by
      ext u
      have : (c : ℝ) ≤ 1 := mod_cast hc
      simp [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff', ← NNReal.coe_pos]
      grind]
  simp

/-- Forms the subgraph of a Radon–Nikodym derivative using the second coordinate as the height. -/
def densitySubgraph (m μ : Measure ℝ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}

theorem measurableSet_density_subgraph (m μ : Measure ℝ) : MeasurableSet (densitySubgraph m μ) :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((Measure.measurable_rnDeriv m μ).comp measurable_fst)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The product measure of a measurable cylinder intersected with a submeasure's density subgraph equals the submeasure of the cylinder base. -/
theorem prod_measure_density_subgraph {m : Measure ℝ} (h : m ≤ μ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod unitIntervalMeasure (A ×ˢ univ ∩ densitySubgraph m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod .univ).inter (measurableSet_density_subgraph m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A, ← lintegral_indicator hA]
  refine lintegral_congr_ae ((Measure.rnDeriv_le_one_of_le h).mono fun x hx ↦ ?_)
  by_cases hx' : x ∈ A <;> simp [hx', densitySubgraph, unit_interval_measure_below hx]

/-- A decreasing family of submeasures with full lower and trivial upper tails admits a finite joint measure satisfying the slice bounds. -/
theorem exists_measure_of_antitone_slices {m : ℝ → Measure ℝ} (le : ∀ b, m b ≤ μ) (anti : Antitone m)
    (low : Tendsto (fun b ↦ m b univ) atBot (𝓝 (μ univ))) (high : Tendsto (fun b ↦ m b univ) atTop (𝓝 0)) :
    ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  set P := μ.prod unitIntervalMeasure with hP
  have H x y (h : x ≤ y) : ∀ᵐ p ∂P, p ∈ densitySubgraph (m y) μ → p ∈ densitySubgraph (m x) μ := by
    have := isFiniteMeasure_of_le μ (le x)
    have := isFiniteMeasure_of_le μ (le y)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv _ μ) fun s hs _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (le y)) hs,
          Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (le x)) hs]
        exact anti h s : (m y).rnDeriv μ ≤ᵐ[μ] (m x).rnDeriv μ)] with p hp hm using lt_of_lt_of_le hm hp
  have hD x : P (densitySubgraph (m x) μ) = m x univ := by
    simpa using prod_measure_density_subgraph (le x) .univ
  have h1 : ∀ᵐ p ∂P, ∃ q : ℚ, p ∈ densitySubgraph (m q) μ := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    calc _ ≤ ⨅ q : ℚ, (μ univ - m q univ) := le_iInf fun q ↦ calc
          P {p | ¬∃ q : ℚ, p ∈ densitySubgraph (m q) μ} ≤ P (densitySubgraph (m q) μ)ᶜ :=
            measure_mono fun p hp h ↦ hp ⟨q, h⟩
          _ = _ := by
            rw [measure_compl (measurableSet_density_subgraph _ _) (measure_ne_top _ _), hD, hP,
              ← univ_prod_univ, Measure.prod_prod]
            simp [unitIntervalMeasure]
      _ = μ univ - ⨆ q : ℚ, m q univ := (ENNReal.sub_iSup (measure_ne_top _ _)).symm
      _ = 0 := tsub_eq_zero_of_le (le_of_tendsto' low fun b ↦
        (exists_rat_lt b).elim fun q hq ↦ le_iSup_of_le q (anti hq.le univ))
  have h2 : ∀ᵐ p ∂P, ∃ q : ℚ, p ∉ densitySubgraph (m q) μ := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    exact le_trans (le_iInf fun q : ℚ ↦ (hD q).le.trans' (measure_mono fun p hp ↦ not_exists_not.1 hp q))
      (ge_of_tendsto' high fun b ↦ (exists_rat_gt b).elim fun q hq ↦ iInf_le_of_le q (anti hq.le univ))
  classical
  let S p : EReal := ⨆ q : ℚ, if p ∈ densitySubgraph (m q) μ then ((q : ℝ) : EReal) else ⊥
  have hY : Measurable fun p ↦ (S p).toReal :=
    (Measurable.iSup fun q ↦ .ite (measurableSet_density_subgraph _ _) measurable_const measurable_const).ereal_toReal
  have hL : ∀ᵐ p ∂P, ∀ q : ℚ, (p ∈ densitySubgraph (m q) μ → q ≤ (S p).toReal) ∧
      (q < (S p).toReal → p ∈ densitySubgraph (m q) μ) := by
    filter_upwards [ae_all_iff.2 fun q : ℚ ↦ ae_all_iff.2 fun q' : ℚ ↦ eventually_imp_distrib_left.2
      fun h : q ≤ q' ↦ H q q' (mod_cast h), h1, h2] with ω mono ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q
    have H (q : ℚ) (h : ω ∈ densitySubgraph (m q) μ) : ((q : ℝ) : EReal) ≤ S ω := le_iSup_of_le q (by simp [h])
    have key : ((S ω).toReal : EReal) = S ω :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top q₁) (iSup_le fun q ↦ by
        split_ifs with h
        exacts [mod_cast (not_le.1 fun hq ↦ h₁ (mono _ _ hq h)).le, bot_le]))
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (H q₀ h₀))
    refine ⟨fun h ↦ EReal.coe_le_coe_iff.1 (key ▸ H q h), fun h ↦ ?_⟩
    obtain ⟨q', hq'⟩ := lt_iSup_iff.1 (key ▸ EReal.coe_lt_coe_iff.2 h : ((q : ℝ) : EReal) < S ω)
    split_ifs at hq' with hm
    exacts [mono _ _ (mod_cast hq'.le) hm, absurd hq' not_lt_bot]
  refine ⟨P.map fun p ↦ (p.1, (S p).toReal), inferInstance, fun A hA b ↦ ?_⟩
  rw [Measure.map_apply (measurable_fst.prodMk hY) (hA.prod measurableSet_Ici)]
  refine ⟨(prod_measure_density_subgraph (le b) hA).ge.trans (measure_mono_ae ?_),
    fun c hc ↦ (measure_mono_ae ?_).trans (prod_measure_density_subgraph (le c) hA).le⟩
  · filter_upwards [hL, ae_all_iff.2 fun q : ℚ ↦ eventually_imp_distrib_left.2 (H q b)] with p h3 h4 hp
    exact ⟨hp.1.1, le_of_forall_rat_lt_imp_le fun q hq ↦ (h3 q).1 (h4 q hq.le hp.2)⟩
  · filter_upwards [hL, ae_all_iff.2 fun q : ℚ ↦ eventually_imp_distrib_left.2 (H c q)] with p h3 h4 hp
    obtain ⟨q, hcq, hqb⟩ := exists_rat_btwn hc
    exact ⟨⟨hp.1, trivial⟩, h4 q hcq.le ((h3 q).2 (hqb.trans_le hp.2))⟩

open ContinuousValuedLattice NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem continuousWithinAt_val_inf_step (S : L) (x : ValuedFiltration L) (a : ℝ) :
    ContinuousWithinAt (fun b ↦ val (S ⊓ x.step b)) (Iic a) a := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := tendsto_val_iInf_of_antitone (a := fun b : Iio a ↦ S ⊓ x.step b) fun _ _ h ↦ inf_le_inf_left S (x.anti h)
  rw [← inf_iInf, iInf_subtype'', ← x.left] at h
  exact continuousWithinAt_Iio_iff_Iic.1 (Iff.mp tendsto_comp_coe_Iio_atTop h)

theorem tendsto_val_inf_step_atTop (S : L) (x : ValuedFiltration L) :
    Tendsto (fun a ↦ val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := tendsto_val_iInf_of_antitone (a := fun a ↦ S ⊓ x.step a)
    fun _ _ h ↦ inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a ↦ inf_le_right).trans x.bot.le), val_bot] at h

theorem tendsto_val_inf_step_atBot (S : L) (x : ValuedFiltration L) :
    Tendsto (fun a ↦ val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := isLUB_val_iSup_of_directed
    (Antitone.directed_le fun _ _ h ↦ inf_le_inf_left S (x.anti h))
  rw [← inf_iSup_eq_of_directed x.anti.directed_le, x.top, inf_top_eq] at hl
  exact tendsto_atBot_isLUB (fun _ _ h ↦ val_le_val_of_le (inf_le_inf_left S (x.anti h))) hl

/-- Nested lattice elements give a finite measure whose upper tails are the differences of their intersection valuations against the filtration. -/
theorem exists_measure_of_slice_difference (x : ValuedFiltration L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a ↦ val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab ↦ by
    have := val_inf_increment_le T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  have top := by simpa using (tendsto_val_inf_step_atTop S x).sub (tendsto_val_inf_step_atTop T x)
  have nonneg := anti.le_of_tendsto top
  let G : StieltjesFunction ℝ :=
    { toFun := fun t ↦ val (S ⊓ x.step (-t)) - val (T ⊓ x.step (-t))
      mono' := fun _ _ h ↦ anti (neg_le_neg h)
      right_continuous' := fun t ↦ ((continuousWithinAt_val_inf_step S x _).sub
        (continuousWithinAt_val_inf_step T x _)).comp continuous_neg.continuousWithinAt fun y hy ↦ neg_le_neg hy }
  have := G.isFiniteMeasure_of_forall_abs_le (C := val S) fun t ↦ (abs_of_nonneg (nonneg (-t))).trans_le
    (by linarith [val_nonneg_of_normalized (T ⊓ x.step (-t)), val_le_val_of_le (inf_le_left : S ⊓ x.step (-t) ≤ S)])
  refine ⟨G.measure.map Neg.neg, inferInstance, fun a ↦ ?_⟩
  simp [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici, G.measure_Iic (top.comp tendsto_neg_atBot_atTop), nonneg, G]

def slice (x : ValuedFiltration L) (S : L) : Measure ℝ := (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose

instance (x : ValuedFiltration L) (S : L) : IsFiniteMeasure (slice x S) :=
  (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_real_Ici_eq_val_inf (x : ValuedFiltration L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  simpa [val_bot, slice] using (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.2 a

private theorem slice_Ici_eq_ofReal_val_inf (x : ValuedFiltration L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  simp [← slice_real_Ici_eq_val_inf]

theorem slice_measure_mono (x : ValuedFiltration L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, hT⟩ := exists_measure_of_slice_difference x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a ↦ ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [ENNReal.toReal_add, ← measureReal_def, slice_real_Ici_eq_val_inf, hT]

theorem slice_measure_univ (x : ValuedFiltration L) (S : L) : slice x S univ = ENNReal.ofReal (val S) :=
  tendsto_nhds_unique (tendsto_measure_Ici_atBot _) (by
    simpa only [slice_Ici_eq_ofReal_val_inf] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot S x))

end Shukta.FiltrationMeasureTheory
namespace Shukta.ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
open ContinuousValuedLattice NormalizedCompleteValuedLattice FiltrationMeasureTheory
theorem is_filtration_single_cut (c : ℝ) : IsValuedFiltration (L := L) fun a ↦ if a ≤ c then ⊤ else ⊥ :=
  FiltrationConstructions.is_filtration_single_cut c
def const (c : ℝ) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ if a ≤ c then ⊤ else ⊥) (is_filtration_single_cut c)
theorem is_filtration_two_cut (S : L) : IsValuedFiltration fun a : ℝ ↦ if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  FiltrationConstructions.is_filtration_two_cut S
/-- Assigns a lattice element to the intermediate step of the filtration with breakpoints zero and one. -/
def unitStep (S : L) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (is_filtration_two_cut S)
theorem is_filtration_translate (x : ValuedFiltration L) (c : ℝ) : IsValuedFiltration fun a ↦ x.step (a - c) :=
  FiltrationConstructions.is_filtration_translate x c
/-- Shifts filtration levels by evaluating each translated step at the original level minus the translation. -/
def translateLevels (x : ValuedFiltration L) (c : ℝ) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ x.step (a - c)) (is_filtration_translate x c)
theorem is_filtration_scale (t : ℝ≥0) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t) := by
  by_cases h : t = 0 <;> simp only [h, ↓reduceIte]
  exacts [(const 0).is_valued_filtration_step, FiltrationConstructions.is_filtration_div_pos x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))]
/-- Scales the filtration parameter by a nonnegative factor and uses the filtration concentrated at zero for scale zero. -/
def scaleFiltration (t : ℝ≥0) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t)) (is_filtration_scale t x)
theorem is_filtration_truncate (A : ℝ≥0) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ :=
  FiltrationConstructions.is_filtration_truncate A x
def truncateRange (A : ℝ≥0) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (is_filtration_truncate A x)
theorem is_filtration_round_up_grid (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  FiltrationConstructions.is_filtration_round_up_grid θ hδ x
/-- Rounds the levels of a filtration or related profile to a grid of prescribed spacing and offset. -/
def discretizeLevels (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ x.step (θ + δ * ⌈(a - θ) / δ⌉)) (is_filtration_round_up_grid δ θ hδ x)
theorem is_filtration_map_of_val_eq {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (x : ValuedFiltration L) : IsValuedFiltration fun a ↦ f (x.step a) :=
  FiltrationConstructions.is_filtration_map_of_val_bound f.monotone (C := 1) (fun a b _ ↦ by simp [statusFlagWeight]) ht
    (eq_bot_of_val_nonpos (by simp [statusFlagWeight, val_bot])) x
/-- Applies a top-preserving, valuation-preserving order map to the steps of a filtration. -/
def mapValuationPreserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : ValuedFiltration L) : ValuedFiltration L' := ofSubspaceFamily (fun a ↦ f (x.step a)) (is_filtration_map_of_val_eq f statusFlagWeight ht x)
theorem is_filtration_map_of_val_bound {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ f (x.step a) :=
  FiltrationConstructions.is_filtration_map_of_val_bound f.monotone statusFlagWeight ht hb x
/-- Applies an endpoint-preserving order map to filtration steps when the map has a uniform bound on valuation increments. -/
def mapValuationControlled {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : ValuedFiltration L) :
    ValuedFiltration L' := ofSubspaceFamily (fun a ↦ f (x.step a)) (is_filtration_map_of_val_bound f C statusFlagWeight ht hb x)
theorem is_filtration_convolution (x y : ValuedFiltration L) :
    IsValuedFiltration fun c ↦ ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) :=
  FiltrationConstructions.is_filtration_convolution x y
def joinVal (x y : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun c ↦ ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (is_filtration_convolution x y)
/-- A real reindexing function is admissible when it is monotone and has at most linear growth in absolute value. -/
structure IsAdmissibleReindexing (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  polynomial_growth_bound : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem is_filtration_of_level_sets {φ : ℝ → ℝ} (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.polynomial_growth_bound.elim fun _ hC ↦ FiltrationConstructions.is_filtration_of_level_sets h.mono hC x
def comp (φ : ℝ → ℝ) (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ ⨆ b ∈ {b | a ≤ φ b}, x.step b) (is_filtration_of_level_sets h x)
theorem is_filtration_finset_threshold_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsValuedFiltration fun a ↦ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i :=
  FiltrationConstructions.is_filtration_finset_threshold_sup s S β h
/-- Builds a filtration by joining weighted lattice elements whose weights meet the requested threshold. -/
def ofWeightedSteps {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (is_filtration_finset_threshold_sup s S β h)
theorem is_filtration_pointwise_sup (x y : ValuedFiltration L) : IsValuedFiltration fun a ↦ x.step a ⊔ y.step a :=
  FiltrationConstructions.is_filtration_pointwise_sup x y
theorem is_filtration_pointwise_inf (x y : ValuedFiltration L) : IsValuedFiltration fun a ↦ x.step a ⊓ y.step a :=
  FiltrationConstructions.is_filtration_pointwise_inf x y
instance : Lattice (ValuedFiltration L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := ValuedFiltration.ext (funext fun a ↦ (h a).antisymm (h' a))
  sup x y := ofSubspaceFamily _ (is_filtration_pointwise_sup x y)
  inf x y := ofSubspaceFamily _ (is_filtration_pointwise_inf x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
/-- Sends a lattice element to its meet with the upper endpoint joined with the lower endpoint of the interval. -/
def intervalProjection (b a : L) [h : Fact (b ≤ a)] : L →o Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem val_interval_projection_sub_le (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (intervalProjection b a S) - val (intervalProjection b a T) ≤ 1 * (val S - val T) := by
  have := (valuation_distance_sup_sup_le (T ⊓ a) (S ⊓ a) b).trans (valuation_distance_inf_inf_le T S a)
  rw [valuation_distance_eq_sub_of_le (sup_le_sup_right (inf_le_inf_right a h) b), valuation_distance_eq_sub_of_le h] at this
  simp only [val_Icc_eq_sub_val_lower]
  exact (sub_sub_sub_cancel_right _ _ _).trans_le (this.trans (one_mul _).symm.le)
def transportData (b a : L) [h : Fact (b ≤ a)] (x : ValuedFiltration L) : ValuedFiltration (Icc b a) :=
  mapValuationControlled (intervalProjection b a) 1 (val_interval_projection_sub_le b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem step_const_cut (c a : ℝ) : (const c : ValuedFiltration L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem step_unit_step (S : L) (a : ℝ) :
    (unitStep S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem step_translate_levels (x : ValuedFiltration L) (c a : ℝ) : (x.translateLevels c).step a = x.step (a - c) := rfl
theorem step_scale_filtration (t : ℝ≥0) (x : ValuedFiltration L) (a : ℝ) :
    (scaleFiltration t x).step a = if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t) := rfl
theorem step_scale_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : ValuedFiltration L) (a : ℝ) :
    (scaleFiltration t x).step a = x.step (a / t) :=
  if_neg ht
theorem step_truncate_range (A : ℝ≥0) (x : ValuedFiltration L) (a : ℝ) :
    (truncateRange A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem step_discretize_levels (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) (a : ℝ) :
    (discretizeLevels δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem step_map_valuation_preserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight) (ht) (x : ValuedFiltration L) (a : ℝ) :
    (mapValuationPreserving f statusFlagWeight ht x).step a = f (x.step a) := rfl
theorem step_const_eq_top_of_le {c a : ℝ} (h : a ≤ c) : (const c : ValuedFiltration L).step a = ⊤ :=
  if_pos h
theorem step_const_eq_bot_of_lt {c a : ℝ} (h : c < a) : (const c : ValuedFiltration L).step a = ⊥ :=
  if_neg h.not_ge
theorem unit_step_eq_top_of_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (unitStep S).step a = ⊤ :=
  if_pos h
theorem unit_step_eq_element_of_pos_le_one (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (unitStep S).step a = S :=
  (if_neg h₀.not_ge).trans (if_pos h₁)
theorem unit_step_eq_bot_of_one_lt (S : L) {a : ℝ} (h : 1 < a) : (unitStep S).step a = ⊥ :=
  (if_neg (one_pos.trans h).not_ge).trans (if_neg h.not_ge)
@[simp] theorem translate_levels_zero (x : ValuedFiltration L) : x.translateLevels 0 = x := by
  ext; simp
theorem translate_levels_translate_levels (x : ValuedFiltration L) (c d : ℝ) :
    (x.translateLevels c).translateLevels d = x.translateLevels (c + d) := by
  ext; simp [sub_sub, add_comm]
@[simp] theorem step_map_valuation_controlled {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C statusFlagWeight ht hb) (x : ValuedFiltration L) (a : ℝ) :
    (mapValuationControlled f C statusFlagWeight ht hb x).step a = f (x.step a) := rfl
theorem step_join_val_eq_left_inf (x y : ValuedFiltration L) (c : ℝ) :
    (joinVal x y).step c = ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem step_comp_eq_threshold_sup (φ : ℝ → ℝ) (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem step_of_weighted_steps {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (ofWeightedSteps s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem step_sup_filtrations (x y : ValuedFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_inf_filtrations (x y : ValuedFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem eq_of_step_eq_on_dense {x y : ValuedFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) :
    x = y :=
  have (x y : ValuedFiltration L) (h : ∀ a ∈ D, x.step a = y.step a) a : x.step a ≤ y.step a :=
    FiltrationConstructions.le_step_of_forall_lt y fun b hb ↦ let ⟨d, hd, hbd, hda⟩ := hD.exists_between hb
      (x.anti hda.le).trans ((h d hd).trans_le (y.anti hbd.le))
  le_antisymm (this x y h) (this y x fun a ha ↦ (h a ha).symm)
theorem exists_strictMono_step_thresholds {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨c, hc⟩ := FiltrationConstructions.exists_step_eq_top_of_finite_range hx
  set B := insert c (hx.toFinset.image fun S ↦ sSup {b | S ≤ x.step b})
  have hcard : B.card = B.card - 1 + 1 := (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 (Finset.insert_nonempty _ _))).symm
  have hr := (B.range_orderEmbOfFin hcard).ge
  refine ⟨_, _, (B.orderEmbOfFin hcard).strictMono, ?_, fun a ↦ le_antisymm ?_ (iSup₂_le fun i hi ↦ x.anti hi)⟩
  · obtain ⟨j, hj⟩ := hr (Finset.mem_insert_self c _)
    rw [← top_le_iff, ← hc, ← hj]
    exact x.anti ((B.orderEmbOfFin hcard).monotone (Fin.zero_le j))
  by_cases ha : x.step a = ⊥
  · simp [ha]
  have hbdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra hb
    refine ha (eq_bot_iff.2 (x.bot ▸ le_iInf fun c ↦ ?_))
    obtain ⟨b, hb', hcb⟩ := not_bddAbove_iff.1 hb c
    exact hb'.trans (x.anti hcb.le)
  obtain ⟨i, hi⟩ := hr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hx.mem_toFinset.2 ⟨a, rfl⟩)))
  refine le_iSup₂_of_le i (hi ▸ le_csSup hbdd le_rfl) (hi ▸ FiltrationConstructions.le_step_of_forall_lt x fun b hb ↦ ?_)
  obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup (s := {b | x.step a ≤ x.step b}) ⟨a, le_rfl⟩ hb
  exact hc.trans (x.anti hbc.le)
section ValuationPreservingMaps
variable {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include statusFlagWeight in
theorem map_bot_of_val_preserving : f ⊥ = ⊥ :=
  eq_bot_of_val_nonpos (by simp [statusFlagWeight, val_bot])
theorem map_valuation_preserving_const (c : ℝ) : mapValuationPreserving f statusFlagWeight ht (const c) = const c := by
  ext; simp [step_const_cut, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
theorem map_valuation_preserving_unit_step (S : L) : mapValuationPreserving f statusFlagWeight ht (unitStep S) = unitStep (f S) := by
  ext; simp [step_unit_step, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
theorem map_valuation_preserving_scale (t : ℝ≥0) (x : ValuedFiltration L) :
    mapValuationPreserving f statusFlagWeight ht (scaleFiltration t x) = scaleFiltration t (mapValuationPreserving f statusFlagWeight ht x) := by
  ext; simp [step_scale_filtration, step_const_cut, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
theorem map_valuation_preserving_truncate (A : ℝ≥0) (x : ValuedFiltration L) :
    mapValuationPreserving f statusFlagWeight ht (truncateRange A x) = truncateRange A (mapValuationPreserving f statusFlagWeight ht x) := by
  ext; simp [step_truncate_range, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
end ValuationPreservingMaps
theorem exists_filtration_pair_measure (x y : ValuedFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, hν, H⟩ := exists_measure_of_antitone_slices (m := fun b ↦ slice x (y.step b))
    (fun _ ↦ slice_measure_mono x le_top) (fun _ _ h ↦ slice_measure_mono x (y.anti h))
    (by simpa [slice_measure_univ] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot ⊤ y))
    (by simpa [slice_measure_univ] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atTop ⊤ y))
  refine ⟨ν, hν, fun a b ↦ ?_⟩
  obtain ⟨h1, h2⟩ := H (Ici a) measurableSet_Ici b
  simp only [slice_Ici_eq_ofReal_val_inf, inf_comm (y.step _)] at h1 h2
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal
    ((continuousWithinAt_val_inf_step (x.step a) y b).mono Iio_subset_Iic_self))
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (val_nonneg_of_normalized _)]

/-- Assigns to a pair of filtrations the finite joint slope measure determined by valuations of intersections of their steps. -/
def jointSlopeMeasure (x y : ValuedFiltration L) : Measure (ℝ × ℝ) := (exists_filtration_pair_measure x y).choose
/-- Assigns to a filtration its finite measure on real slopes, with upper-ray masses given by step valuations. -/
def slopeMeasure (x : ValuedFiltration L) : Measure ℝ := (jointSlopeMeasure x x).map Prod.fst
/-- Integrates the slope against the filtration's slope measure to obtain its first moment. -/
def slopeMoment (x : ValuedFiltration L) : ℝ := ∫ a, a ∂x.slopeMeasure
/-- Integrates a degree along filtration steps with the top degree subtracted on nonpositive indices. -/
def integratedFiltrationDegree (deg : L → ℝ) (x : ValuedFiltration L) : ℝ :=
  (∫ a in Ioi (0:ℝ), deg (x.step a)) + ∫ a in Iic (0:ℝ), (deg (x.step a) - deg ⊤)
theorem val_le_val_of_le {a b : L} (h : a ≤ b) : val a ≤ val b := ContinuousValuedLattice.val_le_val_of_le h
theorem val_nonneg_of_normalized (a : L) : 0 ≤ val a := NormalizedCompleteValuedLattice.val_nonneg_of_normalized a
theorem val_le_total_valuation (a : L) : val a ≤ totalValuation L := NormalizedCompleteValuedLattice.val_le_total_valuation a

instance (x y : ValuedFiltration L) : IsFiniteMeasure (jointSlopeMeasure x y) := (exists_filtration_pair_measure x y).choose_spec.1
instance (x : ValuedFiltration L) : IsFiniteMeasure x.slopeMeasure := by unfold slopeMeasure; infer_instance

theorem joint_slope_real_Ici_prod_Ici (x y : ValuedFiltration L) (a b : ℝ) :
    (jointSlopeMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_filtration_pair_measure x y).choose_spec.2 a b

private theorem iUnion_Ici_neg_nat_eq_univ : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a ↦ (exists_nat_ge (-a)).imp fun _ _ ↦ by simp; linarith

private theorem monotone_Ici_neg_nat : Monotone fun n : ℕ ↦ Ici (-n : ℝ) := fun _ _ h ↦
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendsto_val_step_neg_nat (y : ValuedFiltration L) :
    Tendsto (fun n : ℕ ↦ val (y.step (-n))) atTop (𝓝 (totalValuation L)) := by
  simpa [totalValuation, Function.comp_def] using (tendsto_val_inf_step_atBot ⊤ y).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-- Finite measures on the real plane coincide if their real masses agree on every product of closed upper rays. -/
theorem measure_eq_of_real_Ici_prod_Ici {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have hSpanningFamily : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n ↦ Ici (-n : ℝ), fun _ ↦ ⟨_, rfl⟩, iUnion_Ici_neg_nat_eq_univ⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ ↦ Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ ↦ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq hSpanningFamily hSpanningFamily, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone monotone_Ici_neg_nat monotone_Ici_neg_nat, iUnion_Ici_neg_nat_eq_univ, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

/-- A finite measure with upper-rectangle masses given by intersection valuations equals the joint slope measure. -/
theorem joint_slope_measure_eq_of_rectangle (x y : ValuedFiltration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointSlopeMeasure x y = μ :=
  measure_eq_of_real_Ici_prod_Ici fun a b ↦ (joint_slope_real_Ici_prod_Ici x y a b).trans (h a b).symm

theorem joint_slope_measure_swap (x y : ValuedFiltration L) : jointSlopeMeasure y x = (jointSlopeMeasure x y).map Prod.swap :=
  joint_slope_measure_eq_of_rectangle y x fun a b ↦ by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, joint_slope_real_Ici_prod_Ici, inf_comm]

theorem joint_slope_real_Ici_prod_univ (x y : ValuedFiltration L) (a : ℝ) :
    (jointSlopeMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atBot (μ := jointSlopeMeasure x y) (s := fun b ↦ Ici a ×ˢ Ici b) fun b c h ↦ prod_mono le_rfl (Ici_subset_Ici.2 h))
  rw [← prod_iUnion, iUnion_Ici] at h
  exact tendsto_nhds_unique h ((tendsto_val_inf_step_atBot (x.step a) y).congr fun _ ↦ (joint_slope_real_Ici_prod_Ici x y a _).symm)

theorem joint_slope_real_univ_prod_Ici (x y : ValuedFiltration L) (b : ℝ) :
    (jointSlopeMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [joint_slope_measure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, joint_slope_real_Ici_prod_univ]

theorem slope_measure_real_Ici (x : ValuedFiltration L) (a : ℝ) : x.slopeMeasure.real (Ici a) = val (x.step a) := by
  rw [slopeMeasure, map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, joint_slope_real_Ici_prod_univ]

theorem slope_measure_real_univ (x : ValuedFiltration L) : x.slopeMeasure.real univ = totalValuation L :=
  tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot _))
    ((tendsto_val_inf_step_atBot ⊤ x).congr fun a ↦ by simp [← slope_measure_real_Ici, measureReal_def])

/-- A finite measure with the prescribed step valuation on every closed upper ray equals the filtration's slope measure. -/
theorem slope_measure_eq_of_real_Ici (x : ValuedFiltration L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.slopeMeasure = μ :=
  Measure.ext_of_Ici _ _ fun a ↦ by rw [← ofReal_measureReal, ← ofReal_measureReal, slope_measure_real_Ici, h]

theorem joint_slope_fst_map_eq_slope_measure (x y : ValuedFiltration L) : (jointSlopeMeasure x y).map Prod.fst = x.slopeMeasure :=
  (slope_measure_eq_of_real_Ici x fun a ↦ by rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, joint_slope_real_Ici_prod_univ]).symm

theorem joint_slope_snd_map_eq_slope_measure (x y : ValuedFiltration L) : (jointSlopeMeasure x y).map Prod.snd = y.slopeMeasure :=
  (slope_measure_eq_of_real_Ici y fun b ↦ by rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, joint_slope_real_univ_prod_Ici]).symm

theorem joint_slope_measure_real_univ (x y : ValuedFiltration L) : (jointSlopeMeasure x y).real univ = totalValuation L := by
  rw [← slope_measure_real_univ x, ← joint_slope_fst_map_eq_slope_measure x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem slope_measure_real_Iio (x : ValuedFiltration L) (a : ℝ) : x.slopeMeasure.real (Iio a) = totalValuation L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, slope_measure_real_univ, slope_measure_real_Ici]

theorem memLp_id_slope_measure (x : ValuedFiltration L) : MemLp (fun a : ℝ ↦ a) 2 x.slopeMeasure := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul x.slopeMeasure (ae_of_all _ fun a ↦ abs_nonneg a)
    (by fun_prop : Measurable fun a : ℝ ↦ |a|).aemeasurable two_pos
  simp only [Real.rpow_two, sq_abs] at h
  rw [memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable, Integrable, hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a ↦ sq_nonneg a), h]
  refine ⟨by fun_prop, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans_lt
    (x.integrable_pos_valuation_tail.add ((FiltrationConstructions.integrableOn_Iio_iff_reflected_Ioi _).1 x.integrable_neg_valuation_deficit)).lintegral_lt_top)⟩
  simp only [Pi.add_apply, ← mul_add, ENNReal.ofReal_mul ht.le, show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [mul_comm, ENNReal.ofReal_add (val_nonneg_of_normalized _) (sub_nonneg.2 (val_le_total_valuation _)),
    ← slope_measure_real_Ici, ← slope_measure_real_Iio, ofReal_measureReal, ofReal_measureReal]
  exact mul_le_mul_right ((measure_mono fun a (h : t < |a|) ↦ (lt_abs.1 h).imp le_of_lt lt_neg.1).trans (measure_union_le _ _)) _

theorem memLp_fst_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (jointSlopeMeasure x y) :=
  (joint_slope_fst_map_eq_slope_measure x y ▸ memLp_id_slope_measure x).comp_of_map measurable_fst.aemeasurable

theorem memLp_snd_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (jointSlopeMeasure x y) :=
  (joint_slope_snd_map_eq_slope_measure x y ▸ memLp_id_slope_measure y).comp_of_map measurable_snd.aemeasurable

/-- Defines a real pairing by integrating the coordinate product against the joint slope measure. -/
def slopePairing (x y : ValuedFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂jointSlopeMeasure x y
namespace SlopeMeasureConvolution

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_real_iUnion_eq_val_iSup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone hu)

theorem measure_real_iInter_eq_val_iInf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i ↦ (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone hu)
end Limits

def cat0_four_point_bound (x y : ValuedFiltration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : ValuedFiltration L)

theorem antitone_paired_step : Antitone (cat0_four_point_bound x y) := fun _ _ h ↦ inf_le_inf (x.anti h.1) (y.anti h.2)

theorem joint_slope_real_Ici_pair (p : ℝ × ℝ) : (jointSlopeMeasure x y).real (Ici p) = val (cat0_four_point_bound x y p) :=
  Ici_prod_eq p ▸ joint_slope_real_Ici_prod_Ici x y p.1 p.2

theorem paired_step_inf_finset_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    cat0_four_point_bound x y p ⊓ s.sup (fun i ↦ cat0_four_point_bound x y (f i)) = s.sup fun i ↦ cat0_four_point_bound x y (p ⊔ f i) := by
  classical
  simpa [cat0_four_point_bound, Finset.sup_image, Function.comp_def] using inf_finset_sup_eq_sup_paired_max x.anti y.anti {p} (s.image f)

theorem joint_slope_real_finset_iUnion_Ici {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointSlopeMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i ↦ cat0_four_point_bound x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ ↦ measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := ContinuousValuedLattice.val_sup_add_val_inf (cat0_four_point_bound x y (f j)) (s.sup fun i ↦ cat0_four_point_bound x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, joint_slope_real_Ici_pair] at e1
    rw [paired_step_inf_finset_sup] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

/-- For a countable union of upper orthants, the joint slope mass equals the valuation of the join of their paired steps. -/
theorem joint_slope_real_iUnion_Ici {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointSlopeMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, cat0_four_point_bound x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact measure_real_iUnion_eq_val_iSup
    (fun _ _ h ↦ iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h ↦ biSup_mono fun _ ↦ Finset.mem_of_subset h)
    fun t ↦ by rw [joint_slope_real_finset_iUnion_Ici, Finset.sup_eq_iSup]

/-- The mass of an intersection of two countable unions of upper orthants is the valuation of the meet of the associated joins. -/
theorem joint_slope_real_iUnion_Ici_inter {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (jointSlopeMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, cat0_four_point_bound x y (f i)) ⊓ ⨆ k, cat0_four_point_bound x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k ↦ measurableSet_Ici (a := g k))
  have hFirstDerivedBound := joint_slope_real_iUnion_Ici x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at hFirstDerivedBound
  simp only [joint_slope_real_iUnion_Ici] at e1
  linarith [ContinuousValuedLattice.val_sup_add_val_inf (⨆ i, cat0_four_point_bound x y (f i)) (⨆ k, cat0_four_point_bound x y (g k))]

theorem iSup_paired_step_neg_nat (a : ℝ) : ⨆ n : ℕ, cat0_four_point_bound x y (a, -n) = x.step a := by
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b ↦
    (exists_nat_ge (-b)).elim fun n hn ↦
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ ↦ y.step (-n)) n)
  exact (NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed (Monotone.directed_le fun _ _ h ↦ y.anti (by simpa)) (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem iUnion_Ici_pair_neg_nat (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ (exists_nat_ge (-p.2)).imp fun n hn ↦ ⟨h, neg_le.1 hn⟩⟩

/-- Collects rational pairs whose coordinate sum is strictly above the given real threshold. -/
def RationalPairAboveSum (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (RationalPairAboveSum c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

/-- Casts the coordinates of the represented term to their real values. -/
def RationalPairAboveSum.toRealCoordinates {c : ℝ} (q : RationalPairAboveSum c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rational_pair_above_sum_le {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : RationalPairAboveSum c, q.toRealCoordinates ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem iUnion_Ici_rational_pair_above_sum (c : ℝ) : ⋃ q : RationalPairAboveSum c, Ici q.toRealCoordinates = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ ↦ q.2.trans_le (add_le_add hq.1 hq.2),
    exists_rational_pair_above_sum_le⟩

/-- Joins paired steps over rational pairs whose coordinate sum exceeds the threshold. -/
def sumThresholdSup (c : ℝ) : L := ⨆ q : RationalPairAboveSum c, cat0_four_point_bound x y q.toRealCoordinates

theorem paired_step_le_sum_threshold_sup {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : cat0_four_point_bound x y p ≤ sumThresholdSup x y c := by
  obtain ⟨q, hq⟩ := exists_rational_pair_above_sum_le h
  exact (antitone_paired_step x y hq).trans (le_iSup (fun q : RationalPairAboveSum c ↦ cat0_four_point_bound x y q.toRealCoordinates) q)

theorem antitone_sum_threshold_sup : Antitone (sumThresholdSup x y) := fun _ _ h ↦
  iSup_le fun q ↦ paired_step_le_sum_threshold_sup x y (h.trans_lt q.2)

theorem step_join_eq_iInf_sum_threshold_sup (c : ℝ) : (joinVal x y).step c = ⨅ c' : Iio c, sumThresholdSup x y c' := by
  rw [step_join_val_eq_left_inf]
  apply le_antisymm
  · refine le_iInf fun c' ↦ ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a ↦ paired_step_le_sum_threshold_sup x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' ↦ (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q ↦ ?_)
    have hle : ((q.toRealCoordinates.1, c' - q.toRealCoordinates.1) : ℝ × ℝ) ≤ q.toRealCoordinates :=
      ⟨le_rfl, sub_le_iff_le_add'.2 q.2.le⟩
    exact (antitone_paired_step x y hle).trans (le_iSup (fun a ↦ x.step a ⊓ y.step (c' - a)) q.toRealCoordinates.1)

end SlopeMeasureConvolution
open SlopeMeasureConvolution
theorem joint_slope_measure_join_right (x y : ValuedFiltration L) :
    jointSlopeMeasure x (joinVal x y) = (jointSlopeMeasure x y).map fun p ↦ (p.1, p.1 + p.2) := by
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p ↦ ⟨fun h ↦ mem_iInter.2 fun n ↦ ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h ↦ ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n ↦ (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, measure_real_iInter_eq_val_iInf (s := fun n ↦ {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n ↦ x.step a ⊓ sumThresholdSup x y (d n)) (fun _ ↦ by measurability)
    (fun _ _ h ↦ inter_subset_inter_right _ fun _ hp ↦ (hd.monotone h).trans_lt hp)
    (fun _ _ h ↦ inf_le_inf_left _ (antitone_sum_threshold_sup x y (hd.monotone h)))
    (fun n ↦ by simpa only [iUnion_Ici_pair_neg_nat, iUnion_Ici_rational_pair_above_sum, iSup_paired_step_neg_nat, sumThresholdSup] using
      joint_slope_real_iUnion_Ici_inter x y (fun k : ℕ ↦ (a, (-k : ℝ))) (fun q : RationalPairAboveSum (d n) ↦ q.toRealCoordinates)), ← inf_iInf, step_join_eq_iInf_sum_threshold_sup]
  congr 2
  refine le_antisymm (le_iInf fun c' ↦ ?_) (le_iInf fun n ↦ iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (antitone_sum_threshold_sup x y hn.le)

theorem slope_measure_join_eq_map_add (x y : ValuedFiltration L) : (joinVal x y).slopeMeasure = (jointSlopeMeasure x y).map fun p ↦ p.1 + p.2 := by
  rw [← joint_slope_snd_map_eq_slope_measure x (joinVal x y), joint_slope_measure_join_right, Measure.map_map measurable_snd (by fun_prop)]
  rfl


namespace SlopeMeasureConvolution
private theorem iSup_eq_iSup_coinitial_seq {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (hSequenceCoinitial : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb ↦ (hSequenceCoinitial b hb).elim fun n hn ↦ (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n ↦ le_iSup₂_of_le (a n) (haU n) le_rfl)

/-- For a nested family of measurable masses given by meet valuations, the mass of a union over an interval is the meet valuation at the supremum. -/
theorem measure_real_iUnion_eq_val_inf_iSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : ValuedFiltration L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) (U : Set ℝ) :
    μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | hSideCondition
  · simp [NormalizedCompleteValuedLattice.val_bot]
  obtain ⟨a, ha, haU, hSequenceCoinitial⟩ : ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
    by_cases hMinimizerCondition : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
    · exact hMinimizerCondition.elim fun m ⟨hm, hle⟩ ↦ ⟨fun _ ↦ m, antitone_const, fun _ ↦ hm, fun b hb ↦ ⟨0, hle b hb⟩⟩
    push Not at hMinimizerCondition
    obtain ⟨u, hu, -, hlim, hmem⟩ :=
      (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (hSideCondition.image _)
    choose a haU hau using hmem
    refine ⟨a, fun m n h ↦ by simpa [← hau] using hu h, haU, fun b hb ↦ ?_⟩
    obtain ⟨c, hc, hcb⟩ := hMinimizerCondition b hb
    have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
    exact ⟨n, by simpa [← hau] using hn.le⟩
  have hmono : Monotone fun n ↦ z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from iSup_eq_iSup_coinitial_seq hs haU hSequenceCoinitial,
    iSup_eq_iSup_coinitial_seq z.anti haU hSequenceCoinitial, NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed hmono.directed_le]
  exact measure_real_iUnion_eq_val_iSup (Antitone.comp hs ha) (monotone_const.inf hmono) fun n ↦ h (a n)

theorem iUnion_Ici_eq_of_isUpperSet {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat ↦ hU hat ha) fun _ ht ↦ mem_biUnion ht le_rfl

/-- The mass of a product of upper sets under the joint slope measure is the valuation of the meet of the corresponding joins. -/
theorem joint_slope_real_upper_set_prod (x y : ValuedFiltration L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointSlopeMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  rw [inf_comm, ← measure_real_iUnion_eq_val_inf_iSup (s := fun a ↦ Ici a ×ˢ V) x _
    (fun a c h ↦ prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a ↦ by rw [inf_comm, ← measure_real_iUnion_eq_val_inf_iSup (s := fun b ↦ Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h ↦ prod_mono subset_rfl (Ici_subset_Ici.2 h)) (joint_slope_real_Ici_prod_Ici x y a) V,
      ← prod_iUnion₂, iUnion_Ici_eq_of_isUpperSet hV]) U, ← iUnion₂_prod_const, iUnion_Ici_eq_of_isUpperSet hU]

end SlopeMeasureConvolution
theorem joint_slope_measure_comp_comp (φ ψ : ℝ → ℝ) (hφ : IsAdmissibleReindexing φ) (hψ : IsAdmissibleReindexing ψ) (x y : ValuedFiltration L) :
    jointSlopeMeasure (comp φ hφ x) (comp ψ hψ y) = (jointSlopeMeasure x y).map fun p ↦ (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_comp_eq_threshold_sup, step_comp_eq_threshold_sup]
  exact joint_slope_real_upper_set_prod x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' ↦ h'.trans (hφ.mono h)) fun _ _ h h' ↦ h'.trans (hψ.mono h)

theorem joint_slope_measure_self_eq_diagonal (x : ValuedFiltration L) : jointSlopeMeasure x x = x.slopeMeasure.map fun a ↦ (a, a) := by
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    show (fun t : ℝ ↦ (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) by ext; simp, slope_measure_real_Ici]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

namespace SlopeMeasureConvolution
theorem iSup_step_Ici_eq_step (x : ValuedFiltration L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb ↦ x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem is_admissible_reindexing_mul_nonneg (t : ℝ≥0) : IsAdmissibleReindexing fun a ↦ (t : ℝ) * a :=
  ⟨fun a b hab ↦ by gcongr, t, fun a ↦ by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem scale_filtration_eq_comp_mul (t : ℝ≥0) (x : ValuedFiltration L) : scaleFiltration t x = comp _ (is_admissible_reindexing_mul_nonneg t) x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_comp_eq_threshold_sup]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [step_scale_filtration, step_const_cut, ha, x.top]
  · rw [show {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) by ext b; simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))],
      iSup_step_Ici_eq_step, step_scale_of_ne_zero ht]

end SlopeMeasureConvolution
theorem joint_slope_measure_scale_scale (s t : ℝ≥0) (x y : ValuedFiltration L) :
    jointSlopeMeasure (scaleFiltration s x) (scaleFiltration t y) = (jointSlopeMeasure x y).map fun p ↦ ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_filtration_eq_comp_mul, scale_filtration_eq_comp_mul, joint_slope_measure_comp_comp]

namespace SlopeMeasureConvolution
theorem is_admissible_reindexing_id : IsAdmissibleReindexing id :=
  ⟨monotone_id, 1, fun a ↦ by simp⟩

theorem comp_id_eq_self_filtration (x : ValuedFiltration L) : comp id is_admissible_reindexing_id x = x :=
  ValuedFiltration.ext (funext fun a ↦ by rw [step_comp_eq_threshold_sup]; exact iSup_step_Ici_eq_step x a)

theorem is_admissible_reindexing_indicator {U : Set ℝ} (hU : IsUpperSet U) : IsAdmissibleReindexing (U.indicator 1) :=
  ⟨fun a b hab ↦ by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a ↦ by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem unit_step_iSup_eq_comp_indicator (x : ValuedFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    unitStep (⨆ b ∈ U, x.step b) = comp _ (is_admissible_reindexing_indicator hU) x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_unit_step, step_comp_eq_threshold_sup]
  have hScaledSetEquality : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at hScaledSetEquality ⊢ <;> simp [hScaledSetEquality, x.top]

theorem iInf_sup_le_sup_iInf_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (statusFlagWeight : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d ↦ (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (statusFlagWeight (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← NormalizedCompleteValuedLattice.sup_iInf_eq_of_directed statusFlagWeight.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (NormalizedCompleteValuedLattice.sup_iInf_eq_of_directed hu.directed_ge _).symm

theorem iInf_finset_sup_le_finset_sup_iInf {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k ↦ ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sup_insert]
    exact (iInf_sup_le_sup_iInf_of_antitone (hu k) fun a b h ↦ Finset.sup_mono_fun fun j _ ↦ hu j h).trans (sup_le_sup_left ih _)

/-- A strictly increasing list of thresholds presents a filtration's nonbottom steps, starts at top, and bounds the indices of all nonbottom steps. -/
structure IsFiniteStepPresentation (x : ValuedFiltration L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_filtration_representation {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), IsFiniteStepPresentation x β := by
  obtain ⟨n, β, hβ, h0, hx⟩ := exists_strictMono_step_thresholds hx
  refine ⟨n, β, hβ, h0, fun a ↦ ?_, fun a ha ↦ le_bot_iff.1 ((hx a).trans_le (iSup₂_le fun j hj ↦ (((hβ.monotone (Fin.le_last j)).trans_lt ha).not_ge hj).elim))⟩
  by_cases h : ∃ i, a ≤ β i
  · obtain ⟨i, hi, hm⟩ := wellFounded_lt.has_min {i | a ≤ β i} h
    exact .inr ⟨i, hi, (hx a).trans (le_antisymm (iSup₂_le fun j hj ↦ x.anti (hβ.monotone (not_lt.1 (hm j hj)))) (le_iSup₂_of_le i hi le_rfl))⟩
  · exact .inl (le_bot_iff.1 ((hx a).trans_le (iSup₂_le fun j hj ↦ (h ⟨j, hj⟩).elim)))

/-- A finite step presentation reduces the supremum in the convolution formula to a finite join over its thresholds. -/
theorem IsFiniteStepPresentation.convolution_sup_eq_finset_sup {x : ValuedFiltration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : IsFiniteStepPresentation x β) (y : ValuedFiltration L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i ↦ x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a ↦ ?_)
    (Finset.sup_le fun i _ ↦ le_iSup (fun a ↦ x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp [h0]
  · exact he ▸ Finset.le_sup_of_le (Finset.mem_univ i) (inf_le_inf_left _ (y.anti (by linarith)))

/-- When the first filtration has finite range, its convolution steps are given directly by the supremum of step intersections at the relevant index sum. -/
theorem step_join_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) (y : ValuedFiltration L) (c : ℝ) :
    (joinVal x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_filtration_representation hx
  rw [step_join_val_eq_left_inf]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' ↦ iSup_mono fun a ↦
    inf_le_inf_left _ (y.anti (by simp only [mem_Iio] at hc'; linarith)))
  rw [h.convolution_sup_eq_finset_sup, iInf_subtype']
  simp_rw [h.convolution_sup_eq_finset_sup]
  have : Nonempty (Iio c) := ⟨⟨c - 1, by simp⟩⟩
  refine (iInf_finset_sup_le_finset_sup_iInf (u := fun i (c' : Iio c) ↦ x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab ↦ inf_le_inf_left _ (y.anti (by linarith [Subtype.coe_le_coe.2 hab]))) _).trans (Finset.sup_mono_fun fun i _ ↦ ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ ↦ inf_le_right).trans (by
      rw [y.left (c - β i)]
      exact le_iInf₂ fun d hd ↦ (iInf_le _ ⟨d + β i, by simp only [mem_Iio] at hd ⊢; linarith⟩).trans (by simp)))

end SlopeMeasureConvolution
theorem step_join_mem_sublattice {S : Sublattice L} {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (joinVal x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_filtration_representation hx
  rw [step_join_of_finite_range hx, h.convolution_sup_eq_finset_sup]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ ↦ S.infClosed (hxS _) (hyS _)

theorem join_val_comm (x y : ValuedFiltration L) : joinVal x y = joinVal y x := by
  ext c
  simp only [step_join_val_eq_left_inf]
  exact iInf_congr fun c' ↦ iInf_congr fun _ ↦ (Equiv.subLeft c').iSup_congr fun a ↦ by simp [inf_comm]


namespace SlopeMeasureConvolution
def restrictToDigitInterval (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem threshold_indicator_eq_Ioc_difference (s : ℝ) :
    (restrictToDigitInterval s = fun a ↦ (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
    ∀ a, |restrictToDigitInterval s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a ↦ ?_, fun a ↦ ?_⟩ <;> rcases le_or_gt a s with h1 | h1 <;> rcases le_or_gt a 0 with h2 | h2 <;>
    simp [restrictToDigitInterval, h1, h2, not_lt_of_ge, not_le_of_gt]

private theorem integrable_Ioc_indicator_one (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (continuous_one.integrableOn_Ioc)

private theorem integral_Ioc_indicator_one (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_threshold_integrand (s : ℝ) : Integrable (restrictToDigitInterval s) := by
  rw [(threshold_indicator_eq_Ioc_difference s).1]
  exact (integrable_Ioc_indicator_one 0 s).sub (integrable_Ioc_indicator_one s 0)

theorem integral_threshold_indicator (s : ℝ) : ∫ a, restrictToDigitInterval s a = s := by
  rw [(threshold_indicator_eq_Ioc_difference s).1, integral_sub (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_Ioc_indicator_one, integral_Ioc_indicator_one]
  rcases le_total s 0 with h | h <;> simp [h]

private theorem integral_abs_threshold_indicator (s : ℝ) : ∫ a, |restrictToDigitInterval s a| = |s| := by
  simp_rw [(threshold_indicator_eq_Ioc_difference s).2]
  rw [integral_add (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_Ioc_indicator_one, integral_Ioc_indicator_one]
  rcases le_total s 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_weighted_signed_indicator (hf : Measurable f) (hg : Measurable g)
    (int : Integrable (fun ω ↦ g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ ↦ g q.1 * restrictToDigitInterval (f q.1) q.2) (μ.prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨Eventually.of_forall fun ω ↦ (integrable_threshold_integrand (f ω)).const_mul (g ω), int.norm.congr (Eventually.of_forall fun ω ↦ ?_)⟩
  · exact ((hg.comp measurable_fst).mul ((Measurable.ite (measurableSet_le measurable_snd (hf.comp measurable_fst)) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const))).aestronglyMeasurable
  simp only [norm_mul, Real.norm_eq_abs, integral_const_mul, integral_abs_threshold_indicator]

omit [SFinite μ] in
private theorem weighted_tail_sub_eq_signed_integral (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * restrictToDigitInterval (f ω) a ∂μ := by
  have hi : Integrable (fun ω ↦ g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (measurable_const : Measurable fun _ : Ω ↦ a) hf)).congr
      (Eventually.of_forall fun ω ↦ by simp [indicator_apply])
  by_cases h : a ≤ 0
  · simp only [restrictToDigitInterval, h, ite_true, mul_sub, mul_one]
    rw [integral_sub hi hg]
  · simp [restrictToDigitInterval, h]

theorem integral_centered_weighted_tail (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω ↦ g ω * f ω) μ) :
    (Integrable fun a ↦ (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) ∧
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * f ω ∂μ := by
  simp_rw [weighted_tail_sub_eq_signed_integral hf hg']
  refine ⟨(integrable_weighted_signed_indicator hf hg int).integral_prod_right, ?_⟩
  rw [← integral_integral_swap (integrable_weighted_signed_indicator hf hg int)]
  simp only [integral_const_mul, integral_threshold_indicator]
end Weighted

theorem integral_split_at_zero_eq_centered {u : ℝ → ℝ} {t : ℝ}
    (int : Integrable fun a ↦ u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) =
      ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha ↦ by simp [mem_Iic.1 ha]

variable {ι : Type*} [DecidableEq ι]

/-- A weighting represents a finite set function on every upper threshold subset of the chosen real labels. -/
def HasThresholdSumWeights (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i ↦ c ≤ f i) = ∑ i ∈ P.filter fun i ↦ c ≤ f i, m i

omit [DecidableEq ι] in
theorem HasThresholdSumWeights.eq_sum_of_threshold_weights {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : HasThresholdSumWeights g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi ↦ hc (Finset.mem_image_of_mem f hi)] using h c

theorem HasThresholdSumWeights.insert_min_preserves_threshold_weights {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : HasThresholdSumWeights g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    HasThresholdSumWeights g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi ↦
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi ↦ hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.eq_sum_of_threshold_weights]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi ↦ ha (Finset.mem_filter.1 hi).1]

private theorem isUpperSet_erase_of_minimal_weight [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (hSubsetOfIndexSet : D ⊆ P) {a : ι}
    (hMinimizerCondition : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (hMinimizerCondition x (hSubsetOfIndexSet hx.2)))

/-- A normalized supermodular function on upper sets has weights that represent every threshold subset and dominate its values on all upper subsets. -/
theorem exists_dominating_threshold_weights [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (f : ι → ℝ) (P : Finset ι) :
    ∃ m, HasThresholdSumWeights g f P m ∧ ((∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E)) → StrictMono f → IsUpperSet (P : Set ι) →
      ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hSideCondition
    · exact ⟨0, fun c ↦ by simp [h0], fun _ _ _ D hD _ ↦ by simp [Finset.subset_empty.1 hD, h0]⟩
    obtain ⟨a, ha, hMinimizerCondition⟩ := P.exists_min_image f hSideCondition
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.insert_min_preserves_threshold_weights (Finset.notMem_erase a P) fun i hi ↦ hMinimizerCondition i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun sup hf hP D hSubsetOfIndexSet hD ↦ ?_⟩
    have hPa := isUpperSet_erase_of_minimal_weight hf hP subset_rfl hMinimizerCondition
    replace hle := hle sup hf hPa
    by_cases hInsertedIndexMem : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem hInsertedIndexMem, Finset.union_eq_right.2 hSubsetOfIndexSet, Finset.inter_erase,
        Finset.inter_eq_left.2 hSubsetOfIndexSet] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a hSubsetOfIndexSet)
        (isUpperSet_erase_of_minimal_weight hf hD hSubsetOfIndexSet hMinimizerCondition)
      rw [← Finset.add_sum_erase D _ hInsertedIndexMem, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem hInsertedIndexMem]
      exact hle D (Finset.subset_erase.2 ⟨hSubsetOfIndexSet, hInsertedIndexMem⟩) hD

variable [Fintype ι]

/-- Evaluates a finite set function on the indices above a threshold and subtracts its full-set value at nonpositive thresholds. -/
def centeredThresholdProfile (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i ↦ a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem threshold_profile_eq_sum_indicators (m f : ι → ℝ) :
    centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f = fun a ↦ ∑ i, m i * restrictToDigitInterval (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [centeredThresholdProfile, restrictToDigitInterval, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem integral_additive_threshold_profile (m f : ι → ℝ) :
    Integrable (centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f) ∧ ∫ a, centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [threshold_profile_eq_sum_indicators]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (integrable_threshold_integrand (f i)).const_mul (m i), ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (integrable_threshold_integrand (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_threshold_indicator]

omit [DecidableEq ι] in
theorem HasThresholdSumWeights.threshold_profile_eq_of_sum_weights {g : Finset ι → ℝ} {f m : ι → ℝ} (h : HasThresholdSumWeights g f Finset.univ m) :
    centeredThresholdProfile g f = centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f := by
  funext a
  simp only [centeredThresholdProfile, h a, h.eq_sum_of_threshold_weights]

theorem integrable_centered_threshold_profile [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (centeredThresholdProfile g f) := by
  obtain ⟨m, hm, -⟩ := exists_dominating_threshold_weights h0 f Finset.univ
  rw [hm.threshold_profile_eq_of_sum_weights]
  exact (integral_additive_threshold_profile m f).1

private theorem threshold_profile_le_weighted_profile [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : HasThresholdSumWeights g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    centeredThresholdProfile g f a ≤ centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i ↦ a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx ↦ by simp_all; exact hx.trans (hf hxy)
  simp only [centeredThresholdProfile, hw.eq_sum_of_threshold_weights]
  split_ifs <;> linarith

/-- A supermodular set function gives a superadditive integral on monotone weights whose sum is strictly monotone. -/
theorem integral_threshold_profile_superadd [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i ↦ f i + f' i) :
    (∫ a, centeredThresholdProfile g f a) + ∫ a, centeredThresholdProfile g f' a ≤ ∫ a, centeredThresholdProfile g (fun i ↦ f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := exists_dominating_threshold_weights h0 (fun i ↦ f i + f' i) Finset.univ
  replace hle := hle sup strict (by simp [isUpperSet_univ])
  obtain ⟨i1, e1⟩ := integral_additive_threshold_profile m f
  obtain ⟨i2, e2⟩ := integral_additive_threshold_profile m f'
  rw [hw.threshold_profile_eq_of_sum_weights, (integral_additive_threshold_profile m _).2]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [integral_mono (integrable_centered_threshold_profile h0 f) i1 (threshold_profile_le_weighted_profile hf hw hle), integral_mono (integrable_centered_threshold_profile h0 f') i2 (threshold_profile_le_weighted_profile hf' hw hle)]


/-- When filtration steps come from finite threshold sets, the integrated degree equals the integral of the corresponding centered threshold profile. -/
theorem integrated_degree_eq_threshold_integral {ι : Type*} [DecidableEq ι] [Fintype ι] [PartialOrder ι] {deg : L → ℝ} {F : Finset ι → L}
    (h0 : deg (F ∅) = 0) (top : F Finset.univ = ⊤) {z : ValuedFiltration L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedFiltrationDegree deg z = ∫ a, centeredThresholdProfile (fun D ↦ deg (F D)) f a := by
  have e : ∀ a, centeredThresholdProfile (fun D ↦ deg (F D)) f a = deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 :=
    fun a ↦ by simp only [centeredThresholdProfile, step, top]
  exact (integral_split_at_zero_eq_centered ((integrable_centered_threshold_profile h0 f).congr
    (ae_of_all _ e))).trans (integral_congr_ae (ae_of_all _ e)).symm

section IsScaledIntegral
variable {x y : ValuedFiltration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

/-- Joins the intersections of the two filtration steps indexed by a chosen finite set of grid positions. -/
def gridStepJoin (x y : ValuedFiltration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p ↦ x.step (β p.1) ⊓ y.step (γ p.2)

theorem paired_step_le_grid_step_join {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)}
    (hp : p ∈ D) : x.step (β p.1) ⊓ y.step (γ p.2) ≤ gridStepJoin x y β γ D :=
  Finset.le_sup (f := fun p ↦ x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem grid_step_join_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    gridStepJoin x y β γ (D ∪ E) = gridStepJoin x y β γ D ⊔ gridStepJoin x y β γ E :=
  Finset.sup_union

/-- On upper subsets of a grid of finite step presentations, the grid-step join sends intersection to meet. -/
theorem grid_step_join_inter_upper_sets (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1))))
    (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    gridStepJoin x y β γ (D ∩ E) = gridStepJoin x y β γ D ⊓ gridStepJoin x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)) ((inf_finset_sup_eq_sup_paired_max (x.anti.comp_monotone
    hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).le.trans
    (Finset.sup_le fun q hq ↦ ?_))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
  exact paired_step_le_grid_step_join (p := q.1 ⊔ q.2) (Finset.mem_inter.2 ⟨hD le_sup_left h1, hE le_sup_right h2⟩)

theorem step_left_eq_grid_step_join (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (a : ℝ) :
    x.step a = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ inf_le_left.trans (x.anti (by simpa using hp)))
  rcases hx.next a with h | ⟨i, hi, h⟩
  · simp [h]
  · exact h ▸ Finset.le_sup_of_le (b := (i, 0)) (by simpa using hi) (by simp [hy.top])

theorem step_right_eq_grid_step_join (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (a : ℝ) :
    y.step a = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ inf_le_right.trans (y.anti (by simpa using hp)))
  rcases hy.next a with h | ⟨j, hj, h⟩
  · simp [h]
  · exact h ▸ Finset.le_sup_of_le (b := (0, j)) (by simpa using hj) (by simp [hx.top])

/-- The convolution step of finitely presented filtrations is the grid-step join over pairs of levels with sum at least the threshold. -/
theorem step_join_eq_grid_sum_threshold (fin : (range x.step).Finite) (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (c : ℝ) :
    (joinVal x y).step c = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ c ≤ β p.1 + γ p.2) := by
  rw [step_join_of_finite_range fin, hx.convolution_sup_eq_finset_sup]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun p hp ↦ ?_)
  · rcases hy.next (c - β i) with h | ⟨j, hj, h⟩
    · simp [h]
    · rw [h]
      exact paired_step_le_grid_step_join (p := (i, j)) (by simp; linarith)
  · exact Finset.le_sup_of_le (Finset.mem_univ p.1)
      (inf_le_inf_left _ (y.anti (by simp at hp; linarith)))

theorem grid_step_join_mem_sublattice {S : Sublattice L} (hx : IsFiniteStepPresentation x β) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (D : Finset (Fin (n + 1) × Fin (m + 1))) : gridStepJoin x y β γ D ∈ S :=
  Finset.sup_mem (S : Set L) (hx.high _ (lt_add_one _) ▸ hxS (β (Fin.last n) + 1)) (fun _ h _ h' ↦ S.sup_mem h h') D _
    fun p _ ↦ S.inf_mem (hxS _) (hyS _)
end IsScaledIntegral

end SlopeMeasureConvolution
theorem integrated_degree_add_le_join (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : ValuedFiltration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedFiltrationDegree deg x + integratedFiltrationDegree deg y ≤ integratedFiltrationDegree deg (joinVal x y) := by
  obtain ⟨n, β, hβ⟩ := exists_filtration_representation hx
  obtain ⟨m, γ, hγ⟩ := exists_filtration_representation hy
  have e0 : deg (gridStepJoin x y β γ ∅) = 0 := by simpa [gridStepJoin] using h0
  have top : gridStepJoin x y β γ Finset.univ = ⊤ := eq_top_iff.2 <| Finset.le_sup_of_le (Finset.mem_univ (0, 0)) (by simp [hβ.top, hγ.top])
  rw [integrated_degree_eq_threshold_integral e0 top (step_left_eq_grid_step_join hβ hγ), integrated_degree_eq_threshold_integral e0 top (step_right_eq_grid_step_join hβ hγ),
    integrated_degree_eq_threshold_integral e0 top (step_join_eq_grid_sum_threshold hx hβ hγ)]
  refine integral_threshold_profile_superadd e0 (fun D E hD hE ↦ ?_)
    (hβ.strict.monotone.comp monotone_fst) (hγ.strict.monotone.comp monotone_snd) fun p q h ↦ ?_
  · rw [grid_step_join_union, grid_step_join_inter_upper_sets hβ hγ hD hE]
    exact sup _ (grid_step_join_mem_sublattice hβ hxS hyS D) _ (grid_step_join_mem_sublattice hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h1) (hγ.strict.monotone h2)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h1) (hγ.strict h2)


namespace SlopeMeasureConvolution
theorem mixed_moment_eq_upper_set_integral (z x : ValuedFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    slopePairing z (unitStep (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointSlopeMeasure z x := by
  have h := joint_slope_measure_comp_comp id (U.indicator 1) is_admissible_reindexing_id (is_admissible_reindexing_indicator hU) z x
  rw [comp_id_eq_self_filtration] at h
  rw [unit_step_iSup_eq_comp_indicator x hU, slopePairing, h, integral_map]
  · rfl
  · have := (is_admissible_reindexing_indicator hU).mono.measurable
    fun_prop
  · fun_prop

theorem mixed_moment_unit_step_eq_tail (z x : ValuedFiltration L) (a : ℝ) :
    slopePairing z (unitStep (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointSlopeMeasure z x := by
  rw [← iSup_step_Ici_eq_step, mixed_moment_eq_upper_set_integral z x (isUpperSet_Ici a)]
  simp [indicator_apply]

/-- The mixed slope moment is the integrated degree obtained by pairing each lattice element's unit-step filtration with the fixed filtration. -/
theorem mixed_moment_eq_integrated_degree (z x : ValuedFiltration L) : slopePairing z x = integratedFiltrationDegree (fun S ↦ slopePairing z (unitStep S)) x := by
  obtain ⟨h1, h2⟩ := integral_centered_weighted_tail measurable_snd measurable_fst ((memLp_fst_joint_slope_measure z x).integrable one_le_two) ((memLp_fst_joint_slope_measure z x).integrable_mul (memLp_snd_joint_slope_measure z x))
  simp only [integratedFiltrationDegree, mixed_moment_unit_step_eq_tail]
  rw [show slopePairing z (unitStep ⊤) = ∫ p, p.1 ∂jointSlopeMeasure z x by simpa [x.top] using mixed_moment_eq_upper_set_integral z x isUpperSet_univ,
    integral_split_at_zero_eq_centered h1, h2]
  rfl

/-- Pairing with a unit-step filtration integrates the centered intersection valuation of the other filtration's steps with the given element. -/
theorem mixed_moment_unit_step_eq_integral (z : ValuedFiltration L) (S : L) :
    Integrable (fun a ↦ val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      slopePairing z (unitStep S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have hS : (unitStep S).step 1 = S := unit_step_eq_element_of_pos_le_one S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂jointSlopeMeasure z (unitStep S)) -
      if a ≤ 0 then ∫ p, g p ∂jointSlopeMeasure z (unitStep S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p ↦ g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, joint_slope_real_Ici_prod_Ici, joint_slope_real_univ_prod_Ici, hS]
  obtain ⟨h1, h2⟩ := integral_centered_weighted_tail measurable_fst (measurable_one.indicator hs) ((integrable_const 1).indicator hs) ((((memLp_fst_joint_slope_measure z (unitStep S)).integrable one_le_two).indicator hs).congr
      (ae_of_all _ fun p ↦ by simp [g, indicator_apply]))
  refine ⟨h1.congr (ae_of_all _ key), ?_⟩
  rw [← hS, mixed_moment_unit_step_eq_tail, hS, ← integral_congr_ae (ae_of_all _ key), h2]
  simp [g, indicator_apply, mul_comm]

end SlopeMeasureConvolution
theorem slope_pairing_add_le_join (z : ValuedFiltration L) {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    slopePairing z x + slopePairing z y ≤ slopePairing z (joinVal x y) := by
  rw [mixed_moment_eq_integrated_degree z x, mixed_moment_eq_integrated_degree z y, mixed_moment_eq_integrated_degree z (joinVal x y)]
  refine integrated_degree_add_le_join _ ⊤ (by simp [(mixed_moment_unit_step_eq_integral z ⊥).2, NormalizedCompleteValuedLattice.val_bot]) (fun S _ T _ ↦ ?_) hx hy
    (by simp) (by simp)
  obtain ⟨i1, h1⟩ := mixed_moment_unit_step_eq_integral z S
  obtain ⟨i2, h2⟩ := mixed_moment_unit_step_eq_integral z T
  obtain ⟨i3, h3⟩ := mixed_moment_unit_step_eq_integral z (S ⊔ T)
  obtain ⟨i4, h4⟩ := mixed_moment_unit_step_eq_integral z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add i1 i2, ← integral_add i3 i4]
  refine integral_mono (i1.add i2) (i3.add i4) fun a ↦ ?_
  split_ifs <;> linarith [ContinuousValuedLattice.val_inf_supermodular (z.step a) S T, ContinuousValuedLattice.val_sup_add_val_inf S T]

end Shukta.ValuedFiltration
namespace Shukta.FiltrationMeasureTheory
open ContinuousValuedLattice ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem joint_slope_Ici_prod_Iio_eq_rel (x y : ValuedFiltration L) (a b : ℝ) :
    jointSlopeMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici, rel]

theorem measurable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) :
    Measurable fun a ↦ rel (x.step a) (y.step (a - r)) :=
  (Antitone.measurable fun a b h ↦ ValuedFiltration.val_le_val_of_le (x.anti h)).sub <| Antitone.measurable
    fun a b h ↦ ValuedFiltration.val_le_val_of_le (inf_le_inf (x.anti h) (y.anti (by linarith)))

/-- The integral of shifted relative valuations equals the joint slope integral of the positive excess of the slope difference over the shift. -/
theorem lintegral_rel_eq_lintegral_slope_excess (x y : ValuedFiltration L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointSlopeMeasure x y := by
  set E := {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, jointSlopeMeasure x y ((fun p ↦ (p, a)) ⁻¹' E) := lintegral_congr fun a ↦ by
        rw [← joint_slope_Ici_prod_Iio_eq_rel]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂jointSlopeMeasure x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p ↦ by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem memLp_sub_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)

theorem integrable_slope_excess (x y : ValuedFiltration L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ max (p.1 - p.2 - r) 0) (jointSlopeMeasure x y) :=
  (((memLp_sub_joint_slope_measure x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem ofReal_integral_excess_eq_lintegral (x y : ValuedFiltration L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointSlopeMeasure x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_slope_excess x y r)
    (ae_of_all _ fun _ ↦ le_max_right _ _)]

theorem integrable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) :
    Integrable fun a ↦ rel (x.step a) (y.step (a - r)) :=
  ⟨(measurable_rel_shifted_steps x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ ↦ rel_nonneg _ _)).2 (by simp [lintegral_rel_eq_lintegral_slope_excess, ← ofReal_integral_excess_eq_lintegral])⟩

theorem shift_loss_nonneg (x y : ValuedFiltration L) (r : ℝ) : 0 ≤ local_scalar_map_eq_valuation_shift x y r :=
  integral_nonneg fun _ ↦ rel_nonneg _ _

theorem ofReal_shift_loss_eq_lintegral (x y : ValuedFiltration L) (r : ℝ) :
    ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel_shifted_steps x y r) (ae_of_all _ fun _ ↦ rel_nonneg _ _)

/-- The directional shift loss is the integral of the positive excess over the shift with respect to the corresponding slope measure. -/
theorem shift_loss_eq_integral_excess (x y : ValuedFiltration L) (r : ℝ) : local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (shift_loss_nonneg x y r)
    (integral_nonneg fun p : ℝ × ℝ ↦ le_max_right (p.1 - p.2 - r) 0),
    ofReal_shift_loss_eq_lintegral, lintegral_rel_eq_lintegral_slope_excess, ofReal_integral_excess_eq_lintegral]

theorem antitone_shift_loss (x y : ValuedFiltration L) : Antitone (local_scalar_map_eq_valuation_shift x y) := fun r s h ↦ by
  rw [shift_loss_eq_integral_excess, shift_loss_eq_integral_excess]
  exact integral_mono (integrable_slope_excess x y s) (integrable_slope_excess x y r)
    fun p ↦ by gcongr

theorem lintegral_pos_excess_eq_half_sq (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) ↦ ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) ↦ ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ ↦ u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem integrable_pos_slope_sub_sq (x y : ValuedFiltration L) :
    Integrable (fun p : ℝ × ℝ ↦ max (p.1 - p.2) 0 ^ 2 / 2) (jointSlopeMeasure x y) :=
  (memLp_sub_joint_slope_measure x y).pos_part.integrable_sq.div_const 2

theorem lintegral_shift_loss_eq_excess_moment (x y : ValuedFiltration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointSlopeMeasure x y) := by
  simp_rw [ofReal_shift_loss_eq_lintegral, lintegral_rel_eq_lintegral_slope_excess]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrable_pos_slope_sub_sq x y) (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [lintegral_pos_excess_eq_half_sq]

theorem integrableOn_shift_loss_pos (x y : ValuedFiltration L) : IntegrableOn (local_scalar_map_eq_valuation_shift x y) (Ioi 0) :=
  ⟨(antitone_shift_loss x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (shift_loss_nonneg x y))).2
      (by simp [lintegral_shift_loss_eq_excess_moment])⟩

/-- Integrating directional shift loss over positive shifts gives one half of the second moment of the positive slope difference. -/
theorem integral_shift_loss_eq_excess_moment (x y : ValuedFiltration L) :
    ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointSlopeMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (shift_loss_nonneg x y))
    (integral_nonneg fun _ ↦ by positivity), ← lintegral_shift_loss_eq_excess_moment,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_shift_loss_pos x y) (ae_of_all _ (shift_loss_nonneg x y))]

theorem filtration_distance_sq_eq_shift_integral (x y : ValuedFiltration L) :
    filtrationDistance x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r) + ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift y x r) := by
  rw [filtrationDistance, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r ↦ add_nonneg (shift_loss_nonneg x y r) (shift_loss_nonneg y x r))),
    integral_add (integrableOn_shift_loss_pos x y) (integrableOn_shift_loss_pos y x)]

/-- The squared filtration distance is the second moment of the difference of the slopes under the joint slope measure. -/
theorem filtration_distance_sq_eq_slope_sub_sq (x y : ValuedFiltration L) : filtrationDistance x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y := by
  have hneg : Integrable (fun p : ℝ × ℝ ↦ max (p.2 - p.1) 0 ^ 2 / 2) (jointSlopeMeasure x y) :=
    ((memLp_snd_joint_slope_measure x y).sub (memLp_fst_joint_slope_measure x y)).pos_part.integrable_sq.div_const 2
  rw [filtration_distance_sq_eq_shift_integral, integral_shift_loss_eq_excess_moment x y, integral_shift_loss_eq_excess_moment y x, joint_slope_measure_swap x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_pos_slope_sub_sq x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring


/-- If the level sets of a measurable slope map match the prescribed filtration steps, the joint slope measure is supported on its graph. -/
theorem joint_slope_eq_graph_map_of_steps {x y : ValuedFiltration L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) :
    jointSlopeMeasure x y = x.slopeMeasure.map fun s ↦ (s, φ s) := by
  refine joint_slope_measure_eq_of_rectangle x y fun a b ↦ ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, preimage_id']
  rcases h b with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, h1, h2⟩
  · simp [(eq_univ_of_forall h1 : φ ⁻¹' Ici b = univ), h2, ← slope_measure_real_Ici, measureReal_def]
  · simp [(eq_empty_of_forall_notMem fun s ↦ (h1 s).not_ge : φ ⁻¹' Ici b = ∅), h2, NormalizedCompleteValuedLattice.val_bot]
  · rw [show φ ⁻¹' Ici b = Ici c from ext h1, Ici_inter_Ici, h2, ← x.anti.map_sup, ← slope_measure_real_Ici,
      measureReal_def]

/-- Rounds a slope down to the specified grid and clips the result to the prescribed symmetric interval. -/
def clippedFloor (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_clipped_floor (A δ : ℝ) : Measurable (clippedFloor A δ) := by
  unfold clippedFloor
  fun_prop

theorem dist_sq_discretize_truncate (x : ValuedFiltration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    filtrationDistance x ((x.discretizeLevels δ 0 hδ).truncateRange A) ^ 2 = ∫ s, (s - clippedFloor A δ s) ^ 2 ∂x.slopeMeasure := by
  rw [filtration_distance_sq_eq_slope_sub_sq, joint_slope_eq_graph_map_of_steps (measurable_clipped_floor A δ) fun b ↦ ?_]
  · exact integral_map (measurable_id.prodMk (measurable_clipped_floor _ _)).aemeasurable (by fun_prop)
  have key (s : ℝ) : b ≤ δ * ⌊s / δ⌋ ↔ δ * ⌈b / δ⌉ ≤ s := by
    rw [← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  simp only [step_truncate_range, step_discretize_levels, zero_add, sub_zero]
  split_ifs with h1 h2
  · exact Or.inl ⟨fun s ↦ h1.trans (le_max_left _ _), rfl⟩
  · exact Or.inr (Or.inr ⟨_, fun s ↦ by simp [clippedFloor, h1, h2, key], rfl⟩)
  · exact Or.inr (Or.inl ⟨fun s ↦ by simp [clippedFloor, not_le.1 h1, not_le.1 h2], rfl⟩)

theorem abs_sub_clipped_floor_le {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) :
    |s - clippedFloor A δ s| ≤ δ + max (|s| - A) 0 := by
  have h1 : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h2 := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one (s / δ))
  rw [abs_le, clippedFloor]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self s, neg_abs_le s]

/-- With a finite second moment, the squared error of clipping to expanding intervals and rounding to finer grids tends to zero in integral. -/
theorem tendsto_integral_clipped_floor_error {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp (fun s : ℝ ↦ s) 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ s, (s - clippedFloor n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) (s : ℝ) : |s - clippedFloor n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 :=
    abs_sub_clipped_floor_le n.cast_nonneg (by positivity) s
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ 0)
    (F := fun (n : ℕ) s ↦ (s - clippedFloor n (1 / (n + 1)) s) ^ 2) (fun s ↦ 2 + 2 * s ^ 2)
    (fun n ↦ ((measurable_id.sub (measurable_clipped_floor _ _)).pow_const 2).aestronglyMeasurable)
    ((integrable_const 2).add (hμ.integrable_sq.const_mul 2))
    (fun n ↦ .of_forall fun s ↦ by
      have h : |s - clippedFloor n (1 / (n + 1)) s| ≤ 1 + |s| := (hb n s).trans (add_le_add
        (div_le_one_of_le₀ (by simp) (by positivity)) (max_le (by simp) (abs_nonneg s)))
      simp only [norm_pow, Real.norm_eq_abs]
      nlinarith [abs_nonneg (s - clippedFloor n (1 / (n + 1)) s), sq_abs s, sq_nonneg (|s| - 1)])
    (.of_forall fun s ↦ by
      have h := squeeze_zero (fun _ ↦ abs_nonneg _) (hb · s) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
          (tendsto_nhds_of_eventually_eq
            (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |s|).mono
              fun n hn ↦ max_eq_right (sub_nonpos.2 hn))))
      simpa using h.pow 2)

theorem finite_range_discretize_truncate (x : ValuedFiltration L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.discretizeLevels δ 0 hδ).truncateRange A).step).Finite := by
  refine (({⊤, ⊥} : Set L).toFinite.union
    ((finite_Icc ⌈-(A : ℝ) / δ⌉ ⌈(A : ℝ) / δ⌉).image fun k : ℤ ↦ x.step (δ * k))).subset ?_
  rintro _ ⟨b, rfl⟩
  simp only [step_truncate_range, step_discretize_levels, zero_add, sub_zero]
  split_ifs with h1 h2 <;> simp
  exact Or.inr ⟨_, ⟨Int.ceil_mono (by gcongr; linarith), Int.ceil_mono (by gcongr)⟩, rfl⟩

/-- Every filtration can be approximated arbitrarily well by a finite-range filtration whose steps come from the original steps and the endpoints. -/
theorem exists_finite_range_filtration_near (x : ValuedFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : ValuedFiltration L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ filtrationDistance x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_clipped_floor_error (memLp_id_slope_measure x)).eventually
    (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists
  refine ⟨(x.discretizeLevels _ 0 (Nat.one_div_pos_of_nat (n := n))).truncateRange n, finite_range_discretize_truncate x _ _, fun a ↦ ?_, ?_⟩
  · simp only [step_truncate_range]
    split_ifs <;> simp
  · exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [dist_sq_discretize_truncate, NNReal.coe_natCast])


theorem filtration_distance_nonneg (x y : ValuedFiltration L) : 0 ≤ filtrationDistance x y := Real.sqrt_nonneg _

theorem filtration_distance_self (x : ValuedFiltration L) : filtrationDistance x x = 0 := by
  rw [filtrationDistance, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) ↦ by
    simp [local_scalar_map_eq_valuation_shift, fun a ↦ rel_eq_zero_of_le (x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a))]]
  simp

/-- The loss over a sum of shifts is bounded above by the sum of the losses through an intermediate filtration. -/
theorem shift_loss_add_shift_le_add (x y z : ValuedFiltration L) (r r' : ℝ) : local_scalar_map_eq_valuation_shift x z (r + r') ≤ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y z r' := by
  have h2 := (integrable_rel_shifted_steps y z r').comp_sub_right r
  unfold local_scalar_map_eq_valuation_shift
  rw [← integral_sub_right_eq_self (fun a ↦ rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_rel_shifted_steps x y r) h2]
  refine integral_mono (integrable_rel_shifted_steps x z _) ((integrable_rel_shifted_steps x y r).add h2) fun a ↦ ?_
  simpa only [sub_sub] using rel_triangle_bound (x.step a) (y.step (a - r)) (z.step (a - r - r'))

/-- Positive weights summing to one give a reciprocal-weight bound for the integrated shift loss through an intermediate filtration. -/
theorem integral_shift_loss_le_weighted_add (x y z : ValuedFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift y z r := by
  have key : ∀ (u v : ValuedFiltration L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift u v r := fun u v c hc ↦ by
    rw [integral_comp_mul_left_Ioi _ 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : ValuedFiltration L) {c : ℝ}, 0 < c → IntegrableOn (fun r ↦ local_scalar_map_eq_valuation_shift u v (c * r)) (Ioi 0) :=
    fun u v c hc ↦ (integrableOn_Ioi_comp_mul_left_iff _ 0 hc).2 (by
      simpa using integrableOn_shift_loss_pos u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrableOn_shift_loss_pos x z) ((int x y hs).add (int y z ht)) fun r ↦ ?_
  have e := shift_loss_add_shift_le_add x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

/-- The squared filtration distance is bounded by the two squared distances through an intermediate point weighted by reciprocal positive weights summing to one. -/
theorem filtration_dist_sq_le_weighted_add (x y z : ValuedFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtrationDistance x z ^ 2 ≤ s⁻¹ * filtrationDistance x y ^ 2 + t⁻¹ * filtrationDistance y z ^ 2 := by
  simp only [filtration_distance_sq_eq_shift_integral]
  linarith [integral_shift_loss_le_weighted_add x y z hs ht h, integral_shift_loss_le_weighted_add z y x ht hs (by linarith)]

private theorem step_le_of_filtration_distance_zero {x y : ValuedFiltration L} (h : filtrationDistance x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
    (fun p ↦ sq_nonneg _) (memLp_sub_joint_slope_measure x y).integrable_sq).1 (by simp [← filtration_distance_sq_eq_slope_sub_sq, h])
  have hd : jointSlopeMeasure x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp ↦
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact le_of_rel_nonpos (ENNReal.ofReal_eq_zero.1 ((joint_slope_Ici_prod_Iio_eq_rel x y a a).symm.trans hd))

theorem eq_of_filtration_distance_zero {x y : ValuedFiltration L} (h : filtrationDistance x y = 0) : x = y :=
  ValuedFiltration.ext (funext fun a ↦ le_antisymm (step_le_of_filtration_distance_zero h a)
    (step_le_of_filtration_distance_zero (by simpa only [filtrationDistance, add_comm] using h) a))

theorem filtration_distance_triangle (x y z : ValuedFiltration L) : filtrationDistance x z ≤ filtrationDistance x y + filtrationDistance y z := by
  rcases (filtration_distance_nonneg x y).eq_or_lt with h0 | ha
  · simp [eq_of_filtration_distance_zero h0.symm, filtration_distance_self]
  rcases (filtration_distance_nonneg y z).eq_or_lt with h0 | hb
  · simp [eq_of_filtration_distance_zero h0.symm, filtration_distance_self]
  have hab := add_pos ha hb
  have key := filtration_dist_sq_le_weighted_add x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  simp only [inv_div, div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [filtration_distance_nonneg x z]

theorem measurable_valuation_distance_steps (x y : ValuedFiltration L) : Measurable fun a ↦ valuationDistance (x.step a) (y.step a) := by
  simpa only [valuation_distance_eq_rel_add_rel, sub_zero, Pi.add_def] using (measurable_rel_shifted_steps x y 0).add (measurable_rel_shifted_steps y x 0)

theorem integrable_valuation_distance_steps (x y : ValuedFiltration L) : Integrable fun a ↦ valuationDistance (x.step a) (y.step a) :=
  ((integrable_rel_shifted_steps x y 0).add (integrable_rel_shifted_steps y x 0)).congr
    (.of_forall fun a ↦ by simp [valuation_distance_eq_rel_add_rel])

/-- The integrated valuation distance between steps equals the joint slope integral of the absolute slope difference. -/
theorem integral_step_dist_eq_abs_slope_sub (x y : ValuedFiltration L) : ∫ a, valuationDistance (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y := by
  have h1 := shift_loss_eq_integral_excess x y 0
  have h2 := shift_loss_eq_integral_excess y x 0
  rw [joint_slope_measure_swap, integral_map measurable_swap.aemeasurable (by fun_prop)] at h2
  simp only [local_scalar_map_eq_valuation_shift, sub_zero, Prod.fst_swap, Prod.snd_swap] at h1 h2
  simp_rw [valuation_distance_eq_rel_add_rel, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub]
  rw [integral_add, h1, h2, integral_add]
  all_goals first | simpa using integrable_rel_shifted_steps x y 0 | simpa using integrable_rel_shifted_steps y x 0 | simpa using integrable_slope_excess x y 0 | simpa using ((memLp_sub_joint_slope_measure x y).integrable one_le_two).neg.pos_part

theorem integral_sq_le_mass_mul_sq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω ↦ m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

/-- Integrated step distance is bounded by the filtration distance times the square root of the total valuation. -/
theorem integral_step_dist_le_sqrt_mass_mul_dist (x y : ValuedFiltration L) : ∫ a, valuationDistance (x.step a) (y.step a) ≤ √(totalValuation L) * filtrationDistance x y := by
  have h := integral_sq_le_mass_mul_sq_integral (memLp_sub_joint_slope_measure x y).norm
  simp only [Real.norm_eq_abs, sq_abs, joint_slope_measure_real_univ, ← filtration_distance_sq_eq_slope_sub_sq] at h
  rw [← Real.sqrt_sq (filtration_distance_nonneg x y), ← Real.sqrt_mul NormalizedCompleteValuedLattice.total_valuation_nonneg, integral_step_dist_eq_abs_slope_sub]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- An eventual bound on positive-part integrals passes to an almost everywhere pointwise limit. -/
theorem lintegral_le_of_ae_tendsto_of_bound {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a)))
    (pointwise_bound : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  (lintegral_congr_ae (lim.mono fun _ ha ↦ ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)).trans_le
    ((lintegral_liminf_le fun n ↦ (hf n).ennreal_ofReal).trans (liminf_le_of_frequently_le' pointwise_bound.frequently))

theorem lintegral_steps_dist_le_mul_dist (x y : ValuedFiltration L) :
    ∫⁻ a, ENNReal.ofReal (valuationDistance (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalValuation L) * filtrationDistance x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_valuation_distance_steps x y)
    (ae_of_all _ fun _ ↦ valuation_distance_nonneg _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integral_step_dist_le_sqrt_mass_mul_dist x y))

/-- Summable filtration distances yield almost everywhere summability of their corresponding stepwise valuation distances. -/
theorem ae_summable_step_dist_of_summable {x y : ℕ → ValuedFiltration L} (h : Summable fun n ↦ filtrationDistance (x n) (y n)) :
    ∀ᵐ a, Summable fun n ↦ valuationDistance ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (valuationDistance ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (measurable_valuation_distance_steps _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦ lintegral_steps_dist_le_mul_dist _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (filtration_distance_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
    (measurable_valuation_distance_steps (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (valuation_distance_nonneg _ _)] using ENNReal.summable_toReal ha.ne

/-- A sequence converging in filtration distance has a subsequence whose steps converge in valuation distance almost everywhere. -/
theorem exists_subseq_ae_step_tendsto {x : ℕ → ValuedFiltration L} {y : ValuedFiltration L}
    (h : Tendsto (fun n ↦ filtrationDistance (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n ↦ valuationDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m ↦ filtrationDistance (x m) y < (1 / 2 : ℝ) ^ n) fun n ↦
      h.eventually (gt_mem_nhds (by positivity))
  exact ⟨k, hk, (ae_summable_step_dist_of_summable
    (.of_nonneg_of_le (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ (hlt n).le)
      summable_geometric_two)).mono fun a ha ↦ ha.tendsto_atTop_zero⟩

theorem tendsto_val_of_tendsto {s : ℕ → L} {b : L} (h : Tendsto (fun n ↦ valuationDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n ↦ val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ abs_val_sub_val_le_valuation_distance _ _) h

theorem eq_zero_of_weighted_integrable_lower {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t ↦ t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  simpa using (integrableOn_const_iff (C := c)).1 (Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) ↦ by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le))))

/-- A nonnegative measurable limit on the positive half-line is integrable if the positive-part integrals of the approximants are uniformly bounded. -/
private theorem integrableOn_limit_of_lintegral_bound {u : ℕ → ValuedFiltration L} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (h : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)))
    (hb : ∀ n, ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (f n t) ≤ (u n).slopeMeasure {s | t ≤ |s|} * ENNReal.ofReal t)
    (hB : ∀ n, ∫ s, s ^ 2 ∂(u n).slopeMeasure ≤ B) :
    IntegrableOn g (Ioi 0) :=
  ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hf n).aestronglyMeasurable) lim, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ h))).2 ((lintegral_le_of_ae_tendsto_of_bound hf lim (.of_forall fun n ↦ ((setLIntegral_mono' measurableSet_Ioi
      (hb n)).trans (by
        have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := (u n).slopeMeasure) (f := fun s ↦ |s|)
          (ae_of_all _ fun s ↦ abs_nonneg s) (by fun_prop) two_pos
        norm_num [Real.rpow_two, sq_abs] at lc
        rw [ofReal_integral_eq_lintegral_ofReal (memLp_id_slope_measure (u n)).integrable_sq
          (ae_of_all _ fun s ↦ sq_nonneg s), lc]
        exact le_mul_of_one_le_left zero_le (by norm_num))).trans (ENNReal.ofReal_le_ofReal (hB n)))).trans_lt
      ENNReal.ofReal_lt_top)⟩

/-- The second slope moment is bounded by twice the squared distance to another filtration plus twice its second slope moment. -/
theorem second_moment_le_twice_dist_sq_add (x y : ValuedFiltration L) :
    ∫ s, s ^ 2 ∂x.slopeMeasure ≤ 2 * filtrationDistance x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.slopeMeasure := by
  have h1 := (memLp_sub_joint_slope_measure x y).integrable_sq.const_mul 2
  have h2 := (memLp_snd_joint_slope_measure x y).integrable_sq.const_mul 2
  rw [← joint_slope_fst_map_eq_slope_measure x y, ← joint_slope_snd_map_eq_slope_measure x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), filtration_distance_sq_eq_slope_sub_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (memLp_fst_joint_slope_measure x y).integrable_sq (h1.add h2) fun p ↦ by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

/-- The symmetrized shift loss changes by at most the integrated step distance when its second filtration is perturbed. -/
theorem sym_shift_loss_le_add_integral_dist (x y v : ValuedFiltration L) (r : ℝ) :
    local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r ≤ local_scalar_map_eq_valuation_shift x v r + local_scalar_map_eq_valuation_shift v x r + ∫ a, valuationDistance (v.step a) (y.step a) := by
  have h1 := shift_loss_add_shift_le_add x v y r 0
  have h2 := shift_loss_add_shift_le_add y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : local_scalar_map_eq_valuation_shift v y 0 + local_scalar_map_eq_valuation_shift y v 0 = ∫ a, valuationDistance (v.step a) (y.step a) := by
    simpa [local_scalar_map_eq_valuation_shift, valuation_distance_eq_rel_add_rel] using (integral_add (integrable_rel_shifted_steps v y 0) (integrable_rel_shifted_steps y v 0)).symm
  linarith

theorem lintegral_sym_shift_loss_eq_half_dist (x y : ValuedFiltration L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) =
      ENNReal.ofReal (filtrationDistance x y ^ 2 / 2) := by
  rw [filtration_distance_sq_eq_shift_integral, ← integral_add (integrableOn_shift_loss_pos x y) (integrableOn_shift_loss_pos y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r ↦ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)
      ((integrableOn_shift_loss_pos x y).add (integrableOn_shift_loss_pos y x))
      (ae_of_all _ fun r ↦ add_nonneg (shift_loss_nonneg _ _ _) (shift_loss_nonneg _ _ _))]

/-- Under integrated step convergence, an eventual upper bound on distance to a fixed filtration passes to the limit. -/
theorem filtration_dist_le_of_step_L1_tendsto {x y : ValuedFiltration L} {v : ℕ → ValuedFiltration L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n ↦ ∫ a, valuationDistance ((v n).step a) (y.step a)) atTop (𝓝 0))
    (pointwise_bound : ∀ᶠ n in atTop, filtrationDistance x (v n) ≤ C) : filtrationDistance x y ≤ C := by
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine lintegral_le_of_ae_tendsto_of_bound
      (f := fun n r ↦ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r - ∫ a, valuationDistance ((v n).step a) (y.step a))
      (fun n ↦ ((antitone_shift_loss x y).measurable.add (antitone_shift_loss y x).measurable).sub_const _)
      (ae_of_all _ fun r ↦ by simpa using lim.const_sub (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r))
      (pointwise_bound.mono fun n hn ↦ (lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal
        (sub_le_iff_le_add.2 (sym_shift_loss_le_add_integral_dist x y (v n) r))).trans ?_)
    rw [lintegral_sym_shift_loss_eq_half_dist]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [filtration_distance_nonneg x (v n)])
  rw [lintegral_sym_shift_loss_eq_half_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [filtration_distance_nonneg x y]

theorem tendsto_valuation_distance (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n ↦ valuationDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n ↦ valuationDistance p (s n)) atTop (𝓝 (valuationDistance p b)) :=
  let _ : MetricSpace L := valuationMetricSpace
  tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 (show Tendsto (fun n ↦ dist (s n) b) atTop (𝓝 0) from h))

/-- A filtration sequence with a geometric Cauchy bound has a limit in filtration distance. -/
theorem exists_limit_of_geometric_cauchy (u : ℕ → ValuedFiltration L)
    (h : ∀ N n m, N ≤ n → N ≤ m → filtrationDistance (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n ↦ filtrationDistance (u n) y) atTop (𝓝 0) := by
  let _ : MetricSpace L := valuationMetricSpace
  have _ := completeSpace_of_valuation_metric (L := L)
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n ↦ valuationDistance ((u n).step a) s) atTop (𝓝 0)}
  have hA : ∀ᵐ a, a ∈ A := (ae_summable_step_dist_of_summable (.of_nonneg_of_le
      (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha ↦ ⟨_, tendsto_iff_dist_tendsto_zero.1
        (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := fun n ↦ (u n).step a) ha)).choose_spec⟩
  let w : ℝ → L := fun a ↦ if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n ↦ valuationDistance ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha ↦ by
    simpa [w, ha] using ha.choose_spec
  let y : ℝ → L := fun a ↦ ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h ↦ le_iInf₂ fun c hc ↦ iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have left : ∀ a, y a = ⨅ b ∈ Iio a, y b := fun a ↦ le_antisymm (le_iInf₂ fun b hb ↦ anti hb.le)
    (le_iInf₂ fun c hc ↦ by
      obtain ⟨b, hcb, hba⟩ := exists_between hc.2
      exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩))
  have lim : ∀ᵐ a, Tendsto (fun n ↦ valuationDistance ((u n).step a) (y a)) atTop (𝓝 0) := by
    filter_upwards [hA, (Antitone.countable_not_continuousAt (f := fun a ↦ val (y a)) fun a a' h ↦ ContinuousValuedLattice.val_le_val_of_le (anti h)).ae_notMem volume] with a ha hc
    rw [← eq_of_le_of_val_le (show w a ≤ y a from le_iInf₂ fun c hc ↦ le_of_tendsto_valuation_distance (hw a ha) (hw c hc.1) (.of_forall fun n ↦ (u n).anti hc.2.le))
      (le_of_tendsto ((not_not.1 hc).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' ↦ ContinuousValuedLattice.val_le_val_of_le (iInf₂_le a ⟨ha, h'⟩)))]
    exact hw a ha
  have pointwise_bound : ∀ n, ∫ s, s ^ 2 ∂(u n).slopeMeasure ≤ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).slopeMeasure := fun n ↦ by
    nlinarith [second_moment_le_twice_dist_sq_add (u n) (u 0), h 0 n 0 n.zero_le le_rfl, filtration_distance_nonneg (u n) (u 0)]
  have hy : IsValuedFiltration y := by
    have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a ↦ val (z a) := fun z hz ↦
      Antitone.measurable fun _ _ h ↦ ContinuousValuedLattice.val_le_val_of_le (hz h)
    have hPos : IntegrableOn (fun t ↦ t * val (y t)) (Ioi 0) :=
      integrableOn_limit_of_lintegral_bound (f := fun n t ↦ t * val ((u n).step t))
        (fun n ↦ measurable_id.mul (mv _ (u n).anti))
        (fun t ht ↦ mul_nonneg ht.le (val_nonneg_of_normalized _))
        (ae_restrict_of_ae (lim.mono fun t ht ↦ (tendsto_val_of_tendsto ht).const_mul t)) (fun n t ht ↦ by
          rw [ENNReal.ofReal_mul ht.le, mul_comm, ← slope_measure_real_Ici, ofReal_measureReal]
          exact mul_le_mul' (measure_mono fun s hs ↦ le_trans hs (le_abs_self s)) le_rfl) pointwise_bound
    have hWeightedNegDeficitIntegrable : IntegrableOn (fun t ↦ t * (totalValuation L - val (y (-t)))) (Ioi 0) :=
      integrableOn_limit_of_lintegral_bound (f := fun n t ↦ t * (totalValuation L - val ((u n).step (-t))))
        (fun n ↦ measurable_id.mul (measurable_const.sub ((mv _ (u n).anti).comp measurable_neg)))
        (fun t ht ↦ mul_nonneg ht.le (sub_nonneg.2 (val_le_total_valuation _)))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
          lim).mono fun t ht ↦ ((tendsto_val_of_tendsto ht).const_sub _).const_mul t)) (fun n t ht ↦ by
          rw [ENNReal.ofReal_mul ht.le, mul_comm, ← slope_measure_real_Iio, ofReal_measureReal]
          exact mul_le_mul' (measure_mono fun s (hs : s < -t) ↦ show t ≤ |s| by linarith [neg_le_abs s]) le_rfl) pointwise_bound
    refine ⟨anti, left, NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val (by
      linarith [eq_zero_of_weighted_integrable_lower (g := fun t ↦ totalValuation L - val (y (-t))) hWeightedNegDeficitIntegrable
        (sub_nonneg.2 (val_le_total_valuation (⨆ a, y a)))
        fun t ↦ sub_le_sub_left (ContinuousValuedLattice.val_le_val_of_le (le_iSup y (-t))) _]),
      NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq
      (eq_zero_of_weighted_integrable_lower (g := fun t ↦ val (y t)) hPos (val_nonneg_of_normalized _)
        fun t ↦ ContinuousValuedLattice.val_le_val_of_le (iInf_le y t))), hPos, ?_⟩
    rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, neg_preimage, neg_Iio] using hWeightedNegDeficitIntegrable.neg
  have geodesicInterpolate := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, valuationDistance ((u m).step a) ((ofSubspaceFamily y hy).step a) ≤ √(totalValuation L) * (1 / 2) ^ m :=
    fun m ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_valuation_distance_steps _ _) (ae_of_all _ fun a ↦ valuation_distance_nonneg _ _)]
    exact lintegral_le_of_ae_tendsto_of_bound (fun j ↦ measurable_valuation_distance_steps (u m) (u j))
      (lim.mono fun a ha ↦ tendsto_valuation_distance _ ha)
      ((eventually_ge_atTop m).mono fun j hj ↦ (lintegral_steps_dist_le_mul_dist _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  exact ⟨_, squeeze_zero (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ filtration_dist_le_of_step_L1_tendsto
    (v := u) (by positivity) (squeeze_zero (fun m ↦ integral_nonneg fun a ↦ valuation_distance_nonneg _ _) hl
      (by simpa using geodesicInterpolate.const_mul √(totalValuation L))) ((eventually_ge_atTop n).mono fun m hm ↦ (h n n m le_rfl hm).le))
    geodesicInterpolate⟩

end Shukta.FiltrationMeasureTheory
namespace Shukta
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
theorem integrable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a ↦ ContinuousValuedLattice.rel (x.step a) (y.step (a - r)) :=
  FiltrationMeasureTheory.integrable_rel_shifted_steps x y r
theorem shift_loss_eq_integral_excess (x y : ValuedFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y :=
  FiltrationMeasureTheory.shift_loss_eq_integral_excess x y r
theorem integrableOn_shift_loss_pos (x y : ValuedFiltration L) : IntegrableOn (local_scalar_map_eq_valuation_shift x y) (Ioi 0) :=
  FiltrationMeasureTheory.integrableOn_shift_loss_pos x y
open FiltrationMeasureTheory
theorem filtration_distance_comm (x y : ValuedFiltration L) : filtrationDistance x y = filtrationDistance y x := by
  simp only [filtrationDistance, add_comm]
instance : MetricSpace (ValuedFiltration L) where
  dist := filtrationDistance
  dist_self := filtration_distance_self
  dist_comm := filtration_distance_comm
  dist_triangle := filtration_distance_triangle
  eq_of_dist_eq_zero := eq_of_filtration_distance_zero
/-- Distance is the square root of twice the integral of the symmetrized directional shift loss over positive shifts. -/
theorem dist_eq_sqrt_integrated_shift_loss (x y : ValuedFiltration L) :
    dist x y = √(2 * ∫ r in Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)) := rfl
/-- The squared distance is the second moment of the slope difference under the associated measure. -/
theorem dist_sq_eq_slope_difference_moment (x y : ValuedFiltration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y := filtration_distance_sq_eq_slope_sub_sq x y
theorem integral_step_dist_le_sqrt_mass_mul_dist (x y : ValuedFiltration L) : Integrable (fun a ↦ ContinuousValuedLattice.valuationDistance (x.step a) (y.step a)) ∧
    ∫ a, ContinuousValuedLattice.valuationDistance (x.step a) (y.step a) ≤ √(totalValuation L) * dist x y :=
  ⟨integrable_valuation_distance_steps x y, FiltrationMeasureTheory.integral_step_dist_le_sqrt_mass_mul_dist x y⟩
theorem exists_finite_range_filtration_near (x : ValuedFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : ValuedFiltration L,
    (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  FiltrationMeasureTheory.exists_finite_range_filtration_near x hε
/-- Finite-range filtrations form a dense subset of the filtration space. -/
theorem dense_finite_range_filtrations : Dense {x : ValuedFiltration L | (range x.step).Finite} :=
  Metric.dense_iff.2 fun x ε hε ↦ let ⟨y, hy, _, hxy⟩ := exists_finite_range_filtration_near x hε; ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem completeSpace_of_valuation_metric : CompleteSpace (ValuedFiltration L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N ↦ (1 / 2 : ℝ) ^ N)
    (fun _ ↦ by positivity) fun u hu ↦ (exists_limit_of_geometric_cauchy u hu).imp fun _ ↦ tendsto_iff_dist_tendsto_zero.2
theorem exists_subseq_ae_step_tendsto {x : ℕ → ValuedFiltration L} {y : ValuedFiltration L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n ↦ ContinuousValuedLattice.valuationDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  FiltrationMeasureTheory.exists_subseq_ae_step_tendsto (tendsto_iff_dist_tendsto_zero.1 h)
end ValuedFiltration
def ValuedFiltration.centerBySlopeMoment {L : Type*} [NormalizedCompleteValuedLattice L] (y : ValuedFiltration L) : ValuedFiltration L := y.translateLevels (-y.slopeMoment)
end Shukta
end
end
end
