module

public import Shukta.TensorValuation.FiltrationMatrixRealization
public import Shukta.TensorValuation.PrimeDefectEntropy
public import Shukta.TensorValuation.PrimeTransportFunctionals
public import Shukta.TensorValuation.GraphIntegralRestrictions
public import Shukta.PolynomialFiltration.ProjectiveJetPairings

/-! Proves Gaussian amplification bounds and combines projective heights, prime-local matrix defects, and jet deficits into telescoping degree and pairing estimates for coprime additive triples. -/

section
section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.GaussianAmplification

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem scale_scale_eq_mul (e : HeckeAnalyticTransfer A) (a b : ℝ) : (e.scaleFiltration a).scaleFiltration b = e.scaleFiltration (b * a) := by
  simp [HeckeAnalyticTransfer.scaleFiltration, smul_smul, mul_assoc]

omit [Fintype A] in
theorem forward_point_twist_zero (e : HeckeAnalyticTransfer A) : e.up 0 = e := by
  simp [HeckeAnalyticTransfer.up]

omit [Fintype A] in
theorem scale_up_eq_up_scale_transfer (e : HeckeAnalyticTransfer A) (c t : ℝ) : (e.up c).scaleFiltration t = (e.scaleFiltration t).up (t * c) := by
  simp only [HeckeAnalyticTransfer.scaleFiltration, HeckeAnalyticTransfer.up, mul_add]
  rfl

theorem scale_copy_family_eq_self (t : ℝ) : (HeckeAnalyticTransfer.sumCopyFamily A).scaleFiltration t = HeckeAnalyticTransfer.sumCopyFamily A := by
  simp [HeckeAnalyticTransfer.sumCopyFamily, HeckeAnalyticTransfer.scaleFiltration]


theorem indexed_product_up_eq_up_sum {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, HeckeAnalyticTransfer (B p)) (c : P → ℝ) :
    (HeckeAnalyticTransfer.indexedSubspaceProduct fun p => (e p).up (c p)) = (HeckeAnalyticTransfer.indexedSubspaceProduct e).up (∑ p, c p) := by
  simp only [HeckeAnalyticTransfer.indexedSubspaceProduct, HeckeAnalyticTransfer.up, sum_add_distrib]
  rfl

theorem exists_copy_family_tensor_ne_zero [Nonempty A] : ∃ ω, (HeckeAnalyticTransfer.sumCopyFamily A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [HeckeAnalyticTransfer.sumCopyFamily, ite_true] at this
    exact this⟩

theorem copy_pairing_tensor_ne_zero (s : ℝ) {u : HeckeAnalyticTransfer A} (hu : ∃ ω, u.T ω ≠ 0) :
    (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  classical
  simp [commonRefinement, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.sumCopyFamily] at this
  exact hx this

theorem pairing_scale_both (s t : ℝ) (τ u : HeckeAnalyticTransfer A) :
    commonRefinement (t * s) (τ.scaleFiltration t) (u.scaleFiltration t) = (commonRefinement s τ u).scaleFiltration t := by
  unfold commonRefinement contractTransfers WeightedTensor.up WeightedTensor.scaleFiltration WeightedTensor.replacePlacesAndWeights HeckeAnalyticTransfer.scaleFiltration
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem channel_pairing_scale (hF : F.IsPlacementHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : HeckeAnalyticTransfer A) :
    (commonRefinement (t * s) (τ.scaleFiltration t) (u.scaleFiltration t)).channelRepresentative F = t * (commonRefinement s τ u).channelRepresentative F := by
  rw [pairing_scale_both, WeightedTensor.channel_representative_scale F hF _ ht]

theorem channel_pairing_up_left (s c : ℝ) (τ u : HeckeAnalyticTransfer A) :
    (commonRefinement s (τ.up c) u).channelRepresentative F = (commonRefinement s τ u).channelRepresentative F + c := by
  rw [← WeightedTensor.channel_representative_up]
  congr 1
  unfold commonRefinement contractTransfers WeightedTensor.up HeckeAnalyticTransfer.up
  congr 1
  dsimp only
  ring

theorem copy_pairing_channel_scale (hF : F.IsPlacementHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : HeckeAnalyticTransfer A) :
    (τ.scaleFiltration t).valuationFiltrationPairingSum F = t * τ.valuationFiltrationPairingSum F := by
  simpa only [HeckeAnalyticTransfer.valuationFiltrationPairingSum, mul_zero, scale_copy_family_eq_self] using channel_pairing_scale F hF 0 ht τ (HeckeAnalyticTransfer.sumCopyFamily A)

theorem copy_pairing_channel_up (c : ℝ) (τ : HeckeAnalyticTransfer A) : (τ.up c).valuationFiltrationPairingSum F = τ.valuationFiltrationPairingSum F + c :=
  channel_pairing_up_left F 0 c τ (HeckeAnalyticTransfer.sumCopyFamily A)

theorem exp_eq_exp_channel_div {a : WeightedTensor} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.channelRepresentative F / G) :=
  WeightedTensor.exp_channel_eq_of_tensor_ne_zero F G h

theorem copy_pairing_self_channel_zero [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) (HeckeAnalyticTransfer.sumCopyFamily A)).channelRepresentative F = 0 := by
  have h := exp_copy_pairing_self (A := A) F hs 1
  rwa [exp_eq_exp_channel_div F (copy_pairing_tensor_ne_zero s (exists_copy_family_tensor_ne_zero (A := A))), Real.exp_eq_one_iff, div_one] at h

/-- A pairing channel is bounded above by the sum of the copy pairing channel and the first transfer's copy normalization. -/
theorem channel_pairing_le_copy_channel_add (s : ℝ) {τ u : HeckeAnalyticTransfer A} (h : (commonRefinement s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (commonRefinement 0 τ (HeckeAnalyticTransfer.sumCopyFamily A)).T ≠ 0) :
    (commonRefinement s τ u).channelRepresentative F ≤ (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) u).channelRepresentative F + τ.valuationFiltrationPairingSum F := by
  refine (WeightedTensor.IsTensorReducible.channel_representative_le F (pairing_reduces_to_zero_pair_factor s τ u) h).trans_eq ?_
  rw [WeightedTensor.channel_representative_mul F (b := (commonRefinement 0 τ _).shift !₂[0, s]) (copy_pairing_tensor_ne_zero s hu) hτ,
    WeightedTensor.channel_representative_shift F _ hτ]
  rfl

private theorem channel_affine_data_le (a : WeightedTensor) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.replacePlacesAndWeights (s • y + t • y') (s • w + t • w') (s * c + t * c')).channelRepresentative F ≤
      s * (a.replacePlacesAndWeights y w c).channelRepresentative F + t * (a.replacePlacesAndWeights y' w' c').channelRepresentative F := by
  have := (convexOn_weighted_flat_val F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  dsimp only [WeightedTensor.channelRepresentative, WeightedTensor.replacePlacesAndWeights]
  linarith

private theorem replace_places_weights_congr (a : WeightedTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.replacePlacesAndWeights y w c = a.replacePlacesAndWeights y' w' c' := by
  subst hy hw hc
  rfl

/-- A simultaneous interpolation of separation and input scale gives a convex bound on the pairing channel. -/
theorem channel_pairing_separation_scale_convex {τ u : HeckeAnalyticTransfer A} (h : (commonRefinement 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (commonRefinement ((1 - θ) * s + θ * s') τ (u.scaleFiltration ((1 - θ) * a + θ * a'))).channelRepresentative F ≤
      (1 - θ) * (commonRefinement s τ (u.scaleFiltration a)).channelRepresentative F + θ * (commonRefinement s' τ (u.scaleFiltration a')).channelRepresentative F := by
  refine (congrArg (WeightedTensor.channelRepresentative F) ?_).trans_le <| channel_affine_data_le F (commonRefinement 0 τ u) h
    _ _ _ _ _ _ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine replace_places_weights_congr (commonRefinement 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [commonRefinement, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.scaleFiltration]
    ring

end Shukta.TensorValuations.GaussianAmplification
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.GaussianAmplification

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R) {ι μ : Type} [Fintype ι]
  [Fintype μ]

theorem sum_row_matrix_sum_type_le (b : R) (a : μ ⊕ ι → C) :
    r.sumRowMatrix (fun _ : Unit => b) a ≤
      r.sumRowMatrix (fun _ : Unit => b) (a ∘ .inl) + r.sumRowMatrix (fun _ : Unit => b) (a ∘ .inr) := by
  have hb := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr)
    (fun _ _ => 1) (fun _ _ => 1) 0).1
  have hr := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b)
    (Sum.elim (a ∘ .inl) (a ∘ .inr)) (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1)
    (Matrix.of fun _ _ => 1) (by rintro _ (_ | _) _ <;> exact le_rfl)
  have hm : (Matrix.of fun _ _ => 1 : Matrix Unit (Unit ⊕ Unit) ℚ) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) =
      fun (_ : Unit) (_ : μ ⊕ ι) => (1 : ℚ) := by
    ext _ (_ | _) <;> simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [hm, hb, Sum.elim_comp_inl_inr] at hr
  unfold OrderedMatrixValue.sumRowMatrix
  exact_mod_cast hr

/-- Restricting to an injective subfamily bounds the full row sum after accounting for the omitted pair values. -/
theorem sum_row_subset_with_pair_correction (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.sumRowMatrix (fun _ : Unit => b) a + ∑ m, r.trivialObject b (a (e m)) ≤
      r.sumRowMatrix (fun _ : Unit => b) (a ∘ e) + ∑ i, r.trivialObject b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : r.sumRowMatrix (fun _ : Unit => b) a = r.sumRowMatrix (fun _ : Unit => b) (a ∘ E) :=
    congrArg NNReal.toReal (r.of_reindexing (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _)).symm
  have hl (m : μ) : E (.inl m) = e m := by simp [E]
  have h1 := sum_row_matrix_sum_type_le r b (a ∘ E)
  have h2 := r.matrix_value_le_sum_scalars (fun _ : Unit => b) (a ∘ E ∘ Sum.inr) fun _ _ => 1
  have h3 : ∑ i, r.trivialObject b (a i) = ∑ m, r.trivialObject b (a (e m)) + ∑ j, r.trivialObject b (a (E (.inr j))) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]; simp [E]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  unfold OrderedMatrixValue.sumRowMatrix at *
  rw [hE]
  simp only [Function.comp_def, hl] at h1 h2 ⊢
  linarith
end rank

theorem trivial_object_tag_height_exp {C R : Type} {r : TaggedMatrixValue C R} (hr : r.IsScalarShiftCompat) (b : Tag R) (c : C) (h : ℝ) :
    r.trivialObject b ⟨c, h⟩ = Real.exp h * r.trivialObject b ⟨c, 0⟩ := by
  have := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [OrderedMatrixValue.trivialObject, Function.comp_def, Tag.up] using this

/-- Pairs a row of copy factors against columns in which each possible distinguished slot is replaced by a copy factor. -/
def leaveOneOutRowPairing {A : Type} [Fintype A] (l : ℝ) (c : HeckeAnalyticTransfer A) (n : ℕ) : WeightedTensor :=
  projectiveLineRepresentative l (fun _ : Unit => HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : Fin (n + 1) => HeckeAnalyticTransfer.sumCopyFamily A)
    (fun i : Fin (n + 1) => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => if p = i then HeckeAnalyticTransfer.sumCopyFamily A else c) fun _ _ => 1

/-- Pairs a copy row against an unshifted copy column and a shifted transfer column. -/
def shiftedTwoColumnPairing {A : Type} [Fintype A] (l : ℝ) (c : HeckeAnalyticTransfer A) (β : ℝ) : WeightedTensor :=
  projectiveLineRepresentative l (fun _ : Unit => HeckeAnalyticTransfer.sumCopyFamily A) (fun o : Bool => if o then c.up β else HeckeAnalyticTransfer.sumCopyFamily A)
    fun _ _ => 1

def allocateSlots {A P : Type} [Fintype A] [Fintype P] (c : HeckeAnalyticTransfer A) (f : P → Bool) : HeckeAnalyticTransfer (P → A) :=
  HeckeAnalyticTransfer.indexedSubspaceProduct fun p => if f p then c else HeckeAnalyticTransfer.sumCopyFamily A

theorem allocated_slots_up_eq_product {A P : Type} [Fintype A] [Fintype P] (c : HeckeAnalyticTransfer A) (f : P → Bool) (l β : ℝ) :
    (allocateSlots c f).up (l * ∑ p, if f p then β else 0) =
      HeckeAnalyticTransfer.indexedSubspaceProduct fun p => if f p then c.up (l * β) else HeckeAnalyticTransfer.sumCopyFamily A := by
  rw [mul_sum, allocateSlots, ← indexed_product_up_eq_up_sum]
  congr 1; funext p
  cases f p <;> simp [HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.sumCopyFamily]

theorem allocated_slots_place_radius_le {A P : Type} [Fintype A] [Fintype P] (c : HeckeAnalyticTransfer A) (f : P → Bool) :
    (allocateSlots c f).placeRadius ≤ Fintype.card P * c.placeRadius := by
  refine (HeckeAnalyticTransfer.indexed_product_place_radius_le _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [HeckeAnalyticTransfer.placeRadius, HeckeAnalyticTransfer.sumCopyFamily] using c.place_radius_nonneg
  · exact le_rfl

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, HeckeAnalyticTransfer (𝒜 σ)}

/-- The pairing of copy factors against an allocated product converges to the product of the chosen single-transfer limits. -/
theorem tendsto_pairing_allocated_slots {ι : Type} [Fintype ι] [DecidableEq ι]
    (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hP : Tendsto (fun σ => (commonRefinement l (HeckeAnalyticTransfer.sumCopyFamily _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (commonRefinement l (HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : ι => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ)) (allocateSlots (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [allocateSlots, exp_pairing_indexed_product]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · refine tendsto_const_nhds.congr' (hA.mono fun σ h => ?_)
    simp [exp_copy_pairing_self F hl.le]
  · simpa using hP

/-- The leave-one-out row pairing has an ultralimit satisfying the stated power inequality in terms of the single and shifted two-column limits. -/
theorem exists_leave_one_out_row_limit (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).placeRadius) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (commonRefinement l (HeckeAnalyticTransfer.sumCopyFamily _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (shiftedTwoColumnPairing l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (leaveOneOutRowPairing l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤
        Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hu : HasVanishingPlaceRadius (𝒰 : Filter S) fun (f : Fin (n + 1) → Bool) σ => allocateSlots (c σ) f := fun f =>
    squeeze_zero (fun _ => HeckeAnalyticTransfer.place_radius_nonneg _) (fun σ => allocated_slots_place_radius_le (c σ) f)
      (by simpa using hc.const_mul (Fintype.card (Fin (n + 1)) : ℝ))
  have ht : HasVanishingPlaceRadius (𝒰 : Filter S)
      fun (_ : Unit) σ => HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : Fin (n + 1) => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ) :=
    fun _ => squeeze_zero (fun _ => HeckeAnalyticTransfer.place_radius_nonneg _)
      (fun _ => (HeckeAnalyticTransfer.indexed_product_place_radius_le _).trans (by simp [HeckeAnalyticTransfer.placeRadius, HeckeAnalyticTransfer.sumCopyFamily])) tendsto_const_nhds
  obtain ⟨r, hr, hs⟩ := exists_matrix_transfer_ultralimit F 𝒰 hl _ _ hu ht fun f _ =>
    ⟨_, (tendsto_pairing_allocated_slots F 𝒰 hA hl hP f).eventually_le_const (lt_add_one _)⟩
  set Q := Real.exp β * P
  obtain ⟨a, ha⟩ : ∃ a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool),
      ∀ f, a f = ⟨f, ∑ p, if f p then β else 0⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Fin (n + 1) → Bool, ∀ i p, e i p = !decide (p = i) :=
    ⟨_, fun _ _ => rfl⟩
  have hBaseChangeRel (f) : r.trivialObject ⟨(), 0⟩ (a f) = ∏ p, if f p then Q else 1 := by
    rw [ha, trivial_object_tag_height_exp hs, tendsto_nhds_unique (hr.trivialObject F f ()) (tendsto_pairing_allocated_slots F 𝒰 hA hl hP f), Real.exp_sum,
      ← prod_mul_distrib]
    congr 1; funext p; cases f p <;> simp [Q]
  have hcol (i) : r.trivialObject ⟨(), 0⟩ (a (e i)) = Q ^ n := by
    rw [hBaseChangeRel, Fin.prod_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
  have hPointwiseSquaredBound : ∑ f, r.trivialObject ⟨(), 0⟩ (a f) = (Q + 1) ^ (n + 1) := by
    simp only [hBaseChangeRel]
    rw [← Fintype.prod_sum fun (_ : Fin (n + 1)) (o : Bool) => if o then Q else 1]
    simp [add_comm]
  have hT' : T ^ (n + 1) ≤ r.sumRowMatrix (fun _ : Unit => ⟨(), 0⟩) a := by
    have h := hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1
    simp only [ha, mul_zero, neg_zero, forward_point_twist_zero, allocated_slots_up_eq_product] at h
    refine le_of_tendsto_of_tendsto' (hT.pow (n + 1)) h fun σ => ?_
    have := exp_constant_row_pow_le_product F (P := Fin (n + 1)) l hl (HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ)
    rwa [Fintype.card_fin] at this
  have hN := hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1
  simp only [mul_zero, neg_zero, forward_point_twist_zero] at hN
  refine ⟨r.sumRowMatrix (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, hN.congr fun σ => ?_, ?_⟩
  · simp [leaveOneOutRowPairing, allocateSlots, he]
  have hshift : r.sumRowMatrix (fun _ : Unit => ⟨(), 0⟩) (a ∘ e) =
      Real.exp β ^ n * r.sumRowMatrix (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩ := by
    have hae : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := funext fun i => by
      simp only [Function.comp, ha, Tag.up, zero_add, Tag.mk.injEq, true_and]
      rw [Fin.sum_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
    rw [hae, ← Real.exp_nat_mul]; exact hs.col _ _ _ _
  have hCountablySpanningIci := sum_row_subset_with_pair_correction r ⟨(), 0⟩ a (e := e) fun i j h => by simpa [he] using congrFun h i
  rw [hshift, hPointwiseSquaredBound] at hCountablySpanningIci
  simp only [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hCountablySpanningIci
  push_cast at hCountablySpanningIci
  linarith

/-- The power comparison gives a linear lower bound for the leave-one-out limit under the given condition on the replication count. -/
theorem leave_one_out_lower_of_power_bound {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P)
    (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  have hQ : 0 < E * P := mul_pos hE hP
  set Q := E * P with hProductParameterEq
  set u := ((n : ℝ) + 1) / Q
  have hu : u * Q = n + 1 := div_mul_cancel₀ _ hQ.ne'
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hQ).2 hn
  have hUniformPointwiseBound : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    have := pow_add_mul_le_add_pow hQ.le (by linarith) (b := T - Q) (n + 1)
    simpa using this
  have hPointwiseFormula : (1 + 1 / Q) ^ (n + 1) ≤ Real.exp u := by
    calc (1 + 1 / Q) ^ (n + 1) ≤ Real.exp (1 / Q) ^ (n + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / Q)]
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; push_cast; ring
  have hUniformUpperOrConvexity : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have e : (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
      rw [← mul_pow]; field_simp
    rw [e]; gcongr
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu1)).2]
  have e1 : Q ^ (n + 1) * (1 + u + u ^ 2) =
      Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [pow_succ]; linear_combination (Q ^ n * (1 + u)) * hu
  have e2 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q - u) := by
    rw [hProductParameterEq, mul_pow]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  rw [e2]
  nlinarith

end Shukta.TensorValuations.GaussianAmplification
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.GaussianAmplification

variable {F : Flat} {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {j : ℕ}

theorem eventually_nonempty_index (I : Finset BinaryIndex) : ∀ᶠ j in (natHyperfilter : Filter ℕ), Nonempty (BalancedWindowWord I j) :=
  Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun _ => BalancedWindowWord.nonempty_of_construction)

theorem exists_filtration_transfer_tensor_ne_zero [Nonempty (BalancedWindowWord I j)] (x : IndexedPartitionFiltration BinaryIndex) : ∃ ω, (filtrationTransfer I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (BalancedWindowWord I j)›
  exact ⟨ω, fun h => by
    simpa [filtrationTransfer, filtrationTransferAtLevels] using congrFun h fun t => Option.rec ω (fun e => BalancedWindowWord.indexedStep (x e) ω) t⟩

theorem tendsto_scaled_filtration_place_radius (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((filtrationTransfer I j x).scaleFiltration a).placeRadius) atTop (𝓝 0) := by
  simp_rw [HeckeAnalyticTransfer.place_radius_scale _ ha]
  simpa using (tendsto_filtration_transfer_place_radius I x).const_mul a

/-- The exponential pairing of the scaled filtration transfer with the copy family tends to the Gaussian exponential moment. -/
theorem tendsto_scaled_gaussian_exp_pairing (hF : F.IsPlacementHomogeneous) (hx : x.HasFiniteFiltrationSupport) (statusFlagWeight : HasGaussianTransferLimits F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily _) ((filtrationTransfer I j x).scaleFiltration (s * a))).ex F s) natHyperfilter
      (𝓝 (Real.exp (a ^ 2 * filtrationWindowNorm I x ^ 2 / 2))) := by
  refine (statusFlagWeight.one a ha).congr fun j => ?_
  have h := WeightedTensor.exp_channel_scale F (G := 1) hF (commonRefinement 1 (HeckeAnalyticTransfer.sumCopyFamily _) ((filtrationTransfer I j x).scaleFiltration a)) hs
  rw [← pairing_scale_both, scale_copy_family_eq_self, scale_scale_eq_mul, mul_one] at h; rw [h]
  refine le_antisymm ?_ ?_ <;> refine WeightedTensor.IsTensorReducible.exp_valuation_le F (pairing_reduction_chain (.reductionChain_refl _) ?_) one_pos
  exacts [(filtration_transfer_scale_equivalent hx ha).1, (filtration_transfer_scale_equivalent hx ha).2]

/-- The pairing channel of the scaled filtration transfer converges to the scale times the Gaussian quadratic exponent. -/
theorem tendsto_scaled_gaussian_channel (hF : F.IsPlacementHomogeneous) (hx : x.HasFiniteFiltrationSupport) (statusFlagWeight : HasGaussianTransferLimits F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily _) ((filtrationTransfer I j x).scaleFiltration (s * a))).channelRepresentative F) natHyperfilter
      (𝓝 (s * (a ^ 2 * filtrationWindowNorm I x ^ 2 / 2))) := by
  have h := tendsto_scaled_gaussian_exp_pairing hF hx statusFlagWeight hs ha
  rw [← Real.log_exp (_ / 2)]
  refine ((h.log (Real.exp_pos _).ne').const_mul s).congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  simp only [WeightedTensor.ex] at hj ⊢
  split_ifs at hj ⊢ <;> [simp at hj; (rw [Real.log_exp]; field_simp)]

/-- The shifted two-column test of a scaled filtration transfer tends to the specified Gaussian two-column value. -/
theorem tendsto_scaled_gaussian_two_column (hF : F.IsPlacementHomogeneous) (hx : x.HasFiniteFiltrationSupport) (statusFlagWeight : HasGaussianTransferLimits F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (β : ℝ) :
    Tendsto (fun j => (shiftedTwoColumnPairing s ((filtrationTransfer I j x).scaleFiltration (s * a)) (s * β)).ex F s) natHyperfilter
      (𝓝 (gaussianExpMaxMoment (a * filtrationWindowNorm I x) β 0)) := by
  refine (statusFlagWeight.two a ha β).congr fun j => ?_
  have h := exp_matrix_pairing_scale F hF hs 1 1 (fun _ : Unit => HeckeAnalyticTransfer.sumCopyFamily (BalancedWindowWord I j))
    (fun o : Bool => if o then ((filtrationTransfer I j x).scaleFiltration a).up β else HeckeAnalyticTransfer.sumCopyFamily _) fun _ _ => 1
  simp only [apply_ite (HeckeAnalyticTransfer.scaleFiltration · s), scale_up_eq_up_scale_transfer, scale_scale_eq_mul, scale_copy_family_eq_self, mul_one] at h
  rw [shiftedTwoColumnPairing, h]
  have e := @filtration_transfer_scale_equivalent I x j hx a ha
  refine le_antisymm ?_ ?_ <;> refine WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (fun _ => .reductionChain_refl _) (fun o => ?_) _) one_pos <;> cases o
  exacts [.reductionChain_refl _, e.1.up le_rfl, .reductionChain_refl _, e.2.up le_rfl]

end Shukta.TensorValuations.GaussianAmplification
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.GaussianAmplification

section identityRankArrow
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : HeckeAnalyticTransfer A} (n : ℕ) {h : ℝ}

/-- The centered amplification's copy pairing has a lower bound obtained from the leave-one-out row and the repeated pairing values. -/
theorem centered_amplification_channel_ge (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (leaveOneOutRowPairing (1 + h) c n).channelRepresentative F - (1 + h + 7 * c.placeRadius) * Real.log (n + 1) -
      n * (commonRefinement (1 + h) (HeckeAnalyticTransfer.sumCopyFamily A) c).channelRepresentative F ≤
    (commonRefinement 1 ((leaveOneOutTransfer c n 1 h).up (-(leaveOneOutTransfer c n 1 h).valuationFiltrationPairingSum F)) (HeckeAnalyticTransfer.sumCopyFamily A)).channelRepresentative F := by
  rw [channel_pairing_up_left, leaveOneOutRowPairing]
  linarith [row_channel_le_leave_one_out_pairing F c n zero_le_one hh hc le_rfl, leave_one_out_copy_channel_le F c n zero_le_one hh hc]

/-- The pairing of the centered amplification with the interpolated input satisfies an upper bound from the repeated pairing channels and row channel. -/
theorem centered_amplification_pairing_le (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (commonRefinement 1 ((leaveOneOutTransfer c n 1 h).up (-(leaveOneOutTransfer c n 1 h).valuationFiltrationPairingSum F)) (c.scaleFiltration (h / (1 + h)))).channelRepresentative F ≤
      (n + h / (1 + h)) * (commonRefinement (1 + h) (HeckeAnalyticTransfer.sumCopyFamily A) c).channelRepresentative F +
      (commonRefinement (1 + h) (HeckeAnalyticTransfer.sumCopyFamily A) (c.scaleFiltration 0)).channelRepresentative F / (1 + h) - (leaveOneOutRowPairing (1 + h) c n).channelRepresentative F +
      (1 + 7 * (1 + h / (1 + h)) * c.placeRadius) * Real.log (n + 1) := by
  have hp := exists_copy_family_tensor_ne_zero (A := A)
  have h1 := row_channel_le_leave_one_out_pairing F c n zero_le_one hh hc le_rfl
  have h2 := channel_pairing_le_copy_channel_add F 1 (leave_one_out_pairing_tensor_ne_zero c n (δ := 1) (h := h) hc hp 1) hp
    (leave_one_out_pairing_tensor_ne_zero c n hc hp 0)
  have h3 := leave_one_out_scaled_pairing_le F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((commonRefinement (1 + h) (HeckeAnalyticTransfer.sumCopyFamily A) (c.scaleFiltration 0)).channelRepresentative F) (1 + h)
  rw [e] at h3 e2
  rw [copy_pairing_self_channel_zero F zero_le_one] at h2
  rw [channel_pairing_up_left, leaveOneOutRowPairing]
  linarith
end identityRankArrow

/-- Computes the quadratic Gaussian exponent minus the linear threshold contribution for a replication parameter. -/
def gaussianReplicationExponent (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def projectiveGridSize (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (gaussianReplicationExponent σ b Ξ) / Ξ⌋₊

theorem tendsto_gaussian_exponent_at_top {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (gaussianReplicationExponent σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [gaussianReplicationExponent]; ring

theorem tendsto_replication_count_div_exp {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((projectiveGridSize σ b Ξ : ℝ) + 1) / Real.exp (gaussianReplicationExponent σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (gaussianReplicationExponent σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (tendsto_gaussian_exponent_at_top hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (gaussianReplicationExponent σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem gaussian_exponent_sub_log_le_log_count (σ b : ℝ) {Ξ : ℕ} (hOppositeFiltrations : 0 < Ξ) :
    gaussianReplicationExponent σ b Ξ - Real.log Ξ ≤ Real.log (projectiveGridSize σ b Ξ + 1) := by
  rw [← Real.log_exp (gaussianReplicationExponent σ b Ξ), ← Real.log_div (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {b ε : ℝ}

/-- Scales the finite filtration transfer by the replication parameter times one plus the slack. -/
abbrev amplifiedFiltrationInput (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) (ε : ℝ) (Ξ j : ℕ) : HeckeAnalyticTransfer (BalancedWindowWord I j) :=
  (filtrationTransfer I j x).scaleFiltration ((1 + ε) * Ξ)

theorem centered_amplification_eq_leave_one_out (Ξ j : ℕ) :
    centeredAmplifiedTransfer F I x b ε Ξ j = (leaveOneOutTransfer (amplifiedFiltrationInput I x ε Ξ j) (projectiveGridSize (filtrationWindowNorm I x) b Ξ) 1 ε).up
      (-(leaveOneOutTransfer (amplifiedFiltrationInput I x ε Ξ j) (projectiveGridSize (filtrationWindowNorm I x) b Ξ) 1 ε).valuationFiltrationPairingSum F) := by
  rw [centeredAmplifiedTransfer, amplifiedFiltrationInput, mul_comm (1 + ε)]; rfl

theorem tendsto_amplified_input_place_radius (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (amplifiedFiltrationInput I x ε Ξ j).placeRadius) natHyperfilter (𝓝 0) :=
  (tendsto_scaled_filtration_place_radius I x (by positivity)).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.IsPlacementHomogeneous) (hx : x.HasFiniteFiltrationSupport) (hσ : 0 < filtrationWindowNorm I x) (statusFlagWeight : HasGaussianTransferLimits F I x) (hε : 0 < ε)
include hF hx hσ statusFlagWeight hε

/-- The Gaussian limits give the stated leave-one-out row lower bound eventually in both replication and discretization. -/
theorem eventually_row_channel_ge_gaussian {ϑ : ℝ} (h0 : 0 < ϑ) (hStepNonneg : ϑ < 1 - scaledGaussianTail (filtrationWindowNorm I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ),
      (1 + ε) * (Real.log (projectiveGridSize (filtrationWindowNorm I x) b Ξ + 1) +
        projectiveGridSize (filtrationWindowNorm I x) b Ξ * (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2) + Real.log ϑ) ≤
        (leaveOneOutRowPairing (1 + ε) (amplifiedFiltrationInput I x ε Ξ j) (projectiveGridSize (filtrationWindowNorm I x) b Ξ)).channelRepresentative F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := tendsto_replication_count_div_exp hσ b
  filter_upwards [((tendsto_gaussian_two_column_sub_moment _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [gaussianReplicationExponent] at h1 h2
  set ν := projectiveGridSize (filtrationWindowNorm I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have hWeightNonnegative := Real.exp_pos (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2 - Ξ * b)
  have hNuNonneg : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := exists_leave_one_out_row_limit F natHyperfilter (eventually_nonempty_index I) hl (tendsto_amplified_input_place_radius hε.le Ξ)
    (tendsto_scaled_gaussian_exp_pairing hF hx statusFlagWeight hl (Nat.cast_nonneg Ξ))
    (tendsto_scaled_gaussian_two_column hF hx statusFlagWeight hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := leave_one_out_lower_of_power_bound (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one hWeightNonnegative] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have hT : (leaveOneOutRowPairing (1 + ε) (amplifiedFiltrationInput I x ε Ξ j) ν).T ≠ 0 := fun e => by
    simpa [WeightedTensor.ex, e] using (mul_pos hpos h0).trans hj
  rw [exp_eq_exp_channel_div F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

/-- Any value below the stated logarithmic Gaussian threshold is eventually a lower bound on the centered copy pairing channel. -/
theorem eventually_centered_copy_channel_ge {ϑ m : ℝ} (h0 : 0 < ϑ) (hStepNonneg : ϑ < 1 - scaledGaussianTail (filtrationWindowNorm I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ),
      m ≤ (commonRefinement 1 (centeredAmplifiedTransfer F I x b ε Ξ j) (HeckeAnalyticTransfer.sumCopyFamily _)).channelRepresentative F := by
  filter_upwards [eventually_row_channel_ge_gaussian hF hx hσ statusFlagWeight hε h0 hStepNonneg] with Ξ hOppositeFiltrations
  set ν := projectiveGridSize (filtrationWindowNorm I x) b Ξ
  have hr := tendsto_scaled_gaussian_channel hF hx statusFlagWeight (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((tendsto_amplified_input_place_radius (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, hOppositeFiltrations, eventually_nonempty_index I] with j h1 h2 h3
  have := centered_amplification_channel_ge F ν (c := amplifiedFiltrationInput I x ε Ξ j) hε.le (exists_filtration_transfer_tensor_ne_zero x)
  rw [← centered_amplification_eq_leave_one_out Ξ j] at this
  linarith

/-- The pairing of the centered amplification with the scaled input is eventually bounded by the linear threshold term and logarithmic correction. -/
theorem eventually_amplified_channel_le : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ),
    (commonRefinement 1 (centeredAmplifiedTransfer F I x b ε Ξ j) ((filtrationTransfer I j x).scaleFiltration (ε * Ξ))).channelRepresentative F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  obtain ⟨ϑ, h0, hStepNonneg⟩ := exists_between (sub_pos.2 (gaussian_threshold_value_lt_one hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [eventually_row_channel_ge_gaussian hF hx hσ statusFlagWeight hε h0 hStepNonneg, eventually_gt_atTop 0] with Ξ hOppositeFiltrations hReplicationPos
  have hε' := mul_le_mul_of_nonneg_left (gaussian_exponent_sub_log_le_log_count (filtrationWindowNorm I x) b hReplicationPos) hε.le
  rw [gaussianReplicationExponent] at hε'
  set ν := projectiveGridSize (filtrationWindowNorm I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((tendsto_scaled_gaussian_channel hF hx statusFlagWeight hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((tendsto_scaled_gaussian_channel hF hx statusFlagWeight hl le_rfl).div_const (1 + ε))).add
    (((tendsto_amplified_input_place_radius (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * filtrationWindowNorm I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), hOppositeFiltrations, eventually_nonempty_index I] with j h1 h2 h3
  have hk := centered_amplification_pairing_le F ν (c := amplifiedFiltrationInput I x ε Ξ j) hε.le (exists_filtration_transfer_tensor_ne_zero x)
  have e : (amplifiedFiltrationInput I x ε Ξ j).scaleFiltration (ε / (1 + ε)) = (filtrationTransfer I j x).scaleFiltration (ε * Ξ) := by
    rw [scale_scale_eq_mul]; congr 1; field_simp
  rw [← centered_amplification_eq_leave_one_out Ξ j, e, scale_scale_eq_mul, zero_mul] at hk
  linarith

end Shukta.TensorValuations.GaussianAmplification
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
open GaussianAmplification

variable {F : Flat} {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {b ε δ : ℝ}

private theorem scale_centered_copy_pairing_zero (hF : F.IsPlacementHomogeneous) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ).valuationFiltrationPairingSum F = 0 := by
  rw [copy_pairing_channel_scale F hF hδ, centered_amplification_eq_leave_one_out, copy_pairing_channel_up]; ring

variable (F I x b ε δ) in
private theorem scaled_amplified_pairing_tensor_ne_zero (Ξ j : ℕ)
 [Nonempty (BalancedWindowWord I j)] {u : HeckeAnalyticTransfer (BalancedWindowWord I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (commonRefinement s ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ) u).T ≠ 0 :=
  leave_one_out_pairing_tensor_ne_zero ((filtrationTransfer I j x).scaleFiltration (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (exists_filtration_transfer_tensor_ne_zero x) hu s

private theorem amplified_pairing_channel_le_copy (hF : F.IsPlacementHomogeneous) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (BalancedWindowWord I j)] (s a : ℝ) :
    (commonRefinement s ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ) ((filtrationTransfer I j x).scaleFiltration a)).channelRepresentative F ≤
      (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily _) ((filtrationTransfer I j x).scaleFiltration a)).channelRepresentative F := by
  have hu : ∃ ω, ((filtrationTransfer I j x).scaleFiltration a).T ω ≠ 0 := exists_filtration_transfer_tensor_ne_zero x
  have h := channel_pairing_le_copy_channel_add F s (scaled_amplified_pairing_tensor_ne_zero F I x b ε δ Ξ j hu s) hu
    (scaled_amplified_pairing_tensor_ne_zero F I x b ε δ Ξ j exists_copy_family_tensor_ne_zero 0)
  rwa [scale_centered_copy_pairing_zero hF hδ, add_zero] at h

theorem scaled_amplification_copy_channel_zero (hF : F.IsPlacementHomogeneous) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ).valuationFiltrationPairingSum F = 0 := scale_centered_copy_pairing_zero hF hδ Ξ j

theorem eventually_amplified_place_radius_le (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (centeredAmplifiedTransfer F I x b ε Ξ j).placeRadius ≤ 2 + ε := by
  filter_upwards [(tendsto_scaled_filtration_place_radius I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := BalancedWindowWord.nonempty_of_construction hI
  exact (leave_one_out_place_radius_le _ _ zero_le_one hε).trans (by linarith)

private theorem centered_copy_channel_le_scaled (hF : F.IsPlacementHomogeneous) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (BalancedWindowWord I j)] :
    (commonRefinement 1 (centeredAmplifiedTransfer F I x b ε Ξ j) (HeckeAnalyticTransfer.sumCopyFamily _)).channelRepresentative F ≤
      (commonRefinement 1 ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ) (HeckeAnalyticTransfer.sumCopyFamily _)).channelRepresentative F := by
  have hc := channel_pairing_separation_scale_convex F (scaled_amplified_pairing_tensor_ne_zero F I x b ε δ Ξ j exists_copy_family_tensor_ne_zero 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := channel_pairing_scale F hF 1 hδ.1.le (centeredAmplifiedTransfer F I x b ε Ξ j) (HeckeAnalyticTransfer.sumCopyFamily _)
  have h0 := scale_centered_copy_pairing_zero (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [HeckeAnalyticTransfer.valuationFiltrationPairingSum, scale_copy_family_eq_self, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

/-- The scaled centered amplification paired with the copy family is eventually bounded below by any value below the stated Gaussian tail power. -/
theorem eventually_scaled_copy_pairing_ge (hF : F.IsPlacementHomogeneous) (hx : IsSupportedValidFiltration I x) (hσ : 0 < filtrationWindowNorm I x) (statusFlagWeight : HasGaussianTransferLimits F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - scaledGaussianTail (filtrationWindowNorm I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ),
      p ≤ (commonRefinement 1 ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ) (HeckeAnalyticTransfer.sumCopyFamily _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (WeightedTensor.exp_channel_nonneg _ _ _)
  have hq := sub_pos.2 (gaussian_threshold_value_lt_one hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - scaledGaussianTail (filtrationWindowNorm I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, hAlmostEverywhereCondition, hRightSideCondition⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at hAlmostEverywhereCondition
  filter_upwards [eventually_centered_copy_channel_ge hF hx.1.1 hσ statusFlagWeight hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 hRightSideCondition) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ hOppositeFiltrations
  filter_upwards [hOppositeFiltrations, eventually_nonempty_index I] with j hj hSideCondition
  rw [exp_eq_exp_channel_div F (scaled_amplified_pairing_tensor_ne_zero F I x b ε δ Ξ j exists_copy_family_tensor_ne_zero 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (centered_copy_channel_le_scaled hF hδ))

/-- The scaled amplification paired with the scaled input has channel eventually below any value above the linear threshold. -/
private theorem eventually_amplified_channel_le_threshold (hF : F.IsPlacementHomogeneous) (hx : x.HasFiniteFiltrationSupport) (hσ : 0 < filtrationWindowNorm I x) (statusFlagWeight : HasGaussianTransferLimits F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ),
      (commonRefinement δ ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ) ((filtrationTransfer I j x).scaleFiltration y)).channelRepresentative F ≤ m := by
  obtain ⟨C, hC⟩ := eventually_amplified_channel_le (b := b) hF hx hσ statusFlagWeight hε
  set η := (m - y * b) / 2 with hη
  have hEtaPos : 0 < η := by linarith
  have hg : Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  filter_upwards [hC, hg.eventually_lt_const hEtaPos, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ hOppositeFiltrations hAmplificationAuxBound hCeilReplicationLe hReplicationPos
  filter_upwards [hOppositeFiltrations, (tendsto_scaled_gaussian_channel (I := I) hF hx statusFlagWeight hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * filtrationWindowNorm I x ^ 2 / 2) < η by simpa using hEtaPos)), eventually_nonempty_index I] with j hj hl hSideCondition
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have hParameterAtMostOne : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 hCeilReplicationLe)
  have hParameterPositive : 0 ≤ θ := by positivity
  have hc := channel_pairing_separation_scale_convex F (scaled_amplified_pairing_tensor_ne_zero F I x b ε δ Ξ j (exists_filtration_transfer_tensor_ne_zero x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨hParameterPositive, hParameterAtMostOne⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := channel_pairing_scale F hF 1 hδ.le (centeredAmplifiedTransfer F I x b ε Ξ j) ((filtrationTransfer I j x).scaleFiltration (ε * Ξ))
  rw [mul_one, scale_scale_eq_mul] at hs
  have h0 : _ ≤ η := (amplified_pairing_channel_le_copy hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg hParameterPositive hEtaPos.le
  refine hc.trans ((add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hParameterAtMostOne))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) hParameterPositive)).trans ?_)
  rw [hk]; linarith


/-- The scaled amplification paired with a nonnegative filtration scale is eventually bounded by any value above the exponential threshold. -/
theorem eventually_amplified_scaled_pairing_le (hF : F.IsPlacementHomogeneous) (hx : IsSupportedValidFiltration I x) (hσ : 0 < filtrationWindowNorm I x) (statusFlagWeight : HasGaussianTransferLimits F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ),
      (commonRefinement 1 ((centeredAmplifiedTransfer F I x b ε Ξ j).scaleFiltration δ) (filtrationTransfer I j (scaleFiltrationRay x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hComparisonInequality⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * filtrationWindowNorm I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using hComparisonInequality
  obtain ⟨θ, hChosenGapComparison, hθ⟩ := ((by fun_prop : Continuous fun θ : ℝ => (1 - θ) * m + θ * K).tendsto 0 |>.eventually
 (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le hS

  have hSK : S * ((y / S) ^ 2 * filtrationWindowNorm I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * filtrationWindowNorm I x ^ 2 / 2) = y ^ 2 * filtrationWindowNorm I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [eventually_amplified_channel_le_threshold hF hx.1.1 hσ statusFlagWeight hε hδ.1 hy0 hm1] with Ξ hOppositeFiltrations
  filter_upwards [hOppositeFiltrations, (tendsto_scaled_gaussian_channel hF hx.1.1 statusFlagWeight hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), eventually_nonempty_index I] with j hj hK hSideCondition
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := channel_pairing_separation_scale_convex F (scaled_amplified_pairing_tensor_ne_zero F I x b ε δ Ξ j (exists_filtration_transfer_tensor_ne_zero x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination mul_div_cancel₀ (1 - δ) hθ.1.ne',
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (amplified_pairing_channel_le_copy hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (WeightedTensor.IsTensorReducible.exp_valuation_le F (pairing_reduction_chain (HeckeAnalyticTransfer.IsTensorReducible.reductionChain_refl _) (filtration_transfer_scale_equivalent hx.1.1 hy0).1) one_pos).trans ?_
  rw [exp_eq_exp_channel_div F (scaled_amplified_pairing_tensor_ne_zero F I x b ε δ Ξ j (u := (filtrationTransfer I j x).scaleFiltration y) (exists_filtration_transfer_tensor_ne_zero x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans hChosenGapComparison.le))

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison
open Flat (halfSupportIntegral)

structure SlotExpansionData : Type 1 where
  L : Type
  X : L → Type
  [fintypePlaceIndex : Fintype L]
  [decidableEqPlaceIndex : DecidableEq L]
  [fiberFintype : ∀ l, Fintype (X l)]
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  blank_weight_zero : ∀ l, wt l (blank l) = 0

attribute [instance] SlotExpansionData.fintypePlaceIndex SlotExpansionData.decidableEqPlaceIndex SlotExpansionData.fiberFintype

inductive CellLeg (L : Type) : Type
  | o | z | t
  | branchPlace (l : L)
  deriving DecidableEq

namespace CellLeg
variable {L : Type}

def reindexCoordinates (L : Type) : Option (Option (Option L)) ≃ CellLeg L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => branchPlace l
  invFun | o => none | z => some none | t => some (some none) | branchPlace l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance instFintype [Fintype L] : Fintype (CellLeg L) := Fintype.ofEquiv _ (reindexCoordinates L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : CellLeg L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (branchPlace l) := by
  rw [← (reindexCoordinates L).prod_comp]
  simp [Fintype.prod_option, reindexCoordinates, mul_assoc]

@[reducible] def reindexApproximation (O Z K : Type) (X : L → Type) : CellLeg L → Type := CellLeg.rec O Z K X

/-- Assembles three distinguished coordinates and the ordinary data into a single dependent assignment. -/
def assembleDistinguishedAssignment {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, reindexApproximation O Z K X v :=
  CellLeg.rec a b k x

def splitProfile (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, reindexApproximation O Z K X v where
  toFun p := assembleDistinguishedAssignment p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (branchPlace l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem exists_distinguished_assignment_parts {O Z K : Type} {X : L → Type} (x : ∀ v, reindexApproximation O Z K X v) :
    ∃ a b k y, x = assembleDistinguishedAssignment a b k y :=
  ⟨_, _, _, _, ((splitProfile O Z K X).right_inv x).symm⟩

end CellLeg

def SlotExpansionData.toPlaceEmbedding (H : SlotExpansionData) (h s : ℝ) : CellLeg H.L → EuclideanPlane := CellLeg.rec 0 !₂[0, h] !₂[0, s] H.d

structure HasCardinalityPowerBound (H : SlotExpansionData) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [fintypeOutputIndex : Fintype O]
  [finZModEquiv : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] HasCardinalityPowerBound.fintypeOutputIndex HasCardinalityPowerBound.finZModEquiv

namespace HasCardinalityPowerBound
variable {H : SlotExpansionData} {K : Type} [Fintype K]

/-- Realizes spectral tensor data as a weighted tensor by placing its distinguished coordinates at specified vertical positions. -/
@[reducible] def toSpectralWeightedTensor (A : HasCardinalityPowerBound H K) (h s : ℝ) : WeightedTensor where
  V := CellLeg H.L
  X := CellLeg.reindexApproximation A.O A.Z K H.X
  fiberFintype := CellLeg.rec A.fintypeOutputIndex A.finZModEquiv inferInstance H.fiberFintype
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.branchPlace l)
  y := H.toPlaceEmbedding h s
  wt := CellLeg.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  weightOffset := 0

variable {A B C : HasCardinalityPowerBound H K} {h s G : ℝ}

theorem total_weight_spectral_tensor (A : HasCardinalityPowerBound H K) (h s : ℝ) (a b k x) :
    (A.toSpectralWeightedTensor h s).integratedStepPenalty (CellLeg.assembleDistinguishedAssignment a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  simp [WeightedTensor.integratedStepPenalty, CellLeg.sum_eq, CellLeg.assembleDistinguishedAssignment]

theorem total_weight_spectral_tensor_blank (A : HasCardinalityPowerBound H K) (h s : ℝ) (a b k) :
    (A.toSpectralWeightedTensor h s).integratedStepPenalty (CellLeg.assembleDistinguishedAssignment a b k H.blank) = A.w a := by
  simp [total_weight_spectral_tensor, H.blank_weight_zero]

def SpectralResolution (A B : HasCardinalityPowerBound H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem SpectralResolution.integerMatrixSubspaceImage (hr : A.SpectralResolution B) (h s : ℝ) : (A.toSpectralWeightedTensor h s).IsTensorReducible (B.toSpectralWeightedTensor h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : CellLeg H.L) (x : ∀ v, CellLeg.reindexApproximation A.O A.Z K H.X v) (x' : ∀ v, CellLeg.reindexApproximation B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .branchPlace l => if x (.branchPlace l) = x' (.branchPlace l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (CellLeg.assembleDistinguishedAssignment a b k y) (CellLeg.assembleDistinguishedAssignment a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [CellLeg.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (reduces_of_finite_place_factors (H.toPlaceEmbedding h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]

  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := CellLeg.exists_distinguished_assignment_parts x
    let _ : ∀ v, Fintype (CellLeg.reindexApproximation B.O B.Z K H.X v) := (B.toSpectralWeightedTensor h s).fiberFintype
    have hl : ∀ p, CellLeg.splitProfile B.O B.Z K H.X p = CellLeg.assembleDistinguishedAssignment p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (CellLeg.splitProfile B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, CellLeg.assembleDistinguishedAssignment]
  · intro x x' _ hSideCondition
    obtain ⟨a, b, k, y, rfl⟩ := CellLeg.exists_distinguished_assignment_parts x
    obtain ⟨a', b', k', y', rfl⟩ := CellLeg.exists_distinguished_assignment_parts x'
    rw [hM] at hSideCondition
    split_ifs at hSideCondition with hk
    · obtain ⟨rfl, rfl⟩ := hk
      rw [total_weight_spectral_tensor, total_weight_spectral_tensor]
      linarith [hw a a' (left_ne_zero_of_mul hSideCondition)]
    simp at hSideCondition

omit [Fintype K] in
theorem SpectralResolution.spectral_resolution_of_reindex (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.SpectralResolution B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' h => by simp at h; exact h ▸ hw a⟩

@[reducible] def add (A B : HasCardinalityPowerBound H K) : HasCardinalityPowerBound H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => HasCardinalityPowerBound.add

omit [Fintype K] in
theorem SpectralResolution.add_common_term (hr : A.SpectralResolution B) (C : HasCardinalityPowerBound H K) : (A ⊞ C).SpectralResolution (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') h <;> simp_all [I]

omit [Fintype K] in
theorem spectral_sum_comm (A B : HasCardinalityPowerBound H K) : (A ⊞ B).SpectralResolution (B ⊞ A) :=
  SpectralResolution.spectral_resolution_of_reindex Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> rfl)

omit [Fintype K] in
theorem spectral_sum_assoc (A B C : HasCardinalityPowerBound H K) : ((A ⊞ B) ⊞ C).SpectralResolution (A ⊞ B ⊞ C) :=
  SpectralResolution.spectral_resolution_of_reindex (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> rfl)

omit [Fintype K] in
theorem spectral_sum_assoc_reverse (A B C : HasCardinalityPowerBound H K) : (A ⊞ B ⊞ C).SpectralResolution ((A ⊞ B) ⊞ C) :=
  SpectralResolution.spectral_resolution_of_reindex (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> rfl)


omit [Fintype K] in
theorem of_restriction_left (A B : HasCardinalityPowerBound H K) : A.SpectralResolution (A ⊞ B) :=
  SpectralResolution.spectral_resolution_of_reindex Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end HasCardinalityPowerBound
end Shukta.TensorValuations.SpectralTensorComparison
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison
open Flat (halfSupportIntegral)

/-- Selects the origin and the first distinguished vertical coordinate. -/
def spectralPairPlaces (L : Type) [DecidableEq L] : Finset (CellLeg L) := {.o, .z}

theorem SlotExpansionData.first_separation_le_pair_place_measure (H : SlotExpansionData) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    h ≤ halfSupportIntegral fun v : spectralPairPlaces H.L => H.toPlaceEmbedding h s v :=
  (dist_zero_vertical_of_nonneg hh).symm.le.trans
    (dist_le_place_measure (fun v : spectralPairPlaces H.L => H.toPlaceEmbedding h s v) ⟨.o, by simp [spectralPairPlaces]⟩ ⟨.z, by simp [spectralPairPlaces]⟩)

/-- The spectral place measure is bounded by the larger separation plus pi times the radius bound on the ordinary places. -/
theorem SlotExpansionData.spectral_place_measure_le (H : SlotExpansionData) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) :
    halfSupportIntegral (H.toPlaceEmbedding h s) ≤ s + Real.pi * R :=
  place_measure_le_segment_add_disk _ (hh.trans hs) hR fun v => by
    rcases v with _ | _ | _ | l
    exacts [.inl (by simpa [SlotExpansionData.toPlaceEmbedding] using hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace HasCardinalityPowerBound
variable {H : SlotExpansionData} {K : Type} [Fintype K] {A B C : HasCardinalityPowerBound H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : HasCardinalityPowerBound H K) (F : Flat) (h s G : ℝ) : ℝ := (A.toSpectralWeightedTensor h s).ex F G

theorem SpectralResolution.exp_valuation_le (hr : A.SpectralResolution B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G :=
  WeightedTensor.IsTensorReducible.exp_valuation_le F (hr.integerMatrixSubspaceImage h s) hG

open Classical in
@[reducible] def restrictToDigitInterval (A : HasCardinalityPowerBound H K) (p : A.O → A.Z → Prop) : HasCardinalityPowerBound H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem exp_spectral_min_degree_slice_le (A : HasCardinalityPowerBound H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ)
    (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.restrictToDigitInterval fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, CellLeg.reindexApproximation A.O A.Z K H.X v → ℕ :=
    @CellLeg.rec _ (fun v => CellLeg.reindexApproximation A.O A.Z K H.X v → ℕ) α β (fun _ => 0) fun _ _ => 0
  have hg (x : ∀ v, CellLeg.reindexApproximation A.O A.Z K H.X v) : ∑ v, g v (x v) = α (x .o) + β (x .z) := by
    simp [g, CellLeg.sum_eq]
  have hd := minimal_weight_slice_degenerates (A.toSpectralWeightedTensor h s) g e fun x hx => hg x ▸ he _ _ _ _ hx
  have hT : (fun x => if ∑ v, g v (x v) = e then (A.toSpectralWeightedTensor h s).T x else 0) =
      ((A.restrictToDigitInterval fun a b => α a + β b = e).toSpectralWeightedTensor h s).T := by
    funext x
    simp only [hg]
    split_ifs <;> rfl
  rw [hT] at hd
  exact WeightedTensor.divisorDegree.exp_valuation_le F hd hG

def indexedStep (A B : HasCardinalityPowerBound H K) (h s : ℝ) : ∀ v, ((A ⊞ B).toSpectralWeightedTensor h s).X v → Bool :=
  CellLeg.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem spectral_block_labels_agree (A B : HasCardinalityPowerBound H K) (h s : ℝ) : ((A ⊞ B).toSpectralWeightedTensor h s).HasAgreeingLabels (spectralPairPlaces H.L) (indexedStep A B h s) := by
  intro x hx u hu v statusFlagWeight
  obtain ⟨a, b, k, y, rfl⟩ := CellLeg.exists_distinguished_assignment_parts x
  simp only [spectralPairPlaces, mem_insert, mem_singleton] at hu statusFlagWeight
  rcases a with a | a <;> rcases b with b | b <;>
    first | exact absurd rfl hx | rcases hu with rfl | rfl <;> rcases statusFlagWeight with rfl | rfl <;> rfl

omit [Fintype K] in
theorem spectral_left_reduces_to_slice (A B : HasCardinalityPowerBound H K) : A.SpectralResolution ((A ⊞ B).restrictToDigitInterval fun a _ => a.isLeft = true) :=
  SpectralResolution.spectral_resolution_of_reindex Sum.inl Sum.inl (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem spectral_right_reduces_to_slice (A B : HasCardinalityPowerBound H K) : B.SpectralResolution ((A ⊞ B).restrictToDigitInterval fun a _ => a.isLeft = false) :=
  SpectralResolution.spectral_resolution_of_reindex Sum.inr Sum.inr (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem spectral_left_slice_reduces (A B : HasCardinalityPowerBound H K) : ((A ⊞ B).restrictToDigitInterval fun a _ => a.isLeft = true).SpectralResolution A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a = a' then 1 else 0) 0,
    Sum.elim (fun b b' => if b = b' then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

omit [Fintype K] in
theorem spectral_right_slice_reduces (A B : HasCardinalityPowerBound H K) : ((A ⊞ B).restrictToDigitInterval fun a _ => a.isLeft = false).SpectralResolution B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a = a' then 1 else 0,
    Sum.elim 0 fun b b' => if b = b' then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

/-- When the scale bounds the place measure, the exponential value of a spectral sum is at most the sum of its block values. -/
theorem exp_spectral_sum_le_add (A B : HasCardinalityPowerBound H K) (hG : 0 < G) (hV : halfSupportIntegral (H.toPlaceEmbedding h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  have hs := WeightedTensor.exp_tensor_sum_le_sum_exp F ((A ⊞ B).toSpectralWeightedTensor h s)
    (fun i => (((A ⊞ B).restrictToDigitInterval fun a _ => a.isLeft = i).toSpectralWeightedTensor h s).T) hG hV
  have hT : ∑ i, (((A ⊞ B).restrictToDigitInterval fun a _ => a.isLeft = i).toSpectralWeightedTensor h s).T = ((A ⊞ B).toSpectralWeightedTensor h s).T := by
    rw [Fintype.sum_bool]
    funext x
    cases hx : Sum.isLeft (x .o) <;> simp [hx]
  rw [hT, Fintype.sum_bool] at hs
  exact hs.trans
    (add_le_add (SpectralResolution.exp_valuation_le F (spectral_left_slice_reduces A B) hG) (SpectralResolution.exp_valuation_le F (spectral_right_slice_reduces A B) hG))

/-- At a scale no greater than the first separation, the sum of block exponential values is bounded by the spectral sum's value. -/
theorem add_exp_le_spectral_sum (A B : HasCardinalityPowerBound H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have hc := WeightedTensor.sum_exp_slices_le_of_agreement F ((A ⊞ B).toSpectralWeightedTensor h s) (spectralPairPlaces H.L) (indexedStep A B h s) (spectral_block_labels_agree A B h s) (show CellLeg.o ∈ _ by simp [spectralPairPlaces]) hG
    (hh.trans (H.first_separation_le_pair_place_measure (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at hc
  exact (add_le_add (SpectralResolution.exp_valuation_le F (spectral_left_reduces_to_slice A B) hG)
    (SpectralResolution.exp_valuation_le F (spectral_right_reduces_to_slice A B) hG)).trans hc

def Le (F : Flat) (h s G c : ℝ) (A B : HasCardinalityPowerBound H K) : Prop :=
  ∀ Z : HasCardinalityPowerBound H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem SpectralResolution.le (hr : A.SpectralResolution B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact SpectralResolution.exp_valuation_le F (hr.add_common_term Z) hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) :
    Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.le_of_spectral_resolution_right (h₁ : Le F h s G c A B) (h₂ : B.SpectralResolution C) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c A C := fun Z =>
  (h₁ Z).trans (mul_le_mul_of_nonneg_left (SpectralResolution.exp_valuation_le F (h₂.add_common_term Z) hG) hc)

theorem SpectralResolution.le_of_spectral_resolution_left (h₁ : A.SpectralResolution B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C :=
  fun Z => (SpectralResolution.exp_valuation_le F (h₁.add_common_term Z) hG).trans (h₂ Z)

theorem Le.add_common_term (h₁ : Le F h s G c A B) (C : HasCardinalityPowerBound H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  (SpectralResolution.exp_valuation_le F (spectral_sum_assoc A C Z) hG).trans
    ((h₁ (C ⊞ Z)).trans (mul_le_mul_of_nonneg_left (SpectralResolution.exp_valuation_le F (spectral_sum_assoc_reverse B C Z) hG) hc))

theorem Le.translate_left_preserves_comparison (h₁ : Le F h s G c A B) (C : HasCardinalityPowerBound H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (spectral_sum_comm C A).le_of_spectral_resolution_left ((h₁.add_common_term C hc hG).le_of_spectral_resolution_right (spectral_sum_comm B C) hc hG) hG

end HasCardinalityPowerBound
end Shukta.TensorValuations.SpectralTensorComparison
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison.HasCardinalityPowerBound
variable {H : SlotExpansionData} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
/-- Absorbs the old external index into the second distinguished index and uses equality to match the new external index. -/
@[reducible] def moveSpectralAxis (K : Type) [Fintype K] (P : HasCardinalityPowerBound H K') : HasCardinalityPowerBound H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def subtractProfiles (Y : HasCardinalityPowerBound H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : HasCardinalityPowerBound H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem move_axis_reduces_to_spectral_sum (P P' : HasCardinalityPowerBound H K') : ((P ⊞ P').moveSpectralAxis K).SpectralResolution (P.moveSpectralAxis K ⊞ P'.moveSpectralAxis K) := by
  refine .spectral_resolution_of_reindex id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [HasCardinalityPowerBound.add]

variable (Y : HasCardinalityPowerBound H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def upperTriangularBound : HasCardinalityPowerBound H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.moveSpectralAxis K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.subtractProfiles J).moveSpectralAxis K).T i b
  w := Sum.elim Y.w (Y.subtractProfiles J).w

variable {F : Flat} {h s G : ℝ}

theorem frobeniusAction (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.subtractProfiles J).moveSpectralAxis K) (Y.moveSpectralAxis K ⊞ Y.subtractProfiles J) :=
  Le.le_of_spectral_resolution_right (B := upperTriangularBound Y J) (fun Z => by
  rw [one_mul]
  refine (exp_spectral_min_degree_slice_le F (upperTriangularBound Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (SpectralResolution.exp_valuation_le F (.spectral_resolution_of_reindex id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [upperTriangularBound, HasCardinalityPowerBound.add]) (by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [upperTriangularBound, HasCardinalityPowerBound.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [upperTriangularBound, HasCardinalityPowerBound.add]) zero_le_one hG

end Shukta.TensorValuations.SpectralTensorComparison.HasCardinalityPowerBound
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison

section tot
variable (a : WeightedTensor) {M : Type} [Fintype M] (v₀ : a.V)

private theorem total_weight_copy_label {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlane)
    (z) : (a.copyLabelWithEquality v₀ c q).integratedStepPenalty z = a.integratedStepPenalty fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [WeightedTensor.integratedStepPenalty, WeightedTensor.copyLabelWithEquality, Fintype.sum_sum_type]

private theorem total_weight_conditional_tensor (c : a.X v₀ → M) (Y : M → WeightedTensor)
    (z : ∀ v, (a.attachConditionalTensor v₀ c Y).X v) : (a.attachConditionalTensor v₀ c Y).integratedStepPenalty z = a.integratedStepPenalty (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).weightOffset + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [WeightedTensor.integratedStepPenalty, WeightedTensor.attachConditionalTensor, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : WeightedTensor := WeightedTensor.toActionUnit (V := Empty) Unit Empty.elim

theorem trivial_weighted_tensor_apply (x) : triv.T x = 1 := by simp [triv, WeightedTensor.toActionUnit]

theorem trivial_weighted_tensor_ne_zero : triv.T ≠ 0 := fun h => by
  simpa [trivial_weighted_tensor_apply] using congrFun h fun e => Empty.elim e

namespace HasCardinalityPowerBound
variable {H : SlotExpansionData} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def diagonalLift (H : SlotExpansionData) (K : Type) [Fintype K] : HasCardinalityPowerBound H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : HasCardinalityPowerBound H K') (Z : HasCardinalityPowerBound H K) (h s : ℝ)

def pairingFactorization : Bool → WeightedTensor := Bool.rec triv (P.toSpectralWeightedTensor h h)

def siteIndexedTensor : WeightedTensor := ((diagonalLift H K ⊞ Z).toSpectralWeightedTensor h s).attachConditionalTensor .o (indexedStep (diagonalLift H K) Z h s .o) (pairingFactorization P h)

/-- Forms the spectral sum after moving the first component's axis and copies its block label to the ordinary places. -/
def copySpectralBlockLabels : WeightedTensor := ((P.moveSpectralAxis K ⊞ Z).toSpectralWeightedTensor h s).copyLabelWithEquality .o (indexedStep (P.moveSpectralAxis K) Z h s .o) H.d

/-- Assembles the distinguished indices, ordinary coordinates, and copied Boolean labels of the block tensor. -/
def copiedBlockAssignment (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (copySpectralBlockLabels P Z h s).X v := Sum.rec (CellLeg.assembleDistinguishedAssignment a b k x) β

/-- Assembles the distinguished and ordinary data with optional coordinates of the conditional spectral tensor. -/
def conditionalBlockAssignment (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.toSpectralWeightedTensor h h).X v)) : ∀ v, (siteIndexedTensor P Z h s).X v :=
  Sum.rec (CellLeg.assembleDistinguishedAssignment a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem exists_copied_block_assignment_parts (x : ∀ v, (copySpectralBlockLabels P Z h s).X v) :
    ∃ a b k y β, x = copiedBlockAssignment P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.branchPlace l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem exists_conditional_block_assignment (x : ∀ v, (siteIndexedTensor P Z h s).X v) : ∃ a b k x' y, x = conditionalBlockAssignment P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.branchPlace l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

/-- Extracts optional entries of the left spectral component from the block indices and coordinate flags. -/
def extractLeftBranchAssignment (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.toSpectralWeightedTensor h h).X v) :=
  CellLeg.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

/-- Replaces selected coordinates by their distinguished blank values in the block splitting construction. -/
def eraseSelectedCoordinates (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (copySpectralBlockLabels P Z h s).X v) : ∀ v, (siteIndexedTensor P Z h s).X v :=
  conditionalBlockAssignment P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (eraseSelectedCoordinates (fun l => x (.inl (.branchPlace l))) fun l => x (.inr l))
    (extractLeftBranchAssignment P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.branchPlace l))) fun l => x (.inr l))

theorem split_copied_block_apply (a b k x β) : split P Z h s (copiedBlockAssignment P Z h s a b k x β) =
    conditionalBlockAssignment P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (eraseSelectedCoordinates x β) (extractLeftBranchAssignment P Z h a b x β) :=
  rfl

theorem split_injective_of_cover : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_copied_block_assignment_parts P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := exists_copied_block_assignment_parts P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, eraseSelectedCoordinates x β l = eraseSelectedCoordinates x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.branchPlace l)), e (.inr ⟨true, .branchPlace l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  obtain ⟨rfl, rfl⟩ : x = x' ∧ β = β' := by
    simp only [funext_iff, ← forall_and]
    intro l
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [eraseSelectedCoordinates] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  rfl

open Classical in
theorem copied_block_tensor_eq_ite (a b k x β) : (copySpectralBlockLabels P Z h s).T (copiedBlockAssignment P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.moveSpectralAxis K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem active_spectral_branch_eq_tensor {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (CellLeg.assembleDistinguishedAssignment a' b' k' x' v)) :
    WeightedTensor.applySpecializationData (X := fun m => (pairingFactorization P h m).X) true (pairingFactorization P h true).T
      (fun p => conditionalBlockAssignment P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (specialization_apply_eq_reindexed_action (i := true) (x := CellLeg.assembleDistinguishedAssignment a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem inactive_spectral_branch_eq_unit {a b k x y} (hy : ∀ v, y v = none) :
    WeightedTensor.applySpecializationData (X := fun m => (pairingFactorization P h m).X) false (pairingFactorization P h false).T
      (fun p => conditionalBlockAssignment P Z h s a b k x y (.inr p)) = 1 :=
  (specialization_apply_eq_reindexed_action (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (trivial_weighted_tensor_apply _)

theorem conditional_block_tensor_factorization (a b k x y) : (siteIndexedTensor P Z h s).T (conditionalBlockAssignment P Z h s a b k x y) = (diagonalLift H K ⊞ Z).T a b k x *
    WeightedTensor.applySpecializationData (X := fun m => (pairingFactorization P h m).X) a.isLeft (pairingFactorization P h a.isLeft).T
      fun p => conditionalBlockAssignment P Z h s a b k x y (.inr p) :=
  rfl

theorem split_left_block_assignment (a b k' k x) :
    split P Z h s (copiedBlockAssignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      conditionalBlockAssignment P Z h s (.inl ()) (.inl k) k H.blank fun v => some (CellLeg.assembleDistinguishedAssignment a b k' x v) := by
  rw [split_copied_block_apply]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem split_right_block_assignment (a b k x) :
    split P Z h s (copiedBlockAssignment P Z h s (.inr a) (.inr b) k x fun _ => false) =
      conditionalBlockAssignment P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_copied_block_apply]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem conditional_support_mem_split_range (x) (hx : (siteIndexedTensor P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (copiedBlockAssignment P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (copiedBlockAssignment P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := exists_conditional_block_assignment P Z h s x
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b <;> try exact absurd rfl h1
  · obtain ⟨hb, rfl⟩ : b = k ∧ u = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := active_branch_ne_zero_elim h2
    obtain ⟨a', b', k', x'', rfl⟩ := CellLeg.exists_distinguished_assignment_parts x'
    exact .inl ⟨a', b', k', k, x'', by rw [hb, split_left_block_assignment]; congr 1; exact funext hy⟩
  · exact .inr ⟨a, b, k, u, by rw [split_right_block_assignment]; congr 1; exact funext fun v => (active_branch_ne_zero_elim h2).1 true v fun e => Bool.noConfusion e⟩

/-- Every supported copied block assignment has either the left block with all labels true or the right block with all labels false. -/
theorem copied_block_support_cases (x) (hx : (copySpectralBlockLabels P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = copiedBlockAssignment P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = copiedBlockAssignment P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := exists_copied_block_assignment_parts P Z h s x
  rw [copied_block_tensor_eq_ite] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem split_preserves_left_block_tensor (a b k' k x) :
    (copySpectralBlockLabels P Z h s).T (copiedBlockAssignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (siteIndexedTensor P Z h s).T
        (split P Z h s (copiedBlockAssignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [copied_block_tensor_eq_ite, split_left_block_assignment, conditional_block_tensor_factorization]
  simp [active_spectral_branch_eq_tensor P Z h s (y := fun v => some (CellLeg.assembleDistinguishedAssignment a b k' x v)) fun _ => rfl, HasCardinalityPowerBound.add]

theorem split_preserves_right_block_tensor (a b k x) :
    (copySpectralBlockLabels P Z h s).T (copiedBlockAssignment P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (siteIndexedTensor P Z h s).T (split P Z h s (copiedBlockAssignment P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [copied_block_tensor_eq_ite, split_right_block_assignment, conditional_block_tensor_factorization]
  simp [inactive_spectral_branch_eq_unit P Z h s (y := fun _ => none) fun _ => rfl, HasCardinalityPowerBound.add]

theorem total_weight_conditional_block (a b k x y) : (siteIndexedTensor P Z h s).integratedStepPenalty (conditionalBlockAssignment P Z h s a b k x y) =
    (diagonalLift H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.toSpectralWeightedTensor h h).wt v) := by
  have : IsEmpty (pairingFactorization P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (pairingFactorization P h m).weightOffset = 0 := fun m => by cases m <;> rfl
  refine (total_weight_conditional_tensor ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (pairingFactorization P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (total_weight_spectral_tensor (diagonalLift H K ⊞ Z) h s a b k x)

/-- The copied and conditional block tensors reduce to each other through the local splitting map. -/
theorem copied_and_split_blocks_mutually_reduce : (copySpectralBlockLabels P Z h s).IsTensorReducible (siteIndexedTensor P Z h s) ∧ (siteIndexedTensor P Z h s).IsTensorReducible (copySpectralBlockLabels P Z h s) := by
  refine mutual_reduction_of_local_embedding _ ?_ (split_injective_of_cover P Z h s) (fun x => ?_)
    (fun x hx => (conditional_support_mem_split_range P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) fun x hx => ?_
  · rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
    · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
    · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
    · exact hx (.inl .t) rfl
    · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
        (hx (.inl (.branchPlace l)) rfl)
    · exact Empty.elim v
    rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
        (hx (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
        (hx (.inl .z) rfl)
    · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
        (hx (.inl (.branchPlace l)) rfl)
  · by_cases hx : (copySpectralBlockLabels P Z h s).T x = 0
    · by_contra hSideCondition
      rw [hx] at hSideCondition
      rcases conditional_support_mem_split_range P Z h s _ (Ne.symm hSideCondition) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
        obtain rfl := split_injective_of_cover P Z h s e <;> simp_all [split_preserves_left_block_tensor, split_preserves_right_block_tensor]
    rcases copied_block_support_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [split_preserves_left_block_tensor .., split_preserves_right_block_tensor ..]
  · rcases copied_block_support_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    · have hP : ∑ v, (P.toSpectralWeightedTensor h h).wt v (CellLeg.assembleDistinguishedAssignment a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
        (add_zero _).symm.trans (total_weight_spectral_tensor P h h a b k' y)
      refine ((total_weight_copy_label ..).trans (total_weight_spectral_tensor _ h s _ _ k y)).trans ?_
      rw [split_left_block_assignment, total_weight_conditional_block]
      simp [hP, H.blank_weight_zero, moveSpectralAxis, diagonalLift]
    · refine ((total_weight_copy_label ..).trans (total_weight_spectral_tensor _ h s _ _ k y)).trans ?_
      rw [split_right_block_assignment, total_weight_conditional_block]
      simp

end HasCardinalityPowerBound
end Shukta.TensorValuations.SpectralTensorComparison
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison.HasCardinalityPowerBound
open Flat (halfSupportIntegral)
variable {H : SlotExpansionData} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def transferWidthBound (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem exp_block_copy_cost_le_radius_factor {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((halfSupportIntegral (Sum.elim (fun v : spectralPairPlaces H.L => H.toPlaceEmbedding h s v) q) -
      halfSupportIntegral fun v : spectralPairPlaces H.L => H.toPlaceEmbedding h s v) * Real.log (Fintype.card Bool) / G) ≤
      transferWidthBound R G := by
  have hV := place_measure_le_segment_add_disk (Sum.elim (fun v : spectralPairPlaces H.L => H.toPlaceEmbedding h s v) q) hh hR (by
    rintro (⟨v, statusFlagWeight⟩ | p)
    · simp [spectralPairPlaces] at statusFlagWeight
      rcases statusFlagWeight with rfl | rfl
      · exact .inl (by simpa [SlotExpansionData.toPlaceEmbedding] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.first_separation_le_pair_place_measure hh s
  rw [transferWidthBound, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

/-- Reweights the unit block of the spectral sum by the channel representative of the conditional factor. -/
def reweightSpectralBlockUnit (P : HasCardinalityPowerBound H K') (Z : HasCardinalityPowerBound H K) (h s : ℝ) : WeightedTensor :=
  ((diagonalLift H K ⊞ Z).toSpectralWeightedTensor h s).addCoordinateWeight .o fun x => (pairingFactorization P h (indexedStep (diagonalLift H K) Z h s .o x)).channelRepresentative F

theorem pairing_factor_tensor_ne_zero {P : HasCardinalityPowerBound H K'} (hP : (P.toSpectralWeightedTensor h h).T ≠ 0) : ∀ m, (pairingFactorization P h m).T ≠ 0
  | false => trivial_weighted_tensor_ne_zero
  | true => hP

private theorem spectral_tensor_exp_nonneg (a : WeightedTensor) : 0 ≤ WeightedTensor.ex F G a := by
  unfold WeightedTensor.ex; split_ifs <;> positivity

/-- The moved spectral block sum is bounded above by the reweighted unit block value times the radius factor. -/
theorem exp_moved_block_le_reweighted_unit {P : HasCardinalityPowerBound H K'} (hP : (P.toSpectralWeightedTensor h h).T ≠ 0) (Z : HasCardinalityPowerBound H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.moveSpectralAxis K ⊞ Z).ex F h s G ≤ (reweightSpectralBlockUnit F P Z h s).ex F G * transferWidthBound R G := by
  refine (((WeightedTensor.reduction_chain_to_label_copy _ _ _ _).trans (copied_and_split_blocks_mutually_reduce P Z h s).1).exp_valuation_le F hG).trans ?_
  refine (WeightedTensor.exp_conditional_le_reweighted_mul F _ _ _ (spectral_block_labels_agree (diagonalLift H K) Z h s) (v₀ := .o) (by simp [spectralPairPlaces])
    (pairingFactorization P h) (pairing_factor_tensor_ne_zero hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (spectral_tensor_exp_nonneg F _))
  refine exp_block_copy_cost_le_radius_factor _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [pairingFactorization, SlotExpansionData.toPlaceEmbedding] using hR)
    | branchPlace l => exact .inl (hd l)
    | _ => exact .inr rfl

/-- The reweighted unit block value is bounded above by the moved spectral block sum times the radius factor. -/
theorem exp_reweighted_unit_le_moved_block {P : HasCardinalityPowerBound H K'} (hP : (P.toSpectralWeightedTensor h h).T ≠ 0) (Z : HasCardinalityPowerBound H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (reweightSpectralBlockUnit F P Z h s).ex F G ≤ (P.moveSpectralAxis K ⊞ Z).ex F h s G * transferWidthBound R G := by
  refine (WeightedTensor.exp_reweighted_le_conditional F ((diagonalLift H K ⊞ Z).toSpectralWeightedTensor h s) .o (indexedStep (diagonalLift H K) Z h s .o) (pairingFactorization P h)
    (pairing_factor_tensor_ne_zero hP) hG).trans (((copied_and_split_blocks_mutually_reduce P Z h s).2.exp_valuation_le F hG).trans ?_)
  exact (WeightedTensor.exp_label_copy_le_mul F _ _ _ (spectral_block_labels_agree (P.moveSpectralAxis K) Z h s) (v₀ := .o) (by simp [spectralPairPlaces]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (exp_block_copy_cost_le_radius_factor _ hG hh hR fun l => .inl (hd l))
      (spectral_tensor_exp_nonneg F _))

theorem reweighted_unit_reduces_of_channel_le {P : HasCardinalityPowerBound H K'} {P' : HasCardinalityPowerBound H K''} (statusFlagWeight : (P.toSpectralWeightedTensor h h).channelRepresentative F ≤ (P'.toSpectralWeightedTensor h h).channelRepresentative F)
    (Z : HasCardinalityPowerBound H K) : (reweightSpectralBlockUnit F P Z h s).IsTensorReducible (reweightSpectralBlockUnit F P' Z h s) := by
  refine reduction_chain_of_local_pullback id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (pairingFactorization P h b).channelRepresentative F ≤ (pairingFactorization P' h b).channelRepresentative F
    | false => le_rfl
    | true => statusFlagWeight
  simp only [reweightSpectralBlockUnit, WeightedTensor.integratedStepPenalty, WeightedTensor.addCoordinateWeight, WeightedTensor.replacePlacesAndWeights, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

/-- A diagonal exponential comparison extends to every spectral sum after moving axes, with the squared radius factor. -/
theorem spectral_le_of_diagonal_exp_le {P : HasCardinalityPowerBound H K'} {P' : HasCardinalityPowerBound H K''} (hP : (P.toSpectralWeightedTensor h h).T ≠ 0)
    (statusFlagWeight : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (transferWidthBound R G ^ 2) (P.moveSpectralAxis K) (P'.moveSpectralAxis K) := by
  have hP' : (P'.toSpectralWeightedTensor h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((WeightedTensor.exp_channel_pos_of_tensor_ne_zero F h hP).trans_le statusFlagWeight).trans_eq (ite_eq_left e : WeightedTensor.ex F h _ = 0))
  have hrv : (P.toSpectralWeightedTensor h h).channelRepresentative F ≤ (P'.toSpectralWeightedTensor h h).channelRepresentative F := by
    simpa [HasCardinalityPowerBound.ex, WeightedTensor.ex, hP, hP', div_le_div_iff_of_pos_right hh] using statusFlagWeight
  intro Z
  calc _ ≤ _ := exp_moved_block_le_reweighted_unit F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((reweighted_unit_reduces_of_channel_le F hrv Z).exp_valuation_le F hG).trans
      (exp_reweighted_unit_le_moved_block F hP' Z hG hh.le hR hd)) (Real.exp_pos _).le
    _ = _ := by ring

end Shukta.TensorValuations.SpectralTensorComparison.HasCardinalityPowerBound
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison
open Flat (halfSupportIntegral)
open WeightedTensor (toActionUnit integratedStepPenalty exp_channel_mul exp_channel_eq_of_tensor_ne_zero channel_action_unit_eq_log_card)

theorem action_unit_two_tensor_apply {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → EuclideanPlane) (z : Fin 2 → M) :
    (toActionUnit M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [toActionUnit, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem total_weight_action_unit_zero {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) (z) :
    (toActionUnit M y).integratedStepPenalty z = 0 := by
  simp [integratedStepPenalty, toActionUnit]

theorem exp_action_unit_eq_place_measure (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : EuclideanPlane) :
    (toActionUnit M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  have h1 : (toActionUnit M ![p, q]).T (fun _ => Classical.arbitrary M) = 1 := by simp [toActionUnit]
  rw [exp_channel_eq_of_tensor_ne_zero F G fun h => by rw [h] at h1; exact zero_ne_one h1, channel_action_unit_eq_log_card, family_perimeter_two_points]

namespace HasCardinalityPowerBound
variable {H : SlotExpansionData} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def repeatShuktaSubspace (J : Type) [Fintype J] (X : HasCardinalityPowerBound H K) : HasCardinalityPowerBound H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section repeatShuktaSubspace
variable {J J' : Type} [Fintype J] [Fintype J'] (X : HasCardinalityPowerBound H K)

omit [Fintype K] in
theorem repeat_spectral_mono_of_injective (e : J → J') (he : Function.Injective e) : (repeatShuktaSubspace J X).SpectralResolution (repeatShuktaSubspace J' X) := by
  refine SpectralResolution.spectral_resolution_of_reindex (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem repeat_option_reduces_to_sum : (repeatShuktaSubspace (Option J) X).SpectralResolution (X ⊞ repeatShuktaSubspace J X) := by
  refine SpectralResolution.spectral_resolution_of_reindex (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem spectral_sum_reduces_to_repeat_option : (X ⊞ repeatShuktaSubspace J X).SpectralResolution (repeatShuktaSubspace (Option J) X) := by
  refine SpectralResolution.spectral_resolution_of_reindex (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

/-- The exponential value of repeated spectral data scales by the exponential of the first separation times the logarithm of the repetition count. -/
theorem exp_repeat_spectral_eq_mul [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (repeatShuktaSubspace J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (toActionUnit J ![(0 : EuclideanPlane), !₂[0, h]]).mul (X.toSpectralWeightedTensor h s)
  let r : (∀ v, ((repeatShuktaSubspace J X).toSpectralWeightedTensor h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x .o).1, (x .z).1] i | .inr .o => (x .o).2 | .inr .z => (x .z).2
    | .inr .t => x .t | .inr (.branchPlace l) => x (.branchPlace l)
  have key := mutual_reduction_of_local_embedding (a := (repeatShuktaSubspace J X).toSpectralWeightedTensor h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · exact (le_antisymm (key.1.exp_valuation_le F hG) (key.2.exp_valuation_le F hG)).trans (by rw [exp_channel_mul, exp_action_unit_eq_place_measure, dist_zero_vertical_of_nonneg hh])
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx .o rfl); exact congrArg (·.1) (hx .z rfl)]
    exacts [congrArg (·.2) (hx .o rfl), congrArg (·.2) (hx .z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.branchPlace _))]
  · intro x
    by_cases hx : (x .o).1 = (x .z).1 <;>
      simp [b, r, WeightedTensor.mul, toActionUnit, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .branchPlace l => x' (.inr (.branchPlace l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [integratedStepPenalty, b, WeightedTensor.mul]; erw [Fintype.sum_sum_type]; simp [toActionUnit, r, CellLeg.sum_eq]
end repeatShuktaSubspace

/-- Moving the spectral axis costs at most the exponential cardinality factor determined by the difference in separations. -/
theorem exp_move_axis_le_diagonal_mul [Nonempty K] (P : HasCardinalityPowerBound H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.moveSpectralAxis K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.toSpectralWeightedTensor h h).mul (toActionUnit K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.moveSpectralAxis K).toSpectralWeightedTensor h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x .o | .inl .z => (x .z).1.1 | .inl .t => (x .z).1.2
    | .inl (.branchPlace l) => x (.branchPlace l) | .inr i => ![(x .z).2, x .t] i
  refine ((reduction_chain_of_local_pullback (a := (P.moveSpectralAxis K).toSpectralWeightedTensor h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).exp_valuation_le F hG).trans_eq (by rw [exp_channel_mul, exp_action_unit_eq_place_measure, dist_vertical_eq_sub hs])
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx .z rfl); exact hx .t rfl]
    exacts [hx .o rfl, congrArg (·.1.1) (hx .z rfl), congrArg (·.1.2) (hx .z rfl),
      hx _ rfl]
  · by_cases hx : (x .z).2 = x .t <;>
      simp [b, r, WeightedTensor.mul, toActionUnit, Fin.forall_fin_two, hx, eq_comm]
  · simp only [integratedStepPenalty, b, WeightedTensor.mul]; erw [Fintype.sum_sum_type]; simp [toActionUnit, r, CellLeg.sum_eq]

open Classical in
@[reducible] def unitIntervalQuotient (H : SlotExpansionData) (K : Type) [Fintype K] : HasCardinalityPowerBound H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exp_card_le_spectral_identity [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (unitIntervalQuotient H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (toActionUnit K ![(0 : EuclideanPlane), !₂[0, s]]).T x =
      (unitIntervalQuotient H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [action_unit_two_tensor_apply]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (reduction_chain_of_local_pullback (a := toActionUnit K ![(0 : EuclideanPlane), !₂[0, s]]) (b := (unitIntervalQuotient H K).toSpectralWeightedTensor h s)
    (fun (x : Fin 2 → K) => CellLeg.assembleDistinguishedAssignment (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).exp_valuation_le F hG
  · rwa [exp_action_unit_eq_place_measure, dist_zero_vertical_of_nonneg hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [total_weight_action_unit_zero]; exact (total_weight_spectral_tensor_blank (K := K) (unitIntervalQuotient H K) h s _ _ _).ge

open Classical in
@[reducible] def toRealCoordinates (H : SlotExpansionData) (k₀ : K) (g : ℝ) : HasCardinalityPowerBound H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem exp_single_weighted_basis (k₀ : K) (g : ℝ) (hG : 0 < G) : (toRealCoordinates H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (toActionUnit (V := Empty) Unit Empty.elim).up g
  have h1 : (toActionUnit (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [toActionUnit]
  have key := mutual_reduction_of_local_embedding (a := a) (b := (toRealCoordinates H k₀ g).toSpectralWeightedTensor h s) (fun _ => CellLeg.assembleDistinguishedAssignment () () k₀ H.blank) (fun _ _ _ _ => rfl)
    (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, WeightedTensor.up, toActionUnit, CellLeg.assembleDistinguishedAssignment])
    (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
  · exact (le_antisymm (key.2.exp_valuation_le F hG) (key.1.exp_valuation_le F hG)).trans (by rw [WeightedTensor.exp_channel_up, exp_channel_eq_of_tensor_ne_zero F G fun h => by rw [h] at h1; exact zero_ne_one h1, channel_action_unit_eq_log_card]; simp)
  · obtain ⟨_, _, k, y, rfl⟩ := CellLeg.exists_distinguished_assignment_parts x
    have : k = k₀ ∧ y = H.blank := by by_contra hSideCondition; exact hx (by simp [CellLeg.assembleDistinguishedAssignment, hSideCondition])
    rw [this.1, this.2]
  · rw [total_weight_spectral_tensor_blank]; simp [a, integratedStepPenalty, WeightedTensor.up, toActionUnit]

theorem exp_spectral_independent_of_second_slot (P : HasCardinalityPowerBound H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (reduction_chain_of_local_pullback (a := P.toSpectralWeightedTensor h s) (b := P.toSpectralWeightedTensor h' s) id ?_ (fun _ => rfl)
    fun _ _ => le_rfl).exp_valuation_le F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end HasCardinalityPowerBound
end Shukta.TensorValuations.SpectralTensorComparison
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison.HasCardinalityPowerBound
variable {H : SlotExpansionData} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

/-- Swaps the first two alternatives of a nested sum and preserves the third. -/
private def swapFirstSumBranches {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem spectral_sum_swap_first_two (A B C : HasCardinalityPowerBound H K) : (A ⊞ B ⊞ C).SpectralResolution (B ⊞ A ⊞ C) := by
  refine SpectralResolution.spectral_resolution_of_reindex swapFirstSumBranches swapFirstSumBranches ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : HasCardinalityPowerBound H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (repeatShuktaSubspace (Fin n) A ⊞ C) (repeatShuktaSubspace (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((SpectralResolution.spectral_resolution_of_reindex (A := repeatShuktaSubspace (Fin 0) A) (B := repeatShuktaSubspace (Fin 0) B) (·.1.elim0)
      (·.1.elim0) (·.1.elim0) (·.1.elim0)).add_common_term C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.translate_left_preserves_comparison A hn hG).le_of_spectral_resolution_right (spectral_sum_swap_first_two _ _ _) hn hG).trans
      (h₁.translate_left_preserves_comparison (repeatShuktaSubspace (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((repeat_spectral_mono_of_injective A e e.injective).add_common_term C).le_of_spectral_resolution_left
      (((repeat_option_reduces_to_sum A).add_common_term C).le_of_spectral_resolution_left ((spectral_sum_assoc _ _ _).le_of_spectral_resolution_left ?_ hG) hG) hG
    exact (((L.le_of_spectral_resolution_right (spectral_sum_swap_first_two _ _ _) hm hG).le_of_spectral_resolution_right (spectral_sum_assoc_reverse _ _ _) hm hG).le_of_spectral_resolution_right
      ((spectral_sum_reduces_to_repeat_option (J := Fin n) B).add_common_term C) hm hG).le_of_spectral_resolution_right
      ((repeat_spectral_mono_of_injective B e.symm e.symm.injective).add_common_term C) hm hG

variable [Nonempty K] {Y : HasCardinalityPowerBound H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem le_step_of_forall_lt (k₀ : K) (hY : (unitIntervalQuotient H K).SpectralResolution Y)
    (hg : Y.ex F h h h ≤ (Y.subtractProfiles J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (transferWidthBound R G ^ 2) (unitIntervalQuotient H K ⊞ (Y.subtractProfiles J).moveSpectralAxis K)
      ((Y.subtractProfiles J ⊞ (toRealCoordinates H k₀ g).moveSpectralAxis K) ⊞ (Y.subtractProfiles J).moveSpectralAxis K) := by
  have hP : (Y.toSpectralWeightedTensor h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (CellLeg.assembleDistinguishedAssignment a b k₀ H.blank)
    simpa [unitIntervalQuotient, h1] using hT k₀ () k₀ H.blank
  have statusFlagWeight : Y.ex F h h h ≤ (Y.subtractProfiles J ⊞ toRealCoordinates H k₀ g).ex F h h h := by
    have := add_exp_le_spectral_sum F (s := h) (Y.subtractProfiles J) (toRealCoordinates H k₀ g) hh le_rfl
    rw [exp_single_weighted_basis F k₀ g hh] at this
    linarith
  have hp : 0 ≤ 1 * transferWidthBound R G ^ 2 := by positivity
  rw [← one_mul (transferWidthBound R G ^ 2)]
  exact (hY.add_common_term _).le_of_spectral_resolution_left ((((((frobeniusAction Y J hG).trans
    ((spectral_le_of_diagonal_exp_le F hP statusFlagWeight hG hh hR hd).add_common_term (Y.subtractProfiles J) (sq_nonneg _)
    hG) zero_le_one).le_of_spectral_resolution_right ((move_axis_reduces_to_spectral_sum _ _).add_common_term _) hp hG).le_of_spectral_resolution_right (spectral_sum_comm _ _) hp
    hG).le_of_spectral_resolution_right (spectral_sum_swap_first_two _ _ _) hp hG).le_of_spectral_resolution_right (spectral_sum_comm _ _) hp hG) hG

theorem identityRankArrow (hY : (unitIntervalQuotient H K).SpectralResolution Y)
    (hg : Y.ex F h h h ≤ (Y.subtractProfiles J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (transferWidthBound R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.subtractProfiles J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.subtractProfiles J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hRequiredSideCondition : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.spectral_place_measure_le hh.le hs hR hd).trans hG
  set D := (Y.subtractProfiles J).moveSpectralAxis K
  have L := (le_step_of_forall_lt (s := s) k₀ hY hg hRequiredSideCondition hh hR hd).iterate (sq_nonneg _) hRequiredSideCondition (n + 1) D
  have c0 := exp_repeat_spectral_eq_mul F (unitIntervalQuotient H K) (J := Fin (n + 1)) (s := s) hRequiredSideCondition hh.le
  set cp := repeatShuktaSubspace (Fin (n + 1)) (Y.subtractProfiles J ⊞ (toRealCoordinates H k₀ g).moveSpectralAxis K)
  have c1 := exp_repeat_spectral_eq_mul F (Y.subtractProfiles J ⊞ (toRealCoordinates H k₀ g).moveSpectralAxis K) (J := Fin (n + 1)) (s := s) hRequiredSideCondition hh.le
  simp only [Fintype.card_fin, Nat.cast_succ] at c0 c1
  have hBasisOrProductIdentity := exp_move_axis_le_diagonal_mul F (K := K) (toRealCoordinates H k₀ g) hRequiredSideCondition hs
  rw [exp_single_weighted_basis F k₀ g hRequiredSideCondition] at hBasisOrProductIdentity
  have hFirstDerivedBound := mul_le_mul_of_nonneg_left
    ((exp_spectral_sum_le_add F (Y.subtractProfiles J) _ hRequiredSideCondition hV).trans (add_le_add le_rfl hBasisOrProductIdentity))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ _ := (mul_le_mul_of_nonneg_left (exp_card_le_spectral_identity F hRequiredSideCondition (hh.le.trans hs)) (by positivity)).trans_eq c0.symm
    _ ≤ _ :=
          ((of_restriction_left _ D).exp_valuation_le F hRequiredSideCondition).trans ((of_restriction_left _ D).exp_valuation_le F hRequiredSideCondition)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [exp_spectral_sum_le_add F (cp ⊞ D) D hRequiredSideCondition hV, exp_spectral_sum_le_add F cp D hRequiredSideCondition hV,
            exp_move_axis_le_diagonal_mul F (K := K) (Y.subtractProfiles J) hRequiredSideCondition hs]) (pow_nonneg (sq_nonneg _) _)

end Shukta.TensorValuations.SpectralTensorComparison.HasCardinalityPowerBound
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]
open HeckeAnalyticTransfer

open Classical in
/-- Builds ordinary spectral coordinates from padded transfer columns, with empty assignments of weight zero. -/
@[reducible] def paddedSpectralCoordinates (a : ι → HeckeAnalyticTransfer A) : SlotExpansionData where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  blank_weight_zero _ := rfl

/-- Realizes a transfer matrix as spectral data with padded columns and an external index consisting of a row and alphabet value. -/
@[reducible] def spectralTransferMatrix (a : ι → HeckeAnalyticTransfer A) (v : Matrix ρ ι ℚ) : HasCardinalityPowerBound (paddedSpectralCoordinates a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * WeightedTensor.applySpecializationData (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).weightOffset

/-- Provides the same copy transfer with a prescribed offset at every row index. -/
def constantCopyRows (ρ A : Type) [Fintype A] (c : ℝ) : ρ → HeckeAnalyticTransfer A := fun _ => (sumCopyFamily A).up c

open Classical in
/-- Encodes a row and alphabet value as the distinguished padded assignment of the copy row family. -/
def paddedCopyRowAssignment (c : ℝ) (k : ρ × A) : ∀ l, (unitPaddedProduct (constantCopyRows ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem padded_copy_row_assignment_injective (c : ℝ) : Function.Injective (paddedCopyRowAssignment (ρ := ρ) (A := A) c) := by
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [paddedCopyRowAssignment, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem padded_copy_row_tensor_eq_one (c : ℝ) (k : ρ × A) : (unitPaddedProduct (constantCopyRows ρ A c)).T k (paddedCopyRowAssignment c k) = 1 := by
  classical
  refine (if_pos rfl).trans ((specialization_apply_eq_reindexed_action (X := fun r => (constantCopyRows ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_)
  · intro j l hj
    simp [paddedCopyRowAssignment, hj]
  · intro l
    simp [paddedCopyRowAssignment]
  · simp [constantCopyRows, HeckeAnalyticTransfer.up, sumCopyFamily]

theorem padded_copy_row_support_eq_assignment {c : ℝ} {k : ρ × A} {z} (h : (unitPaddedProduct (constantCopyRows ρ A c)).T k z ≠ 0) :
    z = paddedCopyRowAssignment c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := active_branch_ne_zero_elim h
    simp [constantCopyRows, HeckeAnalyticTransfer.up, sumCopyFamily] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem option_elim_zero_const {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem assemble_assignment_eta {L O Z K : Type} {X : L → Type} (x : ∀ v, CellLeg.reindexApproximation O Z K X v) :
    ∃ o b k y, x = CellLeg.assembleDistinguishedAssignment o b k y :=
  ⟨_, _, _, _, funext fun v => by cases v <;> rfl⟩

variable (s c : ℝ) (a : ι → HeckeAnalyticTransfer A) (v : Matrix ρ ι ℚ)

/-- Embeds a spectral matrix assignment into the transfer pairing by adjoining its copy row assignment and column tag. -/
def spectralMatrixPairingAssignment (i : ι) (k : ρ × A) (x : ∀ l, (paddedSpectralCoordinates a).X l) :
    ∀ l, (projectiveLineRepresentative s (constantCopyRows ρ A c) a v).X l :=
  Sum.rec (paddedCopyRowAssignment c k) (Option.rec i x)

theorem matrix_pairing_tensor_factorization (i k x) :
    (projectiveLineRepresentative s (constantCopyRows ρ A c) a v).T (spectralMatrixPairingAssignment s c a v i k x) = (spectralTransferMatrix a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (unitPaddedProduct (constantCopyRows ρ A c)).T β (fun l => spectralMatrixPairingAssignment s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (padded_copy_row_assignment_injective c (a₁ := k) (padded_copy_row_support_eq_assignment h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [padded_copy_row_tensor_eq_one, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ hSideCondition
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => hSideCondition (by rw [e])
      simp [this]
    · have : (unitPaddedProduct a).T (j, ω) (fun l => spectralMatrixPairingAssignment s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem matrix_pairing_support_mem_embedding (z) (h : (projectiveLineRepresentative s (constantCopyRows ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = spectralMatrixPairingAssignment s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := padded_copy_row_support_eq_assignment (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem total_weight_spectral_matrix_embedding (i k x) : (projectiveLineRepresentative s (constantCopyRows ρ A c) a v).integratedStepPenalty (spectralMatrixPairingAssignment s c a v i k x) =
    c + ((a i).weightOffset + ∑ l, (paddedSpectralCoordinates a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [WeightedTensor.integratedStepPenalty]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [projectiveLineRepresentative, contractTransfers, WeightedTensor.up, unitPaddedProduct, constantCopyRows, HeckeAnalyticTransfer.up, sumCopyFamily, spectralMatrixPairingAssignment]
  erw [Finset.sum_eq_zero fun p _ => option_elim_zero_const (paddedCopyRowAssignment c k (some p))]
  ring

/-- Pairing against zero-offset copy rows equals the diagonal spectral value times the alphabet normalization. -/
theorem exp_matrix_pairing_eq_spectral (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (projectiveLineRepresentative s (constantCopyRows ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (spectralTransferMatrix a v).ex F s s G := by
  have hi := mutual_reduction_of_local_embedding (a := ((spectralTransferMatrix a v).toSpectralWeightedTensor s s).up (-(s * Real.log (Fintype.card A))))
    (b := projectiveLineRepresentative s (constantCopyRows ρ A c) a v) (fun x => spectralMatrixPairingAssignment s c a v (x .o) (x .t) fun l => x (.branchPlace l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (WeightedTensor.IsTensorReducible.exp_valuation_le F hi.1 hG) (WeightedTensor.IsTensorReducible.exp_valuation_le F hi.2 hG), WeightedTensor.exp_channel_up]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [projectiveLineRepresentative, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.unitPaddedProduct, constantCopyRows, HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.sumCopyFamily, SlotExpansionData.toPlaceEmbedding]
        rfl)
      show paddedCopyRowAssignment c (x₁ .t) l = paddedCopyRowAssignment c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [projectiveLineRepresentative, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.unitPaddedProduct, SlotExpansionData.toPlaceEmbedding])
    · exact hx (.branchPlace p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact padded_copy_row_assignment_injective c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (matrix_pairing_tensor_factorization s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := matrix_pairing_support_mem_embedding s c a v x' hx'
    exact ⟨CellLeg.assembleDistinguishedAssignment i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ := assemble_assignment_eta x
    show _ = (projectiveLineRepresentative s (constantCopyRows ρ A c) a v).integratedStepPenalty (spectralMatrixPairingAssignment s c a v i k y)
    rw [total_weight_spectral_matrix_embedding]
    have hu : (((spectralTransferMatrix a v).toSpectralWeightedTensor s s).up (-(s * Real.log (Fintype.card A)))).integratedStepPenalty
        (CellLeg.assembleDistinguishedAssignment i b k y) =
          ((spectralTransferMatrix a v).toSpectralWeightedTensor s s).integratedStepPenalty (CellLeg.assembleDistinguishedAssignment i b k y) - s * Real.log (Fintype.card A) := by
      simp only [WeightedTensor.integratedStepPenalty, WeightedTensor.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, HasCardinalityPowerBound.total_weight_spectral_tensor, hc]
    ring

/-- Appends an identity block to the output index of the spectral realization of a transfer matrix. -/
@[reducible] def adjoinSpectralIdentity : HasCardinalityPowerBound (paddedSpectralCoordinates a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (spectralTransferMatrix a v).T (HasCardinalityPowerBound.unitIntervalQuotient (paddedSpectralCoordinates a) (ρ × A)).T
  w := Sum.elim (spectralTransferMatrix a v).w fun _ => 0

theorem spectral_identity_reduces_to_adjoined : (HasCardinalityPowerBound.unitIntervalQuotient (paddedSpectralCoordinates a) (ρ × A)).SpectralResolution (adjoinSpectralIdentity a v) :=
  HasCardinalityPowerBound.SpectralResolution.spectral_resolution_of_reindex Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem restrict_adjoined_identity_left : (adjoinSpectralIdentity a v).subtractProfiles .inl = spectralTransferMatrix a v := rfl

/-- Extends the column family by a copy transfer on each new row index. -/
def appendCopyColumns (ρ : Type) (a : ι → HeckeAnalyticTransfer A) : ι ⊕ ρ → HeckeAnalyticTransfer A := Sum.elim a (constantCopyRows ρ A 0)

open Classical in
/-- Extends an ordinary spectral assignment to the enlarged column family, filling new copy coordinates according to the selected block. -/
def extendSpectralIdentityAssignment (o : ι ⊕ ρ × A) (x : ∀ l, (paddedSpectralCoordinates a).X l) : ∀ l, (paddedSpectralCoordinates (appendCopyColumns ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem active_branch_value_under_append (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    WeightedTensor.applySpecializationData (X := fun i => (a i).X) i T x =
      WeightedTensor.applySpecializationData (X := fun j => (appendCopyColumns ρ a j).X) (.inl i) T (extendSpectralIdentityAssignment a (.inl i) x) := by
  unfold WeightedTensor.applySpecializationData
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem active_copy_row_coefficient (k : ρ × A) (ω : A) (x) :
    WeightedTensor.applySpecializationData (X := fun j => (appendCopyColumns ρ a j).X) (.inr k.1) ((sumCopyFamily A).T ω)
        (extendSpectralIdentityAssignment a (.inr k) x) =
      if k.2 = ω ∧ x = (paddedSpectralCoordinates a).blank then 1 else 0 := by
  by_cases hx : x = (paddedSpectralCoordinates a).blank
  · subst hx
    refine (specialization_apply_eq_reindexed_action (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [sumCopyFamily]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (active_branch_ne_zero_elim h).1 (.inl i) l Sum.inl_ne_inr)

theorem sum_weight_extend_spectral_assignment (o : ι ⊕ ρ × A) (x) :
    ∑ l, (paddedSpectralCoordinates (appendCopyColumns ρ a)).wt l (extendSpectralIdentityAssignment a o x l) = ∑ l, (paddedSpectralCoordinates a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [extendSpectralIdentityAssignment, appendCopyColumns, constantCopyRows, HeckeAnalyticTransfer.up, sumCopyFamily, option_elim_zero_const]
  rfl

/-- The spectral tensor with an adjoined identity reduces to the spectral realization of the matrix with identity columns appended. -/
theorem adjoined_identity_reduces_to_from_cols [DecidableEq ρ] (h : ℝ) :
    ((adjoinSpectralIdentity a v).toSpectralWeightedTensor h s).IsTensorReducible ((spectralTransferMatrix (appendCopyColumns ρ a) (Matrix.fromCols v 1)).toSpectralWeightedTensor h s) := by
  refine reduction_chain_of_local_pullback (fun x => CellLeg.assembleDistinguishedAssignment (Sum.map id Prod.fst (x .o)) () (x .t)
    (extendSpectralIdentityAssignment a (x .o) fun l => x (.branchPlace l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.branchPlace ⟨j, l⟩) rfl
    · exact congrArg (fun o => extendSpectralIdentityAssignment a o (fun l => x₁ (.branchPlace l)) ⟨.inr r, l⟩)
        (hx .o (by simp [SlotExpansionData.toPlaceEmbedding, appendCopyColumns, constantCopyRows, HeckeAnalyticTransfer.up, sumCopyFamily]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ := assemble_assignment_eta x
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, active_branch_value_under_append (ρ := ρ)]
      rfl
    · show (HasCardinalityPowerBound.unitIntervalQuotient (paddedSpectralCoordinates a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          WeightedTensor.applySpecializationData (X := fun j => (appendCopyColumns ρ a j).X) (.inr k'.1) ((sumCopyFamily A).T k.2)
            (extendSpectralIdentityAssignment a (.inr k') y)
      rw [Matrix.one_apply, active_copy_row_coefficient]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2 <;> by_cases hy : y = (paddedSpectralCoordinates a).blank <;> simp [h1, h2, hy, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ := assemble_assignment_eta x
    apply le_of_eq
    erw [HasCardinalityPowerBound.total_weight_spectral_tensor, HasCardinalityPowerBound.total_weight_spectral_tensor, sum_weight_extend_spectral_assignment]
    rcases o with i | k'
    · rfl
    · simp [appendCopyColumns, constantCopyRows, HeckeAnalyticTransfer.up, sumCopyFamily, CellLeg.assembleDistinguishedAssignment]

end Shukta.TensorValuations.SpectralTensorComparison
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison
open Real

def bound (h s L p : ℝ) (n : ℕ) (R G bs lowerScaleValue : ℝ) : ℝ :=
  (HasCardinalityPowerBound.transferWidthBound R G ^ 2) ^ (n + 1) * (exp (h * log (n + 1) / G) *
    (bs ^ (s / G) + exp (h * log p / G) * exp ((s - h) * L / G)) +
      2 * (lowerScaleValue ^ (h / G) * exp ((s - h) * L / G)))

/-- A bound on adjoining identity columns yields the stated spectral replication estimate for the original transfer matrix. -/
theorem replication_bound_of_identity_extension (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    [Nonempty A] [Nonempty ρ] (a : ι → HeckeAnalyticTransfer A) (v : Matrix ρ ι ℚ) {h s R G p : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hR : 0 ≤ R) (ha : ∀ i, (a i).placeRadius ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p)
    {a' : ι ⊕ ρ → HeckeAnalyticTransfer A} (ha' : ∀ j, (appendCopyColumns ρ a j).IsTensorReducible (a' j))
    (hY : (projectiveLineRepresentative h (constantCopyRows ρ A 0) a' (Matrix.fromCols v 1)).ex F h ≤
      (projectiveLineRepresentative h (constantCopyRows ρ A 0) a v).ex F h + p)
    (n : ℕ) :
    exp (h * log (n + 1) / G) * exp (s * log (Fintype.card ρ) / G) ≤
      bound h s (log (Fintype.card ρ)) p n R G ((projectiveLineRepresentative s (constantCopyRows ρ A 0) a v).ex F s)
        ((projectiveLineRepresentative h (constantCopyRows ρ A 0) a v).ex F h) := by
  have hRequiredSideCondition : 0 < G := by nlinarith [Real.pi_pos]
  have statusFlagWeight : ∀ t, 0 < t → (spectralTransferMatrix a v).ex F h t G = exp (t * log (Fintype.card A) / G) *
      (projectiveLineRepresentative t (constantCopyRows ρ A 0) a v).ex F t ^ (t / G) := fun t ht => by
    rw [exp_matrix_pairing_eq_spectral t a v F rfl ht, le_antisymm (HasCardinalityPowerBound.exp_spectral_independent_of_second_slot F _ h t t hRequiredSideCondition)
      (HasCardinalityPowerBound.exp_spectral_independent_of_second_slot F _ t h t hRequiredSideCondition)]
    simp only [HasCardinalityPowerBound.ex]
    rw [WeightedTensor.exp_channel_eq_rpow F ht hRequiredSideCondition, Real.mul_rpow (Real.exp_pos _).le (WeightedTensor.exp_channel_nonneg _ _ _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    have : t * log (Fintype.card A) / G + -(t * log (Fintype.card A)) / t * (t / G) = 0 :=
      by field_simp; ring
    rw [this, Real.exp_zero, one_mul]
  have hg : (adjoinSpectralIdentity a v).ex F h h h ≤ ((adjoinSpectralIdentity a v).subtractProfiles .inl).ex F h h h +
      exp (h * (log p + log (Fintype.card A)) / h) := by
    have alphabet_auxiliary_instance := (matrix_pairing_reduction_chain (s := h) (b := constantCopyRows ρ A 0) (fun k => HeckeAnalyticTransfer.IsTensorReducible.reductionChain_refl _) ha'
      (Matrix.fromCols v 1)).exp_valuation_le F hh
    rw [exp_matrix_pairing_eq_spectral h _ _ F rfl hh, exp_matrix_pairing_eq_spectral h _ _ F rfl hh] at alphabet_auxiliary_instance hY
    have e1 : exp (-(h * log (Fintype.card A)) / h) *
        exp (h * (log p + log (Fintype.card A)) / h) = p := by
      rw [← Real.exp_add, neg_div, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne',
        add_comm (log p), neg_add_cancel_left, Real.exp_log hp]
    refine ((adjoined_identity_reduces_to_from_cols h a v h).exp_valuation_le F hh).trans (le_of_mul_le_mul_left ?_
      (Real.exp_pos (-(h * log (Fintype.card A)) / h)))
    rw [mul_add, e1]
    exact alphabet_auxiliary_instance.trans hY
  have st := HasCardinalityPowerBound.identityRankArrow (spectral_identity_reduces_to_adjoined a v) hg hh hs hR
    (fun l => ((a l.1).place_norm_le_radius l.2).trans (ha l.1)) hG n
  rw [restrict_adjoined_identity_left, Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    statusFlagWeight s (hh.trans_le hs), statusFlagWeight h hh] at st
  unfold bound
  generalize log (Fintype.card A : ℝ) = Λ at st
  have h4 : exp (s * Λ / G) = exp (h * Λ / G) * exp ((s - h) * Λ / G) := by
    rw [← Real.exp_add]; ring_nf
  simp only [mul_add, add_div, Real.exp_add, h4] at st
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < exp (h * Λ / G) *
    exp ((s - h) * Λ / G))
  convert st using 1 <;> ring

theorem tendsto_corrected_dist_to_cnbound {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ)
    (n : ℕ) {R G bs lowerScaleValue : S → ℝ} {largerScaleLimit lowerScaleLimit : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s))
    (hbs : Tendsto bs 𝒰 (𝓝 largerScaleLimit)) (hRemainingWitnessProperty : Tendsto lowerScaleValue 𝒰 (𝓝 lowerScaleLimit)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (lowerScaleValue σ)) 𝒰
      (𝓝 (bound h s L p n 0 s largerScaleLimit lowerScaleLimit)) := by
  have e : ∀ x : ℝ, Tendsto (fun σ => x / G σ) 𝒰 (𝓝 (x / s)) := fun x =>
    tendsto_const_nhds.div hG hs.ne'
  exact ((((hR.const_mul Real.pi).mul_const (log 2)).div hG hs.ne').rexp.pow 2 |>.pow _).mul
    (((e _).rexp.mul ((hbs.rpow (e s) (.inr (div_pos hs hs))).add ((e _).rexp.mul (e _).rexp))).add
      (((hRemainingWitnessProperty.rpow (e h) (.inr (div_pos hh hs))).mul (e _).rexp).const_mul 2))

/-- The limiting replication inequalities give a cardinality bound by the larger-scale value plus a power of the extension cost. -/
theorem card_le_of_all_replication_bounds {h s ϱ p largerScaleLimit lowerScaleLimit : ℝ} (hh : 0 < h) (hs : 0 < s) (hShiftNonneg : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, exp (h * log (n + 1) / s) * exp (s * log ϱ / s) ≤
      bound h s (log ϱ) p n 0 s largerScaleLimit lowerScaleLimit) : ϱ ≤ largerScaleLimit + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ x, exp (x * log y / s) = y ^ (x / s) := fun hy x => by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have q : (s - h) / s = 1 - h / s := by field_simp
  by_contra hlt
  have X : Tendsto (fun n : ℕ => exp (h * log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <| ((Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hh
      |>.atTop_div_const hs)
  obtain ⟨n, hn⟩ := ((X.atTop_mul_const (sub_pos.2 (not_le.1 hlt))).eventually_gt_atTop
    (2 * (lowerScaleLimit ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  have := H n
  simp only [bound, HasCardinalityPowerBound.transferWidthBound, mul_zero, zero_mul, zero_div, Real.exp_zero, one_pow, one_mul, k hShiftNonneg,
    k hp, div_self hs.ne', Real.rpow_one, q] at this
  linarith

theorem le_rpow_of_forall_gt {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) :
    x ≤ y + c * D ^ e :=
  ge_of_tendsto ((((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add
    y).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] D) _)
    (eventually_nhdsWithin_of_forall fun p hp => H p hp)

end Shukta.TensorValuations.SpectralTensorComparison
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

open SpectralTensorComparison in
/-- Two scales of transfer limits bound the row cardinality by the rescaled matrix value and a power of the identity-column increment. -/
theorem card_le_of_transfer_limits (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)] (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)}
    (hu : HasVanishingPlaceRadius 𝒰 u) {c₀ : C} (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).IsCopyFamilyEquivalent) {h s : ℝ} (hh : 0 < h) (hs : h < s)
    {hTailSuppRec reduceIntVariable : TaggedMatrixValue C Unit} (lowerScaleLimitWitness : IsMatrixTransferLimit F 𝒰 h u (fun _ σ => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ)) hTailSuppRec)
    (hIndexedEvaluation : IsMatrixTransferLimit F 𝒰 s u (fun _ σ => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ)) reduceIntVariable)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ reduceIntVariable.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((hTailSuppRec.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          hTailSuppRec.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 : 0 < s := hh.trans hs
  have hD := hTailSuppRec.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
    (Matrix.fromRows 1 0) (by rintro (i | i) j hq <;> simp_all [Matrix.one_apply])
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hD
  cases isEmpty_or_nonempty ρ
  · simp [Real.zero_rpow (sub_pos.2 ((div_lt_one hs0).2 hs)).ne']
  refine le_rpow_of_forall_gt (div_pos hh hs0) fun p hp => ?_
  have hp0 : 0 < p := (sub_nonneg.2 (NNReal.coe_le_coe.2 hD)).trans_lt hp
  refine card_le_of_all_replication_bounds (lowerScaleLimit := hTailSuppRec.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0
    (Nat.cast_pos.2 Fintype.card_pos) hp0 fun n => ?_
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).placeRadius) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i _ => hu (a i).c
  have hG := (hR.const_mul Real.pi).const_add s
  rw [mul_zero, add_zero] at hG
  have baseScaleDatum := lowerScaleLimitWitness (fun _ : ρ => ⟨(), 0⟩) a v
  have hConstantInputLowerScaleLimit := lowerScaleLimitWitness (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have IndicatorTermIndex := hIndexedEvaluation (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have e (x : ℝ) : s * (h / s * x) = h * x := by field_simp
  simp only [mul_zero, neg_zero, e] at baseScaleDatum hConstantInputLowerScaleLimit IndicatorTermIndex
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    ((tendsto_const_nhds.div hG hs0.ne').rexp)) (tendsto_corrected_dist_to_cnbound hh hs0 _ p n hR hG IndicatorTermIndex baseScaleDatum) ?_
  filter_upwards [hA, h₀, (hConstantInputLowerScaleLimit.sub baseScaleDatum).eventually (gt_mem_nhds hp)] with σ hA h₀ hY
  exact replication_bound_of_identity_extension F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => HeckeAnalyticTransfer.place_radius_nonneg _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).placeRadius) (fun i _ => HeckeAnalyticTransfer.place_radius_nonneg _)
      (mem_univ i))
    le_rfl hp0 (by rintro (i | i); exacts [HeckeAnalyticTransfer.IsTensorReducible.reductionChain_refl _, h₀.2.up (mul_zero h).ge])
    (sub_lt_iff_lt_add'.1 hY).le n

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.SmallScaleTransferLimits

/-- A convex real function bounded between zero and a constant on the positive unit interval has a finite right limit at zero. -/
theorem exists_right_limit_of_bounded_convex {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → HeckeAnalyticTransfer A) (β : κ → ℝ) (a : ι → HeckeAnalyticTransfer A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

/-- Forms the unit-separation matrix pairing after scaling both transfer families and applying the fixed signed tag shifts. -/
def scaledTaggedMatrixPairing (η : ℝ) : WeightedTensor :=
  projectiveLineRepresentative 1 (fun k => ((b k).scaleFiltration η).up (-β k)) (fun i => ((a i).scaleFiltration η).up (α i)) m

/-- Extracts the places of the scaled tagged matrix pairing. -/
def scaledTaggedMatrixPlaces (η : ℝ) : (projectiveLineRepresentative 1 b a m).V → EuclideanPlane := (scaledTaggedMatrixPairing b β a α m η).y

/-- Extracts the coordinate weights of the scaled tagged matrix pairing. -/
def scaledTaggedMatrixWeights (η : ℝ) : ∀ v, (projectiveLineRepresentative 1 b a m).X v → ℝ := (scaledTaggedMatrixPairing b β a α m η).wt


theorem scaled_matrix_places_affine (x y θ : ℝ) :
    scaledTaggedMatrixPlaces b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledTaggedMatrixPlaces b β a α m x + θ • scaledTaggedMatrixPlaces b β a α m y := by
  funext v
  change scaledTaggedMatrixPlaces b β a α m _ v = (1 - θ) • scaledTaggedMatrixPlaces b β a α m x v + θ • scaledTaggedMatrixPlaces b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [scaledTaggedMatrixPlaces, scaledTaggedMatrixPairing, projectiveLineRepresentative, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.unitPaddedProduct, HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.scaleFiltration, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem scaled_matrix_weights_affine (x y θ : ℝ) :
    scaledTaggedMatrixWeights b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledTaggedMatrixWeights b β a α m x + θ • scaledTaggedMatrixWeights b β a α m y := by
  funext v o
  change scaledTaggedMatrixWeights b β a α m _ v o = (1 - θ) * scaledTaggedMatrixWeights b β a α m x v o + θ * scaledTaggedMatrixWeights b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [scaledTaggedMatrixWeights, scaledTaggedMatrixPairing, projectiveLineRepresentative, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.unitPaddedProduct, HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.scaleFiltration, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The exponential value of the tagged matrix pairing is convex in the common scaling parameter. -/
theorem exp_scaled_tagged_pairing_convex (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (scaledTaggedMatrixPairing b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (scaledTaggedMatrixPairing b β a α m x).ex F 1 + θ * (scaledTaggedMatrixPairing b β a α m y).ex F 1 := by
  have h := WeightedTensor.exp_channel_log_convex F (projectiveLineRepresentative 1 b a m) (scaledTaggedMatrixPlaces b β a α m x) (scaledTaggedMatrixPlaces b β a α m y)
    (scaledTaggedMatrixWeights b β a α m x) (scaledTaggedMatrixWeights b β a α m y) (projectiveLineRepresentative 1 b a m).weightOffset (projectiveLineRepresentative 1 b a m).weightOffset hθ one_pos
  rw [← scaled_matrix_places_affine, ← scaled_matrix_weights_affine, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (WeightedTensor.exp_channel_nonneg ..)
    (WeightedTensor.exp_channel_nonneg ..) (sub_add_cancel 1 θ))

theorem exp_scaled_pairing_eq_unit_scale (hF : F.IsPlacementHomogeneous) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (projectiveLineRepresentative s (fun k => ((b k).scaleFiltration δ).up (-(s * β k)))
      (fun i => ((a i).scaleFiltration δ).up (s * α i)) m).ex F s =
      (scaledTaggedMatrixPairing b β a α m (δ / s)).ex F 1 := by
  have h := exp_matrix_pairing_scale F hF hs 1 1 (fun k => ((b k).scaleFiltration (δ / s)).up (-β k))
    (fun i => ((a i).scaleFiltration (δ / s)).up (α i)) m
  simp only [TransferSymmetries.scale_up_transfer, TransferSymmetries.scale_scale_eq_mul, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

/-- Pairwise exponential bounds and a common radius bound give an explicit upper bound for the scaled tagged matrix pairing. -/
theorem exp_scaled_tagged_pairing_le {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).placeRadius ≤ R)
    (ha : ∀ i, (a i).placeRadius ≤ R) (hB : ∀ k i, (commonRefinement 1 ((b k).scaleFiltration η) ((a i).scaleFiltration η)).ex F 1 ≤ B) :
    (scaledTaggedMatrixPairing b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [WeightedTensor.exp_channel_eq_rpow F hG one_pos, div_one]
  refine Real.rpow_le_rpow (WeightedTensor.exp_channel_nonneg ..) ((exp_matrix_pairing_le_of_radius F zero_le_one
    (fun k => ((b k).scaleFiltration η).up (-β k)) (fun i => ((a i).scaleFiltration η).up (α i)) m
    (fun k => (HeckeAnalyticTransfer.place_radius_scale _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (HeckeAnalyticTransfer.place_radius_nonneg _) hη.2).trans (hb k)))
    (fun i => (HeckeAnalyticTransfer.place_radius_scale _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (HeckeAnalyticTransfer.place_radius_nonneg _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← exp_unit_matrix_pairing, exp_matrix_pairing_shift_families, exp_unit_matrix_pairing, WeightedTensor.exp_channel_eq_rpow F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (WeightedTensor.exp_channel_nonneg ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end Shukta.TensorValuations.SmallScaleTransferLimits
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

variable {D S C R : Type}

private theorem tendsto_product_ultrafilter_of_iterated {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (reductionChain 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => eventually_product_ultrafilter_iff.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

/-- Scales each transfer at the second coordinate by the reciprocal of one plus the first coordinate. -/
def dampTransferAlongProduct {𝒜 : S → Type} (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (c : C) (z : ℕ × S) : HeckeAnalyticTransfer (𝒜 z.2) :=
  (u c z.2).scaleFiltration (1 / (z.1 + 1))

/-- Each member of the indexed family has eventually bounded place radius along the filter. -/
def HasEventuallyBoundedPlaceRadius (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).placeRadius ≤ B

/-- Every pair of transfer labels has a common eventual exponential upper bound across the positive unit interval of scales. -/
def HasUniformScaledPairBounds (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (commonRefinement 1 ((t k σ).scaleFiltration η) ((u c σ).scaleFiltration η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.IsPlacementHomogeneous) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)}

private theorem tendsto_reciprocal_succ_hyperfilter : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) natHyperfilter (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem HasEventuallyBoundedPlaceRadius.damped_family_has_vanishing_radius (h : HasEventuallyBoundedPlaceRadius (𝒱 : Filter S) u) :
    HasVanishingPlaceRadius (A := fun z : ℕ × S => 𝒜 z.2) (reductionChain natHyperfilter 𝒱 : Filter (ℕ × S)) (dampTransferAlongProduct u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (reductionChain natHyperfilter 𝒱) (𝓝 0) :=
    tendsto_product_ultrafilter_of_iterated (.of_forall fun _ => tendsto_const_nhds) tendsto_reciprocal_succ_hyperfilter
  refine squeeze_zero' (.of_forall fun z => HeckeAnalyticTransfer.place_radius_nonneg _) ?_ (by simpa using h0.const_mul B)
  refine eventually_product_ultrafilter_iff.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  simp only [dampTransferAlongProduct]
  rw [HeckeAnalyticTransfer.place_radius_scale _ (by positivity), one_div, mul_comm]
  gcongr

section scaledMatrixValues
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (SmallScaleTransferLimits.scaledTaggedMatrixPairing (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

/-- Uniform bounds for pairings and eventual radius bounds give a uniform eventual bound for each scaled tagged matrix pairing. -/
private theorem exists_eventual_scaled_matrix_bound (hu : HasEventuallyBoundedPlaceRadius 𝒱 u) (ht : HasEventuallyBoundedPlaceRadius 𝒱 t)
    (hb : HasUniformScaledPairBounds F 𝒱 u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, val F u t b a m η σ ≤ B := by
  choose B₁ hB₁ using fun i => hu (a i).c
  choose B₂ hB₂ using fun k => ht (b k).c
  choose B hB using fun p : κ × ι => hb (a p.2).c (b p.1).c
  obtain ⟨M₁, hM₁⟩ := Finite.exists_le B₁
  obtain ⟨M₂, hM₂⟩ := Finite.exists_le B₂
  obtain ⟨M, hM⟩ := Finite.exists_le B
  have hR := le_max_right 0 (max M₁ M₂)
  exact ⟨_, fun η hη => ((eventually_all.2 hB₁).and ((eventually_all.2 hB₂).and (eventually_all.2 fun p => hB p η hη))).mono fun σ h =>
    SmallScaleTransferLimits.exp_scaled_tagged_pairing_le F _ _ _ _ m hη (le_max_left _ _)
      (fun k => ((h.2.1 k).trans (hM₂ k)).trans ((le_max_right _ _).trans hR))
      (fun i => ((h.1 i).trans (hM₁ i)).trans ((le_max_left _ _).trans hR)) fun k i => (h.2.2 (k, i)).trans (hM (k, i))⟩

/-- The pointwise ultralimits of the scaled matrix values have a finite right limit as the scale tends to zero. -/
private theorem exists_scaled_matrix_right_limit (hu : HasEventuallyBoundedPlaceRadius 𝒱 u) (ht : HasEventuallyBoundedPlaceRadius 𝒱 t)
    (hb : HasUniformScaledPairBounds F 𝒱 u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := exists_eventual_scaled_matrix_bound b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => WeightedTensor.exp_channel_nonneg _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (realUltralimit 𝒱 (val F u t b a m η))) := fun η hη =>
    tendsto_real_ultralimit_of_bounded 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => realUltralimit 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact SmallScaleTransferLimits.exp_scaled_tagged_pairing_convex F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := SmallScaleTransferLimits.exists_right_limit_of_bounded_convex hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
/-- A tagged matrix pairing of the damped families admits a product-ultrafilter limit independent of its positive separation. -/
private theorem exists_common_scaled_transfer_limit (hu : HasEventuallyBoundedPlaceRadius 𝒱 u) (ht : HasEventuallyBoundedPlaceRadius 𝒱 t)
    (hb : HasUniformScaledPairBounds F 𝒱 u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (projectiveLineRepresentative s (fun k => (dampTransferAlongProduct t (b k).c z).up (-(s * (b k).h)))
        (fun i => (dampTransferAlongProduct u (a i).c z).up (s * (a i).h)) m).ex F s) (reductionChain natHyperfilter 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := exists_scaled_matrix_right_limit b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) natHyperfilter (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendsto_reciprocal_succ_hyperfilter.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine tendsto_product_ultrafilter_of_iterated ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (SmallScaleTransferLimits.exp_scaled_pairing_eq_unit_scale F _ _ _ _ m hF hs (1 / (n + 1))).symm

end scaledMatrixValues

include hF in
/-- Bounded radii and uniformly bounded scaled pairings yield a scalar-compatible common limit at every positive separation. -/
theorem exists_scale_independent_transfer_limit (hu : HasEventuallyBoundedPlaceRadius 𝒱 u) (hb : HasUniformScaledPairBounds F 𝒱 u t)
    (ht : HasEventuallyBoundedPlaceRadius 𝒱 t) : ∃ r : TaggedMatrixValue C R, r.IsScalarShiftCompat ∧ ∀ s > (0 : ℝ),
      IsMatrixTransferLimit F (A := fun z : ℕ × S => 𝒜 z.2) (reductionChain natHyperfilter 𝒱) s (dampTransferAlongProduct u) (dampTransferAlongProduct t)
        r := by
  obtain ⟨r, hr, hSubgradBound⟩ := exists_matrix_transfer_ultralimit F _ one_pos _ _ hu.damped_family_has_vanishing_radius
    ht.damped_family_has_vanishing_radius fun c k => (hb c k).imp fun B hB => eventually_product_ultrafilter_iff.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, hSubgradBound, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := exists_common_scaled_transfer_limit hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.AnalyticRankRealization

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {r r' : TaggedMatrixValue C R}

theorem transfer_limits_rank_eq [𝒰.NeBot] (h : IsMatrixTransferLimit F 𝒰 s u t r) (h' : IsMatrixTransferLimit F 𝒰 s u t r') {ι κ : Type}
    [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem transfer_limit_of_rank_agreement [𝒰.NeBot] (h : IsMatrixTransferLimit F 𝒰 s u t r) (h' : IsMatrixTransferLimit F 𝒰 s u t r')
    (h'' : IsMatrixTransferLimit F 𝒰 s' u t r') : IsMatrixTransferLimit F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [transfer_limits_rank_eq h h' b a m]
  exact h'' b a m
end unique

attribute [local irreducible] IsMatrixTransferLimit

structure ShuktaAnalyticData (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (c₀ : C) (r : TaggedMatrixValue C Unit) : Prop where
  nonempty : ∀ᶠ σ in 𝒱, Nonempty (𝒜 σ)
  placeRadius : HasEventuallyBoundedPlaceRadius 𝒱 u
  pairingTensor : HasUniformScaledPairBounds F 𝒱 u fun (_ : Unit) σ => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ)
  plain : ∀ᶠ σ in 𝒱, (u c₀ σ).IsCopyFamilyEquivalent
  matrix_transfer_limit : IsMatrixTransferLimit F (A := fun z : ℕ × S => 𝒜 z.2) (reductionChain natHyperfilter 𝒱) 1 (dampTransferAlongProduct u)
    (fun _ z => HeckeAnalyticTransfer.sumCopyFamily (𝒜 z.2)) r

section endpointBounds
variable {A B : Type} [Fintype A] [Fintype B]

theorem copy_family_place_radius_zero : (HeckeAnalyticTransfer.sumCopyFamily A).placeRadius = 0 := by
  simp [HeckeAnalyticTransfer.placeRadius, HeckeAnalyticTransfer.sumCopyFamily]


end endpointBounds

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {c₀ : C} {r : TaggedMatrixValue C Unit}

theorem exists_scalar_compatible_limit_rank (hF : F.IsPlacementHomogeneous) (hu : HasEventuallyBoundedPlaceRadius 𝒱 u)
    (hb : HasUniformScaledPairBounds F 𝒱 u fun (_ : Unit) σ => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ)) :
    ∃ r : TaggedMatrixValue C Unit, r.IsScalarShiftCompat ∧
      ∀ s > (0 : ℝ), IsMatrixTransferLimit F (A := fun z : ℕ × S => 𝒜 z.2) (reductionChain natHyperfilter 𝒱) s
        (dampTransferAlongProduct u) (fun _ z => HeckeAnalyticTransfer.sumCopyFamily (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := exists_scale_independent_transfer_limit hF hu hb
    (fun _ => ⟨0, .of_forall fun _ => copy_family_place_radius_zero.le⟩)
  exact ⟨r, hr, fun s hs => IsMatrixTransferLimit.congr F hs (h s hs)
    (fun _ => .of_forall fun _ => ⟨.reductionChain_refl _, .reductionChain_refl _⟩)
    fun _ => .of_forall fun _ => HeckeAnalyticTransfer.copy_equivalent_scale _⟩

namespace ShuktaAnalyticData
variable (hF : F.IsPlacementHomogeneous) (W : ShuktaAnalyticData F 𝒱 u c₀ r)
include W

include hF in
theorem is_transfer_limit_every_pos_scale {s : ℝ} (hs : 0 < s) :
    IsMatrixTransferLimit F (A := fun z : ℕ × S => 𝒜 z.2) (reductionChain natHyperfilter 𝒱) s
      (dampTransferAlongProduct u) (fun _ z => HeckeAnalyticTransfer.sumCopyFamily (𝒜 z.2)) r := by
  obtain ⟨_, _, h⟩ := exists_scalar_compatible_limit_rank hF W.placeRadius W.pairingTensor
  exact transfer_limit_of_rank_agreement W.matrix_transfer_limit (h 1 one_pos) (h s hs)

include hF in
theorem rank_uniform_column_height_shift {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C)
    (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', hr', h⟩ := exists_scalar_compatible_limit_rank hF W.placeRadius W.pairingTensor
  simpa [transfer_limits_rank_eq W.matrix_transfer_limit (h 1 one_pos), Function.comp_def, Tag.up] using hr'.col b (fun i => ⟨a i, 0⟩) m c

theorem eventually_nonempty_product_alphabet : ∀ᶠ z in (reductionChain natHyperfilter 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  eventually_product_ultrafilter_iff.2 (.of_forall fun _ => W.nonempty)

theorem eventually_damped_base_copy_equivalent : ∀ᶠ z in (reductionChain natHyperfilter 𝒱 : Filter (ℕ × S)), (dampTransferAlongProduct u c₀ z).IsCopyFamilyEquivalent :=
  eventually_product_ultrafilter_iff.2 <| .of_forall fun _ => W.plain.mono fun _ h => ⟨(h.1.scaleFiltration (by positivity)).trans (HeckeAnalyticTransfer.copy_equivalent_scale _).1, (HeckeAnalyticTransfer.copy_equivalent_scale _).2.trans (h.2.scaleFiltration (by positivity))⟩

theorem gaussian_scalar_value_eq : r.trivialObject ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (IsMatrixTransferLimit.trivialObject F W.matrix_transfer_limit c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.eventually_damped_base_copy_equivalent, W.eventually_nonempty_product_alphabet] with z hp hn
  exact (exp_copy_pairing_self F zero_le_one 1).symm.trans (le_antisymm
    (WeightedTensor.IsTensorReducible.exp_valuation_le F (pairing_reduction_chain (.reductionChain_refl _) hp.2) one_pos)
    (WeightedTensor.IsTensorReducible.exp_valuation_le F (pairing_reduction_chain (.reductionChain_refl _) hp.1) one_pos))

include hF in
/-- Scaling tag heights gives a rank at least the scale times the rank defect of adjoining identity columns. -/
theorem scaled_tag_rank_ge_identity_defect {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have hq : ∀ i i', Matrix.fromRows (1 : Matrix ι ι ℚ) (0 : Matrix ρ ι ℚ) i i' ≠ 0 →
      a i' ≤ Sum.elim a (fun _ : ρ => ⟨c₀, 0⟩) i := by
    rintro (i | i) i' h <;> simp [Matrix.one_apply] at h
    subst h
    exact le_rfl
  have hD : (r.N (fun _ : ρ => ⟨(), 0⟩) a v : ℝ) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) := by
    have h := r.col (fun _ : ρ => ⟨(), 0⟩) _ a (Matrix.fromCols v 1) _ hq
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at h
    exact_mod_cast h
  have hf := card_le_of_transfer_limits F W.eventually_nonempty_product_alphabet W.placeRadius.damped_family_has_vanishing_radius W.eventually_damped_base_copy_equivalent h0 h1 (W.is_transfer_limit_every_pos_scale hF h0)
    W.matrix_transfer_limit a v
  simp only [div_one] at hf
  have hm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) (sub_nonneg.2 hD) (sub_add_cancel 1 l)
  linarith

include hF in
theorem exists_induced_subquotient_map : ∃ r₂ : TaggedMatrixValue (C × C) Unit,
    ShuktaAnalyticData F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ) (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have hProductFamilyRadiusBound : HasEventuallyBoundedPlaceRadius 𝒱 fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.placeRadius c.1
    obtain ⟨B', hB'⟩ := W.placeRadius c.2
    exact ⟨max B B', (hB.and hB').mono fun _ h => (HeckeAnalyticTransfer.place_radius_mul _ _).trans_le (max_le_max h.1 h.2)⟩
  have hSlopeFamilyProperties : HasUniformScaledPairBounds F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.pairingTensor c.1 ()
    obtain ⟨B', hB'⟩ := W.pairingTensor c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    dsimp only
    rw [TransferSymmetries.scale_filtration_mul]
    refine (WeightedTensor.IsTensorReducible.exp_valuation_le F (pairing_reduction_chain ((HeckeAnalyticTransfer.copy_equivalent_mul (A := 𝒜 σ) (B := 𝒜 σ)).2.scaleFiltration hη.1.le)
      (.reductionChain_refl _)) one_pos).trans ?_
    rw [TransferSymmetries.scale_filtration_mul, exp_pairing_mul F]
    exact mul_le_mul h.1 h.2 (WeightedTensor.exp_channel_nonneg ..) ((WeightedTensor.exp_channel_nonneg ..).trans h.1)
  obtain ⟨r₂, -, hr₂⟩ := exists_scalar_compatible_limit_rank hF hProductFamilyRadiusBound hSlopeFamilyProperties
  refine ⟨r₂, ⟨W.nonempty.mono fun _ ⟨x⟩ => ⟨(x, x)⟩, hProductFamilyRadiusBound, hSlopeFamilyProperties,
    W.plain.mono fun _ h => ⟨(h.1.mul h.1).trans HeckeAnalyticTransfer.copy_equivalent_mul.1, HeckeAnalyticTransfer.copy_equivalent_mul.2.trans (h.2.mul h.2)⟩, hr₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have h₂ := IsMatrixTransferLimit.congr F one_pos (IsMatrixTransferLimit.pull F (hr₂ 1 one_pos) id fun _ : Unit × Unit => ())
    (u' := fun c z => (dampTransferAlongProduct u c.1 z).mul (dampTransferAlongProduct u c.2 z))
    (t' := fun _ z => (HeckeAnalyticTransfer.sumCopyFamily (𝒜 z.2)).mul (HeckeAnalyticTransfer.sumCopyFamily (𝒜 z.2)))
    (fun _ => .of_forall fun _ => by
      simp only [Function.comp_apply, id, dampTransferAlongProduct, TransferSymmetries.scale_filtration_mul]
      exact ⟨.reductionChain_refl _, .reductionChain_refl _⟩)
    fun _ => .of_forall fun z => ⟨(HeckeAnalyticTransfer.copy_equivalent_mul (A := 𝒜 z.2) (B := 𝒜 z.2)).2, HeckeAnalyticTransfer.copy_equivalent_mul.1⟩
  have hm := IsMatrixTransferLimit.mul F one_pos W.matrix_transfer_limit W.matrix_transfer_limit h₂ W.placeRadius.damped_family_has_vanishing_radius (fun _ => tendsto_const_nhds.congr fun _ => copy_family_place_radius_zero.symm) W.placeRadius.damped_family_has_vanishing_radius (fun _ => tendsto_const_nhds.congr fun _ => copy_family_place_radius_zero.symm)
    (W.eventually_nonempty_product_alphabet.mono fun _ h => ⟨h, h⟩) (fun _ => ⟨(), 0⟩) a v
    (fun _ => ⟨(), 0⟩) a' v'
  simp only [Tag.mul, add_zero] at hm ⊢
  exact hm
end ShuktaAnalyticData

end Shukta.TensorValuations.AnalyticRankRealization
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

/-- Adds the number of rows to the matrix rank and subtracts the rank after adjoining the tagged identity columns. -/
def identityColumnRankDefect {C : Type} (r : TaggedMatrixValue C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open AnalyticRankRealization in
/-- The product of the identity-column defects is bounded by the identity-column defect of the Kronecker pairing. -/
theorem mul_identity_defects_le_tensor_defect {C : Type} {r : TaggedMatrixValue C Unit} {r₂ : TaggedMatrixValue (C × C) Unit}
    {c₀ : C}
    (h₀ : r.trivialObject ⟨(), 0⟩ ⟨c₀, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    identityColumnRankDefect r c₀ a v ^ 2 ≤
      identityColumnRankDefect r₂ (c₀, c₀) (fun i : ι × ι => (a i.1).mul (a i.2))
      (Matrix.kroneckerMap (· * ·) v v) := by
  obtain ⟨Z⟩ := r₂.nonempty_matrix_value_realization
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C) w',
      realRelativeRank Z.M.toRelativeRankSubspaceSystem (SubspaceSystem.Sub.pow (ρ × ρ) (Z.K ⟨(), 0⟩)) (matrixWithIdentityFactor Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [matrixWithIdentityFactor, matrix_span_real_rank_eq]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C) (w' : Matrix ρ κ' ℚ),
      realRelativeRank Z.M.toRelativeRankSubspaceSystem (SubspaceSystem.Sub.pow (ρ × ρ) (Z.K ⟨(), 0⟩))
        (matrixWithIdentityFactor Z ⟨(), 0⟩ a v b' w' ⊓
          matrixWithIdentityFactor Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) 1 b' w') =
        identityColumnRankDefect r c₀ a v * r.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (matrixWithIdentityFactor Z ⟨(), 0⟩ a v b' w' ⊔
        matrixWithIdentityFactor Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) 1 b' w')
        (SubspaceSystem.Sub.pow (ρ × ρ) (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [kronecker_span_sup_left]; exact matrix_span_relative_rank_ne_top _ _ _ _
    rw [real_relative_rank_inf_eq_add_sub hT (base_power_le_kronecker_span _ _ _ _ _ _) (base_power_le_kronecker_span _ _ _ _ _ _) le_sup_left
      le_sup_right, kronecker_span_sup_left, hK, hK, hK, constant_identity_rank_eq_card_mul r, h₀, identityColumnRankDefect]
    ring
  have hd : matrixWithIdentityFactor Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) 1 (fun _ : ρ => ⟨c₀, 0⟩)
      1 =
      matrixSupSubspace Z ⟨(), 0⟩ (fun _ : ρ × ρ => ⟨(c₀, c₀), 0⟩)
        (1 : Matrix (ρ × ρ) (ρ × ρ) ℚ) := by
    simp [matrixWithIdentityFactor, Tag.mul, Matrix.one_kronecker_one]
  have hSecondComponentCondition := hK (fun _ : ρ => ⟨c₀, 0⟩) 1 (fun _ : ρ => ⟨c₀, 0⟩)
    1
  rw [hd, matrix_span_real_rank_eq, constant_identity_rank_eq_card_mul r, h₀] at hSecondComponentCondition
  have h4 := four_subspace_intersection_rank_bound (M := Z.M.toRelativeRankSubspaceSystem) (base_power_le_kronecker_span Z ⟨(), 0⟩ a v a v)
    (base_power_le_kronecker_span Z ⟨(), 0⟩ a v (fun _ : ρ => ⟨c₀, 0⟩) 1)
    (base_power_le_kronecker_span Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) 1 a v)
    (base_power_le_kronecker_span Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) 1 (fun _ : ρ => ⟨c₀, 0⟩) 1)
    (by rw [kronecker_span_sup_right, kronecker_span_sup_right, kronecker_span_sup_left]; exact matrix_span_relative_rank_ne_top _ _ _ _)
  rw [hL, hL, kronecker_span_sup_right, kronecker_span_sup_right, hL, hd, matrixWithIdentityFactor, matrix_span_inf_real_rank, hSecondComponentCondition, constant_identity_rank_eq_card_mul r, h₀] at h4
  simp only [identityColumnRankDefect, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.IsPlacementHomogeneous) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

/-- Tensor powers give the scaled rank bound for every power of two of the identity-column defect. -/
private theorem identity_defect_power_le_scaled_rank (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)}
    {c₀ : C} {r : TaggedMatrixValue C Unit}, AnalyticRankRealization.ShuktaAnalyticData F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * identityColumnRankDefect r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k <;> intro C 𝒜 I u c₀ r W ι ρ J K L a v
  · simpa [identityColumnRankDefect] using W.scaled_tag_rank_ge_identity_defect hF h0 h1 a v
  rename_i k ih
  obtain ⟨r₂, W₂, hmul⟩ := W.exists_induced_subquotient_map hF
  rw [pow_succ', pow_mul, pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (mul_identity_defects_le_tensor_defect W.gaussian_scalar_value_eq hmul a v) _)
    h0.le).trans ((ih W₂ _ _).trans_eq ?_)
  rw [sq, ← NNReal.coe_mul, ← hmul]
  congr 3
  ext i <;> simp [Tag.mul, mul_add]
end powers

/-- The rank defect of adjoining the identity columns is bounded by the rank with contracted tag heights. -/
theorem identity_defect_le_scaled_tag_rank {F : Flat} (hF : F.IsPlacementHomogeneous) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)}
    (hu : HasEventuallyBoundedPlaceRadius (𝒱 : Filter S) u)
    (hb : HasUniformScaledPairBounds F (𝒱 : Filter S) u fun (_ : Unit) σ => HeckeAnalyticTransfer.sumCopyFamily (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).IsCopyFamilyEquivalent) {r : TaggedMatrixValue C Unit}
    (hr : IsMatrixTransferLimit F (A := fun z : ℕ × S => 𝒜 z.2) (reductionChain natHyperfilter 𝒱 : Filter (ℕ × S)) 1 (dampTransferAlongProduct u)
      (fun _ z => HeckeAnalyticTransfer.sumCopyFamily (𝒜 z.2)) r) (hc : ∀ c, r.IsColumnLabelDominated c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W := AnalyticRankRealization.ShuktaAnalyticData.mk hA hu hb h₀ hr
  have hle := AnalyticRankRealization.shifted_identity_extension_rank_bound r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) : identityColumnRankDefect r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, l * c⟩) v := by
    by_contra! hlt
    have hα := (NNReal.coe_nonneg _).trans_lt hlt
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
      (gt_mem_nhds hl.1)).exists
    simp only [Function.comp_apply, div_pow] at hk
    rw [div_lt_iff₀ (pow_pos hα _)] at hk
    have := identity_defect_power_le_scaled_rank hF hl.1 hl.2 k W (fun i => ⟨a i, c⟩) v
    dsimp only at this
    linarith
  have hN := W.rank_uniform_column_height_shift hF (fun _ : ρ => ⟨(), 0⟩) a v
  generalize (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v : ℝ) = hRowCountPos
    at hN hle ⊢
  simp only [identityColumnRankDefect, hN] at key
  rw [hN, AnalyticRankRealization.constant_identity_rank_eq_card_mul, W.gaussian_scalar_value_eq, mul_one] at hle
  have := ge_of_tendsto (((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * hRowCountPos).tendsto' 0 hRowCountPos (by simp)).mono_left
      nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.MirrorLimitRelations

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem reflect_vertical_involutive (p : EuclideanPlane) : reflectVertical (reflectVertical p) = p := by
  ext i; fin_cases i <;> simp [reflectVertical]

theorem reflect_vertical_smul (t : ℝ) (p : EuclideanPlane) : reflectVertical (t • p) = t • reflectVertical p := by
  ext i; fin_cases i <;> simp [reflectVertical]

theorem mirror_transfer_involutive (e : HeckeAnalyticTransfer A) : e.transpose_of_mirror.transpose_of_mirror = e := by
  cases e; simp [HeckeAnalyticTransfer.transpose_of_mirror, reflect_vertical_involutive]

theorem mirror_scale_transfer (e : HeckeAnalyticTransfer A) (t : ℝ) : (e.scaleFiltration t).transpose_of_mirror = e.transpose_of_mirror.scaleFiltration t := by
  unfold HeckeAnalyticTransfer.transpose_of_mirror HeckeAnalyticTransfer.scaleFiltration; congr 1; funext l; exact reflect_vertical_smul t _

theorem mirror_mul_transfer (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) : (e.mul f).transpose_of_mirror = e.transpose_of_mirror.mul f.transpose_of_mirror := by
  unfold HeckeAnalyticTransfer.transpose_of_mirror HeckeAnalyticTransfer.mul; congr 1; funext l; rcases l with l | l <;> rfl

theorem forward_point_twist_zero (e : HeckeAnalyticTransfer A) : e.up 0 = e := by
  cases e; simp [HeckeAnalyticTransfer.up]

theorem configuration_eqv_refl (e : HeckeAnalyticTransfer A) : e.Eqv e := ⟨.reductionChain_refl e, .reductionChain_refl e⟩

theorem configuration_eqv_symm {e e' : HeckeAnalyticTransfer A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem configuration_eqv_trans {e e' e'' : HeckeAnalyticTransfer A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem transfer_equivalent_up {e e' : HeckeAnalyticTransfer A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) :=
  ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem transfer_equivalent_mul {e e' : HeckeAnalyticTransfer A} {f f' : HeckeAnalyticTransfer B} (h : e.Eqv e') (h' : f.Eqv f') :
    (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem copy_equivalent_mirror {e : HeckeAnalyticTransfer A} (h : e.IsCopyFamilyEquivalent) : e.transpose_of_mirror.IsCopyFamilyEquivalent :=
  ⟨h.1.transpose_of_mirror.trans HeckeAnalyticTransfer.copy_family_mirror_equivalent.1, HeckeAnalyticTransfer.copy_family_mirror_equivalent.2.trans h.2.transpose_of_mirror⟩

theorem exp_pairing_eq_of_transfer_equiv (hG : 0 < G) {t t' u u' : HeckeAnalyticTransfer A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (commonRefinement s t u).ex F G = (commonRefinement s t' u').ex F G :=
  le_antisymm ((pairing_reduction_chain ht.1 hu.1).exp_valuation_le F hG) ((pairing_reduction_chain ht.2 hu.2).exp_valuation_le F hG)

theorem exp_matrix_eq_of_transfer_equiv (hG : 0 < G) {b b' : κ → HeckeAnalyticTransfer A} {a a' : ι → HeckeAnalyticTransfer A}
    (hb : ∀ k, (b k).Eqv (b' k)) (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s b a m).ex F G = (projectiveLineRepresentative s b' a' m).ex F G :=
  le_antisymm ((matrix_pairing_reduction_chain (fun k => (hb k).1) (fun i => (ha i).1) m).exp_valuation_le F hG)
    ((matrix_pairing_reduction_chain (fun k => (hb k).2) (fun i => (ha i).2) m).exp_valuation_le F hG)

theorem exp_mirrored_pairing_swap (hm : AreMirrorFlatValuations F F') (t u : HeckeAnalyticTransfer A) :
    (commonRefinement s t u.transpose_of_mirror).ex F G = (commonRefinement s u t.transpose_of_mirror).ex F' G := by
  rw [← exp_unit_matrix_pairing, ← exp_unit_matrix_pairing, exp_matrix_pairing_mirror_transpose hm]
  simp only [mirror_transfer_involutive, Matrix.transpose_one]

theorem exp_pairing_le_copy_of_nonpos_channel (hG : 0 < G) {τ : HeckeAnalyticTransfer A} (hτ : τ.valuationFiltrationPairingSum F ≤ 0) (u : HeckeAnalyticTransfer A) :
    (commonRefinement s τ u).ex F G ≤ (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) u).ex F G := by
  refine ((pairing_reduces_to_zero_pair_factor s τ u).exp_valuation_le F hG).trans ((WeightedTensor.exp_channel_mul F _ _).trans_le
    (mul_le_of_le_one_right (WeightedTensor.exp_channel_nonneg F G _) ?_))
  unfold WeightedTensor.ex
  split_ifs with h
  · exact zero_le_one
  · rw [WeightedTensor.channel_representative_shift F (commonRefinement 0 τ (HeckeAnalyticTransfer.sumCopyFamily A)) h]
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)

theorem tendsto_snd_product_ultrafilter {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (reductionChain 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  tendsto_iff_forall_eventually_mem.2 fun _ hs => eventually_product_ultrafilter_iff.2 (.of_forall fun _ => hs)

theorem hyperfilter_eventually_at_top : (natHyperfilter : Filter ℕ) ≤ atTop :=
  hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le

variable {C R : Type} (r : TaggedMatrixValue C R)

theorem mirror_rank_trivial_object (c : C) (k : R) : r.transpose_of_mirror.trivialObject ⟨c, 0⟩ ⟨k, 0⟩ = r.trivialObject ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp [OrderedMatrixValue.trivialObject, OrderedMatrixValue.transpose_mirror_matrix_value, Tag.negateInput, Function.comp_def]

end Shukta.TensorValuations.MirrorLimitRelations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.MirrorLimitRelations

/-- A supported filtration with positive spread together with its real threshold parameter. -/
abbrev PositiveSpreadFiltration (I : Finset BinaryIndex) : Type := {p : IndexedPartitionFiltration BinaryIndex × ℝ // IsSupportedValidFiltration I p.1 ∧ 0 < filtrationWindowNorm I p.1}
abbrev HasBoundedTranslationModel (I : Finset BinaryIndex) : Type := {x : IndexedPartitionFiltration BinaryIndex // IsSupportedValidFiltration I x} ⊕ PositiveSpreadFiltration I

open Classical in
def pairingComparisonKey (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : HasBoundedTranslationModel I :=
  .inl (if h : IsSupportedValidFiltration I x then ⟨x, h⟩ else ⟨IndexedPartitionFiltration.inducedConstruction, zero_filtration_supported_valid I⟩)

open Classical in
/-- Builds an amplification label for an admissible filtration of positive spread and returns the zero filtration label otherwise. -/
def amplifiedTransferLabel (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) (b : ℝ) : HasBoundedTranslationModel I :=
  if h : IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x then .inr ⟨(x, b), h⟩ else pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction

variable {F F' : Flat} {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex}

theorem amplified_label_eq_inr (hx : IsSupportedValidFiltration I x) (hσ : 0 < filtrationWindowNorm I x) (b : ℝ) :
    amplifiedTransferLabel I x b = .inr ⟨(x, b), hx, hσ⟩ := by
  rw [amplifiedTransferLabel, dif_pos ⟨hx, hσ⟩]

/-- Indexes amplification by a natural slack index, replication index, and discretization index. -/
abbrev AmplificationIndexTriple : Type := ℕ × ℕ × ℕ
/-- Takes the nested natural-number hyperfilters on the slack, replication, and discretization indices. -/
abbrev amplificationTripleUltrafilter : Ultrafilter AmplificationIndexTriple := reductionChain natHyperfilter (reductionChain natHyperfilter natHyperfilter)
/-- Adjoins a natural-number damping index to the triple amplification ultrafilter. -/
abbrev mirrorProductUltrafilter : Ultrafilter (ℕ × AmplificationIndexTriple) := reductionChain natHyperfilter amplificationTripleUltrafilter

theorem eventually_triple_index_of_nested {p : AmplificationIndexTriple → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ), p (n, Ξ, j)) :
    ∀ᶠ σ in (amplificationTripleUltrafilter : Filter AmplificationIndexTriple), p σ :=
  eventually_product_ultrafilter_iff.2 <| h.filter_mono hyperfilter_eventually_at_top |>.mono fun _ hn =>
    eventually_product_ultrafilter_iff.2 (hn.filter_mono hyperfilter_eventually_at_top)

theorem eventually_mirror_index_of_nested {p : ℕ × AmplificationIndexTriple → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (natHyperfilter : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)), p z :=
  eventually_product_ultrafilter_iff.2 (.of_forall fun m => eventually_triple_index_of_nested (h m))

theorem tendsto_triple_discretization_hyperfilter : Tendsto (fun σ : AmplificationIndexTriple => σ.2.2) amplificationTripleUltrafilter natHyperfilter :=
  (tendsto_snd_product_ultrafilter natHyperfilter natHyperfilter).comp (tendsto_snd_product_ultrafilter _ _)

theorem tendsto_mirror_discretization_hyperfilter : Tendsto (fun z : ℕ × AmplificationIndexTriple => z.2.2.2) mirrorProductUltrafilter natHyperfilter :=
  tendsto_triple_discretization_hyperfilter.comp (tendsto_snd_product_ultrafilter _ _)

theorem tendsto_triple_discretization_at_top : Tendsto (fun σ : AmplificationIndexTriple => σ.2.2) amplificationTripleUltrafilter atTop :=
  tendsto_triple_discretization_hyperfilter.mono_right hyperfilter_eventually_at_top

theorem tendsto_mirror_discretization_at_top : Tendsto (fun z : ℕ × AmplificationIndexTriple => z.2.2.2) mirrorProductUltrafilter atTop :=
  tendsto_mirror_discretization_hyperfilter.mono_right hyperfilter_eventually_at_top

theorem eventually_mirror_index_ge_support_card (I : Finset BinaryIndex) :
    ∀ᶠ z in (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)), #I ≤ z.2.2.2 :=
  tendsto_mirror_discretization_at_top.eventually_ge_atTop _

theorem reciprocal_succ_mem_ioc (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩

/-- Evaluates the centered amplified transfer using the slack, replication, and discretization entries of the index triple. -/
def amplificationAtTripleIndex (F : Flat) (I : Finset BinaryIndex) (p : PositiveSpreadFiltration I) (σ : AmplificationIndexTriple) : HeckeAnalyticTransfer (BalancedWindowWord I σ.2.2) :=
  centeredAmplifiedTransfer F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def reindexApproximation (F : Flat) (I : Finset BinaryIndex) : HasBoundedTranslationModel I → ∀ z : ℕ × AmplificationIndexTriple, HeckeAnalyticTransfer (BalancedWindowWord I z.2.2.2)
  | .inl y, z => filtrationTransfer I z.2.2.2 y
  | .inr p, z => dampTransferAlongProduct (amplificationAtTripleIndex F I) p z

/-- Reflects the transfer associated with a supported mirror-limit label to obtain the column family. -/
def mirrorColumnTransfer (F : Flat) (I : Finset BinaryIndex) (c : HasBoundedTranslationModel I) (z : ℕ × AmplificationIndexTriple) : HeckeAnalyticTransfer (BalancedWindowWord I z.2.2.2) :=
  (reindexApproximation F I c z).transpose_of_mirror

theorem mirror_row_plain_label_apply (hx : IsSupportedValidFiltration I x) (z : ℕ × AmplificationIndexTriple) : reindexApproximation F I (pairingComparisonKey I x) z = filtrationTransfer I z.2.2.2 x := by
  rw [pairingComparisonKey, dif_pos hx]; rfl

theorem mirror_column_plain_label_equiv (hx : IsSupportedValidFiltration I x) (z : ℕ × AmplificationIndexTriple) :
    (mirrorColumnTransfer F I (pairingComparisonKey I x) z).Eqv (filtrationTransfer I z.2.2.2 x) := by
  rw [mirrorColumnTransfer, mirror_row_plain_label_apply hx]; exact filtration_transfer_mirror_equivalent

theorem zero_filtration_tower_generated (z : ℕ × AmplificationIndexTriple) : (reindexApproximation F I (pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction) z).IsCopyFamilyEquivalent := by
  rw [mirror_row_plain_label_apply (zero_filtration_supported_valid I)]; exact zero_filtration_copy_equivalent

theorem mirror_row_zero_filtration_copy_equiv (z : ℕ × AmplificationIndexTriple) : (mirrorColumnTransfer F I (pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction) z).IsCopyFamilyEquivalent :=
  have h := mirror_column_plain_label_equiv (F := F) (zero_filtration_supported_valid I) z
  ⟨h.1.trans zero_filtration_copy_equivalent.1, zero_filtration_copy_equivalent.2.trans h.2⟩

theorem reflect_mirror_column_eq_row (c : HasBoundedTranslationModel I) (z : ℕ × AmplificationIndexTriple) : (mirrorColumnTransfer F I c z).transpose_of_mirror = reindexApproximation F I c z :=
  mirror_transfer_involutive _

theorem amplification_radius_eventually_bounded : HasEventuallyBoundedPlaceRadius (amplificationTripleUltrafilter : Filter AmplificationIndexTriple) (amplificationAtTripleIndex F I) := fun p =>
  ⟨3, eventually_triple_index_of_nested <| .of_forall fun n => .of_forall fun Ξ =>
    (eventually_amplified_place_radius_le (F := F) (I := I) (x := p.1.1) (b := p.1.2) (reciprocal_succ_mem_ioc n).1.le Ξ).filter_mono
      hyperfilter_eventually_at_top |>.mono fun _ hj => hj.trans (by linarith [(reciprocal_succ_mem_ioc n).2])⟩

theorem mirror_rows_have_vanishing_radius : HasVanishingPlaceRadius (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)) (reindexApproximation F I)
  | .inl y => (tendsto_filtration_transfer_place_radius I y).comp tendsto_mirror_discretization_at_top
  | .inr p => amplification_radius_eventually_bounded.damped_family_has_vanishing_radius p

theorem mirror_columns_have_vanishing_radius : HasVanishingPlaceRadius (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)) (mirrorColumnTransfer F I) := fun c =>
  (mirror_rows_have_vanishing_radius c).congr fun _ => (HeckeAnalyticTransfer.place_radius_mirror _).symm

theorem eventually_amplified_copy_channel_le_zero (hF : F.IsPlacementHomogeneous) (p : PositiveSpreadFiltration I) :
    ∀ᶠ z in (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)), (reindexApproximation F I (.inr p) z).valuationFiltrationPairingSum F ≤ 0 :=
  (eventually_mirror_index_ge_support_card I).mono fun z hz => (scaled_amplification_copy_channel_zero hF (reciprocal_succ_mem_ioc z.1).1.le _ hz).le

/-- Every row pairing is eventually bounded by a pairing using an admissible ordinary filtration row. -/
theorem eventually_row_pairing_le_filtration (hF : F.IsPlacementHomogeneous) (k : HasBoundedTranslationModel I) : ∃ y, IsSupportedValidFiltration I y ∧
    ∀ᶠ z in (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)),
    ∀ u, (commonRefinement 1 (reindexApproximation F I k z) u).ex F 1 ≤ (commonRefinement 1 (filtrationTransfer I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  exacts [⟨y, y.2, .of_forall fun _ _ => le_rfl⟩, ⟨_, zero_filtration_supported_valid I, (eventually_amplified_copy_channel_le_zero hF p).mono fun _ hz u => (exp_pairing_le_copy_of_nonpos_channel one_pos hz u).trans
      ((pairing_reduction_chain zero_filtration_copy_equivalent.2 (HeckeAnalyticTransfer.IsTensorReducible.reductionChain_refl u)).exp_valuation_le F one_pos)⟩]

/-- A mirrored column and an ordinary row of the supported transfer family have an eventually bounded exponential pairing. -/
theorem eventually_bounded_mirror_pairing (hm : AreMirrorFlatValuations F F') (hF : F.IsPlacementHomogeneous) (hF' : F'.IsPlacementHomogeneous) (c k : HasBoundedTranslationModel I) :
    ∃ B : ℝ, ∀ᶠ z in (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)),
    (commonRefinement 1 (reindexApproximation F I k z) (mirrorColumnTransfer F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := eventually_row_pairing_le_filtration hF k
  obtain ⟨y', hy', hc⟩ := eventually_row_pairing_le_filtration hF' c
  obtain ⟨B, hB⟩ := eventually_bounded_filtration_pairing F' hy hy' one_pos
  use B
  filter_upwards [hk, hc, tendsto_mirror_discretization_at_top.eventually hB] with z h1 h2 h3
  refine (h1 _).trans <| (exp_mirrored_pairing_swap hm (filtrationTransfer I z.2.2.2 y) (reindexApproximation F' I c z)).trans_le <|
    (h2 _).trans <| (exp_pairing_eq_of_transfer_equiv one_pos (configuration_eqv_refl _) filtration_transfer_mirror_equivalent).trans_le h3

abbrev IsMirrorLimitOnSupport (F F' : Flat) (I : Finset BinaryIndex) (r : TaggedMatrixValue (HasBoundedTranslationModel I) (HasBoundedTranslationModel I)) : Prop :=
  IsMatrixTransferLimit F (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)) 1 (mirrorColumnTransfer F' I) (reindexApproximation F I) r

/-- A flat valuation and its mirror admit a scalar-compatible matrix transfer limit on the prescribed support. -/
theorem exists_mirror_limit_on_support (hm : AreMirrorFlatValuations F F') (hF : F.IsPlacementHomogeneous) (hF' : F'.IsPlacementHomogeneous) (I : Finset BinaryIndex) :
    ∃ r, IsMirrorLimitOnSupport F F' I r ∧ r.IsScalarShiftCompat :=
  exists_matrix_transfer_ultralimit F mirrorProductUltrafilter one_pos _ _ mirror_columns_have_vanishing_radius mirror_rows_have_vanishing_radius (eventually_bounded_mirror_pairing hm hF hF')

theorem IsMirrorLimitOnSupport.transpose_of_mirror (hm : AreMirrorFlatValuations F F') {r : TaggedMatrixValue (HasBoundedTranslationModel I) (HasBoundedTranslationModel I)} (h : IsMirrorLimitOnSupport F F' I r) :
    IsMirrorLimitOnSupport F' F I r.transpose_of_mirror := by
  have h' : IsMatrixTransferLimit F' (mirrorProductUltrafilter : Filter (ℕ × AmplificationIndexTriple)) 1 (mirrorColumnTransfer F I) (fun c z => (mirrorColumnTransfer F' I c z).transpose_of_mirror)
    r.transpose_of_mirror := IsMatrixTransferLimit.transpose_of_mirror hm @h
  rwa [funext₂ reflect_mirror_column_eq_row] at h'

end Shukta.TensorValuations.MirrorLimitRelations
end
end
end

section
@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Shukta.TensorValuations.MirrorLimitRelations

variable {F F' : Flat} {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)}

theorem ray_origin_eq_base (x : IndexedPartitionFiltration BinaryIndex) : scaleFiltrationRay x 0 = IndexedPartitionFiltration.inducedConstruction := if_pos le_rfl

theorem filtration_spread_sq_eq_inner (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : filtrationWindowNorm I x ^ 2 = IndexedPartitionFiltration.filtrationInnerProd I x x :=
  Real.sq_sqrt (filtrationInnerProd_self_nonneg I x)

/-- The Gaussian formulas for the limit rank's one- and two-column evaluations imply Gaussian transfer limits. -/
theorem gaussian_transfer_limits_of_rank_values (h : IsFiltrationTransferLimit F r) (hx : IsSupportedValidFiltration I x)
    (one : ∀ y ≥ (0 : ℝ), r.trivialObject ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩ ⟨scaleFiltrationRay x y, 0⟩ = Real.exp (y ^ 2 * filtrationWindowNorm I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.sumRowMatrix (fun _ : Unit => ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩)
      (fun o : Bool => if o then ⟨scaleFiltrationRay x y, β⟩ else ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) = gaussianExpMaxMoment (y * filtrationWindowNorm I x) β 0) :
    HasGaussianTransferLimits F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun _ : Unit => ⟨scaleFiltrationRay x y, 0⟩) 1
      (fun _ => zero_filtration_supported_valid I) fun _ => hx.scaleFiltrationRay y).congr fun j => ?_
    simp only [neg_zero, forward_point_twist_zero, exp_unit_matrix_pairing]
    exact exp_pairing_eq_of_transfer_equiv one_pos zero_filtration_copy_equivalent (configuration_eqv_refl _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩)
      (fun o : Bool => if o then ⟨scaleFiltrationRay x y, β⟩ else ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun _ _ => 1)
      (fun _ => zero_filtration_supported_valid I) fun o => by cases o; exacts [zero_filtration_supported_valid I, hx.scaleFiltrationRay y]).congr
      fun j => exp_matrix_eq_of_transfer_equiv one_pos (fun _ => ?_) (fun o => ?_) _ <;> try cases o
    all_goals first | simpa [forward_point_twist_zero, HeckeAnalyticTransfer.IsCopyFamilyEquivalent] using zero_filtration_copy_equivalent | exact configuration_eqv_refl _

theorem gaussian_transfer_limits_of_gaussian_rank (hm : AreMirrorFlatValuations F F') (h : IsFiltrationTransferLimit F r) (h0 : HasGaussianFiltrationMatrixLaws r) (hx : IsSupportedValidFiltration I x) :
    HasGaussianTransferLimits F I x ∧ HasGaussianTransferLimits F' I x :=
  have e : HasGaussianRayModel r (fun _ : Bool => scaleFiltrationRay x) (fun _ : Bool => scaleFiltrationRay x) fun _ _ => IndexedPartitionFiltration.filtrationInnerProd I x x :=
    h0.chain I (fun _ => x) (fun _ => hx.1) hx.chain_compatible_self_of_supported
  have z := fun _ : Bool => ray_origin_eq_base x
  ⟨gaussian_transfer_limits_of_rank_values h hx (fun y hy => by rw [e.gaussian_scalar_value_eq z z true hy, filtration_spread_sq_eq_inner]; simp)
    fun y hy β => e.ones_value_two_columns_eq_gaussian z z true hy β 0,
  gaussian_transfer_limits_of_rank_values (h.transpose_of_mirror hm) hx
    (fun y hy => by rw [mirror_rank_trivial_object, e.gaussian_row_ray_scalar_value z z true hy, filtration_spread_sq_eq_inner]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.transpose_mirror_matrix_value _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.negateInput])
      (e.ones_value_two_rows_eq_gaussian z z true hy β 0)⟩

theorem gaussian_threshold_le_complement_neg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : scaledGaussianTail σ b ≤ 1 - scaledGaussianTail σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  unfold scaledGaussianTail
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by simp [Measure.real]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rw [eq_div_iff hσ.ne', mul_comm z]
  exact (show σ * z ≤ -b by linarith).lt_or_eq

end Shukta.TensorValuations.MirrorLimitRelations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.MirrorLimitRelations

variable {F F' : Flat} {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {r : TaggedMatrixValue (HasBoundedTranslationModel I) (HasBoundedTranslationModel I)}

/-- Shows that a limit kernel agrees with the base kernel r₀ on mapped tagged configurations. -/
theorem IsMirrorLimitOnSupport.eval_eq_base_kernel {r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (h : IsMirrorLimitOnSupport F F' I r)
    (h₀ : IsFiltrationTransferLimit F r₀) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex))
    (a : ι → Tag (IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c) (ha : ∀ i, IsSupportedValidFiltration I (a i).c) :
    r.N (Tag.map (pairingComparisonKey I) ∘ b) (Tag.map (pairingComparisonKey I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendsto_mirror_discretization_hyperfilter).congr fun z =>
    exp_matrix_eq_of_transfer_equiv one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, mirror_row_plain_label_apply (hb k), one_mul]
    exact configuration_eqv_refl _
  · simp only [Function.comp, Tag.map, one_mul]
    exact transfer_equivalent_up (configuration_eqv_symm (mirror_column_plain_label_equiv (ha i) z)) _

/-- Shows that every right-summand point .inr p is dominated by the base point under a limit kernel r. -/
theorem IsMirrorLimitOnSupport.dom_base_of_inr (hF : F.IsPlacementHomogeneous) (h : IsMirrorLimitOnSupport F F' I r) (p : PositiveSpreadFiltration I) :
    r.IsRowLabelDominated (.inr p) (pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction) :=
  IsMatrixTransferLimit.dom_base_of_inr F one_pos @h mirror_rows_have_vanishing_radius (.of_forall fun z => (zero_filtration_tower_generated z).2) (eventually_amplified_copy_channel_le_zero hF p)

/-- Shows convergence of the pairwise expectation functional to the limit kernel pair value. -/
theorem IsMirrorLimitOnSupport.tendsto_pair_expect (h : IsMirrorLimitOnSupport F F' I r) (p : PositiveSpreadFiltration I) (hx : IsSupportedValidFiltration I x) :
    Tendsto (fun z : ℕ × AmplificationIndexTriple => (commonRefinement 1 (reindexApproximation F I (.inr p) z) (filtrationTransfer I z.2.2.2 x)).ex F 1)
      mirrorProductUltrafilter (𝓝 (r.trivialObject ⟨.inr p, 0⟩ ⟨pairingComparisonKey I x, 0⟩)) :=
  (IsMatrixTransferLimit.trivialObject F @h _ _).congr fun z => exp_pairing_eq_of_transfer_equiv one_pos (configuration_eqv_refl _) (mirror_column_plain_label_equiv hx z)

theorem eventually_lt_rpow_one_add_inv {ϑ p : ℝ} (hp : p < ϑ) :
    ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have e : Tendsto (fun n : ℕ => ϑ ^ (1 + (1 / (n + 1) : ℝ))) atTop (𝓝 (ϑ ^ (1 : ℝ))) :=
    tendsto_const_nhds.rpow (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)) (Or.inr one_pos)
  exact (Real.rpow_one ϑ ▸ e).eventually_const_lt hp

theorem IsMirrorLimitOnSupport.target (hF : F.IsPlacementHomogeneous) (h : IsMirrorLimitOnSupport F F' I r) (hx : IsSupportedValidFiltration I x)
    (hσ : 0 < filtrationWindowNorm I x) (statusFlagWeight : HasGaussianTransferLimits F I x) (b : ℝ) :
    IsGaussianTargetCut r (pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction) (fun y => pairingComparisonKey I (scaleFiltrationRay x y)) (filtrationWindowNorm I x) b
      (amplifiedTransferLabel I x b) := by
  rw [amplified_label_eq_inr hx hσ]
  refine ⟨IsMirrorLimitOnSupport.dom_base_of_inr hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun q hq => le_of_tendsto
      (IsMirrorLimitOnSupport.tendsto_pair_expect @h _ (hx.scaleFiltrationRay y)) (eventually_mirror_index_of_nested fun m => .of_forall fun n =>
    eventually_amplified_scaled_pairing_le hF hx hσ statusFlagWeight (reciprocal_succ_mem_ioc n).1 (reciprocal_succ_mem_ioc m) hy hq),
    le_of_forall_lt_imp_le_of_dense fun q hq => ?_⟩
  rw [ray_origin_eq_base]
  refine ge_of_tendsto (IsMirrorLimitOnSupport.tendsto_pair_expect @h _ (zero_filtration_supported_valid I))
      (eventually_mirror_index_of_nested fun m => (eventually_lt_rpow_one_add_inv hq).mono fun n hn => ?_)
  filter_upwards [eventually_scaled_copy_pairing_ge hF hx hσ statusFlagWeight (reciprocal_succ_mem_ioc n).1 (reciprocal_succ_mem_ioc m) hn]
      with Ξ hOppositeFiltrations
  filter_upwards [hOppositeFiltrations] with j hj
  exact hj.trans_eq (exp_pairing_eq_of_transfer_equiv one_pos (configuration_eqv_refl _) (configuration_eqv_symm zero_filtration_copy_equivalent))

def mirrorTestFamily (F : Flat) (I : Finset BinaryIndex) : Option (PositiveSpreadFiltration I) → ∀ σ : AmplificationIndexTriple, HeckeAnalyticTransfer (BalancedWindowWord I σ.2.2)
  | none, _ => HeckeAnalyticTransfer.sumCopyFamily _
  | some p, σ => (amplificationAtTripleIndex F I p σ).transpose_of_mirror

/-- Embeds Option (PositiveSpreadFiltration I) into HasBoundedTranslationModel I by sending none to the base point and some p to .inr p. -/
def embedOptionPoint (I : Finset BinaryIndex) (o : Option (PositiveSpreadFiltration I)) : HasBoundedTranslationModel I := o.elim (pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction) .inr


/-- Shows uniform boundedness of the option-indexed family mirrorTestFamily F I along amplificationTripleUltrafilter. -/
theorem isBounded_option_family : HasEventuallyBoundedPlaceRadius (amplificationTripleUltrafilter : Filter AmplificationIndexTriple) (mirrorTestFamily F I)
  | none => ⟨0, .of_forall fun _ => by simp [mirrorTestFamily, HeckeAnalyticTransfer.placeRadius, HeckeAnalyticTransfer.sumCopyFamily]⟩
  | some p => by simpa only [mirrorTestFamily, HeckeAnalyticTransfer.place_radius_mirror] using amplification_radius_eventually_bounded p

/-- Establishes the pairwise boundedness property HasUniformScaledPairBounds for the option-indexed family on a mirror pair. -/
theorem pair_bounded_option_family (hm : AreMirrorFlatValuations F F') (hF' : F'.IsPlacementHomogeneous) :
    HasUniformScaledPairBounds F (amplificationTripleUltrafilter : Filter AmplificationIndexTriple) (mirrorTestFamily F' I)
      fun (_ : Unit) σ => HeckeAnalyticTransfer.sumCopyFamily (BalancedWindowWord I σ.2.2) := by
  intro c _
  refine ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_triple_discretization_at_top.eventually_ge_atTop #I] with σ hσ
  have := BalancedWindowWord.nonempty_of_construction hσ
  rcases c with _ | p
  · exact (exp_pairing_eq_of_transfer_equiv one_pos (HeckeAnalyticTransfer.copy_equivalent_scale η) (HeckeAnalyticTransfer.copy_equivalent_scale η)).trans_le
      (exp_copy_pairing_self F zero_le_one 1).le
  rw [mirrorTestFamily, ← mirror_scale_transfer, exp_mirrored_pairing_swap hm]
  exact (exp_pairing_le_copy_of_nonpos_channel one_pos (scaled_amplification_copy_channel_zero hF' hη.1.le _ hσ).le _).trans <| (exp_pairing_eq_of_transfer_equiv one_pos (configuration_eqv_refl _) (copy_equivalent_mirror (HeckeAnalyticTransfer.copy_equivalent_scale η))).trans_le
      (exp_copy_pairing_self F' zero_le_one 1).le

/-- Shows equivalence between evaluating the limit family at embedOptionPoint I c and the option-indexed family. -/
theorem eqv_option_family_eval (c : Option (PositiveSpreadFiltration I)) (z : ℕ × AmplificationIndexTriple) :
    (mirrorColumnTransfer F I (embedOptionPoint I c) z).Eqv (dampTransferAlongProduct (mirrorTestFamily F I) c z) := by
  rcases c with _ | p
  · exact configuration_eqv_trans (mirror_row_zero_filtration_copy_equiv z) (configuration_eqv_symm (HeckeAnalyticTransfer.copy_equivalent_scale _))
  rw [dampTransferAlongProduct, mirrorTestFamily, ← mirror_scale_transfer]; exact configuration_eqv_refl _

/-- Evaluates the limit kernel on a column-augmented matrix [v | 1] as (exp c - 1) * r.N ... + card ρ. -/
theorem IsMirrorLimitOnSupport.eval_fromCols_one_eq (hm : AreMirrorFlatValuations F F') (hF : F.IsPlacementHomogeneous) (hF' : F'.IsPlacementHomogeneous)
    (h : IsMirrorLimitOnSupport F F' I r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → HasBoundedTranslationModel I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, ∃ o, embedOptionPoint I o = a i) :
    (r.N (fun _ : ρ => ⟨pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction, 0⟩)
        (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun i => ⟨a i, 0⟩) v
        + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl := funext fun i => (ho i).symm
  let r' : TaggedMatrixValue (Option (PositiveSpreadFiltration I)) Unit :=
    r.pull (Tag.cellRepresentationData (embedOptionPoint I)) (Tag.cellRepresentationData fun _ => pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction)
  have hrk : IsMatrixTransferLimit F (A := fun z : ℕ × AmplificationIndexTriple => BalancedWindowWord I z.2.2.2) mirrorProductUltrafilter 1
      (dampTransferAlongProduct (mirrorTestFamily F' I)) (fun _ _ => HeckeAnalyticTransfer.sumCopyFamily _) r' :=
    IsMatrixTransferLimit.congr F one_pos (IsMatrixTransferLimit.pull F @h (embedOptionPoint I) fun _ : Unit => pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction)
      (fun c => .of_forall (eqv_option_family_eval c)) fun _ => .of_forall zero_filtration_tower_generated
  have below : ∀ c, r'.IsColumnLabelDominated c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.cellRepresentationData (embedOptionPoint I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨embedOptionPoint I c, t⟩ (Tag.map (embedOptionPoint I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [r', OrderedMatrixValue.pull, e]
      exact OrderedMatrixValue.IsRowLabelDominated.column_domination_of_mirrored_rows (IsMirrorLimitOnSupport.dom_base_of_inr hF' (IsMirrorLimitOnSupport.transpose_of_mirror hm @h) p) _ _ m t
  have pure := identity_defect_le_scaled_tag_rank hF ((tendsto_triple_discretization_at_top.eventually_ge_atTop #I).mono fun _ => BalancedWindowWord.nonempty_of_construction) isBounded_option_family (pair_bounded_option_family hm hF')
    (c₀ := none) (.of_forall fun _ => configuration_eqv_refl _) @hrk below o v hc
  simp only [r', OrderedMatrixValue.pull, Sum.comp_elim] at pure
  exact pure

/-- Shows that the base point and every point amplifiedTransferLabel I x (g b) lie in the image of embedOptionPoint. -/
theorem exists_embedOptionPoint_eq {c : HasBoundedTranslationModel I} {g : ℝ → ℝ}
    (h : c = pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction ∨ ∃ x b, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ c = amplifiedTransferLabel I x (g b)) :
    ∃ o, embedOptionPoint I o = c := by
  obtain rfl | ⟨x, b, hx, hσ, rfl⟩ := h
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (amplified_label_eq_inr hx hσ _).symm⟩

/-- Bundles a mirror pair of normalized flats (F, F') together with a regular limit kernel r₀. -/
structure MirrorKernelPackage (F F' : Flat) (r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) : Prop where
  mirror : AreMirrorFlatValuations F F'
  left_normalized : F.IsPlacementHomogeneous
  right_normalized : F'.IsPlacementHomogeneous
  is_limit_kernel : IsFiltrationTransferLimit F r₀
  is_regular_kernel : HasGaussianFiltrationMatrixLaws r₀

variable {r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)}

/-- Builds a local kernel extension on I from a MirrorKernelPackage and a symmetric limit kernel r. -/
def MirrorKernelPackage.toLocalKernelExt (S : MirrorKernelPackage F F' r₀) (h : IsMirrorLimitOnSupport F F' I r) (hs : r.IsScalarShiftCompat) :
    FiltrationCutExtension r₀ I where
  C := HasBoundedTranslationModel I
  R := HasBoundedTranslationModel I
  r := r
  pc := pairingComparisonKey I
  pr := pairingComparisonKey I
  sourceCutLabel x b := amplifiedTransferLabel I x (-b)
  sτ := amplifiedTransferLabel I
  scalar_shift_compat := hs
  agree := IsMirrorLimitOnSupport.eval_eq_base_kernel @h S.is_limit_kernel
  source x b hx hσ :=
    have h := IsMirrorLimitOnSupport.target S.right_normalized (IsMirrorLimitOnSupport.transpose_of_mirror S.mirror @h) hx hσ
      (gaussian_transfer_limits_of_gaussian_rank S.mirror S.is_limit_kernel S.is_regular_kernel hx).2 (-b)
    ⟨OrderedMatrixValue.IsRowLabelDominated.column_domination_of_mirrored_rows h.below, fun y hy => by simpa only [mirror_rank_trivial_object, mul_neg] using h.kill y hy,
      (gaussian_threshold_le_complement_neg hσ b).trans (h.mass.trans_eq (mirror_rank_trivial_object r _ _))⟩
  target x b hx hσ := IsMirrorLimitOnSupport.target S.left_normalized @h hx hσ (gaussian_transfer_limits_of_gaussian_rank S.mirror S.is_limit_kernel S.is_regular_kernel hx).1 b
  eval_fromCols_one_eq a v _ hc ha :=
    IsMirrorLimitOnSupport.eval_fromCols_one_eq S.mirror S.left_normalized S.right_normalized @h a v hc fun i => exists_embedOptionPoint_eq (ha i)
  eval_from_rows_one_eq b v _ hc hb := by
    have h := IsMirrorLimitOnSupport.eval_fromCols_one_eq S.mirror.symm S.right_normalized S.left_normalized
      (IsMirrorLimitOnSupport.transpose_of_mirror S.mirror @h) b v.transpose hc fun k => exists_embedOptionPoint_eq (g := id) (hb k)
    rw [r.transpose_mirror_matrix_value, r.transpose_mirror_matrix_value, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
      Matrix.transpose_one] at h
    simpa only [Function.comp_def, Tag.negateInput, neg_zero] using h

end Shukta.TensorValuations.MirrorLimitRelations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
namespace MirrorLimitRelations

variable {F F' : Flat} {I I' : Finset BinaryIndex} {r : TaggedMatrixValue (HasBoundedTranslationModel I × HasBoundedTranslationModel I') (HasBoundedTranslationModel I × HasBoundedTranslationModel I')}

abbrev IsProductMirrorLimit (F F' : Flat) (I I' : Finset BinaryIndex) (r : TaggedMatrixValue (HasBoundedTranslationModel I × HasBoundedTranslationModel I') (HasBoundedTranslationModel I × HasBoundedTranslationModel I')) :
    Prop :=
  IsMatrixTransferLimit F mirrorProductUltrafilter.1 1 (fun c z => (mirrorColumnTransfer F' I c.1 z).mul (mirrorColumnTransfer F' I' c.2 z))
    (fun k z => (reindexApproximation F I k.1 z).mul (reindexApproximation F I' k.2 z)) r

/-- Shows that the pointwise product of two bounded tensor families along a filter is bounded. -/
theorem isBounded_family_mul {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {u' : C' → ∀ σ, HeckeAnalyticTransfer (ℬ σ)} (h : HasVanishingPlaceRadius 𝒰 u) (h' : HasVanishingPlaceRadius 𝒰 u') :
    HasVanishingPlaceRadius 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [HeckeAnalyticTransfer.place_radius_mul, max_self] using (h c.1).max (h' c.2)

/-- Shows that transposing a product-limit kernel swaps a mirror pair of flats (F, F'). -/
theorem IsProductMirrorLimit.transpose_of_mirror (hm : AreMirrorFlatValuations F F') (h : IsProductMirrorLimit F F' I I' r) :
    IsProductMirrorLimit F' F I I' r.transpose_of_mirror := by
  intro ι κ _ _ b a m
  have h' := IsMatrixTransferLimit.transpose_of_mirror hm @h b a m
  simp only [mirror_mul_transfer, reflect_mirror_column_eq_row] at h'
  exact h'

/-- Proves dominance by the base point in the first factor of a product-limit kernel. -/
theorem IsProductMirrorLimit.dom_left_factor (hF : F.IsPlacementHomogeneous) (h : IsProductMirrorLimit F F' I I' r) {x : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x)
    (hs : 0 < filtrationWindowNorm I x) (b : ℝ) (k : HasBoundedTranslationModel I') :
    r.IsRowLabelDominated (amplifiedTransferLabel I x b, k) (pairingComparisonKey I IndexedPartitionFiltration.inducedConstruction, k) :=
  IsMatrixTransferLimit.dom_left_factor F one_pos @h mirror_rows_have_vanishing_radius (.of_forall fun z => (zero_filtration_tower_generated z).2)
    (by rw [amplified_label_eq_inr hx hs]; exact eventually_amplified_copy_channel_le_zero hF _) k

/-- Proves dominance by the base point in the second factor of a product-limit kernel. -/
theorem IsProductMirrorLimit.dom_right_factor (hF : F.IsPlacementHomogeneous) (h : IsProductMirrorLimit F F' I I' r) {x : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I' x)
    (hs : 0 < filtrationWindowNorm I' x) (b : ℝ) (k : HasBoundedTranslationModel I) :
    r.IsRowLabelDominated (k, amplifiedTransferLabel I' x b) (k, pairingComparisonKey I' IndexedPartitionFiltration.inducedConstruction) :=
  IsMatrixTransferLimit.dom_right_factor F one_pos @h mirror_rows_have_vanishing_radius (.of_forall fun z => (zero_filtration_tower_generated z).2)
    (by rw [amplified_label_eq_inr hx hs]; exact eventually_amplified_copy_channel_le_zero hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)}
  {a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)}

/-- Expectation of the matrix combination formed on the union index set I ∪ I' by adding paired coordinates. -/
def unionMatrixExpect (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex))
    (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (projectiveLineRepresentative 1 (fun k => (filtrationTransfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (filtrationTransfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

/-- Expectation of the matrix combination formed by multiplying separate tensors on I and I'. -/
def prodMatrixExpect (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex))
    (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (projectiveLineRepresentative 1 (fun k => ((filtrationTransfer I j (b k).c.1).mul (filtrationTransfer I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((filtrationTransfer I j (a i).c.1).mul (filtrationTransfer I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, IsSupportedValidFiltration I (b k).c.1 ∧ IsSupportedValidFiltration I' (b k).c.2)
  (ha : ∀ i, IsSupportedValidFiltration I (a i).c.1 ∧ IsSupportedValidFiltration I' (a i).c.2)
include hb ha

/-- Proves convergence of unionMatrixExpect to the base limit kernel r₀.N evaluated on coordinate sums. -/
theorem tendsto_unionMatrixExpect {r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (h₀ : IsFiltrationTransferLimit F r₀) :
    Tendsto (unionMatrixExpect F I I' b a m) natHyperfilter
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex => p.1.add p.2) ∘ b)
    (Tag.map (fun p : IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

/-- Proves convergence of prodMatrixExpect to the product-limit kernel r.N. -/
theorem IsProductMirrorLimit.tendsto_prodMatrixExpect (h : IsProductMirrorLimit F F' I I' r) :
    Tendsto (fun z : ℕ × AmplificationIndexTriple => prodMatrixExpect F I I' b a m z.2.2.2) mirrorProductUltrafilter
      (𝓝 (r.N (Tag.map (Prod.map (pairingComparisonKey I) (pairingComparisonKey I')) ∘ b)
        (Tag.map (Prod.map (pairingComparisonKey I) (pairingComparisonKey I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => exp_matrix_eq_of_transfer_equiv one_pos (fun k => ?_) (fun i => ?_) m <;>
    simp only [Function.comp, Tag.map, Prod.map, one_mul]
  · simp only [mirror_row_plain_label_apply (hb k).1, mirror_row_plain_label_apply (hb k).2]
    exact configuration_eqv_refl _
  · exact transfer_equivalent_up (transfer_equivalent_mul (mirror_column_plain_label_equiv (ha i).1 z) (mirror_column_plain_label_equiv (ha i).2 z)) _

end cover

/-- Constructs a disjoint product-coupling witness on disjoint finsets I and I' from a MirrorKernelPackage. -/
theorem MirrorKernelPackage.nonempty_disjoint_product_coupling {r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (S : MirrorKernelPackage F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (DisjointFiltrationProductModel r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := exists_mirror_limit_on_support S.mirror S.left_normalized S.right_normalized I
  obtain ⟨r₂, h₂, s₂⟩ := exists_mirror_limit_on_support S.mirror S.left_normalized S.right_normalized I'
  obtain ⟨r, h, s⟩ : ∃ r, IsProductMirrorLimit F F' I I' r ∧ r.IsScalarShiftCompat :=
    exists_matrix_transfer_ultralimit F mirrorProductUltrafilter one_pos _ _ (isBounded_family_mul mirror_columns_have_vanishing_radius mirror_columns_have_vanishing_radius)
      (isBounded_family_mul mirror_rows_have_vanishing_radius mirror_rows_have_vanishing_radius) fun c k => by
        obtain ⟨B, hB⟩ := eventually_bounded_mirror_pairing S.mirror S.left_normalized S.right_normalized c.1 k.1
        obtain ⟨B', hB'⟩ := eventually_bounded_mirror_pairing S.mirror S.left_normalized S.right_normalized c.2 k.2
        refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
        rw [exp_pairing_mul]
        exact mul_le_mul hz.1 hz.2 (WeightedTensor.exp_channel_nonneg ..) ((WeightedTensor.exp_channel_nonneg ..).trans hz.1)
  exact ⟨{
    A := S.toLocalKernelExt h₁ s₁
    B := S.toLocalKernelExt h₂ s₂
    r := r
    scalar_shift_compat := s
    mul := IsMatrixTransferLimit.mul F one_pos @h₁ @h₂ @h mirror_columns_have_vanishing_radius mirror_rows_have_vanishing_radius mirror_columns_have_vanishing_radius
      mirror_rows_have_vanishing_radius (((eventually_mirror_index_ge_support_card I).and (eventually_mirror_index_ge_support_card I')).mono fun _ h =>
      ⟨BalancedWindowWord.nonempty_of_construction h.1, BalancedWindowWord.nonempty_of_construction h.2⟩)
    agree := fun b a m hb ha => by
      have hX := h.tendsto_prodMatrixExpect m hb ha
      have hY := (tendsto_unionMatrixExpect m hb ha S.is_limit_kernel).comp tendsto_mirror_discretization_hyperfilter
      refine NNReal.eq (le_antisymm ?_ ?_) <;>
        refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun e he => ?_ <;>
        have E := tendsto_mirror_discretization_at_top.eventually (eventually_disjoint_add_product_compare F hd b a m hb ha he) <;>
        rw [mul_comm]
      · exact le_of_tendsto_of_tendsto hX (hY.const_mul e) (E.mono fun _ h => h.2)
      · exact le_of_tendsto_of_tendsto hY (hX.const_mul e) (E.mono fun _ h => h.1)
    source_left_factor_dominated := fun x b u hx hs => OrderedMatrixValue.IsRowLabelDominated.column_domination_of_mirrored_rows (IsProductMirrorLimit.dom_left_factor S.right_normalized (h.transpose_of_mirror S.mirror) hx hs (-b) u)
    source_right_factor_dominated := fun x b u hx hs => OrderedMatrixValue.IsRowLabelDominated.column_domination_of_mirrored_rows (IsProductMirrorLimit.dom_right_factor S.right_normalized (h.transpose_of_mirror S.mirror) hx hs (-b) u)
    dom_left_factor := fun x b t hx hs => h.dom_left_factor S.left_normalized hx hs b t
    dom_right_factor := fun x b t hx hs => h.dom_right_factor S.left_normalized hx hs b t }⟩

end MirrorLimitRelations

section
@[expose] public section

section
@[expose] public section

section
@[expose] public section

/-- Constructs the full asymptotic Shukta witness from an extremal flat package. -/
theorem shukta_witness_of_extremal_flat (C : MinimalFlatValuationData) : ExistsBinaryGaussianModel := by
  have hF := C.left_normalized _ C.mem
  obtain ⟨r, hr, hSubgradBound⟩ := exists_filtration_transfer_limit C.F
  have h0 : HasGaussianFiltrationMatrixLaws r := ⟨hSubgradBound, hr.move, hr.monotoneMajorant, hr.add⟩
  obtain ⟨F', hF', hm⟩ := exists_homogeneous_mirror_flat _ hF
  have S := MirrorLimitRelations.MirrorKernelPackage.mk hm hF hF' hr h0
  obtain ⟨m⟩ := h0.nonempty_gaussian_realization r.nonempty_matrix_value_realization.some
  have Z : GaussianFiltrationModel C.F := ⟨m.W.N, h0.totalValuation m, m.F, h0.rank_realization_matrix_span_move m, h0.exists_fin_subspace_presentation m, h0.add' m,
    lift_limit_has_indep_prod h0 m fun _ _ => S.nonempty_disjoint_product_coupling, by
    intro σ κ _ _ _ s I E hs U hU
    obtain ⟨w⟩ := S.nonempty_disjoint_product_coupling (disjoint_empty_right I)
    obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
    refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
    filter_upwards [tendsto_matrix_log_eval_to_degree h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
      (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL hZeroTermFiniteOrScalePos
    cases isEmpty_or_nonempty σ
    · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
      exact .of_forall fun j => by simpa [normalizedFiltrationVal] using hL
    have t := ((hr.encodedInput hF s I E hs (Nat.cast_pos.2 hZeroTermFiniteOrScalePos)).sub_const
      ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
    rw [← mul_sub] at t
    exact (t.congr fun j => by simp only [normalizedFiltrationVal]; ring) (hV.mem_nhds hL)⟩
  obtain ⟨Δ, hΔ⟩ := exists_prime_defect_bounds_of_finite _ fun I E P hP => exists_additive_majorant I E _ (Z.integralDegree_joinVal_eq_add I E)
    (Z.integral_degree_diagonal I E) P hP (primeFiltrationLimit C Z I E) (fun ℓ h => by
      rw [prime_filtration_limit_eq_of_prime C (hP ℓ h)]
      let Φ := primeFiltrationLimitFamily C (hP ℓ h) Z I E
      exact ⟨⟨Φ.limit_degree_matrix_mono, Φ.limit_degree_triangular_bound, Φ.limit_degree_prime_scale_invariant (hP ℓ h).ne_zero fun p hp _ _ T hT =>
        prime_breakpoint_val_smul_prime C (hP ℓ h) p hp T hT, Φ.limit_degree_block_renaming, Φ.limit_degree_disjoint_context, Φ.limit_degree_block_shift, Φ.bump_filtration_le_scaled_partition Z⟩,
        Φ.limit_degree_join_subadditive, Φ.limit_degree_self_join⟩) (prime_limit_has_gap_entropy_bound C Z P hP)
  exact ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩
end
end
end
end
end
end
end Shukta.TensorValuations
end
end
end
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations SubspaceSystem.Sub
local notation "coordinateProduct" => _root_.Shukta.PolynomialFiltrations.coordinateProduct
variable {A} (d : ShuktaDegree A) {p : ℤ × ℤ}

theorem one_le_max_natAbs_of_coprime (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra!
  exact not_isCoprime_zero_zero (by convert h <;> omega)

theorem projective_height_eq_log_snd (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

/-- Multiplication by the primitive vanishing form lowers adjusted degree by rank times projective height up to a dimension error. -/
theorem linear_mul_adjusted_degree_le ν (h : IsCoprime p.1 p.2) {e} {S} (hS : A.IsGeneratedSubspace S) :
    d.localPointAdjustedDegree ν (integerMatrixSubspaceImage (linearPolynomialMulMatrix p.2 (-p.1) e) S) ≤ d.localPointAdjustedDegree ν S - RankedSubspaceSystem.subspaceRank S * ht p + 2 * mulLogTwiceNat (2 * e + 1) := by
  obtain ⟨s, hs⟩ := exists_left_inv_linear_mul_of_coprime h.symm.neg_right e
  have split := d.defect_eq_comap_add_map_split ν hs hS
  have low := d.degree_defect_ge_projective_height hS h
  rw [← Int.cast_neg, ← cast_int_linear_mul_matrix, d.rat_degree_defect_int_cast hS] at low
  linarith

/-- The integer evaluation defect is bounded by degree times height times image rank, with a dimension error. -/
theorem binary_eval_degree_defect_le (h : IsCoprime p.1 p.2) {j} {S} (hS : A.IsGeneratedSubspace S) :
    d.integerMatrixDegreeDefect S (homogeneousEvaluationMatrix p (j + 1)) ≤ j * ht p * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) + 2 * mulLogTwiceNat (j + 2) := by
  let N : ℝ := (max p.1.natAbs p.2.natAbs : ℕ)
  have bound := d.rat_degree_defect_le_of_entry_bound hS (t := homogeneousEvaluationMatrix (intPairToRatPair p) (j + 1))
    (N := N ^ j) (pow_pos (Nat.cast_pos.2 (one_le_max_natAbs_of_coprime h)) j) (by
      intro _ i
      simp [homogeneousEvaluationMatrix, intPairToRatPair, abs_mul, abs_pow]
      calc
        _ ≤ N ^ (i : ℕ) * N ^ (j - i) := by
          gcongr <;> simp [N, ← Int.cast_abs, ← Nat.cast_natAbs]
        _ = _ := by rw [← pow_add]; congr 1; omega)
  rw [← cast_int_binary_eval_matrix, d.rat_degree_defect_int_cast hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at bound
  unfold ht
  linarith

open Int Real in
/-- A dominant second coordinate bounds the evaluation defect by a height term, a restricted power-row correction, and a dimension error. -/
theorem eval_degree_defect_le_row_correction (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.IsFinitelyGeneratedFiltration z)
    (hz : IsBoundedIntegralFiltration z R) {j : ℕ} {S} (hS : A.IsGeneratedSubspace S)
    (le : S ≤ coordinateProduct fun i : Fin (j + 1) ↦ z.step (R - i)) :
    d.integerMatrixDegreeDefect S (homogeneousEvaluationMatrix p (j + 1)) ≤
      (j * ht p - R * log |((p.2 / p.1 : ℚ) : ℝ)|) * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) +
      d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix (p.2 / p.1) R) (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) + 3 * mulLogTwiceNat (2 * R + 1 + (j + 1)) := by
  let a : ℚ := p.1
  let b : ℚ := p.2
  let s := a / b
  have hp2 : p.2 ≠ 0 := by omega
  have b0 : b ≠ 0 := cast_ne_zero.2 hp2
  have s0 : s ≠ 0 := div_ne_zero (cast_ne_zero.2 h₀) b0
  -- Column k uses the row for level R - k, clamped at the top step -R.
  let idx (k : Fin (j + 1)) : Fin (2 * R + 1) := ⟨2 * R - k, by omega⟩
  let g := Matrix.of fun i k ↦ if i = idx k then s ^ ((k : ℕ) - 2 * R) else 0
  let T := castIntMatrix ℚ (homogeneousEvaluationMatrix p (j + 1))
  let q := b ^ j * s ^ R
  have factor : T = q • (rationalPowerRowMatrix (b / a) R * g) := by
    simp only [T, cast_int_binary_eval_matrix]
    ext _ k
    simp [q, homogeneousEvaluationMatrix, intPairToRatPair, Matrix.mul_apply, rationalPowerRowMatrix, g, mul_ite]
    trans b ^ j * s ^ (k : ℕ)
    · rw [pow_sub₀ b b0 (by omega : (k : ℕ) ≤ j)]
      simp only [s, a, div_pow]
      field_simp
    · rw [show b / a = s⁻¹ from (inv_div a b).symm, inv_zpow', mul_assoc]
      simp_rw [← zpow_natCast, ← zpow_add₀ s0]
      congr 2
      simp [idx]
      omega
  have bound := d.row_defect_le_restricted_of_factor
    (t := rationalPowerRowMatrix (b / a) R) (t' := T) (q := q) (g := g)
    (integer_step_direct_sum_generated fin R) hS (by simp [q, b0, s0])
    (by
      have small : |(s : ℝ)| ≤ 1 := by
        simp only [s, Rat.cast_div, abs_div]
        refine div_le_one_of_le₀ ?_ (abs_nonneg _)
        simpa [a, b, ← Int.cast_abs, ← Nat.cast_natAbs] using h.le
      intro i k
      simp only [g, Matrix.of_apply]
      split <;> simp [abs_pow, pow_le_one₀ (abs_nonneg _) small])
    ((subspace_map_mono g le).trans (by
      rintro _ ⟨x, hx, rfl⟩
      refine (mem_coordinate_product_iff _ _).2 fun i ↦ sum_smul_columns_mem fun k ↦ ?_
      simp only [g, Matrix.of_apply]
      split
      · subst i
        refine Submodule.smul_mem _ _ ?_
        obtain hk | hk := le_or_gt (k : ℕ) (2 * R)
        · rw [show ((idx k : ℕ) : ℝ) - R = R - (k : ℕ) by simp [idx, Nat.cast_sub hk]; ring]
          exact (mem_coordinate_product_iff _ _).1 hx k
        · simp [idx, Nat.sub_eq_zero_of_le hk.le, hz.2.1]
      · simp))
    (by simp [factor])
  have hlog : log |(q : ℝ)| =
      j * ht p - R * log |((p.2 / p.1 : ℚ) : ℝ)| := by
    push_cast [q, s, a, b]
    simp [projective_height_eq_log_snd h, log_pow, log_mul, log_div, h₀, hp2]
    ring
  simp only [T, d.rat_degree_defect_int_cast hS, Fintype.card_fin, hlog] at bound
  linarith

theorem generated_space_le_jet_coeff_product {k} (E : IntegralNodeFamily A k) {v} (h : E.integralNodeMatrices v = 1) e :
    E.divisorConstrainedLevel e ≤ coordinateProduct fun j : Fin e ↦ (E.z v).step (E.R v - j) := by
  exact (iInf_le _ v).trans_eq (by rw [E.cast v, h, HasRoutingSizeBound.int_matrix_cast_one,
    homogeneous_substitution_matrix_one, subspace_map_one])

open Real in
theorem dimension_error_le_log_bound R : (2 * R : ℕ) * (5 * mulLogTwiceNat (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [mulLogTwiceNat]
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl := log_le_log (y := (2 * (R : ℝ)) ^ 4)
    (show 0 < 2 * (4 * (R : ℝ) + 1) by positivity)
    (by nlinarith [le_self_pow₀ hR' (by decide : 4 ≠ 0)])
  simp [log_pow] at hl
  push_cast [mulLogTwiceNat]
  calc
    _ ≤ (2 * R : ℝ) * (5 * ((5 * R) * (4 * log (2 * R)))) := by
      have := log_nonneg (show (1 : ℝ) ≤ 2 * (4 * R + 1) by linarith)
      gcongr; linarith
    _ = _ := by ring

end NodeDegreeTelescoping
end Shukta
end
end
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations SubspaceSystem.Sub ClosedSubspaceSystem
variable {A : ArithmeticShukta} (ℓ : Nat.Primes)

open ValuedFiltration in
theorem shifted_local_step_le_tensor_point {z} (hz : A.IsFinitelyGeneratedFiltration z) (q : ℕ) R j :
    (A.pl ℓ).T.approx_tensor_pow (j * q) (A.localSubspaceOrderHom ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.approx_tensor_pow (R * q) ((A.pl ℓ).filtrationLift ((q : ℝ≥0) • z)).pt.1 := by
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.local_order_hom_eq_realization]
  have hC := fun S ↦ (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, zero_filtration_step], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, zero_smul_cone_point, zero_filtration_step]
      split_ifs <;> simp
    · have hs := smul_filtration_step (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ ↦ ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (shift_le_shift_iff_closed (R * q) (P.T.shift_mem_closed _ _ (hC _)) (P.T.lattice_le_closed Unit (P.filtrationLift y).pt.2)).2
    (((shift_le_shift_iff_closed _ (hC _) (hC _)).2 (P.localSubspaceOrderHom.monotone hle)).trans ((P.finite_range_lift_spec y hfin).1 ⟨_, rfl⟩))
  rw [← ClosedSubspaceSystem.shift_add_closed _ _ (hC _)] at h2
  convert h2 using 2
  ring

section
local notation "coordinateProduct" => PolynomialFiltrations.coordinateProduct

/-- The localized evaluation image of jet coefficients lies below the tensor shift of the point of the valuation-scaled filtration. -/
theorem local_eval_image_le_tensor_point {z} (hz : A.IsFinitelyGeneratedFiltration z) {u} (hu : u ≠ 0) (u' : ℤ) R e :
    (A.localSubspaceOrderHom ℓ (coordinateProduct fun j : Fin e ↦ z.step (R - j))).map (homogeneousEvaluationMatrix (u, u') e) ≤
      (A.pl ℓ).T.approx_tensor_pow (R * padicValInt ℓ u) ((A.pl ℓ).filtrationLift ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have hPowerOrMembershipBound : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n ↦ by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [loc_box_subspace_eq_inf_comap]
  rintro _ ⟨x, hx, rfl⟩
  refine sum_smul_columns_mem (i := ()) fun j ↦ mul_smul_mem_of_smul_mem (a := u ^ (j : ℕ)) ?_ _
  have hm := smul_mem_scalar_matrix_image (N := A.localSubspaceOrderHom ℓ (z.step (R - j))) (x := fun _ ↦ x j) (by
    simpa [generated_subspace_action, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      mem_subspace_pullback.1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.local_scalar_map_eq_valuation_shift ℓ _ (A.local_image_pure_and_rank_eq ℓ _).1.1 _ (pow_ne_zero _ hu), hPowerOrMembershipBound] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (shifted_local_step_le_tensor_point ℓ hz (padicValInt ℓ u) R j) hm

end

variable {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem local_section_eval_le_node_point (hp : E.IsOffDivisor (intPairToRatPair p)) v e :
    (A.localSubspaceOrderHom ℓ (E.divisorConstrainedLevel e)).map (homogeneousEvaluationMatrix p e) ≤ (A.pl ℓ).T.approx_tensor_pow (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).filtrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.divisorConstrainedLevel e ≤
      integerMatrixSubspaceImage (homogeneousSubstitutionMatrix (E.integralNodeMatrices v) e) (PolynomialFiltrations.coordinateProduct fun j : Fin e ↦ (E.z v).step (E.R v - j)) := by
    rw [integerMatrixSubspaceImage, cast_int_binary_basis_matrix, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (subspace_map_mono _ ((A.localSubspaceOrderHom ℓ).monotone hG)) ?_
  rw [loc_int_image_of_left_inv ℓ (binary_basis_adjugate_mul_eq_one (E.one v) e), subspace_map_map_eq_mul, evaluation_matrix_mul_substitution]
  exact local_eval_image_le_tensor_point ℓ (E.fin v) (node_int_eval_ne_zero_of_off_nodes E hp v) _ _ e

/-- A local matrix defect bounds the rank-weighted contribution after subtracting the corresponding local point value. -/
theorem local_pairing_le_matrix_defect (d : ShuktaDegree A) {ι : Type} [Fintype ι] {t} {S : A.M.Sub ι} (hS : A.IsGeneratedSubspace S)
    {n} {ϑ : ℝ} (h : (A.localSubspaceOrderHom ℓ S).map t ≤ (A.pl ℓ).T.approx_tensor_pow ϑ n.pt.1) :
    ϑ * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) - A.localSubspacePointValue ℓ (integerMatrixSubspaceImage t S) n ≤ A.localMatrixDefectReal ℓ t S := by
  have hP := (A.local_image_pure_and_rank_eq ℓ (integerMatrixSubspaceImage t S)).1
  have hX := A.local_matrix_image_le ℓ t S
  have hn := shift_mem_lattice ϑ n.pt.2
  have key := signed_rel_le_lattice_degree hP hn (φ := 0) (by rwa [subspace_pow_unit_eq])
    (by rwa [neg_zero, shift_zero_closed hP.1]) (localMatrixDefect_ne_top_of_logSum ℓ (d.summable t S hS))
  rw [signedRelRank, (A.pl ℓ).T.rel_eq_zero_of_le hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, lattice_degree_shift_lattice_add hP n.pt.2, (A.local_image_pure_and_rank_eq ℓ _).2] at key
  delta localSubspacePointValue; rw [localMatrixDefectReal]; linarith

/-- The local defect bounds the node evaluation rank weighted by the centered radius and valuation, after subtracting the local point value. -/
theorem node_point_value_le_local_defect (d : ShuktaDegree A) (hp : E.IsOffDivisor (intPairToRatPair p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).slopeMoment) * padicValInt ℓ (E.u v p) * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p e) (E.divisorConstrainedLevel e)) -
      A.localSubspacePointValue ℓ (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p e) (E.divisorConstrainedLevel e)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.localMatrixDefectReal ℓ (homogeneousEvaluationMatrix p e) (E.divisorConstrainedLevel e) := by
  refine local_pairing_le_matrix_defect ℓ d (node_subspace_is_generated E.toDivisorFiltrationData E.fin e) ?_
  rw [(A.pl ℓ).centered_lift_eq_shift_by_mean, ← ClosedSubspaceSystem.shift_add_closed _ _ ((A.pl ℓ).T.lattice_le_closed Unit ((A.pl ℓ).filtrationLift _).pt.2), ValuedFiltration.slope_moment_smul]
  convert local_section_eval_le_node_point ℓ E hp v e using 2
  push_cast
  ring

open Real in
/-- The absolute prime-weighted pairing is bounded by the valuation, log prime, and product of centered filtration norms. -/
theorem abs_prime_pairing_le_norm_mul u y z :
    |A.primeValuationFiltrationPairing ℓ u y z| ≤ padicValInt ℓ u * log ℓ * (radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment) := by
  have hl : 0 ≤ log ℓ := log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).abs_busemann_le_norm_mul_dist y ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).dist_centered_lift_origin, ValuedFiltration.centered_filtration_smul, radial_norm_smul] at h1
  rw [primeValuationFiltrationPairing, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end NodeDegreeTelescoping
end Shukta
end
end
section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations Finset Real RankedSubspaceSystem
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k) {p : ℤ × ℤ} (ν : PrimeLocalPointFamily A) {𝔓 : Fin k → Finset Nat.Primes}

theorem successor_step_le_bound (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) (hd : Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) j :
    d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (j + 1)) - d.localPointAdjustedDegree ν (E.divisorConstrainedLevel j) + subspaceRank (E.divisorConstrainedLevel j) * ht p - 2 * mulLogTwiceNat (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * log ℓ) *
        subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
        ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤ d.localPointAdjustedDegree ν ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) := by
  have hw := node_subspace_is_generated E.toDivisorFiltrationData E.fin
  have hvol := d.adjusted_degree_split_with_local_defect ν (homogeneousEvaluationMatrix p (j + 1)) (hw (j + 1)) _
    ((disjoint_biUnion_left univ _ _).2 fun v _ ↦ hν v)
  rw [node_eval_kernel_eq_linear_mul_image E hp j, node_eval_image_eq_fiber_step E hp j, sum_biUnion fun v _ w _ hvw ↦ hd hvw] at hvol
  have : (∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * log ℓ) *
      subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step
        (E.totalWindowRadius - j)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localMatrixDefectReal ℓ (homogeneousEvaluationMatrix p (j + 1)) (E.divisorConstrainedLevel (j + 1)) := by
    simp [sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun v _ ↦ sum_le_sum fun ℓ _ ↦ ?_
    have := node_eval_image_eq_fiber_step E hp j ▸ node_point_value_le_local_defect ℓ E d hp v (j + 1)
    nlinarith [log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [linear_mul_adjusted_degree_le d ν hc (hw j)]

theorem comparison_bound_of_compatibility (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) (hd : Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.totalWindowRadius, d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤
      j * ht p * subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) + V j + 3 * mulLogTwiceNat (4 * E.totalWindowRadius + 1)) :
    d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) + ht p * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
      (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * ∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * log ℓ -
      200 * E.totalWindowRadius ^ 2 * log (2 * E.totalWindowRadius) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) + ∑ j ∈ range (2 * E.totalWindowRadius), V j -
      d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p)) := by
  set G := ∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * log ℓ
  set B : ℕ → ℝ := fun j ↦ ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
    ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := sum_le_sum fun j (hj : j ∈ range (2 * E.totalWindowRadius)) ↦ show d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (j + 1)) -
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel j) + ht p * (subspaceRank (E.divisorConstrainedLevel j) - j * subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))) +
      G * subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) - B j - V j - 5 * mulLogTwiceNat (4 * E.totalWindowRadius + 1) ≤
        d.localPointAdjustedDegree ν ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) by
    have hj := mem_range.1 hj
    linarith [successor_step_le_bound d E ν hc hp hd hν j, hV j hj, monotone_log_size_bound (show 2 * j + 1 ≤ 4 * E.totalWindowRadius + 1 by omega)]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [← sum_sub_distrib, sum_range_sub (fun j ↦ d.localPointAdjustedDegree ν (E.divisorConstrainedLevel j)), ← sum_sub_distrib,
    sum_jet_rank_diff_eq_norm_sq E hp, sum_integer_step_ranks_eq (convolution_fiber_has_integral_cutoff E hp), sum_const, card_range, nsmul_eq_mul] at hsum
  have hD := d.adjusted_filtration_degree_eq_neg_sum ν (output_filtration_is_generated E.toDivisorFiltrationData E.fin (intPairToRatPair p)) (convolution_fiber_has_integral_cutoff E hp)
  rw [sum_signed_interval_eq_reverse_range E.totalWindowRadius (fun a ↦ d.localPointAdjustedDegree ν ((E.evaluationFiber (intPairToRatPair p)).step a))] at hD
  have := (congrArg _ (SubspaceSystem.Sub.subspace_eq_of_isEmpty_index (E.divisorConstrainedLevel 0) ⊥)).trans (d.adjusted_subspace_degree_bot ν)
  have : ∑ j ∈ range (2 * E.totalWindowRadius), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ sum_comm.trans (sum_congr rfl fun ℓ _ ↦ ?_)
    rw [← mul_sum, primeValuationFiltrationPairing, local_filtration_value_eq_integer_sum ℓ (convolution_fiber_has_integral_cutoff E hp) _ ((A.pl ℓ).centered_lift_metric_and_slope _ (E.z v)).2.1,
      sum_signed_interval_eq_reverse_range E.totalWindowRadius (fun a ↦ A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step a) _)]
  have := dimension_error_le_log_bound E.totalWindowRadius
  linarith

/-- The ordinary jet evaluation defect is bounded by its height term and a dimension error. -/
theorem node_eval_defect_le_height_term (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) {j} (hj : j < 2 * E.totalWindowRadius) :
    d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤
      j * ht p * RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) + 0 + 3 * mulLogTwiceNat (4 * E.totalWindowRadius + 1) := by
  have h := binary_eval_degree_defect_le d hc (node_subspace_is_generated E.toDivisorFiltrationData E.fin (j + 1))
  rw [node_eval_image_eq_fiber_step E hp j] at h
  linarith [monotone_log_size_bound (show j + 2 ≤ 4 * E.totalWindowRadius + 1 by omega), mul_log_twice_nat_nonneg (j + 2)]

/-- At an identity node with a dominant second coordinate, the restricted power-row defect refines the evaluation defect estimate. -/
theorem node_eval_defect_le_with_row_term (hp : E.IsOffDivisor (intPairToRatPair p)) {v} (statusFlagWeight : E.integralNodeMatrices v = 1) (h : p.1.natAbs < p.2.natAbs) {j}
    (hj : j < 2 * E.totalWindowRadius) :
    d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤ j * ht p * RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) +
      (d.rationalRowRestrictedDefect (integerStepDirectSum (E.z v) (E.R v)) (rationalPowerRowMatrix (p.2 / p.1) (E.R v)) ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) -
        RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * mulLogTwiceNat (4 * E.totalWindowRadius + 1) := by
  have hle := eval_degree_defect_le_row_correction d (by simpa [IntegralNodeFamily.u, statusFlagWeight] using node_int_eval_ne_zero_of_off_nodes E hp v) h (E.fin v) (E.int v)
    (node_subspace_is_generated E.toDivisorFiltrationData E.fin (j + 1)) (generated_space_le_jet_coeff_product E statusFlagWeight (j + 1))
  rw [node_eval_image_eq_fiber_step E hp j] at hle
  have : E.R v ≤ E.totalWindowRadius := Finset.single_le_sum (fun w _ ↦ Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [monotone_log_size_bound (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.totalWindowRadius + 1 by omega)]

/-- Summing the normalized row defects over the grid gives the filtration row defect with the explicit mean correction. -/
theorem sum_row_defect_eq_filtration_defect {y : A.M.F} {R'} (hy : IsBoundedIntegralFiltration y R') z R x :
    ∑ j ∈ range (2 * R'), (d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix x R) (y.step (R' - j)) -
      RankedSubspaceSystem.subspaceRank (y.step (R' - j)) * (R * log |(x : ℝ)|)) =
    d.powerRowFiltrationDefect y z R' R x - (R' + y.slopeMoment) * ((R - z.slopeMoment) * log |(x : ℝ)|) := by
  rw [ShuktaDegree.powerRowFiltrationDefect, sum_signed_interval_eq_reverse_range R' (fun a ↦ d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix x R) (y.step a) -
      RankedSubspaceSystem.subspaceRank (y.step a) * (z.slopeMoment * log |(x : ℝ)|)), ← sum_integer_step_ranks_eq hy, sum_mul,
    eq_sub_iff_add_eq, ← sum_add_distrib]
  grind

end NodeDegreeTelescoping
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeDegreeTelescoping

open Real in
theorem sum_log_edge_sizes_le (s : Finset Nat.Primes) u :
    ∑ ℓ ∈ s, padicValInt ℓ u * log ℓ ≤ log |(u : ℝ)| :=
  sum_le_hasSum s (fun ℓ _ ↦ by positivity)
    (by simpa only [mul_comm] using hasSum_log_mul_padicValInt u)

open Real in
theorem sum_prime_val_log_eq_log_abs {s : Finset Nat.Primes} {u}
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) :
    ∑ ℓ ∈ s, padicValInt ℓ u * log ℓ = log |(u : ℝ)| :=
  (hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦ by
    aesop).unique
    (by simpa only [mul_comm] using hasSum_log_mul_padicValInt u)

theorem finite_prime_divisors_of_ne_zero {u} (hu : u ≠ 0) : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
  ((Set.finite_le_nat u.natAbs).preimage Subtype.val_injective.injOn).subset fun _ hℓ ↦
    Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)

theorem padic_val_le_of_common_dvd (ℓ : Nat.Primes) {u u' D : ℤ} (hD : D ≠ 0)
    (h : ∀ m, m ∣ u → m ∣ u' → m ∣ D)
    (le : padicValInt ℓ u ≤ padicValInt ℓ u') : padicValInt ℓ u ≤ padicValInt ℓ D := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  exact ((padicValInt_dvd_iff _ _).1
    (h _ (padicValInt_dvd _) ((padicValInt_dvd_iff _ _).2 (.inr le)))).resolve_left hD

open Finset Nat in
theorem exists_transport_subgradient {k} {u : Fin k → ℤ} (hu : ∀ v, u v ≠ 0) {B} (hB : 0 ≤ B)
    (h : Pairwise fun v w ↦ ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ B ∧
      ∀ m, m ∣ u v → m ∣ u w → m ∣ D) :
    ∃ 𝔓 𝔔 : Fin k → Finset Primes, (Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Disjoint (𝔓 v) (𝔔 v) ∧ (∀ ℓ : Primes, ((ℓ : ℕ) : ℤ) ∣ u v ↔ ℓ ∈ 𝔓 v ∨ ℓ ∈ 𝔔 v) ∧
      ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (u v) * Real.log ℓ ≤ k * B := by
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · simp
  choose a ha using fun ℓ : Primes ↦ Finite.exists_max fun v ↦ padicValInt ℓ (u v)
  let P : Fin k → Finset Primes := fun v ↦ (finite_prime_divisors_of_ne_zero (hu v)).toFinset
  refine ⟨fun v ↦ (P v).filter (a · = v), fun v ↦ (P v).filter (a · ≠ v),
    fun v w hvw ↦ disjoint_left.2 fun ℓ statusFlagWeight hw ↦ hvw ((mem_filter.1 statusFlagWeight).2.symm.trans
      (mem_filter.1 hw).2), fun v ↦ ⟨disjoint_filter.2 fun _ _ h₁ h₂ ↦ h₂ h₁,
    fun ℓ ↦ by
      simp [P, mem_filter, Set.Finite.mem_toFinset]
      tauto, ?_⟩⟩
  rw [← sum_fiberwise (s := (P v).filter (a · ≠ v)) (g := a)]
  refine (sum_le_sum fun w _ ↦ ?_).trans (b := ∑ _w : Fin k, B) (by simp)
  rcases eq_or_ne w v with rfl | hwv
  · simpa [filter_filter] using hB
  obtain ⟨D, hD, hAggregateUpperBound, hContinuity⟩ := h hwv.symm
  refine (sum_le_sum fun ℓ hℓ ↦ ?_).trans ((sum_log_edge_sizes_le _ D).trans hAggregateUpperBound)
  gcongr
  exact padic_val_le_of_common_dvd ℓ hD hContinuity ((mem_filter.1 hℓ).2 ▸ ha ℓ v)

theorem dvd_node_cross_det_of_dvd_evals {a b a' b' m} {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (h : m ∣ a * p.1 + b * p.2)
    (h' : m ∣ a' * p.1 + b' * p.2) : m ∣ a * b' - b * a' := by
  obtain ⟨x, y, hxy⟩ := hp
  rw [show a * b' - b * a' =
      (a * p.1 + b * p.2) * (x * b' - y * a') + (a' * p.1 + b' * p.2) * (y * a - x * b) by
    grind]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)

end NodeDegreeTelescoping
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
open MetricCone
namespace ShuktaDegree
open ArithmeticShukta Real
variable {A} (d : ShuktaDegree A) (C : ℝ)

/-- Sums the integer valuations of an input over a finite set of primes, weighted by their logarithms. -/
def _root_.Shukta.primeValuationLogSum (s : Finset Nat.Primes) u := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

/-- Asserts uniform telescoped degree estimates along integral node sections, including an estimate with a distinguished power-row correction. -/
def HasNodeTelescopingDegreeBound : Prop :=
  ∀ {k} (E : IntegralNodeFamily A k) (p : ℤ × ℤ) (ν : PrimeLocalPointFamily A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.IsOffDivisor (intPairToRatPair p) → (Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) + ht p * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
        (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * ∑ v, (E.R v - (E.z v).slopeMoment) * primeValuationLogSum (𝔓 v) (E.u v p) -
        C * E.totalWindowRadius ^ 2 * log (2 * E.totalWindowRadius) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) - d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p))) ∧
    ∀ v₀, E.integralNodeMatrices v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) + ht p * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
        (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * (∑ v, (E.R v - (E.z v).slopeMoment) * primeValuationLogSum (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).slopeMoment) * log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.totalWindowRadius ^ 2 * log (2 * E.totalWindowRadius) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
        d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) E.totalWindowRadius (E.R v₀) (p.2 / p.1) - d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p))










end ShuktaDegree
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open ArithmeticShukta SubspaceSystem.Sub Matrix ContinuousValuedLattice Fintype RankedSubspaceSystem Finset IntegralNodeDegreeEstimates
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem valuation_distance_copies_eq_card_mul (S T : M.Sub ι) :
    valuationDistance (indexedSubspaceProduct fun _ : J ↦ S : M.Sub (ι × J)) (indexedSubspaceProduct fun _ : J ↦ T) =
      Fintype.card J * valuationDistance S T := by
  simp [valuationDistance, ← indexed_subspace_product_sup, ← indexed_subspace_product_inf, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.subspace_rank_product_eq_sum, Finset.sum_const, Finset.card_univ]
  ring
theorem valuation_distance_top_direct_sum (S T : M.Sub κ) :
    valuationDistance ((⊤ : M.Sub ι).degree_direct_sum_of_generated S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).degree_direct_sum_of_generated T) = valuationDistance S T := by
  simp only [valuationDistance, ← generated_direct_sum_sup, generated_direct_sum_inf, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.subspace_rank_direct_sum, sup_idem, inf_idem]
  ring
end Sums

/-- Bounds the degree error arising from input and output dimensions and a uniform bound on matrix entries. -/
def matrixDegreeError m n N := n * Real.log N + 2 * mulLogTwiceNat (m + n)

variable {A} (d : ShuktaDegree A) {I : Nat.Primes → Type}

/-- Records a generated subspace, nonnegative local errors, a degree-adjusted aggregate budget, and distance bounds for the target reductions. -/
structure HasAdelicReductionBudget (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.IsGeneratedSubspace S
  nonneg : ∀ P, 0 ≤ ε P
  cube_weight_sum_le_presentation : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  tendsto_of_approximation : ∀ P i, ContinuousValuedLattice.valuationDistance (A.red P S) (X P i) ≤ 2 * ε P

/-- The degree plus the weighted local matrix defects is bounded by the degrees of the image and kernel plus a matrix error. -/
theorem deg_add_local_defects_le_image_kernel {S} (hS : A.IsGeneratedSubspace S) (t : Matrix κ ι ℤ) {N} (hN : 1 ≤ N)
    (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) s :
    d.deg S + ∑ P ∈ s, A.localMatrixDefectReal P t S * Real.log P - matrixDegreeError (card ι) (card κ) N ≤
      d.deg (integerMatrixSubspaceImage t S) + d.deg (integerMatrixKernelPart t S) := by
  have integerMatrixDegreeDefect := d.adjusted_degree_split_with_local_defect (PrimeLocalPointFamily.triv A) t hS s (Finset.disjoint_empty_right _)
  simp [d.adjusted_subspace_degree_trivial] at integerMatrixDegreeDefect
  have law := d.rat_degree_defect_le_of_entry_bound hS (zero_lt_one.trans_le hN) ht
  rw [d.rat_degree_defect_int_cast hS] at law
  have rank : subspaceRank (integerMatrixSubspaceImage t S) ≤ card κ :=
    (subspace_rank_mono le_top).trans_eq (by rw [rank_top_eq_card_mul_system_rank, A.mass, mul_one])
  simp [matrixDegreeError, mul_comm (A.localMatrixDefectReal _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace HasAdelicReductionBudget
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : HasAdelicReductionBudget d S X ε β) (le : β ≤ β') : HasAdelicReductionBudget d S X ε β' := ⟨h.word, h.nonneg, fun s ↦ (h.cube_weight_sum_le_presentation s).trans le, h.tendsto_of_approximation⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : HasAdelicReductionBudget d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    HasAdelicReductionBudget d S X' ε β := ⟨h.word, h.nonneg, h.cube_weight_sum_le_presentation, fun P i ↦ eq _ _ ▸ h.tendsto_of_approximation P i⟩
theorem neg_deg_le_reduction_budget (h : HasAdelicReductionBudget d S X ε β) : -d.deg S ≤ β := by
  simpa using h.cube_weight_sum_le_presentation ∅
theorem comparison_bound_of_compatibility (h : HasAdelicReductionBudget d S X ε β) s : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.cube_weight_sum_le_presentation s, d.nonpos S h.word]
theorem repeatShuktaSubspace (h : HasAdelicReductionBudget d S X ε β) J [Fintype J] :
    HasAdelicReductionBudget d (indexedSubspaceProduct fun _ : J ↦ S : A.M.Sub (ι × J)) (fun P i ↦ indexedSubspaceProduct fun _ : J ↦ X P i)
      (fun P ↦ card J * ε P) (card J * β) := by
  have c0 : (0 : ℝ) ≤ card J := by simp
  refine ⟨isGeneratedSubspace_pi_subspace fun _ ↦ h.word, fun P ↦ mul_nonneg c0 (h.nonneg P), fun s ↦ ?_,
    fun P i ↦ ?_⟩
  · simp [d.degree_indexed_direct_sum fun _ ↦ h.word, sum_const, nsmul_eq_mul, mul_assoc, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.cube_weight_sum_le_presentation s) c0]
  · rw [red_pi_subspace_eq, valuation_distance_copies_eq_card_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h.tendsto_of_approximation P i) c0]
theorem adelic_budget_top_direct_sum (h : HasAdelicReductionBudget d S X ε β) κ [Fintype κ] :
    HasAdelicReductionBudget d (shuktaSubspaceDirectSum (⊤ : A.M.Sub κ) S) (fun P i ↦ (⊤ : (A.res P).M.Sub κ).degree_direct_sum_of_generated (X P i)) ε β := by
  refine ⟨isGeneratedSubspace_direct_sum isGeneratedSubspace_top h.word, h.nonneg, fun s ↦ ?_, fun P i ↦ ?_⟩
  · rw [d.degree_direct_sum_of_generated _ _ isGeneratedSubspace_top h.word, d.shukta_degree_top, zero_add]
    exact h.cube_weight_sum_le_presentation s
  · simp [A.reduction_preserves_direct_sum, red_top_eq_top, valuation_distance_top_direct_sum]
    exact h.tendsto_of_approximation P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem integerMatrixSubspaceImage (h : HasAdelicReductionBudget d S X ε β) (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    HasAdelicReductionBudget d (integerMatrixSubspaceImage t S) (fun P i ↦ (X P i).map (castIntMatrix _ t)) (fun P ↦ ε P + A.localMatrixDefectReal P t S)
      (β + matrixDegreeError (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨isGeneratedSubspace_map _ h.word, fun P ↦ add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s ↦ ?_, fun P i ↦ ?_⟩
  · simp [add_mul, Finset.sum_add_distrib]
    linarith [h.cube_weight_sum_le_presentation s, deg_add_local_defects_le_image_kernel d h.word t hN ht s, d.nonpos _ (isGeneratedSubspace_int_kernel_part t h.word)]
  · refine (le_add_of_nonneg_right (ContinuousValuedLattice.valuation_distance_nonneg _ _)).trans ((red_image_ker_metric_le_defect P t S (X P i)
      (localMatrixDefect_ne_top_of_logSum P (d.summable t S h.word))).trans ?_)
    linarith [h.tendsto_of_approximation P i]
theorem integerMatrixKernelPart (h : HasAdelicReductionBudget d S X ε β) (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    HasAdelicReductionBudget d (integerMatrixKernelPart t S) (fun P i ↦ X P i ⊓ pullbackTensorValuation (castIntMatrix _ t) ⊥) (fun P ↦ ε P + A.localMatrixDefectReal P t S)
      (β + matrixDegreeError (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨isGeneratedSubspace_int_kernel_part t h.word, fun P ↦ add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s ↦ ?_, fun P i ↦ ?_⟩
  · simp [add_mul, Finset.sum_add_distrib]
    linarith [h.cube_weight_sum_le_presentation s, deg_add_local_defects_le_image_kernel d h.word t hN ht s, d.nonpos _ (isGeneratedSubspace_map (castIntMatrix ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (ContinuousValuedLattice.valuation_distance_nonneg _ _)).trans ((red_image_ker_metric_le_defect P t S (X P i)
      (localMatrixDefect_ne_top_of_logSum P (d.summable t S h.word))).trans ?_)
    linarith [h.tendsto_of_approximation P i]
private theorem cast_int_fromCols_one_zero R [CommRing R] [DecidableEq κ] :
    castIntMatrix R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [one_apply]
theorem pullbackTensorValuation t (h : HasAdelicReductionBudget d S X ε β) (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    ∃ ε', HasAdelicReductionBudget d (S.pullbackTensorValuation (castIntMatrix ℚ t) : A.M.Sub κ) (fun P i ↦ (X P i).pullbackTensorValuation (castIntMatrix _ t)) ε'
      (β + matrixDegreeError (card κ + card ι) (card ι) N +
        matrixDegreeError (card κ + card ι) (card κ) 1) := by
  classical
  have h2 := ((h.adelic_budget_top_direct_sum κ).integerMatrixKernelPart (graphComparison t) hN (by
    rintro k (i | j)
    · aesop
    · simp [graphComparison, one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).integerMatrixSubspaceImage (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [one_apply]
    aesop)
  rw [int_graph_kernel_eq_restricted_graph, ArithmeticShukta.integerMatrixSubspaceImage, cast_int_fromCols_one_zero, endomorphism_graph_map_inl_top,
    card_sum] at h2
  refine ⟨_, h2.congr fun P i ↦ ?_⟩
  rw [cast_int_graph_matrix, cast_int_fromCols_one_zero]
  exact (endomorphism_graph_map_inl_top _ _).symm
end HasAdelicReductionBudget
end NodeReductionEstimates
end Shukta
end
open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open PolynomialFiltrations SubspaceSystem.Sub Matrix
variable {k : ℕ}

def scalar_shift_compat e e' : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p ↦ polynomialMulMatrix (X ^ (p.2 : ℕ)) e e' r p.1

/-- Multiplies the integral node linear forms raised to twice their respective radii. -/
def integralNodeProductPolynomial (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, rowLinearPolynomial (integralNodeMatrices v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- The image under a block row of maps is the supremum of the images of its individual factors. -/
theorem map_product_block_eq_iSup {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((indexedSubspaceProduct S).map (of fun r p ↦ t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (of fun r p ↦ t p.2 r p.1 : Matrix κ (ι × J) K) *
      (coordinateSelectorMatrix K fun i : ι ↦ (i, j)).transpose = t j :=
    fun j ↦ ext fun r i ↦ by simp [mul_apply, coordinateSelectorMatrix]
  refine le_antisymm (subspace_map_le_iff_le_pullback.2 ?_) (iSup_le fun j ↦ ?_)
  · rw [product_subspace_eq_inf_selector_comap]
    refine inf_comap_le_of_sum_matrix_products _ _ (sum_slice_selector_gram K ι J) fun j ↦ subspace_map_le_iff_le_pullback.1 ?_
    rw [subspace_map_map_eq_mul, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← subspace_map_map_eq_mul]
    exact subspace_map_mono _ (component_transpose_map_le_product S j)
variable (D : DivisorFiltrationData M k) {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

/-- The section extension is the image of repeated section spaces under the matrix of monomial shifts. -/
theorem section_extension_eq_monomial_image (e e' : ℕ) :
    D.monomialGeneratedLevel e e' = (indexedSubspaceProduct fun _ : Fin (e' - e + 1) ↦ D.divisorConstrainedLevel e).map (castIntMatrix K (scalar_shift_compat e e')) := by
  rw [DivisorFiltrationData.monomialGeneratedLevel, ← map_product_block_eq_iSup]
  congr 1
  ext
  simp [scalar_shift_compat, polynomialMulMatrix, ← pow_add]
theorem cast_node_product_mul_matrix (hg : ∀ v, D.g v = castIntMatrix K (integralNodeMatrices v)) (e e' : ℕ) :
    castIntMatrix K (polynomialMulMatrix (integralNodeProductPolynomial integralNodeMatrices D.R) e e') = polynomialMulMatrix D.divisorVanishingPolynomial e e' := by
  have h : (integralNodeProductPolynomial integralNodeMatrices D.R).map (Int.castRingHom K) = D.divisorVanishingPolynomial := by
    simp [integralNodeProductPolynomial, DivisorFiltrationData.divisorVanishingPolynomial, rowLinearPolynomial, Polynomial.map_prod, hg]
  ext r i
  simp only [Matrix.map_apply, polynomialMulMatrix, ← h, coeff_mul_X_pow']
  simp
/-- A fiber step is obtained by extending a section space, pulling back along the node product, and applying evaluation. -/
theorem fiber_step_eq_section_pullback_eval [Infinite K] (hg : ∀ v, D.g v = castIntMatrix K (integralNodeMatrices v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.totalWindowRadius) :
    (D.divisorFiltration.evaluationFiber (p.1, p.2)).step (D.totalWindowRadius - j) =
      (((indexedSubspaceProduct fun _ ↦ D.divisorConstrainedLevel (j + 1)).map (castIntMatrix K (scalar_shift_compat (j + 1) (j + 1 + 2 * D.totalWindowRadius)))).pullbackTensorValuation
        (castIntMatrix K (polynomialMulMatrix (integralNodeProductPolynomial integralNodeMatrices D.R) (j + 1) (j + 1 + 2 * D.totalWindowRadius)))).map
          (castIntMatrix K (homogeneousEvaluationMatrix p (j + 1))) := by
  have he : homogeneousEvaluationMatrix ((p.1 : K), (p.2 : K)) (j + 1) = castIntMatrix K (homogeneousEvaluationMatrix p (j + 1)) := by
    ext
    simp [homogeneousEvaluationMatrix]
  have hi : D.signedRelRank (D.totalWindowRadius - j) = j + 1 := by
    simp [DivisorFiltrationData.signedRelRank]
  rw [D.generated_fiber_step_eq, hi, D.divisor_generated_eval_eq_diagonal _ hp, DivisorFiltrationData.divisorGeneratedFamily,
    min_eq_left (by omega), section_extension_eq_monomial_image, cast_node_product_mul_matrix D hg, he]
end Field

theorem monomial_block_entries_le_one (e e' : ℕ) : HasBoundedRatMatrixEntries (castIntMatrix ℚ (scalar_shift_compat e e')) 1 := by
  intro r c
  simp [Matrix.map_apply, scalar_shift_compat, polynomialMulMatrix, ← pow_add]
  aesop
theorem binary_eval_entries_le_height_pow p j :
    HasBoundedRatMatrixEntries (castIntMatrix ℚ (homogeneousEvaluationMatrix p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  simp only [Matrix.map_apply, homogeneousEvaluationMatrix]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast ((Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]
                                                               grind))
variable {A : ArithmeticShukta} (E : ArithmeticShukta.IntegralNodeFamily A k)

theorem node_product_coeff_abs_le (i : ℕ) :
    |(integralNodeProductPolynomial E.integralNodeMatrices E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.totalWindowRadius) := by
  have hH : ∀ v a b, |E.integralNodeMatrices v a b| ≤ E.H := fun v a b ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q ↦ (E.integralNodeMatrices v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, rowLinearPolynomial (E.integralNodeMatrices v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => aesop
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact IntegralNodeDegreeEstimates.abs_coeff_mul_linear_pow_le ih (hH a 0 0) (hH a 0 1) _ i
  aesop
theorem node_product_mul_matrix_entries_le (e e' : ℕ) :
    HasBoundedRatMatrixEntries (castIntMatrix ℚ (polynomialMulMatrix (integralNodeProductPolynomial E.integralNodeMatrices E.R) e e')) ((2 * E.H) ^ (2 * E.totalWindowRadius)) := by
  intro r c
  simp [Matrix.map_apply, polynomialMulMatrix, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast node_product_coeff_abs_le E _
  simp
end NodeReductionEstimates
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open ArithmeticShukta PolynomialFiltrations Real Fintype
theorem mul_log_twice_nat_le_quadratic {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    mulLogTwiceNat n ≤ 12 * m ^ 2 * log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by simp_all
  have h1 : log (2 * (4 * m ^ 2 : ℕ)) ≤ log ((2 * m) ^ 3) :=
    log_le_log (by positivity) (by push_cast
                                   nlinarith)
  have : log (2 * m) ≤ log (2 * H * m) :=
    by bound
  rw [log_pow] at h1
  refine (monotone_log_size_bound hn).trans ?_
  unfold mulLogTwiceNat
  push_cast at h1 ⊢
  nlinarith
theorem projective_height_nonneg p : 0 ≤ ht p := Real.log_natCast_nonneg _
/-- The four matrix errors in the fiber step presentation fit within the quadratic logarithmic and projective height budget. -/
theorem sum_matrix_errors_le_step_budget {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) p :
    matrixDegreeError ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        matrixDegreeError (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        matrixDegreeError (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        matrixDegreeError (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) ↦ mul_log_twice_nat_le_quadratic hn (by omega) hH
  have := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]
        nlinarith)
  have := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have hProjectiveHeightEstimate := projective_height_nonneg p
  have : (1 : ℝ) ≤ H := by simp_all
  have hLogCardSupportLe : log (2 * H) ≤ log (2 * H * ((R : ℝ) + 1)) :=
    by bound
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have := mul_le_mul hc hLogCardSupportLe (log_nonneg (by linarith)) (by positivity)
  have hFirstTriangleEstimate := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) hProjectiveHeightEstimate
  simp only [matrixDegreeError, log_one, mul_zero, zero_add, log_pow]
  unfold ht at hProjectiveHeightEstimate hFirstTriangleEstimate ⊢
  grind
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k : ℕ} (E : IntegralNodeFamily A k)

/-- An admissible reduction is a residue-field node family equipped with compatibility with the given integral family. -/
abbrev NodeFamilyReduction P := {E' : DivisorFiltrationData (A.res P).M k // E.IsNodeFamilyReduction P E'}

def baseTower C := ∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)

/-- The node matrix defect bound supplies a common adelic reduction budget for sections at every prime. -/
theorem exists_section_reduction_budget {C} (hC : d.HasNodeDegreeAndReductionBounds C) {e} (he : e ≤ 2 * E.totalWindowRadius + 1) (hR : 1 ≤ E.totalWindowRadius) :
    ∃ ε, HasAdelicReductionBudget d (E.divisorConstrainedLevel e) (fun P (E' : NodeFamilyReduction E P) ↦ E'.1.divisorConstrainedLevel e) ε (2 * baseTower d E C) := by
  obtain ⟨hWitnessQuantitativeBound, δ, total_error_nonneg, hApproximantValueBound, hδ⟩ := hC E e he hR
  refine ⟨δ, node_subspace_is_generated E.toDivisorFiltrationData E.fin e, total_error_nonneg, fun s ↦ ?_, fun P E' ↦ ?_⟩
  · have := hApproximantValueBound s
    rw [Finset.sum_neg_distrib] at hWitnessQuantitativeBound
    unfold baseTower
    linarith
  · have le := reduce_node_subspace_le_reduced_node E P E'.1 E'.2 e
    simp [ContinuousValuedLattice.valuationDistance, RankedSubspaceSystem.lattice_val_eq_subspace_rank, sup_eq_right.2 le, inf_eq_left.2 le, A.reduction_preserves_rank]
    grind
theorem cast_coprime_pair_ne_zero (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem total_radius_eq_of_node_reduction {P} (E' : NodeFamilyReduction E P) : E'.1.totalWindowRadius = E.totalWindowRadius := by
  simp [DivisorFiltrationData.totalWindowRadius, E'.2.2.2]
def exists_level_extension_gadget C p := (2 * E.totalWindowRadius + 1) * (2 * baseTower d E C) +
  (104 * (E.totalWindowRadius + 1) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) + 2 * (E.totalWindowRadius + 1) * ht p)

/-- Every relevant fiber step admits a common adelic budget for its distances to the corresponding reduced steps. -/
theorem exists_fiber_step_reduction_budget {C : ℝ} (hC : d.HasNodeDegreeAndReductionBounds C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j}
    (hj : j < 2 * E.totalWindowRadius) :
    ∃ ε, HasAdelicReductionBudget d ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
      (fun P (E' : NodeFamilyReduction E P) ↦ (E'.1.divisorFiltration.evaluationFiber (p.1, p.2)).step (E.totalWindowRadius - j)) ε (exists_level_extension_gadget d E C p) := by
  have hR : 1 ≤ E.totalWindowRadius := by omega
  have hH := IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
  obtain ⟨ε, h0⟩ := exists_section_reduction_budget d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.repeatShuktaSubspace _).integerMatrixSubspaceImage (scalar_shift_compat (j + 1) (j + 1 + 2 * E.totalWindowRadius)) le_rfl
    (monomial_block_entries_le_one _ _)).pullbackTensorValuation (polynomialMulMatrix (integralNodeProductPolynomial E.integralNodeMatrices E.R) (j + 1) (j + 1 + 2 * E.totalWindowRadius))
    (one_le_pow₀ (by bound)) (node_product_mul_matrix_entries_le E _ _)
  have L := sum_matrix_errors_le_step_budget hj hH p
  rw [show intPairToRatPair p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    fiber_step_eq_section_pullback_eval E.toDivisorFiltrationData E.cast (cast_coprime_pair_ne_zero ℚ hp) hj]
  refine ⟨_, ((h2.integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) (one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h ↦ by
      simp_all [not_isCoprime_zero_zero]))) (binary_eval_entries_le_height_pow p j)).mono ?_).congr fun P E' ↦ ?_⟩
  · simp [exists_level_extension_gadget, card_prod, card_fin] at L ⊢
    grind
  · have hAggregateEquality := total_radius_eq_of_node_reduction E E'
    have := fiber_step_eq_section_pullback_eval E'.1 E'.2.1 (cast_coprime_pair_ne_zero _ hp) (hAggregateEquality ▸ hj)
    rw [E'.2.2.2, hAggregateEquality] at this
    simp_all
end NodeReductionEstimates
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open MetricCone ArithmeticShukta PolynomialFiltrations ContinuousValuedLattice Real Finset
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem fiber_degree_eq_sum_step_degrees (hp : IsCoprime p.1 p.2) : d.D (E.divisorFiltration.evaluationFiber (intPairToRatPair p)) =
    ∑ j ∈ Finset.range (2 * E.totalWindowRadius), -d.deg ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) := by
  have h0 := cast_coprime_pair_ne_zero ℚ hp
  rw [← d.adjusted_filtration_degree_trivial, d.adjusted_filtration_degree_eq_neg_sum (y := E.divisorFiltration.evaluationFiber (intPairToRatPair p)) _ (generated_output_of_nonzero_parameter _ E.fin h0) (E.convolution_fiber_has_integral_cutoff h0),
    IntegralNodeDegreeEstimates.sum_ioc_eq_reverse_range E.totalWindowRadius fun a ↦ d.localPointAdjustedDegree (PrimeLocalPointFamily.triv A) ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step a),
    ← Finset.sum_neg_distrib]
  simp [d.adjusted_subspace_degree_trivial]

theorem truncation_error_le (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : NodeFamilyReduction E P) :
    dist (A.reduceFiltration P (E.divisorFiltration.evaluationFiber (intPairToRatPair p))) (E'.1.divisorFiltration.evaluationFiber (p.1, p.2)) ^ 2 ≤
      4 * E.totalWindowRadius * ∑ j ∈ Finset.range (2 * E.totalWindowRadius),
        valuationDistance (A.red P ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)))
          ((E'.1.divisorFiltration.evaluationFiber (p.1, p.2)).step (E.totalWindowRadius - j)) := by
  set x := A.reduceFiltration P (E.divisorFiltration.evaluationFiber (intPairToRatPair p))
  set y := E'.1.divisorFiltration.evaluationFiber (p.1, p.2)
  have hx : IsBoundedGridFiltration x 1 E.totalWindowRadius := reduce_bounded_grid_filtration P (grid_filtration_one_iff_integer_steps.2 (E.convolution_fiber_has_integral_cutoff (cast_coprime_pair_ne_zero ℚ hp)))
  have hy : IsBoundedGridFiltration y 1 E.totalWindowRadius := total_radius_eq_of_node_reduction E E' ▸ grid_filtration_one_iff_integer_steps.2 (E'.1.convolution_fiber_has_integral_cutoff (cast_coprime_pair_ne_zero _ hp))
  have mean : x.slopeMoment = y.slopeMoment := by
    rw [reduceFiltration_mean_eq, E.generated_fiber_mean_eq_sum (p := intPairToRatPair p) (cast_coprime_pair_ne_zero ℚ hp),
      E'.1.generated_fiber_mean_eq_sum (cast_coprime_pair_ne_zero _ hp)]
    simp [E'.2.2.1, reduceFiltration_mean_eq]
  have key := (ValuedFiltration.dist_sq_and_norm_sq_sub_le_of_bounded hx.has_bounded_filtration_support hy.has_bounded_filtration_support).1
  simp [ValuedFiltration.integral_abs_slope_sub_eq_twice_rel mean, (integral_grid_step_eq_finset_sum one_pos (r := E.totalWindowRadius) (f := fun a ↦ rel (x.step a) (y.step a))
    (fun a ↦ by rw [hx.1 a, hy.1 a]) (fun a ha ↦ by
      simp [hy.has_bounded_filtration_support.low a (by linarith), rel])
    (fun a ha ↦ by
      simp [hx.has_bounded_filtration_support.high a (by linarith), rel])), one_mul, mul_one] at key
  rw [IntegralNodeDegreeEstimates.sum_ioc_eq_reverse_range E.totalWindowRadius fun a ↦ rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.totalWindowRadius * 2 = 4 * E.totalWindowRadius by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ rel_le_valuation_distance _ _) (by positivity))

theorem fiber_step_budget_le_node_budget {C₀ C} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) p :
    2 * (2 * E.totalWindowRadius * exists_level_extension_gadget d E C₀ p) ≤ d.nodeDegreeReductionBudget C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ ↦ d.filtration_degree_nonneg (E.fin v)
  have hh := projective_height_nonneg p
  have hR : 0 ≤ (E.totalWindowRadius : ℝ) := by simp
  have hL : 0 ≤ log (2 * E.H * (E.totalWindowRadius + 1)) := by exact_mod_cast log_natCast_nonneg _
  have hLargeIndexEstimate : log (2 * E.H * E.totalWindowRadius) ≤ log (2 * E.H * (E.totalWindowRadius + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.totalWindowRadius)).eq_or_lt with h | h
    · aesop
    · exact log_le_log (by simp_all) (by simp_all)
  simp [exists_level_extension_gadget, baseTower, ShuktaDegree.nodeDegreeReductionBudget]
  nlinarith [mul_le_mul_of_nonneg_left hLargeIndexEstimate (by positivity : 0 ≤ C₀ * E.totalWindowRadius ^ 3 * (2 * E.totalWindowRadius + 1)), mul_nonneg (pow_nonneg hR 3) hL, mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh, mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh, mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

/-- The fiber degree and aggregate reduction errors obey the same budget, with the local errors controlling squared filtration distances. -/
theorem node_degree_and_reduction_le_budget {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (restrictedIdentityWeight : d.HasNodeDegreeAndReductionBounds C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.divisorFiltration.evaluationFiber (intPairToRatPair p)) ≤ d.nodeDegreeReductionBudget C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeDegreeReductionBudget C E p) ∧
      ∀ P (E' : DivisorFiltrationData (A.res P).M k), E.IsNodeFamilyReduction P E' →
        dist (A.reduceFiltration P (E.divisorFiltration.evaluationFiber (intPairToRatPair p))) (E'.divisorFiltration.evaluationFiber (p.1, p.2)) ^ 2 ≤ 4 * E.totalWindowRadius * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.totalWindowRadius then (exists_fiber_step_reduction_budget d E restrictedIdentityWeight hp h).choose else 0
  have tr : ∀ j ∈ range (2 * E.totalWindowRadius), HasAdelicReductionBudget d ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
      (fun P (E' : NodeFamilyReduction E P) ↦ (E'.1.divisorFiltration.evaluationFiber (p.1, p.2)).step (E.totalWindowRadius - j)) (ε j) (exists_level_extension_gadget d E C₀ p) :=
    by grind
  have := fiber_step_budget_le_node_budget d E h₀ hC p
  have count : ∑ _j ∈ range (2 * E.totalWindowRadius), exists_level_extension_gadget d E C₀ p = 2 * E.totalWindowRadius * exists_level_extension_gadget d E C₀ p := by simp
  have :=
    fiber_degree_eq_sum_step_degrees d E hp ▸ count ▸ sum_le_sum fun j hj ↦ (tr j hj).neg_deg_le_reduction_budget
  have : 0 ≤ d.D (E.divisorFiltration.evaluationFiber (intPairToRatPair p)) := d.filtration_degree_nonneg (generated_output_of_nonzero_parameter _ E.fin (cast_coprime_pair_ne_zero ℚ hp))
  refine ⟨by linarith, fun P ↦ 2 * ∑ j ∈ range (2 * E.totalWindowRadius), ε j P,
    fun P ↦ mul_nonneg zero_le_two (sum_nonneg fun j hj ↦ (tr j hj).nonneg P), fun s ↦ ?_,
    fun P E' hPointwiseCompatibility ↦ (truncation_error_le E hp ⟨E', hPointwiseCompatibility⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ range (2 * E.totalWindowRadius), ∑ P ∈ s, ε j P * Real.log P := by
          simp [mul_sum, sum_mul, mul_assoc]
          exact sum_comm
      _ ≤ _ := by linarith [(sum_le_sum fun j hj ↦ (tr j hj).comparison_bound_of_compatibility s).trans_eq count]
  · simp [mul_sum]
    exact sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left ((tr j hj).tendsto_of_approximation P ⟨E', hPointwiseCompatibility⟩) (by positivity)

end NodeReductionEstimates
end Shukta
end
end
@[expose] public section

noncomputable section
namespace Shukta
namespace AbcNodePairings
open MetricCone ArithmeticShukta

open Finset in
theorem sum_ioc_eq_reverse_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (R - j)), NodeDegreeTelescoping.sum_signed_interval_eq_reverse_range]

/-- Returns the finite set of prime divisors of a natural number, using bundled primes. -/
def natPrimeFactorSet (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_prime_factor_set_iff_dvd {u : ℕ} (hu : u ≠ 0) {ℓ} : ℓ ∈ natPrimeFactorSet u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by grind)

theorem disjoint_prime_factors_of_coprime {u v : ℕ} (hu : u ≠ 0) (statusFlagWeight : v ≠ 0) (h : u.Coprime v) :
    Disjoint (natPrimeFactorSet u) (natPrimeFactorSet v) :=
  Finset.disjoint_left.2 fun _ h₁ h₂ ↦
    Finset.disjoint_left.1 ((Nat.disjoint_primeFactors hu statusFlagWeight).2 h)
      (Finset.mem_subtype.1 h₁) (Finset.mem_subtype.1 h₂)

theorem sum_log_mul_val_eq_log_nat {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ natPrimeFactorSet u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  simpa [mul_comm (Real.log _)] using
    NodeDegreeTelescoping.sum_prime_val_log_eq_log_abs (u := (u : ℤ)) fun ℓ h ↦
      (mem_prime_factor_set_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 h)

variable {A : ArithmeticShukta}

theorem valuation_pairing_eq_prime_factor_sum {u : ℕ} (hu : u ≠ 0) y z :
    A.valuationFiltrationPairingSum u y z = ∑ ℓ ∈ natPrimeFactorSet u, A.primeValuationFiltrationPairing ℓ u y z :=
  valuation_pairing_eq_sum_of_prime_cover (by simp_all) y z _ fun _ h ↦
    (mem_prime_factor_set_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem abs_mean_le_of_integral_cutoff (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) : |z.slopeMoment| ≤ R :=
  NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff hz

def subspaceCodimension (z : A.M.F) R (j : Fin (2 * R)) := 1 - RankedSubspaceSystem.subspaceRank (z.step (R - j))

theorem jet_rank_deficit_mem_Icc (j : Fin (2 * R)) : subspaceCodimension z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((RankedSubspaceSystem.subspace_rank_mono le_top).trans_eq A.mass), sub_le_self _ (RankedSubspaceSystem.subspace_rank_nonneg _)⟩

/-- Sums the rank deficits of the finite jet steps weighted by their positions in the descending grid. -/
def jetDeficitMoment (z : A.M.F) R := ∑ j : Fin (2 * R), subspaceCodimension z R j * j

theorem jet_deficit_moment_nonneg : 0 ≤ jetDeficitMoment z R :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (jet_rank_deficit_mem_Icc j).1 (Nat.cast_nonneg _)

theorem jet_deficit_moment_le_two_mul_sq : jetDeficitMoment z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (Nat.cast_nonneg _) (jet_rank_deficit_mem_Icc j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)), ← Nat.cast_sum]
  norm_cast
  rw [Finset.sum_range_id]
  apply Nat.div_le_of_le_mul
  nlinarith [Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)]

open Finset in
/-- The weighted sum of jet rank deficits against an affine function equals its constant contribution minus its slope times the deficit moment. -/
theorem sum_deficit_mul_affine_eq (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, subspaceCodimension z R j * f j = α * (R - z.slopeMoment) - β * jetDeficitMoment z R := by
  have hsum : ∑ j, subspaceCodimension z R j = R - z.slopeMoment := by
    simp [subspaceCodimension, sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun j ↦ RankedSubspaceSystem.subspaceRank (z.step (R - j))),
      NodeDegreeTelescoping.sum_integer_step_ranks_eq hz]
    ring
  rw [← hsum, jetDeficitMoment, mul_sum, mul_sum, ← sum_sub_distrib]
  grind

open Real in
theorem mul_log_twice_nat_le_quadratic {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    mulLogTwiceNat m ≤ 32 * n ^ 2 * log (2 * n) := by
  refine (monotone_log_size_bound h).trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mulLogTwiceNat
  push_cast
  calc
    _ ≤ (8 * n ^ 2 : ℝ) * log ((2 * n) ^ 4) := by
      gcongr
      nlinarith [pow_le_pow_right₀ hn' (by decide : 2 ≤ 4)]
    _ = _ := by rw [log_pow]; ring

open Matrix

/-- Records the four-node configuration for coprime inputs satisfying the sum relation, including radii, generating conditions, and excluded local primes. -/
structure AbcNodeConfiguration (a b c : ℕ) (E : PolynomialFiltrations.DivisorFiltrationData A.M 4) (R₀ R₁ : ℕ) (ν : PrimeLocalPointFamily A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  localMatrixComap : Nat.Coprime a b
  triple_radius_pos : 1 ≤ R₀
  fourth_radius_pos : 1 ≤ R₁
  fin : ∀ v, A.IsFinitelyGeneratedFiltration (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  replicateSubspace : (fun v ↦ E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace AbcNodeConfiguration
variable {a b c : ℕ} {E : PolynomialFiltrations.DivisorFiltrationData A.M 4} {R₀ R₁ : ℕ} {ν} (h : AbcNodeConfiguration a b c E R₀ R₁ ν)
include h

theorem totalWindowRadius : E.totalWindowRadius = 3 * R₀ + R₁ := by
  simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, h.range, Fin.sum_univ_four]
  omega

theorem abc_left_ne_zero : a ≠ 0 := Nat.ne_of_gt h.a_pos

theorem abc_right_ne_zero : b ≠ 0 := Nat.ne_of_gt (h.a_pos.trans h.le)

theorem abc_sum_ne_zero : c ≠ 0 := Nat.ne_of_gt (h.add ▸ Nat.add_pos_left h.a_pos b)

theorem abc_left_coprime_sum : Nat.Coprime a c := h.add ▸ Nat.coprime_self_add_right.2 h.localMatrixComap

theorem abc_right_coprime_sum : Nat.Coprime b c := h.add ▸ Nat.coprime_add_self_right.2 h.localMatrixComap.symm

theorem fourth_node_has_integral_cutoff : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v.castSucc) R₀ := by
  have hi := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using hi

theorem prime_divisors_disjoint_local_support {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (hWitnessMembership : u ≠ 0) :
    Disjoint (natPrimeFactorSet u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν ↦ h.off ℓ hν (((mem_prime_factor_set_iff_dvd hWitnessMembership).1 hℓ).trans hu)

open NodeDegreeTelescoping (centered_norm_le_norm)

open Nat in
theorem strictThresholdStep (d : ShuktaDegree A) {C : ℝ} (hC : d.HasNodeTelescopingDegreeBound C) :
    d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) +
        Real.log c * ((E.totalWindowRadius + ∑ v, (E.z v).slopeMoment) * (R₁ - (E.z 3).slopeMoment)) ≤
      -d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (1, -1)) + Real.log c * radialNorm (E.z 3).centerBySlopeMoment * radialNorm (E.evaluationFiber (1, -1)).centerBySlopeMoment +
        Real.log 2 * (R₁ * E.totalWindowRadius) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.totalWindowRadius) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast pos_of_ne_zero h.abc_sum_ne_zero
  have hu0 : a + c ≠ 0 := by aesop
  have hcop : IsCoprime (c : ℤ) (-(a : ℤ)) := (isCoprime_iff_coprime.2 h.abc_left_coprime_sum.symm).neg_right
  obtain ⟨s, t, hst⟩ := hcop
  let g : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
    ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0], !![c, -a; -t, s]]
  have hdet (v : Fin 4) : (g v).det = 1 := by
    fin_cases v <;> simp [g, det_fin_two_of]
    grind
  have hrow (v : Fin 4) : castIntMatrix ℚ (g v) 0 = E.g v 0 := by
    rw [congrFun h.replicateSubspace v]
    fin_cases v <;> ext j <;> fin_cases j <;> simp [g, one_apply]
  let E' : IntegralNodeFamily A 4 :=
    ⟨⟨fun v ↦ castIntMatrix ℚ (g v), fun v ↦ by rw [castIntMatrix, ← Int.cast_det, hdet]; simp,
      fun v w hvw ↦ by simpa only [hrow] using E.pairwise_distinct_directions hvw,
      E.z, E.R, E.int⟩, g, fun _ ↦ rfl, hdet, h.fin, _,
      fun v ↦ Finset.le_sup (f := fun v ↦ intMatrixMaxAbs (g v)) (Finset.mem_univ v)⟩
  have hoff : E.IsOffDivisor (1, -1) := by
    refine ⟨by simp, fun v ↦ ?_⟩
    rw [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, congrFun h.replicateSubspace v]
    have hc' : (0 : ℚ) < c := by exact_mod_cast hc
    fin_cases v <;> simp
    linarith
  obtain ⟨hoff', hfiber⟩ := fiber_eq_of_node_rows_eq (D' := E'.toDivisorFiltrationData) hrow rfl rfl hoff
  have hq : intPairToRatPair (1, -1) = (1, -1) := by decide
  let P (v : Fin 4) := if v = 3 then natPrimeFactorSet (a + c) else ∅
  have key := (hC E' (1, -1) ν P isCoprime_one_left (hq.symm ▸ hoff') (by
    intro v w hvw
    simp only [P]
    split_ifs <;> simp_all) (fun v ↦ by
    dsimp [P]
    split
    · exact h.prime_divisors_disjoint_local_support (dvd_mul_left _ _) hu0
    · simp)).1
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by
    simp [E', IntegralNodeFamily.u, g, add_comm]
  have hlog : primeValuationLogSum (natPrimeFactorSet (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simpa only [primeValuationLogSum, mul_comm (Real.log _)] using sum_log_mul_val_eq_log_nat hu0
  rw [hq, hfiber, show E'.totalWindowRadius = E.totalWindowRadius from rfl,
    sections_eq_of_node_rows_eq (D' := E'.toDivisorFiltrationData) hrow rfl rfl,
    ← E.generated_fiber_eq_of_avoids_nodes hoff] at key
  simp [ht, Fin.sum_univ_four, P, hu3, hlog, show E'.R = E.R from rfl, show E'.z = E.z from rfl,
    h.range, -Nat.cast_add, -Int.natCast_add,
    show ∀ u, primeValuationLogSum ∅ u = 0 by simp [primeValuationLogSum],
    ← valuation_pairing_eq_prime_factor_sum hu0] at key
  rw [← E.generated_fiber_mean_eq_sum hoff.1, ← E.generated_fiber_eq_of_avoids_nodes hoff]
  set y := E.divisorFiltration.evaluationFiber ((1 : ℚ), (-1 : ℚ))
  have hy : PolynomialFiltrations.IsBoundedIntegralFiltration y E.totalWindowRadius :=
    E.convolution_fiber_has_integral_cutoff hoff.1
  have hz₃ := h.fourth_node_has_integral_cutoff
  have hP := mul_nonneg (neg_le_iff_add_nonneg.1 (abs_le.1 (abs_mean_le_of_integral_cutoff hy)).1)
    (sub_nonneg.2 (abs_le.1 (abs_mean_le_of_integral_cutoff hz₃)).2)
  have hG := (abs_le.1 (abs_valuation_pairing_le_log_mul_norm (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, abs_cast] at hG
  have hN := mul_nonneg (radial_norm_nonneg (E.z 3).centerBySlopeMoment)
    (radial_norm_nonneg y.centerBySlopeMoment)
  have hLogLower : Real.log c ≤ Real.log (a + c : ℕ) := by bound
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  linarith [mul_le_mul_of_nonneg_right hLogLower hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (centered_norm_le_norm hz₃) (centered_norm_le_norm hy) (radial_norm_nonneg _)
      (cast_nonneg _)) (Real.log_nonneg one_le_two)]

end AbcNodeConfiguration

open SubspaceSystem.Sub HasRoutingSizeBound
variable (d : ShuktaDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_int_fromCols_append_identity : castIntMatrix ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (castIntMatrix ℚ r) 1 := by
  rw [int_matrix_cast_fromCols, int_matrix_cast_one]

open Submodule IntegralNodeDegreeEstimates in
theorem chosenEndomorphismGraph (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    let p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
    let K := integerMatrixKernelPart (fromCols r 1) (shuktaSubspaceDirectSum Γ S)
    integerMatrixSubspaceImage p K = Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r) ∧
      integerMatrixKernelPart p K = ⊥ := by
  dsimp
  let p : Matrix ι (ι ⊕ κ) ℚ := fromCols 1 0
  let g := castIntMatrix ℚ r
  let G := IntegralNodeDegreeEstimates.chosenEndomorphismGraph (-g) S
  have hg : integerMatrixKernelPart (fromCols r 1) (shuktaSubspaceDirectSum Γ S) =
      G ⊓ Γ.pullbackTensorValuation p := by
    ext x
    simp [integerMatrixKernelPart, cast_int_fromCols_append_identity, p, G, g, graphComparison,
      mem_subspace_direct_sum, generated_action_fromCols_apply, generated_subspace_action_neg_apply,
      ← neg_add, -neg_add_rev, and_assoc, and_comm]
  have hs : S.pullbackTensorValuation (-g) = S.pullbackTensorValuation g := by
    ext x
    simp [generated_subspace_action_neg_apply]
  rw [hg]
  simp only [integerMatrixSubspaceImage, integerMatrixKernelPart, int_matrix_cast_fromCols,
    int_matrix_cast_one, int_matrix_cast_zero_rat]
  change (G ⊓ Γ.pullbackTensorValuation p).map p = Γ ⊓ S.pullbackTensorValuation g ∧
    (G ⊓ Γ.pullbackTensorValuation p) ⊓ pullbackTensorValuation p ⊥ = ⊥
  rw [subspace_inf_pullback_map, endomorphism_graph_map_inl_top, hs, inf_comm _ Γ]
  exact ⟨rfl, bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq (graph_inf_left_projection_kernel_bot (-g) S))⟩

open RankedSubspaceSystem in
/-- The block row on a direct sum is surjective when the ranks of the summands and the pullback intersection have the stated difference. -/
theorem graph_row_image_top_of_rank_eq
    (h : subspaceRank Γ + subspaceRank S = subspaceRank (Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r)) + Fintype.card κ) :
    integerMatrixSubspaceImage (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S) = ⊤ := by
  obtain ⟨image, kernel⟩ := chosenEndomorphismGraph r Γ S
  simp only [integerMatrixSubspaceImage, integerMatrixKernelPart] at image kernel ⊢
  have project := rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (integerMatrixKernelPart (fromCols r 1) (shuktaSubspaceDirectSum Γ S))
  rw [image, kernel, subspace_rank_bot, add_zero] at project
  apply eq_of_le_of_rank_ge le_top
  rw [rank_top_eq_card_mul_system_rank, A.mass, mul_one]
  linarith [subspace_rank_direct_sum Γ S,
    rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (fromCols r 1)) (shuktaSubspaceDirectSum Γ S)]

/-- The degree of a graph pullback intersection is bounded below by the two input degrees and the local defects, with matrix corrections. -/
theorem adjusted_degree_inf_comap_ge ν (hΓ : A.IsGeneratedSubspace Γ) (hS : A.IsGeneratedSubspace S)
    (top : integerMatrixSubspaceImage (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.localPointAdjustedDegree ν Γ + d.localPointAdjustedDegree ν S + ∑ ℓ ∈ s, Real.log ℓ * A.localMatrixDefectReal ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (shuktaSubspaceDirectSum Γ S) +
        RankedSubspaceSystem.subspaceRank S * Real.log q - d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum Γ S) (fromCols (castIntMatrix ℚ r) (q • 1)) -
        mulLogTwiceNat (Fintype.card ι + Fintype.card κ) ≤ d.localPointAdjustedDegree ν (Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r)) := by
  have hX := isGeneratedSubspace_direct_sum hΓ hS
  have hK := isGeneratedSubspace_int_kernel_part (fromCols r 1) hX
  obtain ⟨h₁, h₂⟩ := chosenEndomorphismGraph r Γ S
  have a := d.adjusted_degree_split_with_local_defect ν (fromCols r 1) hX s hs
  have b := d.adjusted_degree_split_with_local_defect ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.rat_degree_defect_int_cast hX, cast_int_fromCols_append_identity, top, d.adjusted_subspace_degree_top, d.adjusted_degree_direct_sum ν hΓ hS] at a
  rw [← d.rat_degree_defect_int_cast hK, int_matrix_cast_fromCols, int_matrix_cast_one, int_matrix_cast_zero_rat, h₁, h₂, d.adjusted_subspace_degree_bot, Finset.sum_empty] at b
  have c := d.rat_defect_scale_cols_kernel_identity hΓ hS (castIntMatrix ℚ r) 1 hq.ne'
  have e := d.rat_defect_left_projection_le (isGeneratedSubspace_inf hX (isGeneratedSubspace_comap (fromCols (castIntMatrix ℚ r) (q • 1)) isGeneratedSubspace_bot))
  rw [subspace_map_one, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp [integerMatrixKernelPart, cast_int_fromCols_append_identity] at a b
  linarith
end AbcNodePairings

universe u

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

omit [Fintype κ] in
theorem sum_smul_columns_mem {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit ↦ x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit ↦ generated_subspace_action M.W t x k) ∈ V.1 := by
  simpa [generated_subspace_action_apply, Finset.sum_fn] using
    V.1.sum_mem (t := Finset.univ) fun i _ ↦ h i (mem_subspace_map.2 ⟨_, hx i, rfl⟩)

end SubspaceSystem.Sub

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open SubspaceSystem SubspaceSystem.Sub RankedSubquotientCalculus

/-- Coordinate constraints on a subspace give a lower bound for its relative codimension in a replicated subspace. -/
theorem sum_coordinate_rel_le_pow_rel (U : M.toSubspaceSystem.Sub Unit) (V : J → M.toSubspaceSystem.Sub Unit) {X : M.toSubspaceSystem.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit ↦ x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  let e := (Equiv.punitProd J).symm
  have hu : reindexSubspace e (U.pow J) = indexedSubspaceProduct (fun _ : J ↦ U) := by
    ext x
    simp [e, mem_reindexed_subspace_iff, mem_indexed_subspace_product, mem_subspace_coordinate_power]
  rw [← rel_reindex_subspace M e, hu, ← M.rel_product_eq_sum (fun _ ↦ U)]
  exact M.rel_le_rel_of_right_ge _ fun x hx ↦
    mem_indexed_subspace_product.2 (h _ (mem_reindexed_subspace_iff.1 hx))

end RelativeRankSubspaceSystem

end Shukta
end
end
end
end
