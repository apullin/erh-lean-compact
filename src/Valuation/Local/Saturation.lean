module

public import RankedSubspace.FilteredSymmetries
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Partition.EntropyInputs
import Ultraproduct.TightFiltrations
public import RankedSubspace.IndependentSublattices
public import Filtration.Partition.QuantileGeometry

/-! Constructs saturation from asymptotic shift slopes and proves its modularity, rank-nullity, and degree integral formulas. -/

section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.ClosedSystemBasic
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_rel_tendsto_zero_sandwich (h : Tendsto (fun n ↦ T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n ↦
    (T.rel_le_rel_of_left_le (hX n) Y).trans (T.rel_le_rel_of_right_ge _ (hY n))

theorem tendsto_rel_sup_right_of_zero (h : Tendsto (fun n ↦ T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n ↦ T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun _ ↦ T.rel_sup_sup_le _ _ X

/-- A bounded antitone sequence in the distinguished sublattice converges in relative rank to a lower bound in the sublattice. -/
theorem antitone_lattice_seq_inf_limit (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n ↦ T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n ↦ T.strict (h0 n), hB⟩

/-- A bounded monotone sequence in the distinguished sublattice converges in relative rank to an upper bound in the sublattice. -/
theorem monotone_lattice_seq_sup_limit (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n ↦ T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n ↦ T.strict (h0 n), hB⟩

theorem rel_truncate_shift_base_ne_top φ (hS : S ∈ T.C ι) : T.rel (T.truncateAtLevel φ S) (T.approx_tensor_pow φ (T.o.pow ι)) ≠ ∞ :=
  T.relative_rank_ne_top ⟨_, truncateAtLevel_mem_lattice_of_closed φ hS⟩ ⟨_, shift_base_pow_mem_lattice φ⟩

theorem truncate_succ_sup_shift_eq n S : T.truncateAtLevel (n + 1 : ℕ) S ⊔ T.approx_tensor_pow n (T.o.pow ι) = T.truncateAtLevel n S :=
  truncateAtLevel_idem_of_le (by exact_mod_cast n.le_succ) S

/-- Every antitone sequence of closed subspaces has a closed limit approached at every truncation level. -/
theorem exists_closed_inf_antitone_seq (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.truncateAtLevel n S ≤ T.truncateAtLevel n (A k)) ∧
      Tendsto (fun k ↦ T.rel (T.truncateAtLevel n (A k)) (T.truncateAtLevel n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := antitone_lattice_seq_inf_limit (A := fun k ↦ T.truncateAtLevel n (A k)) (fun k ↦ truncateAtLevel_mem_lattice_of_closed _ (hA k))
    (fun k l h ↦ truncateAtLevel_mono_subspace _ (anti h)) (rel_truncate_shift_base_ne_top n (hA 0)) fun k ↦
      T.rel_le_rel_of_right_ge _ (shift_base_pow_le_truncate _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.approx_tensor_pow n (T.o.pow ι) := by
    have hs := by simpa only [truncate_succ_sup_shift_eq] using tendsto_rel_sup_right_of_zero (hlim (n + 1)) (T.approx_tensor_pow n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.approx_tensor_pow n (T.o.pow ι) ≤ T.truncateAtLevel n (A k) :=
      truncate_succ_sup_shift_eq n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_rel_tendsto_zero_sandwich (B := fun _ ↦ _) hs (hle n) fun _ ↦ le_rfl)
      (le_of_rel_tendsto_zero_sandwich (B := fun _ ↦ _) (hlim n) le fun _ ↦ le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ ↦
    ⟨hS, fun n ↦ (show T.truncateAtLevel n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

/-- Every bounded-above monotone sequence of closed subspaces has a closed limit approached at every truncation level. -/
theorem exists_closed_sup_monotone_seq (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.truncateAtLevel n (A k) ≤ T.truncateAtLevel n S) ∧
        Tendsto (fun k ↦ T.rel (T.truncateAtLevel n S) (T.truncateAtLevel n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := monotone_lattice_seq_sup_limit (A := fun k ↦ T.truncateAtLevel n (A k)) (fun k ↦ truncateAtLevel_mem_lattice_of_closed _ (hA k))
    (fun k l h ↦ truncateAtLevel_mono_subspace _ (mono h)) (rel_truncate_shift_base_ne_top n hU) fun k ↦
      (T.rel_le_rel_of_left_le (truncateAtLevel_mono_subspace _ (hAU k)) _).trans (T.rel_le_rel_of_right_ge _ (shift_base_pow_le_truncate _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.approx_tensor_pow n (T.o.pow ι) := by
    have hs := by simpa only [truncate_succ_sup_shift_eq] using tendsto_rel_sup_right_of_zero (hlim (n + 1)) (T.approx_tensor_pow n (T.o.pow ι))
    have le k : T.truncateAtLevel n (A k) ≤ L (n + 1) ⊔ T.approx_tensor_pow n (T.o.pow ι) :=
      truncate_succ_sup_shift_eq n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_rel_tendsto_zero_sandwich (A := fun _ ↦ _) (hlim n) (fun _ ↦ le_rfl) le)
      (le_of_rel_tendsto_zero_sandwich (A := fun _ ↦ _) hs (fun _ ↦ le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ ↦
    ⟨hS, fun n ↦ (show T.truncateAtLevel n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem closedInf_eq_of_isClosedInf {s : Set (T.Sub ι)} (h : T.IsClosedInf s S) : T.closedInf s = S := by
  have e : ∃ S, T.IsClosedInf s S := ⟨S, h⟩
  simp only [closedInf, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem closedSup_eq_of_isClosedSup {s : Set (T.Sub ι)} (h : T.IsClosedSup s S) : T.closedSup s = S := by
  have e : ∃ S, T.IsClosedSup s S := ⟨S, h⟩
  simp only [closedSup, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

/-- An antitone curve of closed subspaces has a closed infimum approached in truncated relative rank. -/
theorem exists_closedInf_antitone_curve {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.IsClosedInf (Set.range A) S ∧
      ∀ φ, Tendsto (fun t ↦ T.rel (A t) (T.truncateAtLevel φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := exists_closed_inf_antitone_seq (A := fun k : ℕ ↦ A k) (fun k ↦ hA k)
    fun k l h ↦ anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA ↦ le_of_forall_le_nat_truncate hB hS fun n ↦ ?_⟩, fun φ ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_forall_le_nat_truncate hS (hA t) fun n ↦
      ((le_truncateAtLevel _ S).trans ((hle n).1 ⌈t⌉₊)).trans (truncateAtLevel_mono_subspace _ (anti (Nat.le_ceil t)))
  · exact le_of_rel_tendsto_zero_sandwich (B := fun _ ↦ _) (hle n).2
      (fun k ↦ (hBA _ ⟨k, rfl⟩).trans (le_truncateAtLevel _ _)) fun _ ↦ le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.rel_le_rel_of_left_le ((anti (Nat.floor_le ht)).trans (le_truncateAtLevel _ _)) _).trans
      (T.rel_le_rel_of_right_ge _ (truncateAtLevel_anti_level (Nat.le_ceil φ) S))

/-- A bounded-above monotone curve of closed subspaces has a closed supremum approached in truncated relative rank. -/
theorem exists_closedSup_monotone_curve {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.IsClosedSup (Set.range A) S ∧
      ∀ φ, Tendsto (fun t ↦ T.rel S (T.truncateAtLevel φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := exists_closed_sup_monotone_seq (A := fun k : ℕ ↦ A k) (fun k ↦ hA k)
    (fun k l h ↦ mono (Nat.cast_le.2 h)) hU fun k ↦ hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB ↦ le_of_forall_le_nat_truncate hS hB fun n ↦ ?_⟩, fun φ ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_forall_le_nat_truncate (hA t) hS fun n ↦
      ((mono (Nat.le_ceil t)).trans (le_truncateAtLevel _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact le_of_rel_tendsto_zero_sandwich (A := fun _ ↦ _) (hle n).2 (fun _ ↦ le_truncateAtLevel _ _)
      fun k ↦ truncateAtLevel_mono_subspace _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ ↦ zero_le) fun t ↦ ?_
    exact (T.rel_le_rel_of_right_ge _
      ((truncateAtLevel_mono_subspace _ (mono (Nat.floor_le t.2))).trans (truncateAtLevel_anti_level (Nat.le_ceil φ) _))).trans
      (T.rel_le_rel_of_left_le (le_truncateAtLevel _ S) _)

theorem rel_closed_base_pow_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (truncateAtLevel_mem_lattice_of_closed 0 hS)).1 (T.rel_le_rel_of_left_le (le_truncateAtLevel 0 S) _)

theorem mem_lattice_of_closed_rel_ne_top (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := antitone_lattice_seq_inf_limit (A := fun n : ℕ ↦ T.truncateAtLevel n S) (fun n ↦ truncateAtLevel_mem_lattice_of_closed _ hS)
    (fun m n h ↦ truncateAtLevel_anti_level (Nat.cast_le.2 h) S) h fun n ↦
      (T.rel_le_rel_of_right_ge _ (le_truncateAtLevel _ S)).trans <| (T.rel_sup_left_eq _ S).le.trans <|
        T.rel_le_rel_of_left_le (T.shift_le_self_of_nonneg _ (Nat.cast_nonneg 0) _ (T.lattice_le_closed ι (T.base_pow_mem_lattice ι))) S
  exact le_antisymm (le_of_forall_le_nat_truncate (T.lattice_le_closed ι hB) hS hBS)
    (le_of_rel_tendsto_zero_sandwich (B := fun _ ↦ B) hlim (fun _ ↦ le_truncateAtLevel _ S) fun _ ↦ le_rfl) ▸ hB

end Shukta.ClosedSystemBasic
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem base_pow_mem_closed : T.o.pow ι ∈ T.C ι := T.lattice_le_closed ι (T.base_pow_mem_lattice ι)
theorem le_of_forall_le_nat_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.truncateAtLevel φ S') : S ≤ S' :=
  ClosedSystemBasic.le_of_forall_le_nat_truncate hS hS' h
open ClosedSystemBasic in
theorem shift_zero_closed (hS : S ∈ T.C ι) : T.approx_tensor_pow 0 S = S :=
  eq_of_forall_truncateAtLevel_eq (T.shift_mem_closed 0 S hS) hS fun φ ↦ by
    rw [truncateAtLevel_shift_eq 0 φ hS, shift_zero_lattice (truncateAtLevel_mem_lattice_of_closed _ hS), sub_zero]
open ClosedSystemBasic in
theorem shift_add_closed s t (hS : S ∈ T.C ι) : T.approx_tensor_pow (s + t) S = T.approx_tensor_pow s (T.approx_tensor_pow t S) :=
  eq_of_forall_truncateAtLevel_eq (T.shift_mem_closed _ S hS) (T.shift_mem_closed s _ (T.shift_mem_closed t S hS)) fun φ ↦ by
    rw [truncateAtLevel_shift_eq (s + t) φ hS, truncateAtLevel_shift_eq s φ (T.shift_mem_closed t S hS), truncateAtLevel_shift_eq t _ hS,
      shift_add_lattice s t (truncateAtLevel_mem_lattice_of_closed _ hS), sub_sub]
private theorem shift_neg_shift_closed t (hS : S ∈ T.C ι) : T.approx_tensor_pow (-t) (T.approx_tensor_pow t S) = S := by
  rw [← shift_add_closed _ _ hS, neg_add_cancel, shift_zero_closed hS]
open ClosedSystemBasic in
private theorem shift_mono_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.approx_tensor_pow t S ≤ T.approx_tensor_pow t S' :=
  le_of_forall_le_nat_truncate (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS') fun n ↦ by
    rw [truncateAtLevel_shift_eq t _ hS']
    exact ((le_truncateAtLevel (n : ℝ) _).trans (truncateAtLevel_shift_eq t _ hS).le).trans <|
      shift_mono_lattice t (truncateAtLevel_mem_lattice_of_closed _ hS) (truncateAtLevel_mem_lattice_of_closed _ hS') (truncateAtLevel_mono_subspace _ h)
theorem shift_le_shift_iff_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t S ≤ T.approx_tensor_pow t S' ↔ S ≤ S' := by
  refine ⟨fun h ↦ ?_, shift_mono_closed t hS hS'⟩
  have := shift_mono_closed (-t) (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS') h
  rwa [shift_neg_shift_closed t hS, shift_neg_shift_closed t hS'] at this
theorem shift_anti_closed {s t} (h : s ≤ t) (hS : S ∈ T.C ι) : T.approx_tensor_pow t S ≤ T.approx_tensor_pow s S := by
  rw [show t = s + (t - s) by ring, shift_add_closed s _ hS]
  exact shift_mono_closed s (T.shift_mem_closed _ S hS) hS (T.shift_le_self_of_nonneg _ (sub_nonneg.2 h) S hS)
private theorem shift_le_iff_le_neg_shift t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t S ≤ S' ↔ S ≤ T.approx_tensor_pow (-t) S' := by
  rw [← shift_le_shift_iff_closed (-t) (T.shift_mem_closed t S hS) hS', shift_neg_shift_closed t hS]
private theorem le_shift_iff_neg_shift_le t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.approx_tensor_pow t S' ↔ T.approx_tensor_pow (-t) S ≤ S' := by
  rw [← shift_le_shift_iff_closed (-t) hS (T.shift_mem_closed t S' hS'), shift_neg_shift_closed t hS']
theorem shift_bot_eq_bot (t : ℝ) : T.approx_tensor_pow t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((shift_le_iff_le_neg_shift t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem shift_sup_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t (S ⊔ S') = T.approx_tensor_pow t S ⊔ T.approx_tensor_pow t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS')
  exact le_antisymm
    ((shift_le_iff_le_neg_shift t h h').2 (sup_le ((shift_le_iff_le_neg_shift t hS h').1 le_sup_left) ((shift_le_iff_le_neg_shift t hS' h').1 le_sup_right)))
    (sup_le (shift_mono_closed t hS h le_sup_left) (shift_mono_closed t hS' h le_sup_right))
theorem shift_inf_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t (S ⊓ S') = T.approx_tensor_pow t S ⊓ T.approx_tensor_pow t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS')
  exact le_antisymm (le_inf (shift_mono_closed t h hS inf_le_left) (shift_mono_closed t h hS' inf_le_right))
    ((le_shift_iff_neg_shift_le t h' h).2 (le_inf ((le_shift_iff_neg_shift_le t h' hS).1 inf_le_left) ((le_shift_iff_neg_shift_le t h' hS').1 inf_le_right)))
open ClosedSystemBasic in
theorem shift_map_closed t (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.approx_tensor_pow t (S.map g) = (T.approx_tensor_pow t S).map g := by
  have hg := T.map_mem_closed g S hS
  refine eq_of_forall_truncateAtLevel_eq (T.shift_mem_closed t _ hg) (T.map_mem_closed g _ (T.shift_mem_closed t S hS)) fun φ ↦ ?_
  rw [truncateAtLevel_shift_eq t φ hg, truncateAtLevel_map_eq (φ - t) g S,
    shift_map_sup_lattice t g (truncateAtLevel_mem_lattice_of_closed _ hS) (shift_base_pow_mem_lattice _), shift_shift_base_pow,
    ← truncateAtLevel_shift_eq t φ hS, truncateAtLevel_map_eq φ g (T.approx_tensor_pow t S)]
private theorem le_comap_shift_iff_closed (t : ℝ) g {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.approx_tensor_pow t A).pullbackTensorValuation g ↔ T.approx_tensor_pow (-t) X ≤ A.pullbackTensorValuation g := by
  rw [← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, ← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, ← shift_map_closed _ g hX, le_shift_iff_neg_shift_le t (T.map_mem_closed g X hX) hA]
theorem shift_inf_comap_closed t g (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.approx_tensor_pow t (S ⊓ B.pullbackTensorValuation g) = T.approx_tensor_pow t S ⊓ (T.approx_tensor_pow t B).pullbackTensorValuation g := by
  have hL := T.inf_comap_mem_closed g S hS B hB
  have hR := T.inf_comap_mem_closed g _ (T.shift_mem_closed t S hS) _ (T.shift_mem_closed t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, le_comap_shift_iff_closed t g (T.shift_mem_closed t _ hL) hB, shift_neg_shift_closed t hL]
    exact ⟨shift_mono_closed t hL hS inf_le_left, inf_le_right⟩
  · rw [le_shift_iff_neg_shift_le t hR hL, le_inf_iff, ← le_comap_shift_iff_closed t g hR hB]
    exact ⟨(le_shift_iff_neg_shift_le t hR hS).1 inf_le_left, inf_le_right⟩
theorem shift_directSum_closed t (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.approx_tensor_pow t (S.degree_direct_sum_of_generated B) = (T.approx_tensor_pow t S).degree_direct_sum_of_generated (T.approx_tensor_pow t B) := by
  have hL := T.directSum_mem_closed S hS B hB
  have hR := T.directSum_mem_closed _ (T.shift_mem_closed t S hS) _ (T.shift_mem_closed t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.approx_tensor_pow t A).degree_direct_sum_of_generated (T.approx_tensor_pow t B') ↔ T.approx_tensor_pow (-t) X ≤ A.degree_direct_sum_of_generated B') := by
    intro X hX A B' hA hB'
    rw [SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, le_inf_iff, le_inf_iff, le_comap_shift_iff_closed t _ hX hA, le_comap_shift_iff_closed t _ hX hB']
  refine le_antisymm ((key (T.shift_mem_closed t _ hL) hS hB).2 (shift_neg_shift_closed t hL).le) ?_
  exact (le_shift_iff_neg_shift_le t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem subspace_pow_unit_eq (n : T.Sub Unit) : n.pow Unit = n := SubspaceSystem.Sub.subspace_pow_unit_eq n
private theorem finset_sup_mem_closed {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb ↦ (T.C ι).sup_mem ha hb) fun j _ ↦ h j
private theorem shift_finset_sup_closed (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.approx_tensor_pow t (s.sup A) = s.sup fun j ↦ T.approx_tensor_pow t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact shift_bot_eq_bot t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, shift_sup_closed t (h j) (finset_sup_mem_closed s h), ih]
theorem matrixSup_mem_closed v {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    SubspaceSystem.Sub.matrixSupSubspace v V ∈ T.C ι :=
  finset_sup_mem_closed _ fun i ↦ T.map_mem_closed _ _ (h i)
open SubspaceSystem in
theorem shift_matrixSup_closed t (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.approx_tensor_pow t (Sub.matrixSupSubspace v V) = Sub.matrixSupSubspace v fun i ↦ T.approx_tensor_pow t (V i) := by
  unfold Sub.matrixSupSubspace
  rw [shift_finset_sup_closed t Finset.univ (A := fun i ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) (V i)) fun i ↦
    T.map_mem_closed _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ ↦ shift_map_closed t _ (h i)
private theorem pow_eq_matrixSup_one [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = SubspaceSystem.Sub.matrixSupSubspace (1 : Matrix ι ι ℤ) fun _ ↦ n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ ↦ ?_)
  · rw [SubspaceSystem.Sub.subspace_pow_eq_inf_pullbacks]
    refine SubspaceSystem.Sub.inf_comap_le_of_sum_matrix_products (fun j ↦ reindexMatrix ℤ fun _ : Unit ↦ j)
      (fun j ↦ Matrix.of fun i _ ↦ (1 : Matrix ι ι ℤ) i j) ?_ fun j ↦
        Finset.le_sup (f := fun j ↦ SubspaceSystem.Sub.localFiltrationBoxDefect (fun i ↦ (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, reindexMatrix, Matrix.one_apply]
  · have := SubspaceSystem.Sub.matrix_map_pow_le (Matrix.of fun i (_ : Unit) ↦ (1 : Matrix ι ι ℤ) i j) n
    rwa [SubspaceSystem.Sub.subspace_pow_unit_eq] at this
theorem coordinate_power_mem_system {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact pow_eq_matrixSup_one (ι := ι) n ▸ matrixSup_mem_closed 1 fun _ ↦ h
theorem pow_mem_lattice_of_mem {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toShiftedLatticeSystem.coordinate_power_mem_system h
theorem shift_pow_closed (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.approx_tensor_pow t (n.pow ι) = (T.approx_tensor_pow t n).pow ι := by
  classical
  rw [pow_eq_matrixSup_one, shift_matrixSup_closed t 1 fun _ ↦ h, pow_eq_matrixSup_one]
theorem shift_mem_lattice t (hS : S ∈ T.L ι) : T.approx_tensor_pow t S ∈ T.L ι := ClosedSystemBasic.shift_mem_lattice t hS
private theorem rel_eq_iSup_real_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S') := by
  rw [ClosedSystemBasic.rel_eq_iSup_nat_truncate hS hS']
  exact (ClosedSystemBasic.rel_truncateAtLevel_mono S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
open ClosedSystemBasic in
theorem rel_shift_closed_eq t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.approx_tensor_pow t S) (T.approx_tensor_pow t S') = T.rel S S' := by
  rw [rel_eq_iSup_real_truncate (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS'), rel_eq_iSup_real_truncate hS hS']
  simp_rw [truncateAtLevel_shift_eq t _ hS, truncateAtLevel_shift_eq t _ hS',
    rel_shift_lattice_eq t (truncateAtLevel_mem_lattice_of_closed _ hS) (truncateAtLevel_mem_lattice_of_closed _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ ↦ T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S'))
theorem defect_shift_closed_eq t (hS : S ∈ T.L ι) :
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.approx_tensor_pow t S) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S - t * Fintype.card ι := by
  rw [ClosedSystemBasic.shift_eq_lattice_shift_of_mem t hS, ShiftedLatticeSystem.valuation_shift_eq_add_mul_rank]
  ring
theorem mem_lattice_iff_rel_base_ne_top (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h ↦ (T.fin S h).2, ClosedSystemBasic.mem_lattice_of_closed_rel_ne_top hS⟩
theorem rel_closed_base_pow_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := ClosedSystemBasic.rel_closed_base_pow_ne_top hS
theorem signedRelRank_eq_defect_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.signedRelRank S S' = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' :=
  (ShiftedLatticeSystem.defect_sub_eq_rel_sub_rel ⟨S, hS⟩ ⟨S', hS'⟩).symm
open ENNReal in
theorem tendsto_defect_truncateAtLevel (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ ↦ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.truncateAtLevel φ S)) atTop (𝓝 (T.toShiftedLatticeSystem.integerMatrixDegreeDefect S)) := by
  have e : ∀ φ : ℝ, T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.truncateAtLevel φ S) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S + (T.rel (T.truncateAtLevel φ S) S).toReal := fun φ ↦ by
    have := signedRelRank_eq_defect_sub (ClosedSystemBasic.truncateAtLevel_mem_lattice_of_closed φ (T.lattice_le_closed ι hS)) hS
    rw [signedRelRank, T.rel_eq_zero_of_le (ClosedSystemBasic.le_truncateAtLevel φ S), toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ ↦ T.rel (T.truncateAtLevel φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ ↦ zero_le)
      fun φ ↦ ?_
    have := T.rel_sup_sup_le (T.approx_tensor_pow φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((tendsto_toReal zero_ne_top).comp lim).const_add (T.toShiftedLatticeSystem.integerMatrixDegreeDefect S)
theorem tendsto_rel_truncateAtLevel (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ ↦ T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [rel_eq_iSup_real_truncate hS hS']
  exact tendsto_atTop_iSup (ClosedSystemBasic.rel_truncateAtLevel_mono S S')
open ENNReal in
private theorem signedRelRank_eq_sub_common_lower {D} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (hRelRightNeTop : T.rel S' D ≠ ∞) : T.signedRelRank S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.rel_eq_rel_inf_right] at e
  rw [T.rel_eq_rel_inf_right, inf_comm S' S] at e'
  rw [e, add_ne_top] at fin
  rw [e', add_ne_top] at hRelRightNeTop
  rw [signedRelRank, e, e', toReal_add fin.1 fin.2, toReal_add hRelRightNeTop.1 hRelRightNeTop.2]
  ring
/-- Cocycle additivity of the signed relative rank on subspaces with mutually finite relative ranks. -/
theorem signedRelRank_add_trans (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.signedRelRank S U = T.signedRelRank S S' + T.signedRelRank S' U := by
  have upperTriangularBound : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_bound _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.rel_eq_rel_inf_right]
    exact upperTriangularBound h₂ (by rw [T.rel_eq_rel_inf_right]; exact upperTriangularBound h₁ h₃)
  have digitTupleWeightedFiltration : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have hInfLeRight : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [signedRelRank_eq_sub_common_lower digitTupleWeightedFiltration hInfLeRight (upperTriangularBound h₁ f') (upperTriangularBound h₄ f'), signedRelRank_eq_sub_common_lower digitTupleWeightedFiltration inf_le_left (upperTriangularBound h₁ f') f',
    signedRelRank_eq_sub_common_lower inf_le_left hInfLeRight f' (upperTriangularBound h₄ f')]
  ring
theorem closedInf_spec_antitone_curve {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.IsClosedInf (Set.range A) (T.closedInf (Set.range A)) ∧
      ∀ φ, Tendsto (fun t ↦ T.rel (A t) (T.truncateAtLevel φ (T.closedInf (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := ClosedSystemBasic.exists_closedInf_antitone_curve hA anti
  exact ClosedSystemBasic.closedInf_eq_of_isClosedInf h ▸ ⟨h, lim⟩
theorem closedSup_spec_monotone_curve {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.IsClosedSup (Set.range A) (T.closedSup (Set.range A)) ∧
      ∀ φ, Tendsto (fun t ↦ T.rel (T.closedSup (Set.range A)) (T.truncateAtLevel φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := ClosedSystemBasic.exists_closedSup_monotone_curve hA mono hU le
  exact ClosedSystemBasic.closedSup_eq_of_isClosedSup h ▸ ⟨h, lim⟩
end ClosedSubspaceSystem

end Shukta
end
open scoped ENNReal
noncomputable section
namespace Shukta
universe u

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toSubspaceSystem.Sub ι}

theorem rel_eq_sup_add_inf_fixed (h : a ≤ A) B :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have hm : a ⊔ A ⊓ B ≤ A := sup_le h inf_le_left
  have e1 : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [M.rel_eq_of_inf_eq (B' := a ⊔ B) (by
      rw [inf_eq_right.2 hm, inf_comm A (a ⊔ B), sup_inf_assoc_of_le B h, inf_comm B A]),
      ← M.rel_sup_right_eq A (a ⊔ B), ← sup_assoc, sup_eq_left.2 h]
  have e2 : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.rel_sup_left_eq]
    refine M.rel_eq_of_inf_eq ?_
    rw [inf_eq_right.2 (inf_le_inf_right B h), inf_comm, ← inf_assoc, inf_eq_left.2 h]
  rw [M.rel_add le_sup_left hm, e1, e2]

/-- Two-pair modularity identity for relative rank when each lower subspace lies below its upper partner. -/
theorem rel_add_eq_sup_add_inf (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel_eq_sup_add_inf_fixed h B, M.rel_eq_sup_add_inf_fixed h' a,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B),
    M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    sup_comm B a, sup_comm b a, inf_comm B a, inf_comm b a]
  ac_rfl
end RelativeRankSubspaceSystem

end Shukta
end
end
@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta.SaturationCalculus
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem shift_base_pow_mem_closed φ : T.approx_tensor_pow φ (T.o.pow ι) ∈ T.C ι := T.shift_mem_closed φ _ base_pow_mem_closed

theorem shift_shift_base_pow s t : T.approx_tensor_pow s (T.approx_tensor_pow t (T.o.pow ι)) = T.approx_tensor_pow (s + t) (T.o.pow ι) :=
  (shift_add_closed s t base_pow_mem_closed).symm

theorem rel_base_pow_shift_eq_ofReal {φ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.approx_tensor_pow φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_shift_closed_eq (-φ) base_pow_mem_closed (shift_base_pow_mem_closed φ), shift_shift_base_pow, neg_add_cancel, shift_zero_closed base_pow_mem_closed,
    T.shift_eq_lattice_shift_neg (-φ) ⟨_, T.base_pow_mem_lattice ι⟩, neg_neg]; exact (T.base_pow_le_shift_and_rel φ ι h).2

theorem rel_le_base_shift_le_ofReal (ho : S ≤ T.o.pow ι) {φ} (h : 0 ≤ φ) :
    T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_le_rel_of_left_le ho _).trans (rel_base_pow_shift_eq_ofReal h).le

theorem rel_le_base_shift_ne_top (ho : S ≤ T.o.pow ι) {φ} (h : 0 ≤ φ) : T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_le_base_shift_le_ofReal ho h)

theorem ofReal_shift_loss_eq_lintegral (ho : S ≤ T.o.pow ι) {φ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.local_scalar_map_eq_valuation_shift S φ) = T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) :=
  ENNReal.ofReal_toReal (rel_le_base_shift_ne_top ho h)

theorem shift_loss_nonneg (S : T.Sub ι) φ : 0 ≤ T.local_scalar_map_eq_valuation_shift S φ := ENNReal.toReal_nonneg

theorem valuationShift_mono_subspace (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ} (h : 0 ≤ φ) : T.local_scalar_map_eq_valuation_shift S φ ≤ T.local_scalar_map_eq_valuation_shift S' φ :=
  ENNReal.toReal_mono (rel_le_base_shift_ne_top ho h) (T.rel_le_rel_of_left_le le _)

private theorem rel_inf_add_rel_sup_le (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.rel_eq_rel_inf_right S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.rel_eq_rel_inf_right]; congr 1
  exact T.rel_eq_of_inf_eq (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))

theorem rel_shift_base_eq_truncate_add (le : B ≤ S) φ :
    T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) = T.rel S (T.truncateAtLevel φ B) + T.rel B (T.approx_tensor_pow φ (T.o.pow ι)) := by
  rw [rel_inf_add_rel_sup_le S (le_sup_right : T.approx_tensor_pow φ (T.o.pow ι) ≤ T.truncateAtLevel φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.rel_sup_eq_of_le inf_le_left]

/-- Relative rank of the intersection of a subspace with a shifted base power against a further shifted base power. -/
def levelSliceRel (S : T.Sub ι) φ ϑ := T.rel (S ⊓ T.approx_tensor_pow φ (T.o.pow ι)) (T.approx_tensor_pow (φ + ϑ) (T.o.pow ι))

theorem rel_shift_base_add_eq_slice (S : T.Sub ι) φ {ϑ} (h : 0 ≤ ϑ) :
    T.rel S (T.approx_tensor_pow (φ + ϑ) (T.o.pow ι)) = T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) + levelSliceRel S φ ϑ :=
  rel_inf_add_rel_sup_le S (shift_anti_closed (le_add_of_nonneg_right h) base_pow_mem_closed)

theorem levelSliceRel_le_ofReal_card (S : T.Sub ι) φ {ϑ} (h : 0 ≤ ϑ) : levelSliceRel S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold levelSliceRel; refine (T.rel_le_rel_of_left_le inf_le_right _).trans (le_of_eq ?_)
  rw [← shift_shift_base_pow, rel_shift_closed_eq φ base_pow_mem_closed (shift_base_pow_mem_closed ϑ), rel_base_pow_shift_eq_ofReal h]

theorem levelSliceRel_ne_top (S : T.Sub ι) φ {ϑ} (h : 0 ≤ ϑ) : levelSliceRel S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (levelSliceRel_le_ofReal_card S φ h)

theorem valuationShift_sub_eq_slice_toReal (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hStepNonneg : 0 ≤ ϑ) :
    T.local_scalar_map_eq_valuation_shift S (φ + ϑ) - T.local_scalar_map_eq_valuation_shift S φ = (levelSliceRel S φ ϑ).toReal := by
  unfold local_scalar_map_eq_valuation_shift
  rw [rel_shift_base_add_eq_slice S φ hStepNonneg, ENNReal.toReal_add (rel_le_base_shift_ne_top ho hφ) (levelSliceRel_ne_top S φ hStepNonneg), add_sub_cancel_left]

theorem levelSliceRel_mono_level (hS : S ∈ T.C ι) φ ϑ {δ} (hδ : 0 ≤ δ) : levelSliceRel S φ ϑ ≤ levelSliceRel S (δ + φ) ϑ := by
  unfold levelSliceRel
  rw [← rel_shift_closed_eq δ ((T.C ι).inf_mem hS (shift_base_pow_mem_closed φ)) (shift_base_pow_mem_closed _), shift_shift_base_pow, shift_inf_closed δ hS (shift_base_pow_mem_closed φ),
    shift_shift_base_pow, ← add_assoc]; exact T.rel_le_rel_of_left_le (inf_le_inf_right _ (T.shift_le_self_of_nonneg δ hδ S hS)) _

theorem levelSliceRel_eq_neg_shift_inf (hS : S ∈ T.C ι) φ ϑ :
    levelSliceRel S φ ϑ = T.rel (T.o.pow ι ⊓ T.approx_tensor_pow (-φ) S) (T.approx_tensor_pow ϑ (T.o.pow ι)) := by
  unfold levelSliceRel
  rw [← rel_shift_closed_eq (-φ) ((T.C ι).inf_mem hS (shift_base_pow_mem_closed φ)) (shift_base_pow_mem_closed _), shift_inf_closed (-φ) hS (shift_base_pow_mem_closed φ),
    shift_shift_base_pow, shift_shift_base_pow, neg_add_cancel, neg_add_cancel_left, shift_zero_closed base_pow_mem_closed, inf_comm]

private theorem valuationShift_diff_bounds (ho : S ≤ T.o.pow ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ T.local_scalar_map_eq_valuation_shift S y - T.local_scalar_map_eq_valuation_shift S x ∧ T.local_scalar_map_eq_valuation_shift S y - T.local_scalar_map_eq_valuation_shift S x ≤ (y - x) * Fintype.card ι := by
  have e := valuationShift_sub_eq_slice_toReal ho hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hxy) (Nat.cast_nonneg _))
    (levelSliceRel_le_ofReal_card S x (sub_nonneg.2 hxy))⟩

theorem valuationShift_continuousOn_Ici (ho : S ≤ T.o.pow ι) : ContinuousOn (T.local_scalar_map_eq_valuation_shift S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy ↦ ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  rcases le_total x y with h | h
  · have := valuationShift_diff_bounds ho hx h; rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := valuationShift_diff_bounds ho hy h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg this.1]
    linarith [this.2]

theorem convexOn_shifted_lattice_loss (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.local_scalar_map_eq_valuation_shift S) :=
  convexOn_Ici_of_continuous_midpoint (valuationShift_continuousOn_Ici ho) fun c h h₀ h₁ ↦ by
  have e₁ := valuationShift_sub_eq_slice_toReal ho h₁ h₀
  have e₂ := valuationShift_sub_eq_slice_toReal ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := levelSliceRel_mono_level hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (levelSliceRel_ne_top S c h₀) m]

theorem tendsto_levelSliceRel_shift_self (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t} (ht : 0 ≤ t) :
    Tendsto (fun φ ↦ levelSliceRel S φ t) atTop (𝓝 (T.rel S (T.approx_tensor_pow t S))) := by
  refine ((tendsto_rel_truncateAtLevel hS (T.shift_mem_closed t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := rel_shift_base_eq_truncate_add (T.shift_le_self_of_nonneg t ht S hS) (φ + t)
  rw [rel_shift_base_add_eq_slice S φ ht, add_comm φ t, ← shift_shift_base_pow, rel_shift_closed_eq t hS (shift_base_pow_mem_closed φ)] at e
  show T.rel (T.truncateAtLevel (φ + t) S) (T.truncateAtLevel (φ + t) (T.approx_tensor_pow t S)) = _
  rw [(ENNReal.add_right_inj (rel_le_base_shift_ne_top ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [truncateAtLevel]; rw [sup_comm S, T.rel_sup_eq_of_le le_sup_right]

private theorem levelSliceRel_le_rel_shift_self (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t} (ht : 0 ≤ t) φ :
    levelSliceRel S φ t ≤ T.rel S (T.approx_tensor_pow t S) :=
  ge_of_tendsto ((tendsto_levelSliceRel_shift_self hS ho ht).comp (tendsto_atTop_add_const_right _ φ tendsto_id))
    ((eventually_ge_atTop 0).mono fun _ hδ ↦ levelSliceRel_mono_level hS φ t hδ)

theorem rel_shift_self_ne_top (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_levelSliceRel_shift_self hS ho ht) fun φ ↦ levelSliceRel_le_ofReal_card S φ ht)

variable (T) in
/-- Unit-shift relative rank measuring the asymptotic slope of a closed subspace below the base power. -/
def asymptoticSlope (S : T.Sub ι) := (T.rel S (T.approx_tensor_pow 1 S)).toReal

theorem asymptoticSlope_nonneg (S : T.Sub ι) : 0 ≤ asymptoticSlope T S := ENNReal.toReal_nonneg

/-- Relative rank between a closed subspace below the base power and its positive shift is linear in the asymptotic slope. -/
theorem rel_shift_self_eq_ofReal_slope (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) = ENNReal.ofReal (t * asymptoticSlope T S) := by
  have add : ∀ a b, 0 ≤ a → 0 ≤ b → T.rel S (T.approx_tensor_pow (a + b) S) = T.rel S (T.approx_tensor_pow a S) + T.rel S (T.approx_tensor_pow b S) :=
    fun a b ha hb ↦ by
      rw [shift_add_closed a b hS, T.rel_add ((shift_le_shift_iff_closed a (T.shift_mem_closed b S hS) hS).2 (T.shift_le_self_of_nonneg b hb S hS)) (T.shift_le_self_of_nonneg a ha S hS),
        rel_shift_closed_eq a hS (T.shift_mem_closed b S hS)]
  have := eq_mul_at_one_of_additive_nonneg (l := fun a ↦ (T.rel S (T.approx_tensor_pow a S)).toReal) (fun a b ha hb ↦ by
    simp only [add a b ha hb, ENNReal.toReal_add (rel_shift_self_ne_top hS ho ha) (rel_shift_self_ne_top hS ho hb)])
    (fun _ _ ↦ ENNReal.toReal_nonneg) ht
  rw [← ENNReal.ofReal_toReal (rel_shift_self_ne_top hS ho ht)]; exact congrArg ENNReal.ofReal this

theorem tendsto_valuationShift_diff_slope (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t} (ht : 0 ≤ t) :
    Tendsto (fun φ ↦ T.local_scalar_map_eq_valuation_shift S (φ + t) - T.local_scalar_map_eq_valuation_shift S φ) atTop (𝓝 (t * asymptoticSlope T S)) := by
  have h := (ENNReal.tendsto_toReal (rel_shift_self_ne_top hS ho ht)).comp (tendsto_levelSliceRel_shift_self hS ho ht)
  rw [rel_shift_self_eq_ofReal_slope hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (asymptoticSlope_nonneg S))] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun φ hφ ↦ (valuationShift_sub_eq_slice_toReal ho hφ ht).symm)

open ENNReal in
/-- Asymptotic ratio of the valuation-shift profile to the level converges to the asymptotic slope. -/
theorem tendsto_valuationShift_div_slope (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ ↦ T.local_scalar_map_eq_valuation_shift S φ / φ) atTop (𝓝 (asymptoticSlope T S)) := by
  refine tendsto_div_of_convex_increment_limit (convexOn_shifted_lattice_loss hS ho) (shift_loss_nonneg S) (fun x hx ↦ ?_)
    (by simpa only [one_mul] using tendsto_valuationShift_diff_slope hS ho zero_le_one)
  have z : T.local_scalar_map_eq_valuation_shift S 0 = 0 := by rw [local_scalar_map_eq_valuation_shift, shift_zero_closed base_pow_mem_closed, T.rel_eq_zero_of_le ho, toReal_zero]
  have e := valuationShift_sub_eq_slice_toReal ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← toReal_ofReal (mul_nonneg hx (asymptoticSlope_nonneg S)), ← rel_shift_self_eq_ofReal_slope hS ho hx]
  exact toReal_mono (rel_shift_self_ne_top hS ho hx) (levelSliceRel_le_rel_shift_self hS ho hx 0)

theorem asymptoticSlope_mono (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : asymptoticSlope T S ≤ asymptoticSlope T S' :=
  le_of_tendsto_of_tendsto (tendsto_valuationShift_div_slope hS (le.trans ho)) (tendsto_valuationShift_div_slope hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ ↦ div_le_div_of_nonneg_right (valuationShift_mono_subspace ho le hφ.le) hφ.le)

/-- Modularity of the asymptotic slope on closed subspaces below the base power. -/
theorem asymptoticSlope_modular (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    asymptoticSlope T (S ⊔ S') + asymptoticSlope T (S ⊓ S') = asymptoticSlope T S + asymptoticSlope T S' := by
  have e := T.rel_add_eq_sup_add_inf (T.shift_le_self_of_nonneg 1 zero_le_one S hS) (T.shift_le_self_of_nonneg 1 zero_le_one S' hS')
  rw [← shift_sup_closed 1 hS hS', ← shift_inf_closed 1 hS hS'] at e
  unfold asymptoticSlope
  rw [← ENNReal.toReal_add (rel_shift_self_ne_top ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_shift_self_ne_top ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (rel_shift_self_ne_top hS ho zero_le_one) (rel_shift_self_ne_top hS' ho' zero_le_one)]

theorem map_le_base_pow_of_le g (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (SubspaceSystem.Sub.subspace_map_mono g ho).trans (SubspaceSystem.Sub.matrix_map_pow_le g _)

theorem inf_ker_mem_closed (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ SubspaceSystem.Sub.pullbackTensorValuation g ⊥ ∈ T.C ι :=
  T.inf_comap_mem_closed g S hS ⊥ (T.bot_mem' κ)

open SubspaceSystem in
/-- Rank-nullity identity for the asymptotic slope under a matrix image. -/
theorem asymptoticSlope_rank_nullity (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    asymptoticSlope T S = asymptoticSlope T (S.map g) + asymptoticSlope T (S ⊓ Sub.pullbackTensorValuation g ⊥) := by
  have k : T.rel (S ⊓ Sub.pullbackTensorValuation g ⊥) (T.approx_tensor_pow 1 S) = T.rel (S ⊓ Sub.pullbackTensorValuation g ⊥) (T.approx_tensor_pow 1 (S ⊓ Sub.pullbackTensorValuation g ⊥)) := by
    rw [shift_inf_comap_closed 1 g hS (T.bot_mem' κ), shift_bot_eq_bot]
    exact T.rel_eq_of_inf_eq (le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left))
  unfold asymptoticSlope
  rw [T.rel_eq_rel_map_add_kernel g (T.shift_le_self_of_nonneg 1 zero_le_one S hS), ← shift_map_closed 1 g hS, k,
    ENNReal.toReal_add (rel_shift_self_ne_top (T.map_mem_closed g S hS) (map_le_base_pow_of_le g ho) zero_le_one)
      (rel_shift_self_ne_top (inf_ker_mem_closed g hS) (inf_le_left.trans ho) zero_le_one)]

theorem rel_saturated_shift_base_eq (h : T.IsSaturatedSubspace S) {t} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t (T.o.pow ι)) = T.rel S (T.approx_tensor_pow t S) := by rw [← T.rel_eq_rel_inf_right, h.2.2 t ht]

theorem saturatedRank_eq_asymptoticSlope (h : T.IsSaturatedSubspace S) : T.endomorphismRank S = asymptoticSlope T S := by unfold asymptoticSlope endomorphismRank; rw [rel_saturated_shift_base_eq h zero_le_one]

theorem rel_saturated_shift_self_eq (h : T.IsSaturatedSubspace S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) = ENNReal.ofReal (t * T.endomorphismRank S) := by rw [rel_shift_self_eq_ofReal_slope h.1 h.2.1 ht, saturatedRank_eq_asymptoticSlope h]

end Shukta.SaturationCalculus
namespace Shukta.SaturationCalculus
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_lattice_eq_ofReal_defect_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toShiftedLatticeSystem.integerMatrixDegreeDefect S - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S') := by
  rw [← signedRelRank_eq_defect_sub hS hS', signedRelRank, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (ShiftedLatticeSystem.relative_rank_ne_top ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem defect_mono_lattice (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect S := by
  have h := signedRelRank_eq_defect_sub hS hS'
  rw [signedRelRank, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem exists_lub_monotone_lattice_seq {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v}
    (lim : Tendsto (fun n ↦ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toShiftedLatticeSystem.integerMatrixDegreeDefect b = v := by
  obtain ⟨b, hb, lb⟩ := T.toShiftedLatticeSystem.monotone_seq_lub_in_lattice ι (fun n ↦ ⟨a n, ha n⟩) (fun _ _ h ↦ mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU ↦ T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.toShiftedLatticeSystem.integerMatrixDegreeDefect b.1))) fun n ↦ ?_
  exact (T.rel_triangle_bound _ (a n) U).trans_eq (by rw [T.rel_eq_zero_of_le (hU ⟨n, rfl⟩), add_zero, rel_lattice_eq_ofReal_defect_sub b.2 (ha n) (hb n)])

theorem exists_glb_antitone_lattice_seq {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v}
    (lim : Tendsto (fun n ↦ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toShiftedLatticeSystem.integerMatrixDegreeDefect b = v := by
  obtain ⟨b, hb, lb⟩ := T.toShiftedLatticeSystem.antitone_seq_glb_in_lattice ι (fun n ↦ ⟨a n, ha n⟩) (fun _ _ h ↦ anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU ↦ T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.toShiftedLatticeSystem.integerMatrixDegreeDefect b.1))) fun n ↦ ?_
  exact (T.rel_triangle_bound U (a n) _).trans_eq (by rw [T.rel_eq_zero_of_le (hU ⟨n, rfl⟩), zero_add, rel_lattice_eq_ofReal_defect_sub (ha n) b.2 (hb n)])

theorem exists_isLUB_with_valuation {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.approx_tensor_pow φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY ↦
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU ↦ sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.toShiftedLatticeSystem.integerMatrixDegreeDefect '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact defect_mono_lattice hS hX.1 (hX.2 le)⟩
  have w : T.approx_tensor_pow φ (T.o.pow ι) ∈ K := ⟨shift_mem_lattice φ (T.base_pow_mem_lattice ι), fun U hU ↦ hU hφ⟩
  obtain ⟨u, -, hu, hSeqTendstoSup⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.toShiftedLatticeSystem.integerMatrixDegreeDefect w⟩ bdd
  choose X hX hSeqDefectEq using hSeqTendstoSup
  have hPartialSupMem : ∀ n, partialSups X n ∈ K := fun n ↦ by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ ↦ hX i
  obtain ⟨b, hbL, hIsLubSeq, statusFlagWeight⟩ := exists_lub_monotone_lattice_seq (fun n ↦ (hPartialSupMem n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n ↦ (hSeqDefectEq n).symm) tendsto_const_nhds
      (fun n ↦ defect_mono_lattice (hPartialSupMem n).1 (hX n).1 (le_partialSups X n)) fun n ↦ le_csSup bdd ⟨_, hPartialSupMem n, rfl⟩)
  have hFractionalBasisDef : b ∈ K := ⟨hbL, fun U hU ↦ hIsLubSeq.2 (by rintro _ ⟨n, rfl⟩; exact (hPartialSupMem n).2 hU)⟩
  refine ⟨b, hbL, fun g hg ↦ ?_, fun U hU ↦ hFractionalBasisDef.2 hU⟩
  have hc := sup_mem b hFractionalBasisDef _ ⟨T.truncateAtLevel_mem_lattice φ g (hG g hg), fun U hU ↦ sup_le (hU hg) (hU hφ)⟩
  have hcb := T.strict (by
    rw [rel_lattice_eq_ofReal_defect_sub hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, statusFlagWeight]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (le_sup_left).trans (le_sup_right.trans hcb)

end Shukta.SaturationCalculus
end
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta.SaturationCalculus
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

/-- Set of negatively shifted slices of a subspace curve up to a cutoff together with a lower base shift. -/
def shiftedFiltrationWindow (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.approx_tensor_pow (-a) (T.o.pow ι)) ((fun b ↦ T.approx_tensor_pow (-b) (A b)) '' Set.Iic c)

theorem mem_upperBounds_window_iff {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (shiftedFiltrationWindow A a c) ↔ T.approx_tensor_pow (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.approx_tensor_pow (-b) (A b) ≤ U := by
  simp [shiftedFiltrationWindow, upperBounds_insert, mem_upperBounds]

theorem shift_base_mem_upperBounds_window (hA : ∀ b, T.IsSaturatedSubspace (A b)) {a c d} (ha : a ≤ d) (hc : c ≤ d) :
    T.approx_tensor_pow (-d) (T.o.pow ι) ∈ upperBounds (shiftedFiltrationWindow A a c) :=
  mem_upperBounds_window_iff.2 ⟨shift_anti_closed (neg_le_neg ha) base_pow_mem_closed, fun b hb ↦
    ((shift_le_shift_iff_closed _ (hA b).1 base_pow_mem_closed).2 (hA b).2.1).trans (shift_anti_closed (neg_le_neg (hb.trans hc)) base_pow_mem_closed)⟩

theorem exists_lattice_lub_window (hA : ∀ b, T.IsSaturatedSubspace (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (shiftedFiltrationWindow A a c) N := by
  refine exists_isLUB_with_valuation (φ := -a) ?_ (Set.mem_insert _ _) (shift_mem_lattice _ (T.base_pow_mem_lattice ι))
    (shift_base_mem_upperBounds_window hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [shift_base_pow_mem_closed _, T.shift_mem_closed _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

open Set in
theorem window_lub_monotone (hN : ∀ c, IsLUB (shiftedFiltrationWindow A a c) (N c)) : Monotone N := fun _ _ h ↦
  (hN _).mono (hN _) (insert_subset_insert (image_mono (Iic_subset_Iic.2 h)))

theorem ofReal_le_rel_window_lub (hA : ∀ b, T.IsSaturatedSubspace (A b)) (hN : ∀ c, IsLUB (shiftedFiltrationWindow A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.endomorphismRank (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.approx_tensor_pow (-x) (T.o.pow ι) = T.approx_tensor_pow (-y) (T.approx_tensor_pow (y - x) (T.o.pow ι)) := by rw [shift_shift_base_pow]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.endomorphismRank (A y)) = T.rel (T.approx_tensor_pow (-y) (A y)) (T.approx_tensor_pow (-x) (T.o.pow ι)) := by
        rw [e, rel_shift_closed_eq _ (hA y).1 (shift_base_pow_mem_closed _), rel_saturated_shift_base_eq (hA y) (sub_nonneg.2 h),
          rel_saturated_shift_self_eq (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.rel_le_rel_of_left_le ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.rel_le_rel_of_right_ge _ ((hN x).2 (shift_base_mem_upperBounds_window hA hx le_rfl)))

theorem rel_window_lub_le_ofReal (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (shiftedFiltrationWindow A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.endomorphismRank (A x)) := by
  have term := fun b hb ↦ (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up := (hN y).2 <| mem_upperBounds_window_iff.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb ↦ (le_or_gt b x).elim
      (fun hbx ↦ (term b hbx).trans le_sup_left) fun hxb ↦ le_sup_of_le_right <|
        ((shift_le_shift_iff_closed _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (shift_anti_closed (neg_le_neg hb) (hA x).1)⟩
  have e : T.approx_tensor_pow (-x) (A x) = T.approx_tensor_pow (-y) (T.approx_tensor_pow (y - x) (A x)) := by rw [← shift_add_closed _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.approx_tensor_pow (-y) (A x)) (N x) := T.rel_le_rel_of_left_le up _
    _ = T.rel (T.approx_tensor_pow (-y) (A x)) (N x) := T.rel_sup_left_eq _ _
    _ ≤ T.rel (T.approx_tensor_pow (-y) (A x)) (T.approx_tensor_pow (-x) (A x)) := T.rel_le_rel_of_right_ge _ (term x le_rfl)
    _ = _ := by rw [e, rel_shift_closed_eq _ (hA x).1 (T.shift_mem_closed _ _ (hA x).1), rel_saturated_shift_self_eq (hA x) (sub_nonneg.2 h)]

theorem saturatedRank_antitone_of_curve (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A) : Antitone fun b ↦ T.endomorphismRank (A b) := fun b _ h ↦
  ENNReal.toReal_mono (rel_le_base_shift_ne_top (hA b).2.1 zero_le_one) (T.rel_le_rel_of_left_le (anti h) _)

open ENNReal in
/-- Degree defect of a finite-window supremum equals the base shift plus the integral of the saturated ranks. -/
theorem defect_window_lub_eq_integral (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (shiftedFiltrationWindow A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect (N c) = a * Fintype.card ι + ∫ b in a..c, T.endomorphismRank (A b) := by
  have hBaseWindowEq :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, shift_base_mem_upperBounds_window hA le_rfl le_rfl⟩)
  have key :=
    sub_eq_interval_integral_of_bounds (saturatedRank_antitone_of_curve hA anti) hc fun x y hx h ↦ by
      have l₁ := ofReal_le_rel_window_lub hA hN hx h
      have l₂ := rel_window_lub_le_ofReal hA anti hN h
      rw [rel_lattice_eq_ofReal_defect_sub (hL y) (hL x) (window_lub_monotone hN h)] at l₁ l₂
      exact ⟨(ofReal_le_ofReal_iff (sub_nonneg.2 (defect_mono_lattice (hL y) (hL x) (window_lub_monotone hN h)))).1 l₁,
        (ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) toReal_nonneg)).1 l₂⟩
  rw [hBaseWindowEq, defect_shift_closed_eq _ (T.base_pow_mem_lattice ι), ShiftedLatticeSystem.defect_base_pow_eq_zero] at key
  linarith
end Window

theorem intervalIntegral_ite_neg_eq {a c m} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ ↦ if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx ↦ by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ ↦ m) measurableSet_Ioo fun x hx ↦ by simp [hx.2]]
  simp [ha]

open Set Fintype in
/-- Constructs a lattice supremum over all shifted saturated slices above a lower cutoff with half-line integral defect. -/
theorem exists_lattice_lub_halfline (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A)
    (int : Integrable fun b ↦ T.endomorphismRank (A b) - if b < 0 then (card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.approx_tensor_pow (-a) (T.o.pow ι)) (range fun b ↦ T.approx_tensor_pow (-b) (A b))) M ∧
      T.toShiftedLatticeSystem.integerMatrixDegreeDefect M = ∫ b in Ioi a, (T.endomorphismRank (A b) - if b < 0 then (card ι : ℝ) else 0) := by
  choose N hL hN using exists_lattice_lub_window hA a
  have step : Antitone fun b : ℝ ↦ if b < 0 then (card ι : ℝ) else 0 := fun b b' h ↦ by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, integerMatrixDegreeDefect⟩ := exists_lub_monotone_lattice_seq (fun n : ℕ ↦ hL n) (fun _ _ h ↦ window_lub_monotone hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n ↦ by
      rw [intervalIntegral.integral_sub (saturatedRank_antitone_of_curve hA anti).intervalIntegrable step.intervalIntegrable,
        intervalIntegral_ite_neg_eq ha n.cast_nonneg step, defect_window_lub_eq_integral hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (range fun n : ℕ ↦ N n) =
      upperBounds (insert (T.approx_tensor_pow (-a) (T.o.pow ι)) (range fun b ↦ T.approx_tensor_pow (-b) (A b))) := by
    ext U; refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (mem_insert _ _)).trans (by simpa using hU (mem_range_self 0)),
        ((hN _).1 (mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx ↦ hU (insert_subset_insert (image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, integerMatrixDegreeDefect⟩

open Set in
/-- Reconstructs a lattice element as the closed supremum of shifted saturated slices with defect equal to the rank integral. -/
theorem exists_lattice_closedSup_integral (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A)
    (int : Integrable fun b ↦ T.endomorphismRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.IsClosedSup (range fun b ↦ T.approx_tensor_pow (-b) (A b)) n ∧
      T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = ∫ b, (T.endomorphismRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub integerMatrixDegreeDefect using fun k : ℕ ↦ exists_lattice_lub_halfline hA anti int (neg_nonpos.2 k.cast_nonneg)
  have hWindowAntitone := fun k k' h ↦ (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(shift_anti_closed (by simpa using h) base_pow_mem_closed).trans ((lub k).1 (mem_insert _ _)),
      (lub k).1 (mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Ioi (-(k : ℝ))) = univ :=
    iUnion_eq_univ_iff.2 fun x ↦ (exists_nat_gt (-x)).imp fun n hn ↦ by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ ↦ Ioi (-(k : ℝ))) (fun _ ↦ measurableSet_Ioi)
    (fun _ _ h ↦ Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, hDirectedLimitProperty, hLimitDefectEq⟩ := exists_glb_antitone_lattice_seq hM hWindowAntitone (lim.congr fun k ↦ (integerMatrixDegreeDefect k).symm)
  refine ⟨n, hn, ⟨T.lattice_le_closed ι hn, ?_, fun B hB ub ↦ le_of_forall_le_nat_truncate (T.lattice_le_closed ι hn) hB fun k ↦ ?_⟩, hLimitDefectEq⟩
  · rintro _ ⟨b, rfl⟩
    exact hDirectedLimitProperty.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (hDirectedLimitProperty.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end Shukta.SaturationCalculus
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SaturationCalculus
set_option warn.classDefReducibility false
universe u

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOn_shifted_lattice_loss (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.local_scalar_map_eq_valuation_shift S) :=
  SaturationCalculus.convexOn_shifted_lattice_loss hS ho
private theorem endomorphism_rank_nonneg (S : T.Sub ι) : 0 ≤ T.endomorphismRank S := ENNReal.toReal_nonneg
private theorem IsSaturatedSubspace.rel_saturated_shift_base_ofReal (h : T.IsSaturatedSubspace S) {φ} (hφ : 0 ≤ φ) :
    T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.endomorphismRank S) := by
  rw [rel_saturated_shift_base_eq h hφ, rel_saturated_shift_self_eq h hφ]

private theorem isSaturated_of_linear_valuationShift (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.local_scalar_map_eq_valuation_shift S φ = φ * r) : T.IsSaturatedSubspace S := by
  have hr : asymptoticSlope T S = r := tendsto_nhds_unique (tendsto_valuationShift_div_slope hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ ↦ by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht ↦ le_antisymm ?_ (le_inf (T.shift_le_self_of_nonneg t ht S hS) ((shift_le_shift_iff_closed t hS base_pow_mem_closed).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.shift_le_self_of_nonneg t ht S hS) ((shift_le_shift_iff_closed t hS base_pow_mem_closed).2 ho)) inf_le_left
  rw [T.rel_eq_rel_inf_right, rel_shift_self_eq_ofReal_slope hS ho ht, hr, ← ofReal_shift_loss_eq_lintegral ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

/-- A closed subspace below the base power is saturated iff its valuation-shift profile is linear. -/
theorem isSaturated_iff_linear_valuationShift (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.IsSaturatedSubspace S ↔ ∀ φ, 0 ≤ φ → T.local_scalar_map_eq_valuation_shift S φ = φ * T.endomorphismRank S :=
  ⟨fun h φ hφ ↦ by rw [local_scalar_map_eq_valuation_shift, h.rel_saturated_shift_base_ofReal hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (endomorphism_rank_nonneg S))],
    isSaturated_of_linear_valuationShift hS ho⟩
theorem isSaturated_base_pow_and_rank : T.IsSaturatedSubspace (T.o.pow ι) ∧ T.endomorphismRank (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨base_pow_mem_closed, le_rfl, fun t ht ↦ inf_eq_right.2 (T.shift_le_self_of_nonneg t ht _ base_pow_mem_closed)⟩, ?_⟩
  rw [endomorphismRank, rel_base_pow_shift_eq_ofReal zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem isSaturated_bot_and_rank_zero : T.IsSaturatedSubspace (⊥ : T.Sub ι) ∧ T.endomorphismRank (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ ↦ by rw [bot_inf_eq, shift_bot_eq_bot]⟩, by rw [endomorphismRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem IsSaturatedSubspace.meet_closed (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') : T.IsSaturatedSubspace (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht ↦ by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, shift_inf_closed t h.1 h'.1]⟩
theorem IsSaturatedSubspace.inf_comap_mem_closed (h : T.IsSaturatedSubspace S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.IsSaturatedSubspace B) :
    T.IsSaturatedSubspace (S ⊓ B.pullbackTensorValuation g) := by
  refine ⟨T.inf_comap_mem_closed g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht ↦ ?_⟩
  have le : T.approx_tensor_pow t (T.o.pow ι) ≤ (T.approx_tensor_pow t (T.o.pow κ)).pullbackTensorValuation g := SubspaceSystem.Sub.matrix_map_le_iff_le_comap.1 <| by
    rw [← shift_map_closed t g base_pow_mem_closed]
    exact (shift_le_shift_iff_closed t (T.map_mem_closed g _ base_pow_mem_closed) base_pow_mem_closed).2 (map_le_base_pow_of_le g le_rfl)
  rw [shift_inf_comap_closed t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SubspaceSystem.Sub.subspace_pullback_inf]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
open SubspaceSystem in
theorem IsSaturatedSubspace.degree_direct_sum_of_generated (h : T.IsSaturatedSubspace S) {B : T.Sub κ} (hB : T.IsSaturatedSubspace B) :
    T.IsSaturatedSubspace (S.degree_direct_sum_of_generated B) ∧ T.endomorphismRank (S.degree_direct_sum_of_generated B) = T.endomorphismRank S + T.endomorphismRank B := by
  refine ⟨⟨T.directSum_mem_closed S h.1 B hB.1, by rw [Sub.subspace_pow_sum]; exact Sub.generated_direct_sum_mono h.2.1 hB.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [Sub.subspace_pow_sum, shift_directSum_closed t base_pow_mem_closed base_pow_mem_closed, Sub.generated_direct_sum_inf, h.2.2 t ht, hB.2.2 t ht, shift_directSum_closed t h.1 hB.1]
  · rw [endomorphismRank, Sub.subspace_pow_sum, shift_directSum_closed 1 base_pow_mem_closed base_pow_mem_closed, T.rel_direct_sum_direct_sum, ENNReal.toReal_add
      (rel_le_base_shift_ne_top h.2.1 zero_le_one) (rel_le_base_shift_ne_top hB.2.1 zero_le_one), endomorphismRank, endomorphismRank]
theorem IsSaturatedSubspace.saturated_eq_of_le_of_rank_le (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') (le : S ≤ S') (e : T.endomorphismRank S' ≤ T.endomorphismRank S) : S = S' := by
  refine le_antisymm le (le_of_forall_le_nat_truncate h'.1 h.1 fun φ ↦ T.strict ?_)
  have := rel_shift_base_eq_truncate_add le φ
  rw [h'.rel_saturated_shift_base_ofReal φ.cast_nonneg, h.rel_saturated_shift_base_ofReal φ.cast_nonneg] at this
  have key : T.rel S' (T.truncateAtLevel φ S) + ENNReal.ofReal (φ * T.endomorphismRank S) ≤ 0 + ENNReal.ofReal (φ * T.endomorphismRank S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem IsSaturatedSubspace.rel_shift_closed_eq (h : T.IsSaturatedSubspace S) {t} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) = ENNReal.ofReal (t * T.endomorphismRank S) := rel_saturated_shift_self_eq h ht
private theorem IsSaturatedSubspace.rel_saturated_truncate_of_le (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') (le : S' ≤ S) {φ} (hφ : 0 ≤ φ) :
    T.rel S (T.truncateAtLevel φ S') = ENNReal.ofReal (φ * (T.endomorphismRank S - T.endomorphismRank S')) := by
  have := rel_shift_base_eq_truncate_add le φ
  rw [h.rel_saturated_shift_base_ofReal hφ, h'.rel_saturated_shift_base_ofReal hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (endomorphism_rank_nonneg _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem IsSaturatedSubspace.rel_saturated_truncate_le (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') {φ} (hφ : 0 ≤ φ) :
    T.rel S (T.truncateAtLevel φ S') ≤ ENNReal.ofReal (φ * (T.endomorphismRank S - T.endomorphismRank (S ⊓ S'))) :=
  (T.rel_le_rel_of_right_ge S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_saturated_truncate_of_le (h.meet_closed h') inf_le_left hφ)

private theorem saturateSubspace_closedSup_spec (hS : S ∈ T.C ι) :
    T.IsClosedSup (Set.range fun t : ℝ≥0 ↦ T.o.pow ι ⊓ T.approx_tensor_pow (-t) S) (T.saturateSubspace S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 ↦ T.rel (T.saturateSubspace S) (T.truncateAtLevel φ (T.o.pow ι ⊓ T.approx_tensor_pow (-t) S))) atTop (𝓝 0) :=
  closedSup_spec_monotone_curve (fun _ ↦ (T.C ι).inf_mem base_pow_mem_closed (T.shift_mem_closed _ S hS))
    (fun _ _ st ↦ inf_le_inf_left _ (shift_anti_closed (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) base_pow_mem_closed
    fun _ ↦ inf_le_left
private theorem rel_saturate_shift_base_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ} (hφ : 0 ≤ φ) :
    T.rel (T.saturateSubspace S) (T.approx_tensor_pow φ (T.o.pow ι)) = T.rel S (T.approx_tensor_pow φ S) := by
  have lim := ((saturateSubspace_closedSup_spec hS).2 φ).add ((tendsto_levelSliceRel_shift_self hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e :=
    lim.congr fun t ↦ by
      simp only [Function.comp_apply, id, levelSliceRel_eq_neg_shift_inf hS]
      exact (rel_shift_base_eq_truncate_add ((saturateSubspace_closedSup_spec hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem saturatedRank_saturate_eq_slope (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.endomorphismRank (T.saturateSubspace S) = asymptoticSlope T S := by
  rw [endomorphismRank, rel_saturate_shift_base_eq hS ho zero_le_one, asymptoticSlope]
/-- Saturation produces a saturated closed subspace dominating the input whose rank equals its asymptotic slope. -/
theorem saturateSubspace_spec (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.IsSaturatedSubspace (T.saturateSubspace S) ∧ S ≤ T.saturateSubspace S ∧
    Tendsto (fun φ ↦ T.local_scalar_map_eq_valuation_shift S φ / φ) atTop (𝓝 (T.endomorphismRank (T.saturateSubspace S))) := by
  have sp := (saturateSubspace_closedSup_spec hS).1
  have le := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, shift_zero_closed hS]))
  refine ⟨isSaturated_of_linear_valuationShift sp.1 (sp.2.2 _ base_pow_mem_closed fun _ ⟨_, e⟩ ↦ e ▸ inf_le_left) (r := asymptoticSlope T S) fun φ hφ ↦ ?_, le, ?_⟩
  · rw [local_scalar_map_eq_valuation_shift, rel_saturate_shift_base_eq hS ho hφ, rel_shift_self_eq_ofReal_slope hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (asymptoticSlope_nonneg S))]
  · rw [saturatedRank_saturate_eq_slope hS ho]
    exact tendsto_valuationShift_div_slope hS ho
theorem saturateSubspace_le_of_saturated (hS : S ∈ T.C ι) (h' : T.IsSaturatedSubspace S') (le : S ≤ S') : T.saturateSubspace S ≤ S' := by
  refine (saturateSubspace_closedSup_spec hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem base_pow_mem_closed (T.shift_mem_closed (-t) S' h'.1)
  refine (inf_le_inf_left _ ((shift_le_shift_iff_closed _ hS h'.1).2 le)).trans ((shift_le_shift_iff_closed t hX h'.1).1 ?_)
  rw [shift_inf_closed t base_pow_mem_closed (T.shift_mem_closed _ S' h'.1), ← shift_add_closed _ _ h'.1, add_neg_cancel, shift_zero_closed h'.1, inf_comm,
    h'.2.2 t t.2]
theorem saturateSubspace_inf_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.saturateSubspace (S ⊓ S') = T.saturateSubspace S ⊓ T.saturateSubspace S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (saturateSubspace_spec hS ho).1.meet_closed (saturateSubspace_spec hS' ho').1
  have hs := (T.C ι).sup_mem (saturateSubspace_spec hS ho).1.1 (saturateSubspace_spec hS' ho').1.1
  have hSaturateInfSpec := saturateSubspace_spec hi (inf_le_left.trans ho)
  refine hSaturateInfSpec.1.saturated_eq_of_le_of_rank_le p ?_ ?_
  · exact le_inf (saturateSubspace_le_of_saturated hi (saturateSubspace_spec hS ho).1 (inf_le_left.trans (saturateSubspace_spec hS ho).2.1))
      (saturateSubspace_le_of_saturated hi (saturateSubspace_spec hS' ho').1 (inf_le_right.trans (saturateSubspace_spec hS' ho').2.1))
  · have := asymptoticSlope_modular (saturateSubspace_spec hS ho).1.1 (saturateSubspace_spec hS ho).1.2.1 (saturateSubspace_spec hS' ho').1.1 (saturateSubspace_spec hS' ho').1.2.1
    have m := asymptoticSlope_mono ((T.C ι).sup_mem hS hS') hs (sup_le (saturateSubspace_spec hS ho).1.2.1 (saturateSubspace_spec hS' ho').1.2.1)
      (sup_le_sup (saturateSubspace_spec hS ho).2.1 (saturateSubspace_spec hS' ho').2.1)
    have := asymptoticSlope_modular hS ho hS' ho'
    rw [← saturatedRank_eq_asymptoticSlope (saturateSubspace_spec hS ho).1, ← saturatedRank_eq_asymptoticSlope (saturateSubspace_spec hS' ho').1, saturatedRank_saturate_eq_slope hS ho, saturatedRank_saturate_eq_slope hS' ho'] at *
    rw [saturatedRank_eq_asymptoticSlope p, saturatedRank_saturate_eq_slope hi (inf_le_left.trans ho)]
    linarith
theorem saturate_map_saturate_eq (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.saturateSubspace ((T.saturateSubspace S).map g) = T.saturateSubspace (S.map g) := by
  have p := saturateSubspace_spec hS ho
  have hm := T.map_mem_closed g _ p.1.1
  have hm' := saturateSubspace_spec hm (map_le_base_pow_of_le g p.1.2.1)
  have hn := saturateSubspace_spec (T.map_mem_closed g S hS) (map_le_base_pow_of_le g ho)
  refine (hn.1.saturated_eq_of_le_of_rank_le hm'.1 (saturateSubspace_le_of_saturated (T.map_mem_closed g S hS) hm'.1 ((SubspaceSystem.Sub.subspace_map_mono g p.2.1).trans hm'.2.1)) ?_).symm
  have k := inf_ker_mem_closed g hS
  have k' := inf_ker_mem_closed g p.1.1
  have a := asymptoticSlope_rank_nullity g hS ho
  have b := asymptoticSlope_rank_nullity g p.1.1 p.1.2.1
  have := asymptoticSlope_mono k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [saturatedRank_saturate_eq_slope hm (map_le_base_pow_of_le g p.1.2.1), saturatedRank_saturate_eq_slope (T.map_mem_closed g S hS) (map_le_base_pow_of_le g ho)]
  rw [← saturatedRank_eq_asymptoticSlope p.1, saturatedRank_saturate_eq_slope hS ho] at b
  linarith
/-- Rank-nullity identity for the saturated rank of saturations under a matrix image. -/
theorem saturatedRank_saturate_rank_nullity (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.endomorphismRank (T.saturateSubspace S) = T.endomorphismRank (T.saturateSubspace (S.map g)) + T.endomorphismRank (T.saturateSubspace (S ⊓ SubspaceSystem.Sub.pullbackTensorValuation g ⊥)) := by
  rw [saturatedRank_saturate_eq_slope hS ho, saturatedRank_saturate_eq_slope (T.map_mem_closed g S hS) (map_le_base_pow_of_le g ho), saturatedRank_saturate_eq_slope (inf_ker_mem_closed g hS) (inf_le_left.trans ho),
    asymptoticSlope_rank_nullity g hS ho]
/-- Modularity of the saturated rank of saturations of closed subspaces below the base power. -/
theorem saturatedRank_saturate_modular (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.endomorphismRank (T.saturateSubspace (S ⊔ S')) + T.endomorphismRank (T.saturateSubspace (S ⊓ S')) = T.endomorphismRank (T.saturateSubspace S) + T.endomorphismRank (T.saturateSubspace S') := by
  rw [saturatedRank_saturate_eq_slope ((T.C ι).sup_mem hS hS') (sup_le ho ho'), saturatedRank_saturate_eq_slope ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    saturatedRank_saturate_eq_slope hS ho, saturatedRank_saturate_eq_slope hS' ho', asymptoticSlope_modular hS ho hS' ho']

theorem exists_lattice_closedSup_integral {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A)
    (int : Integrable fun b ↦ T.endomorphismRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.IsClosedSup (Set.range fun b ↦ T.approx_tensor_pow (-b) (A b)) n ∧
      T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = ∫ b, (T.endomorphismRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  SaturationCalculus.exists_lattice_closedSup_integral hA anti int
open Set in
set_option linter.unusedVariables false in
theorem isLub_of_closedSup_saturated_top {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n} (h : T.IsClosedSup (range fun b ↦ T.approx_tensor_pow (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (range fun b ↦ T.approx_tensor_pow (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_isLUB_with_valuation (G := range fun b ↦ T.approx_tensor_pow (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.shift_mem_closed _ _ (hA c).1) ⟨b, congrArg (fun X ↦ T.approx_tensor_pow (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.lattice_le_closed ι hN) lub.1)) ▸ lub
end ClosedSubspaceSystem

end Shukta
end
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta
universe u
variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem SubspaceSystem.Sub

omit [Fintype κ] in
theorem isSplitSurjective_iff_mul_eq_one [DecidableEq κ] {t : Matrix κ ι R} : IsSplitSurjective t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s ↦ ⟨fun h ↦ Matrix.ext fun j j' ↦ ?_, fun h j j' ↦ ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem isSplitSurjective_permMatrix_inj {f : κ → ι} (hf : Function.Injective f) : IsSplitSurjective (coordinateSelectorMatrix R f) := by
  classical exact isSplitSurjective_iff_mul_eq_one.2 ⟨_, selector_mul_transpose_of_injective hf⟩

open Matrix in
theorem isSplitSurjective_fromCols_one [DecidableEq κ] (t : Matrix κ ι R) : IsSplitSurjective (fromCols t (1 : Matrix κ κ R)) :=
  isSplitSurjective_iff_mul_eq_one.2 ⟨fromRows 0 1, by simp [fromCols_mul_fromRows]⟩

theorem SubspaceSystem.Sub.pow_map_eq_of_splitSurjective {M : SubspaceSystem.{u} R} {t} (h : IsSplitSurjective t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := isSplitSurjective_iff_mul_eq_one.1 h
  exact matrix_map_pow_of_right_inverse hs U

private theorem rel_matrix_comap_le (M : RelativeRankSubspaceSystem.{u} R) (t : Matrix κ ι R) B B' :
    M.rel (B.pullbackTensorValuation t) (B'.pullbackTensorValuation t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.pullbackTensorValuation t) B', ← M.rel_sup_right_eq B B']
  exact M.rel_le_rel_of_left_le (sup_le_sup_right (matrix_map_comap_le t B) _) _

namespace PositiveSubspaceTerm
/-- Reindexes the generator labels of a positive subspace term along a function. -/
def reindexTermLabels (f : A → B) : ∀ {ι : Type} [Fintype ι], PositiveSubspaceTerm R A ι → PositiveSubspaceTerm R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @degree_direct_sum_of_generated _ _ _ _ _ _ _ e e' => .degree_direct_sum_of_generated (e.reindexTermLabels f) (e'.reindexTermLabels f)
  | _, _, @map _ _ _ _ _ _ _ t h e => .map t h (e.reindexTermLabels f)
  | _, _, @infComapTerm _ _ _ _ _ _ _ t e e' => .infComapTerm t (e.reindexTermLabels f) (e'.reindexTermLabels f)

variable {M : SubspaceSystem.{u} R}
theorem positiveTerm_reindex_eval f (U : B → M.Sub Unit) (e : PositiveSubspaceTerm R A ι) : (e.reindexTermLabels f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [reindexTermLabels, eval, Function.comp_apply, *]

open Sub in
theorem positiveTerm_eval_mono {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : PositiveSubspaceTerm R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | degree_direct_sum_of_generated _ _ ih ih' => exact generated_direct_sum_mono ih ih'
  | map t _ _ ih => exact subspace_map_mono t ih
  | infComapTerm t _ _ ih ih' => exact inf_le_inf ih (subspace_pullback_mono t ih')

theorem positiveTerm_eval_const_eq_pow (V : M.Sub Unit) (e : PositiveSubspaceTerm R A ι) : e.eval (fun _ ↦ V) = V.pow ι := by
  induction e with
  | gen a => exact (subspace_pow_unit_eq V).symm
  | degree_direct_sum_of_generated _ _ ih ih' => simp only [eval, ih, ih', subspace_pow_sum]
  | map t h _ ih =>
    simp only [eval, ih]
    exact pow_map_eq_of_splitSurjective h V
  | infComapTerm t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.subspace_map_le_iff_le_pullback.1 (matrix_map_pow_le t V))

private theorem exists_repeat_pow_of_injective (a : A) {ι κ} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : PositiveSubspaceTerm R A ι, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : PositiveSubspaceTerm R A κ, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (isSplitSurjective_permMatrix_inj hf) e, fun M U ↦ by
    simp only [eval, he]
    exact pow_map_eq_of_splitSurjective (isSplitSurjective_permMatrix_inj hf) _⟩

theorem exists_repeat_pow a ι [Fintype ι] :
    ∃ e : PositiveSubspaceTerm R A ι, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ ↦ ∃ e : PositiveSubspaceTerm R A ι, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h ↦ ?_) (exists_repeat_pow_of_injective a (f := PEmpty.elim) (fun x ↦ x.elim)
      ⟨.gen a, fun M U ↦ (subspace_pow_unit_eq _).symm⟩) (fun α _ ⟨e, he⟩ ↦ ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact exists_repeat_pow_of_injective a e.symm.injective h
  · refine exists_repeat_pow_of_injective a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.degree_direct_sum_of_generated (.gen a), fun M U ↦ ?_⟩
    simp only [eval, he, subspace_pow_sum, subspace_pow_unit_eq]


open List in
/-- Relative rank between two evaluations of a positive subspace term is bounded by a finite list sum of generator relative ranks. -/
theorem exists_list_rel_positiveTerm_le (e : PositiveSubspaceTerm R A ι) : ∃ l : List A, ∀ (M : RelativeRankSubspaceSystem.{u} R) (U V : A → M.toSubspaceSystem.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a ↦ M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V ↦ by simp [eval]⟩
  | degree_direct_sum_of_generated _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V ↦ ?_⟩
    simp only [eval, M.rel_direct_sum_direct_sum, map_append, sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V ↦ le_trans ?_ (hl M U V)⟩
    simp only [eval, M.rel_map_map_eq_rel_sup_kernel]
    exact M.rel_le_rel_of_right_ge _ le_sup_left
  | infComapTerm t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V ↦ (M.rel_inf_inf_le_add _ _ _ _).trans ?_⟩
    simp only [map_append, sum_append]
    exact add_le_add (hl M U V) ((rel_matrix_comap_le M t _ _).trans (hl' M U V))

variable {M : RelativeRankSubspaceSystem.{u} R}
theorem positiveTerm_rel_ne_top {U V : A → M.toSubspaceSystem.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : PositiveSubspaceTerm R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := exists_list_rel_positiveTerm_le e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem positiveTerm_relTendsto_of_gens {α} {l : Filter α} {U V : α → A → M.toSubspaceSystem.Sub Unit}
    (h : ∀ a, M.IsReductionCompatible l (fun x ↦ U x a) fun x ↦ V x a) (e : PositiveSubspaceTerm R A ι) :
    M.IsReductionCompatible l (fun x ↦ e.eval (U x)) fun x ↦ e.eval (V x) := by
  obtain ⟨s, hs⟩ := exists_list_rel_positiveTerm_le e
  refine RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_of_le_tendsto_zero ?_ (.of_forall fun x ↦ hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α ↦ (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

open Sub in
theorem eventually_pow_le_positiveTerm_eval {M : SubspaceSystem.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : PositiveSubspaceTerm R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, subspace_pow_unit_eq] using h a
  | degree_direct_sum_of_generated _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx ↦ (subspace_pow_sum _).trans_le (generated_direct_sum_mono hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx ↦ (pow_map_eq_of_splitSurjective ht _).symm.trans_le (subspace_map_mono t hx)
  | infComapTerm t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx ↦
      le_inf hx.1 ((subspace_map_le_iff_le_pullback.1 (matrix_map_pow_le t _)).trans (subspace_pullback_mono t hx.2))
end PositiveSubspaceTerm

open Sub Matrix in
/-- Relative rank of a split-surjective stacked-row image against a unit power splits into kernel and projected parts. -/
theorem RelativeRankSubspaceSystem.rel_fromRows_pow_eq_add (M : RelativeRankSubspaceSystem.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : IsSplitSurjective (fromRows k p)) {P : M.toSubspaceSystem.Sub ι} {V : M.toSubspaceSystem.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ pullbackTensorValuation k ⊥).map p) (V.pow κ) := by
  classical
  have hk : coordinateSelectorMatrix R (Sum.inl : μ → μ ⊕ κ) * fromRows k p = k := by ext; simp [selector_matrix_mul_eq_submatrix]
  have hp : coordinateSelectorMatrix R (Sum.inr : κ → μ ⊕ κ) * fromRows k p = p := by ext; simp [selector_matrix_mul_eq_submatrix]
  have hB :=
    (pow_map_eq_of_splitSurjective h V).symm.trans_le (subspace_map_mono _ hV)
  set K := pullbackTensorValuation (coordinateSelectorMatrix R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.toSubspaceSystem.Sub μ)
  have hKernelCondition : K ⊓ pullbackTensorValuation (coordinateSelectorMatrix R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx ↦ mem_subspace_bot_iff.2 <| funext fun j ↦ by
      rw [mem_subspace_inf_iff, mem_selector_comap_iff, mem_selector_comap_iff, mem_subspace_bot_iff, mem_subspace_bot_iff] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (coordinateSelectorMatrix R Sum.inr) = V.pow κ := by
    refine le_antisymm ((subspace_map_mono _ inf_le_left).trans (matrix_map_pow_le _ _)) fun y hy ↦ ?_
    refine ⟨Sum.elim 0 y, ⟨mem_subspace_coordinate_power.2 fun j ↦ ?_, mem_selector_comap_iff.2 (mem_subspace_bot_iff.2 rfl)⟩,
      by rw [selector_matrix_action_apply]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, mem_subspace_coordinate_power.1 hy i]
  rw [M.rel_eq_rel_map_add_kernel (coordinateSelectorMatrix R (Sum.inl : μ → μ ⊕ κ)) hB, subspace_map_map_eq_mul, hk,
    pow_map_eq_of_splitSurjective (isSplitSurjective_permMatrix_inj Sum.inl_injective)]
  congr 1
  rw [M.rel_eq_of_inf_eq (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.rel_matrix_map_of_inf_kernel_bot (coordinateSelectorMatrix R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans hKernelCondition.le)),
    ← subspace_inf_pullback_map, subspace_pullback_pullback_eq_mul, hk, subspace_map_map_eq_mul, hp, hV']

end Shukta
end
end
end
