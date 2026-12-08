module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedWideGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostNearestGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedWideGeometry

/-! The finite bands of a packed mixed neck may contain genuine old
occupied sites. A nearest signed outer width controls every tested
smaller width's ancestor premise, so fixed-test fences can be
constructed without asserting that the entire band is empty. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- The order and all existing occupied-site fences fit one original
subsequence, with no change to the pack, labels or selected maps. -/
theorem PhysicalAffinePacking.exists_packed_mixed_ordered_bands_of_dominating_floor
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    {ε ρ : ℕ → ℝ}
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hFirst : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0)) (hSep : RadialBelow ε ρ) :
    Nonempty (OriginalMovingRootOrderedBands P inner ε ρ) := by
  obtain ⟨τ,m,w,old,hτ,_,hm,hw,hw₀,hwFirst,hwLast,hOld,hwRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths P.center inner hε hρ hε₀ hρ₀ hSep P.strict
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (InteriorNeckMiddleIndex m) := Fintype.ofFinite _
  have hHierarchy' :
      (¬ ∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ C*|P'.scale j n| := by
    rw [hwLast]
    exact native_ghost_hierarchy_refineOriginal P hτ inner hHierarchy
  have hInner (i : InteriorNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n/w i.1 n) atTop (𝓝 0) := by
    apply native_floor_dominates_signed_width (hw 0)
    · rw [hwFirst]
      exact hFirst.comp hτ.tendsto_atTop
    · exact hwRad 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
  obtain ⟨κ,F,hκ,_,hF,hTests⟩ := exists_interior_common_finite_old_fences
    P'.center P'.scale P'.domain P'.attachment inner (fun i : InteriorNeckMiddleIndex m ↦ w i.1)
    (fun i ↦ hw i.1) P'.scale_nonzero P'.domain_closed hInner (P'.pair inner)
    (native_ordered_ghost_ancestor_control_of_nearest_outer (P := P') inner w hw hwRad hHierarchy') P'.strict
  let sel := τ ∘ κ
  let W (i : Fin (m+1)) := w i ∘ κ
  have hSel : StrictMono sel := hτ.comp hκ
  have hWFirst : W 0 = ε ∘ sel := by
    funext n
    exact congrFun hwFirst (κ n)
  have hWLast : W (Fin.last m) = ρ ∘ sel := by
    funext n
    exact congrFun hwLast (κ n)
  refine ⟨⟨sel,hSel,m,hm,W,(fun i n ↦ hw i (κ n)),(fun i ↦ (hw₀ i).comp hκ.tendsto_atTop),
    hWFirst,hWLast,(fun i j h ↦ (hwRad i j h).comp hκ.tendsto_atTop),old,
    (fun i ↦ congrArg (fun r ↦ r ∘ κ) (hOld i)),F,hF,?_,?_⟩⟩
  · intro i A hA hAF k
    exact hTests i A hA hAF k
  · intro i d hd hd₁ hd₂
    have hh := native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance (fun j ↦ P.center j ∘ τ) inner j (ε ∘ τ))
      (hw i.castSucc) (hw i.succ) (hwRad _ _ (by change i.val < i.val+1; omega))
      (hGap i) hκ hd hd₁ hd₂
    intro j
    have hEq : nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j (W 0) =
        nativeRadialDistance (fun j ↦ P.center j ∘ τ) inner j (ε ∘ τ) ∘ κ := by
      funext n
      simp only [nativeRadialDistance,Function.comp_def,hWFirst,sel]
    rw [hEq]
    exact hh j

/-- A genuinely vacant intermediate width remains small relative to
the literal nearest signed outer chart. The inherited ancestor rate
and old fixed compact exclusions hold on one strict original selection.
No old physical chart is thrown away. -/
theorem OriginalMovingRootOrderedBands.packed_mixed_vacant_fences
    {P : PhysicalAffinePacking u δ N} {inner : Fin N} {ε ρ : ℕ → ℝ}
    (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (hε : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0))
    (i : Fin B.m) {ν : ℕ → ℕ} (hν : StrictMono ν)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hLo : RadialBelow (B.width i.castSucc ∘ ν) d)
    (hHi : RadialBelow d (B.width i.succ ∘ ν)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      Tendsto (fun n ↦ P.scale inner (B.select (ν (κ n))) / d (κ n)) atTop (𝓝 0) ∧
      (∀ j z, z ∈ P.attachment j →
        Tendsto (fun n ↦ (P.center inner (B.select (ν (κ n)))-P.center j (B.select (ν (κ n))))/
          (P.scale j (B.select (ν (κ n))):ℂ)) atTop (𝓝 z) →
        Tendsto (fun n ↦ P.scale inner (B.select (ν (κ n)))/P.scale j (B.select (ν (κ n)))) atTop (𝓝 0) →
        Tendsto (fun n ↦ d (κ n)/P.scale j (B.select (ν (κ n)))) atTop (𝓝 0)) ∧
      ∀ T : Set ℂ, IsCompact T → (0 : ℂ) ∉ T → ∀ k : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (B.select (ν (κ n)))) (d (κ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (B.select (ν (κ n))) k) := by
  let ξ := B.select ∘ ν
  have hξ : StrictMono ξ := B.strict.comp hν
  have hLo' : ∀ᶠ n in atTop, B.width 0 n ≤ B.width i.castSucc n := by
    rcases lt_or_eq_of_le (show (0 : Fin (B.m+1)) ≤ i.castSucc from Fin.zero_le _) with h | h
    · filter_upwards [(B.separated _ _ h).eventually (Iio_mem_nhds one_pos)] with n hn
      have hh : B.width 0 n / B.width i.castSucc n < 1 := hn
      simpa only [one_mul] using ((div_lt_iff₀ (B.width_pos _ _)).1 hh).le
    · rw [h]
      exact Eventually.of_forall fun _ ↦ le_rfl
  have hFloor : RadialBelow (B.width 0 ∘ ν) d := by
    apply squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (B.width_pos 0 (ν n)).le (hd n).le) ?_ hLo
    filter_upwards [hν.tendsto_atTop.eventually hLo'] with n hn
    exact div_le_div_of_nonneg_right hn (hd n).le
  have hInner :
      Tendsto (fun n ↦ P.scale inner (ξ n)/d n) atTop (𝓝 0) := by
    apply native_floor_dominates_signed_width (fun n ↦ B.width_pos 0 (ν n))
    · rw [B.first]
      exact hε.comp hξ.tendsto_atTop
    · exact hFloor
  let P' := P.refineOriginal ξ hξ
  have hOuterLe : ∀ᶠ n in atTop,B.width i.succ n ≤ B.width (Fin.last B.m) n := by
    rcases lt_or_eq_of_le (Fin.le_last i.succ) with h | h
    · filter_upwards [(B.separated _ _ h).eventually (Iio_mem_nhds one_pos)] with n hn
      have hh : B.width i.succ n / B.width (Fin.last B.m) n < 1 := hn
      simpa only [one_mul] using ((div_lt_iff₀ (B.width_pos _ _)).1 hh).le
    · rw [h]
      exact Eventually.of_forall fun _ ↦ le_rfl
  have hLarge : Tendsto (fun n ↦ d n / B.width (Fin.last B.m) (ν n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hd n).le (B.width_pos _ _).le) ?_ hHi
    filter_upwards [hν.tendsto_atTop.eventually hOuterLe] with n hn
    exact div_le_div_of_nonneg_left (hd n).le (B.width_pos _ _) hn
  have hLarge' : Tendsto (fun n ↦ d n / ρ (ξ n)) atTop (𝓝 0) := by
    rw [B.last] at hLarge
    exact hLarge
  have hρ' (n : ℕ) : 0 < ρ (ξ n) := by
    rw [show ρ (ξ n) = B.width (Fin.last B.m) (ν n) from (congrFun B.last (ν n)).symm]
    exact B.width_pos _ _
  have hHierarchy' := native_ghost_hierarchy_refineOriginal P hξ inner hHierarchy
  have hAnc := native_forest_lens_ancestor_control (P := P') (i := inner) (d := d)
    (hHierarchy'.imp id (fun ⟨j,hNear,C,hCap⟩ ↦
      ⟨j,hNear,tendsto_interior_ghost_under_signed_outer_width hd hρ' (P'.scale_nonzero j)
        hLarge' (C := C) hCap⟩))
  have hOld := native_radial_gap_exclusion_refine
    (fun j ↦ nativeRadialDistance (fun j ↦ P.center j ∘ B.select) inner j (B.width 0))
    (B.width_pos i.castSucc) (B.width_pos i.succ)
    (B.separated _ _ (by change i.val < i.val+1; omega)) (B.gap i) hν
    (Eventually.of_forall fun n ↦ (hd n).ne') hLo hHi
  obtain ⟨κ,hκ,hFence⟩ := native_empty_gap_old_trim_avoidance_of_eventual_width
    P'.center P'.scale P'.domain P'.attachment inner hd P'.scale_nonzero P'.domain_closed hInner
    (P'.pair inner) (fun j ⟨w,hw,hPt,hR⟩ ↦ hAnc j w hw hPt hR) hFloor (show ∀ j, _ from hOld)
  refine ⟨κ,hκ,hInner.comp hκ.tendsto_atTop,?_,hFence⟩
  exact intermediate_lens_ancestor_rates_refine_eventual inner P'.scale_nonzero (P'.pair inner) hAnc hκ

end General
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_packed_mixed_ordered_bands_of_dominating_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_packed_mixed_ordered_bands_of_dominating_floor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.packed_mixed_vacant_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.packed_mixed_vacant_fences


