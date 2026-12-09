module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedGeometry

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorLiteralWidths

/-! Above an original mixed sphere's true clearance, the first
signed width is the physical clearance rather than the much smaller
sphere width. Its actual original packed scale is dominated, so the
same exact finite ordered-lens construction applies. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

private theorem native_floor_dominates_signed_width
    {r floor d : ℕ → ℝ} (hf : ∀ n, 0 < floor n)
    (hInner : Tendsto (fun n ↦ r n/floor n) atTop (𝓝 0)) (h : RadialBelow floor d) :
    Tendsto (fun n ↦ r n/d n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n ↦ (r n/floor n)*(floor n/d n)) atTop (𝓝 (0*0)) := hInner.mul h
  rw [mul_zero] at hh
  exact hh.congr fun n ↦ by field_simp [(hf n).ne']

/-- The order and all existing occupied-site fences fit one original
subsequence, with no change to the pack, labels or selected maps. -/
theorem PhysicalAffinePacking.exists_original_moving_root_ordered_bands_of_dominating_floor
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    {ε ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hFirst : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0)) (hSep : RadialBelow ε ρ) :
    Nonempty (OriginalMovingRootOrderedBands P inner ε ρ) := by
  obtain ⟨τ,m,w,old,hτ,_,hm,hw,hw₀,hwFirst,hwLast,hOld,hwRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths P.center inner hε hρ hε₀ hρ₀ hSep P.strict
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (InteriorNeckMiddleIndex m) := Fintype.ofFinite _
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hInner (i : InteriorNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n/w i.1 n) atTop (𝓝 0) := by
    apply native_floor_dominates_signed_width (hw 0)
    · rw [hwFirst]
      exact hFirst.comp hτ.tendsto_atTop
    · exact hwRad 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
  obtain ⟨κ,F,hκ,_,hF,hTests⟩ :=
    P'.exists_original_moving_root_native_fences inner hRoot' (fun i : InteriorNeckMiddleIndex m ↦ w i.1) (fun i ↦ hw i.1) hInner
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

/-- On any newly proposed vacant width, the stored lower end
dominates the actual packed scale and the true-root property
makes the ancestor premise empty. No old actual chart is lost. -/
theorem OriginalMovingRootOrderedBands.vacant_fences_of_dominating_floor
    {P : PhysicalAffinePacking u δ N} {inner : Fin N} {ε ρ : ℕ → ℝ}
    (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hε : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0))
    (i : Fin B.m) {ν : ℕ → ℕ} (hν : StrictMono ν)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hLo : RadialBelow (B.width i.castSucc ∘ ν) d)
    (hHi : RadialBelow d (B.width i.succ ∘ ν)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      Tendsto (fun n ↦ P.scale inner (B.select (ν (κ n))) / d (κ n)) atTop (𝓝 0) ∧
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
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hξ hj⟩
  have hOld := native_radial_gap_exclusion_refine
    (fun j ↦ nativeRadialDistance (fun j ↦ P.center j ∘ B.select) inner j (B.width 0))
    (B.width_pos i.castSucc) (B.width_pos i.succ)
    (B.separated _ _ (by change i.val < i.val+1; omega)) (B.gap i) hν
    (Eventually.of_forall fun n ↦ (hd n).ne') hLo hHi
  obtain ⟨κ,hκ,_,hFence⟩ := P'.exists_original_moving_root_empty_gap_fences inner hRoot' hd hInner hFloor
    (show ∀ j, _ from hOld)
  exact ⟨κ,hκ,hInner.comp hκ.tendsto_atTop,hFence⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_of_dominating_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_of_dominating_floor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.vacant_fences_of_dominating_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.vacant_fences_of_dominating_floor
