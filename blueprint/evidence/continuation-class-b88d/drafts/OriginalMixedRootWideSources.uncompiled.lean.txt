module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources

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

private theorem original_root_floor_dominates_signed_width
    {r floor d : ℕ → ℝ} (hf : ∀ n, 0 < floor n)
    (hInner : Tendsto (fun n ↦ r n/floor n) atTop (𝓝 0)) (h : RadialBelow floor d) :
    Tendsto (fun n ↦ r n/d n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n ↦ (r n/floor n)*(floor n/d n)) atTop (𝓝 (0*0)) := hInner.mul h
  rw [mul_zero] at hh
  exact hh.congr fun n ↦ by field_simp [(hf n).ne']

/-- The order and all existing occupied-site fences fit one original
subsequence, with no change to the pack, labels or selected maps. -/
theorem PhysicalAffinePacking.exists_original_moving_root_ordered_bands_of_dominating_floor_with_sources
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    {ε ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hFirst : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0)) (hSep : RadialBelow ε ρ) :
    ∃ (B : OriginalMovingRootOrderedBands P inner ε ρ)
      (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ),
      (∀ i j,IntermediateLensOldChart (P.center inner ∘ B.select) (P.center j ∘ B.select)
        (B.width i.1) (P.scale j ∘ B.select) (P.attachment j) (points i j)) ∧
      (∀ i z,z ∈ B.F i ↔ z = 0 ∨ ∃ j,points i j = some z) := by
  obtain ⟨τ,m,w,old,hτ,_,hm,hw,hw₀,hwFirst,hwLast,hOld,hwRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths P.center inner hε hρ hε₀ hρ₀ hSep P.strict
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (InteriorNeckMiddleIndex m) := Fintype.ofFinite _
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hInner (i : InteriorNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n/w i.1 n) atTop (𝓝 0) := by
    apply original_root_floor_dominates_signed_width (hw 0)
    · rw [hwFirst]
      exact hFirst.comp hτ.tendsto_atTop
    · exact hwRad 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
  obtain ⟨κ,points,F,hκ,_,hSources,hF,hTests⟩ :=
    P'.exists_original_moving_root_native_fences_with_sources inner hRoot' (fun i : InteriorNeckMiddleIndex m ↦ w i.1) (fun i ↦ hw i.1) hInner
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
    (fun i ↦ congrArg (fun r ↦ r ∘ κ) (hOld i)),F,
    (fun i ↦ (hF i 0).2 (Or.inl rfl)),?_,?_⟩,points,hSources,hF⟩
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


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_of_dominating_floor_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_of_dominating_floor_with_sources
