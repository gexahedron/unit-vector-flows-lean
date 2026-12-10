module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroBandsGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedWideGeometry

/-! Actual old-chart provenance for the mixed wide bands.

The original dominating-floor constructor already obtains the finite
intrusion alternatives. Retain them with the same ordered band packet;
no provenance or minimality is asserted for an arbitrary supplied packet.
The original clearance floor and parent width are left unchanged. -/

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

/-- Retain the constructor's actual old-chart alternatives on exactly
the selected band clock. The floor may be the genuine mixed clearance;
the same nearest-ancestor outer cap supplies all ancestor bounds. -/
theorem PhysicalAffinePacking.exists_packed_mixed_ordered_bands_with_sources_of_dominating_floor
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    {ε ρ : ℕ → ℝ}
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hFirst : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0)) (hSep : RadialBelow ε ρ) :
    ∃ (B : OriginalMovingRootOrderedBands P inner ε ρ)
      (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ),
      (∀ i j, IntermediateLensOldChart (P.center inner ∘ B.select) (P.center j ∘ B.select)
        (B.width i.1) (P.scale j ∘ B.select) (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ B.F i ↔ z = 0 ∨ ∃ j, points i j = some z) := by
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
  obtain ⟨κ,points,F,hκ,_,hSources,hFmem,hTests⟩ :=
    exists_interior_common_finite_old_fences_with_sources
    P'.center P'.scale P'.domain P'.attachment inner (fun i : InteriorNeckMiddleIndex m ↦ w i.1)
    (fun i ↦ hw i.1) P'.scale_nonzero P'.domain_closed hInner (P'.pair inner)
    (native_ordered_ghost_ancestor_control_of_nearest_outer (P := P') inner w hw hwRad hHierarchy') P'.strict
  have hF (i : InteriorNeckMiddleIndex m) : (0:ℂ) ∈ F i :=
    (hFmem i 0).2 (Or.inl rfl)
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
    (fun i ↦ congrArg (fun r ↦ r ∘ κ) (hOld i)),F,hF,?_,?_⟩,points,hSources,hFmem⟩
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

end General
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_packed_mixed_ordered_bands_with_sources_of_dominating_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_packed_mixed_ordered_bands_with_sources_of_dominating_floor
