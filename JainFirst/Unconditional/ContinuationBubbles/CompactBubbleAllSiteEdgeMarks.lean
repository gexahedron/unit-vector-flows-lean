module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPackedPlane
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPackedDisc
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPackedDisc
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactNearestClean
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEdgeDispatch

/-! The four actual compact packed nearest edges. The legal source
case and literal same original root tag are obtained from the exact
native asymptotics. Each chosen analytic case identifies these two
given component marks. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}

theorem compact_actual_forest_edge_marks_equal {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B)
    (i j : Fin A.size) (z : ℂ)
    (hNear : immediateNativeAncestor A.packing i j)
    (hAt : Tendsto (fun n ↦ (A.packing.center i n-A.packing.center j n)/
      (A.packing.scale j n:ℂ)) atTop (𝓝 z)) :
    (A.payload.terminal i).payload.attachmentValue = A.packing.map j z := by
  let root := A.payload.root i
  have hData := A.local_datum F b rfl root.1 root.2.val
  have hEnergy : ∀ᶠ n in atTop, (u (A.packing.subsequence n)).energy ≤ B :=
    Eventually.of_forall fun _ ↦ hB _
  have hScale := hNear.1.choose_spec.2.2
  have hOrder (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n)-W.ordered.centre i (A.τ n)) atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  have hRoots : A.payload.root i = A.payload.root j :=
    (A.actual.shapes.anchors.root_eq_of_relative hOrder W.site_injective hAt hScale).symm
  have hzD := A.packing.ancestor_attachment_in_domain (A.actual.shapes.anchors.fence j) hScale hAt
  have hCut : (0:ℝ) ≤ 1 := by norm_num
  have hNeg := F.family.exact_negative b
  have hPos := F.family.exact_positive b
  rcases native_physical_attachment_cases (A.actual.shapes.shape i) (A.actual.shapes.shape j)
      (A.packing.scale_nonzero j) (A.actual.shapes.anchors.anchor j).2 hNear.1 hzD hAt with
    ⟨hI,hJ⟩ | ⟨top,hI,hJ,_⟩ | ⟨top,hI,hJ,hZ⟩ | ⟨top,hI,hJ,hZ⟩
  · obtain ⟨_,_,_,_,_,⟨C⟩⟩ := compact_actual_sphere_to_nearest_packed_plane_interior_chain
      A.gap A.payload A.retains A.maximal A.actual hCut hNeg hPos i j hNear hI hJ hAt hData hEnergy
    exact C.mark_eq
  · obtain ⟨q,_,hQ,hM⟩ := compact_packed_signed_disc_nearest_attachment
      A.gap A.payload A.retains A.maximal A.actual hL hU hCut hNeg hPos i j top top
      hNear hI hJ hData hEnergy
    have he := native_attachment_coordinate_unique A.packing hQ hAt
    exact he ▸ hM.symm
  · obtain ⟨_,_,_,_,_,⟨C⟩⟩ := compact_actual_sphere_to_nearest_packed_disc_interior_chain
      A.gap A.payload A.retains A.maximal A.actual hCut hNeg hPos i j hNear hI hJ hZ hAt hData hEnergy
    exact C.mark_eq
  · exact (compact_actual_sphere_to_nearest_packed_disc_real_mark
      A.gap A.payload A.retains A.maximal A.actual hL hU hCut hNeg hPos i j hNear hRoots hI hJ hZ
      hAt hData hEnergy).2.2

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_forest_edge_marks_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_forest_edge_marks_equal
