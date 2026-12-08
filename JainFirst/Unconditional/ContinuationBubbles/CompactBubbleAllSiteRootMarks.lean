module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSitePlanarRoots
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSigned

/-! Mark every physical root of the actual fixed compact forest.
Neither choosing a planar/signed root case nor selecting its actual
comparison ray changes the original packing or its given data. -/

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

theorem compact_actual_forest_root_marks_equal {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B)
    (i : Fin A.size)
    (hRoot : ¬∃ j, NativeAffineParent A.packing.center A.packing.scale A.packing.attachment i j) :
    (A.payload.terminal i).payload.attachmentValue = (W.roots (A.payload.root i)).filledValue := by
  cases hEdge : (A.actual.shapes.shape i).edge with
  | none => exact compact_actual_forest_planar_root_marks_equal F b u W A hL hU hB i hEdge hRoot
  | some top =>
    let j := A.payload.root i
    let p := j.2.val
    have hpZ : p ∈ W.punctures j.1 := j.2.property
    have hWin := A.native_windows j.1
    have hFilled := compact_forest_original_level_outcome_at W j.1
    have hData := A.local_datum F b rfl j.1 p
    have hEnergy : ∀ᶠ n in atTop, (u (A.packing.subsequence n)).energy ≤ B :=
      Eventually.of_forall fun _ ↦ hB _
    have hDom : A.packing.domain i = boundaryHalfPlane := by
      simpa only [hEdge,compactRootDomain] using (A.actual.shapes.shape i).domain_eq
    obtain ⟨C⟩ := compact_original_signed_disc_root_occupied_attachment
      A.gap A.payload A.retains A.maximal A.actual hL hU (show (0:ℝ) ≤ 1 by norm_num)
      (F.family.exact_negative b) (F.family.exact_positive b) i top hEdge hDom hRoot
      hData hWin hpZ hFilled hEnergy
    exact C.mark_eq

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_forest_root_marks_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_forest_root_marks_equal
