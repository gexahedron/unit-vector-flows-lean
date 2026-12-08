module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteLevelOutcome
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedInterior
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedOriginal

/-! Select the two actual planar-root branches at each represented
site of the original compact extraction. Interior and physical edge
sites use their respective native necks; the ordered level and its
fill are read literally, including the zero shift and both signed
escape levels. -/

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

theorem compact_actual_forest_planar_root_marks_equal {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B)
    (i : Fin A.size)
    (hPlane : (A.actual.shapes.shape i).edge = none)
    (hRoot : ¬∃ j, NativeAffineParent A.packing.center A.packing.scale A.packing.attachment i j) :
    (A.payload.terminal i).payload.attachmentValue = (W.roots (A.payload.root i)).filledValue := by
  let j := A.payload.root i
  let p := j.2.val
  have hpZ : p ∈ W.punctures j.1 := j.2.property
  have hWin := A.native_windows j.1
  have hpS : p ∈ closedStrip := hWin.punctures_in_strip hpZ
  have hFilled := compact_forest_original_level_outcome_at W j.1
  have hData := A.local_datum F b rfl j.1 p
  have hEnergy : ∀ᶠ n in atTop, (u (A.packing.subsequence n)).energy ≤ B :=
    Eventually.of_forall fun _ ↦ hB _
  have hDom : A.packing.domain i = univ := by
    simpa only [hPlane,compactRootDomain] using (A.actual.shapes.shape i).domain_eq
  change (A.payload.terminal i).payload.attachmentValue = W.filled j.1 p
  by_cases hp : p ∈ openStrip
  · obtain ⟨_,_,_,⟨C⟩⟩ := compact_original_interior_sphere_root_physical_neck_chain
      A.gap A.payload A.retains A.maximal A.actual (show (0:ℝ) ≤ 1 by norm_num)
      (F.family.exact_negative b) (F.family.exact_positive b) i hDom hRoot hp
      hData hWin hpZ hFilled hEnergy
    exact C.mark_eq
  · have hEdges : p.2 = 0 ∨ p.2 = 1 := by
      have hh := hpS
      change p.2 ∈ Icc (0:ℝ) 1 at hh
      change p.2 ∉ Ioo (0:ℝ) 1 at hp
      exact or_iff_not_imp_left.2 fun he ↦ by
        have h₀ : 0 < p.2 := lt_of_le_of_ne hh.1 (Ne.symm he)
        exact le_antisymm hh.2 (le_of_not_gt fun h₁ ↦ hp ⟨h₀,h₁⟩)
    rcases hEdges with hp₀ | hp₁
    · exact compact_original_boundary_sphere_root_match A.gap A.payload A.retains A.maximal A.actual
        i false hPlane hRoot hL hU (show (0:ℝ) ≤ 1 by norm_num) (F.family.exact_negative b)
        (F.family.exact_positive b) (by simpa using hp₀) hData hWin hpZ hFilled hEnergy
    · exact compact_original_boundary_sphere_root_match A.gap A.payload A.retains A.maximal A.actual
        i true hPlane hRoot hL hU (show (0:ℝ) ≤ 1 by norm_num) (F.family.exact_negative b)
        (F.family.exact_positive b) (by simpa using hp₁) hData hWin hpZ hFilled hEnergy

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_forest_planar_root_marks_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_forest_planar_root_marks_equal
