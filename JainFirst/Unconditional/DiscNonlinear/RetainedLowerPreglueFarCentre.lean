module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection
public import JainFirst.Native.NativeDiscFacePreglueFibre
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.Pairwise.MixedStageEndWeights
public import JainFirst.Floer.V4.Cards.PotentialGeometry

/-! The zero of the same completed graph tube on the lower exterior is the
original chord start. The centre of the retained section is indexed by the
literal preglue of the lower marked Maslov-two fibre. No frame or comparison
map is chosen for the conclusion. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise NativeInterface.V2 NativeDiscFacePreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ i, Fin 3 ≃ G.Incident i} {s : Finset E}
  {A : StripData (sphereProductForm (Dart E))} {x : mixedStageChord G A s}
  {node ε δ : ℝ} {hε : 0 < ε}

variable {b : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (fun (B : DiscClass (M := Dart E → UnitSphere) G.vertexConstraint) ↦ mixedStageDiscMaslov G φ none B) (sideChordPoint x false)}

variable (Q : RetainedNativeDiscSection A x (graphBranes G φ Floer.V2.Label.vertex)
  (nativeStageBrane s) (fibrePreglue (A := A) (L₀ := G.vertexConstraint) (L₁ := edgeStage s) (x := x) (upper := false) (J := (potentialProductStructure (Dart E))) (μ := (fun (B : DiscClass (M := Dart E → UnitSphere) G.vertexConstraint) ↦ mixedStageDiscMaslov G φ none B)) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate b node (ε := ε) hε) δ)

/-- Every far lower-edge zero of this original completed tube reads the
same initial chord point at every positive insertion scale. -/
theorem retainedLowerPreglue_far_zero {r : ℝ} (hfar : 1 / 4 ≤ |r - node|) :
    Q.tube.compactTube ((stripParameter r, chordStart), 0) = x.val chordStart := by
  rw [← Q.tube.map_zero, Q.map_eq, Q.centre_eq]
  have h := fibrePreglue_eq_chord_of_far (x := x) (upper := false) (J := (potentialProductStructure (Dart E))) (μ := (fun (B : DiscClass (M := Dart E → UnitSphere) G.vertexConstraint) ↦ mixedStageDiscMaslov G φ none B))
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate b node hε (p := (r,0)) (by simp [Floer.closedStrip]) hfar
  change (fibrePreglue (A := A) (L₀ := G.vertexConstraint) (L₁ := edgeStage s) (x := x) (upper := false) (J := (potentialProductStructure (Dart E))) (μ := (fun (B : DiscClass (M := Dart E → UnitSphere) G.vertexConstraint) ↦ mixedStageDiscMaslov G φ none B)) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate b node (ε := ε) hε) (stripParameter r, chordParameter 0) = x.val (chordParameter 0) at h
  rwa [show chordParameter (0 : ℝ) = chordStart from projIcc_left zero_le_one] at h

/-- This actual far tube centre belongs to the physical vertex constraint;
no brane-membership hypothesis for the centre is required. -/
theorem retainedLowerPreglue_far_mem_vertex {r : ℝ} (hfar : 1 / 4 ≤ |r - node|) :
    Q.tube.compactTube ((stripParameter r, chordStart), 0) ∈ G.vertexConstraint := by
  rw [retainedLowerPreglue_far_zero Q hfar]
  exact x.property.1

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.retainedLowerPreglue_far_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.retainedLowerPreglue_far_zero

/-- info: 'JainFirst.Unconditional.DiscNonlinear.retainedLowerPreglue_far_mem_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.retainedLowerPreglue_far_mem_vertex
