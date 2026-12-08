module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.FixedCompactSelected

/-! The two actual ordinary/selected-incoming compact comparison directions,
and their literal final-time fixed-pair versions. The common support is
proved by the incoming label formula in the physical frame and retained as
the true moved-pair equality in the final frame. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v) {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) {δ : ℝ} (s : Finset E) (he : edge ∉ s)
  {axes : Dart E → Vec3} {ε rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters} {p : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
  (hRegOrd : RetainedRegular G φ P hw) (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
  (S : RetainedSelectionWindows hQ W p δ) (b : HilbertParameters)
  (hRegCyl : SelectedStageParameterRegular hQ W S s b)
include he hRegOrd hPacket hRegCyl

local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "A" => P.data s
local notation "B" => Q.data p (s, false)
local notation "AF" => chordFinalFrameData A hΩ
local notation "BF" => chordFinalFrameData B hΩ
local notation "LF" => chordFinalLower A G.vertexConstraint

/-- Both paper directions between the actual ordinary member and the
selected incoming compact member `Q.data p (s, false)`. At this end the
literal upper brane support is `edgeStage s`; no brane or chord name is
identified merely by cardinality. -/
theorem fixedCompact_ordinary_selectedIncoming_signed_rigid_end_compactification
    (toSelectedPositive : Bool)
    (K : CompactContinuationFamily (if toSelectedPositive then A else B)
      (if toSelectedPositive then B else A)) (c : HilbertParameters) :
    SignedRigidEndCompactification (K.family.data c) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s)
      (fun positive ↦ if positive then (if toSelectedPositive then B else A)
        else (if toSelectedPositive then A else B))
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) := by
  have hA := fixedCompact_ordinary_endpoint_finite G φ P hw hRegOrd hPacket s
  have hB : Finite (HamiltonianChord B G.vertexConstraint (edgeStage s)) ∧
      ∀ x y : HamiltonianChord B G.vertexConstraint (edgeStage s),
        Finite (IsolatedStrip x y) :=
    fixedCompact_selected_endpoint_finite hQ W s S b hRegCyl (1 : Fin 3) (fun _ ↦ he)
  cases toSelectedPositive
  · exact fixedCompact_signed_rigid_end_compactification K c G.vertexConstraint (edgeStage s) hB hA
  · exact fixedCompact_signed_rigid_end_compactification K c G.vertexConstraint (edgeStage s) hA hB

/-- Both exact final-time directions when the physical comparison is carried
to the true shared moved lower brane. The equality here is of the actual
Hamiltonian images; it is not inferred just because the physical lower
support was shared. -/
theorem fixedCompact_ordinary_selectedIncoming_final_signed_rigid_end_compactification
    (hLower : chordFinalLower B G.vertexConstraint = LF) (toSelectedPositive : Bool)
    (K : CompactContinuationFamily (if toSelectedPositive then AF else BF)
      (if toSelectedPositive then BF else AF)) (c : HilbertParameters) :
    SignedRigidEndCompactification (K.family.data c) (fun _ ↦ LF)
      (fun _ ↦ edgeStage s)
      (fun positive ↦ if positive then (if toSelectedPositive then BF else AF)
        else (if toSelectedPositive then AF else BF))
      (fun _ ↦ LF) (fun _ ↦ edgeStage s) := by
  have hA := fixedCompact_ordinary_finalFrame_endpoint_finite G φ P hw hRegOrd hPacket s
  have hB' : Finite (HamiltonianChord BF (chordFinalLower B G.vertexConstraint) (edgeStage s)) ∧
      ∀ x y : HamiltonianChord BF (chordFinalLower B G.vertexConstraint) (edgeStage s),
        Finite (IsolatedStrip x y) :=
    fixedCompact_selected_finalFrame_endpoint_finite hQ W s S b hRegCyl (1 : Fin 3) (fun _ ↦ he)
  rw [hLower] at hB'
  cases toSelectedPositive
  · exact fixedCompact_signed_rigid_end_compactification K c LF (edgeStage s) hB' hA
  · exact fixedCompact_signed_rigid_end_compactification K c LF (edgeStage s) hA hB'

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_selectedIncoming_signed_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_selectedIncoming_signed_rigid_end_compactification

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_selectedIncoming_final_signed_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_selectedIncoming_final_signed_rigid_end_compactification
