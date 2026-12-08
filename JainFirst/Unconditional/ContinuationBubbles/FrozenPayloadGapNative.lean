module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGap
public import JainFirst.Unconditional.ContinuationBubbles.BoundarySelectedDisc
public import JainFirst.Unconditional.ContinuationRemovable.CompactRemovedLevelsPaper
public import JainFirst.GraphNativeStripConcentration

/-! The positive gap is applied to the actual compact pair and to the
retained cylindrical family. For an escaping root the selected signed
original end label is used; for a central root the lower moving track
is frozen at its actual attaching time. -/

@[expose] public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise NativeCylindricalGraph
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalSelectedComparison
  CylindricalGraphBraneAttachment JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  ContinuationCentralSmallEnergy ContinuationRemovable NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

section Compact

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "formS" => sphereProductForm (Dart E)
local notation "hS" => sphereProductForm_isSymplectic (Dart E)

/-- A verified compact original brane already has the genuine closed
model required by the gap. Its given support is kept literally. -/
theorem frozen_payload_brane_of_compact_removal {B : Set X} (hB : CompactRemovalBraneAt B) :
    FrozenPayloadClosedBrane (hS).isNondegenerate B := by
  obtain ⟨L,hM,hBL,hCL,hLag,hSupport⟩ := hB
  let _ := hM
  let _ := hBL
  let _ := hCL
  exact ⟨L,hM,hBL,hLag,(isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed,hSupport⟩

/-- Any finite list of exactly frozen compact roots, with the original
fixed pair, admits one positive threshold for all future payloads. -/
theorem exists_common_compact_frozen_payload_gap
    {ι : Type} [Fintype ι] (D : ι → ContinuationData formS) (p : ι → R2)
    {L₀ L₁ : Set X} (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁) :
    ∃ η > 0, ∀ i (b : NativeFrozenBubblePayload (D i) (p i) L₀ L₁),
      b.Confined univ → η ≤ b.area := by
  apply exists_common_frozen_payload_area_gap D p (hS).isNondegenerate
    (sphereProductInclusion_isometry (Dart E)).isEmbedding
    (sphereProductInclusion_isImmersion (Dart E)).contMDiff
    (fun _ ↦ univ) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ isCompact_univ)
  intro _ top _
  cases top
  · exact frozen_payload_brane_of_compact_removal hL
  · exact frozen_payload_brane_of_compact_removal hU

end Compact

section Cylinder

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "X" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "formC" => (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "hC" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

include φ in
omit [Fact (R < 1 / 8)] in
/-- The actual moving lower brane at a given time is a closed embedded
Lagrangian, using the genuine tapered profile at that time. -/
theorem frozen_cylindrical_payload_closed_lower (W : NativeCylindricalTestWindow hR)
    (axes : Dart E → Vec3) (forward : Bool) (t : ChordInterval) :
    FrozenPayloadClosedBrane (hC).isNondegenerate
      (movingLowerTrack G edge hRef upper hUpper W axes forward t) := by
  let P := originalHeightData hRef upper hUpper axes (∅,false)
  have hSmooth : ContDiff ℝ ∞ (movingProfile W forward t) := by
    have ho : ContDiff ℝ ∞ W.outgoingProfile :=
      contDiff_cylindricalTestProfile W.H (W.C + 1)
    have hi : ContDiff ℝ ∞ W.incomingProfile :=
      contDiff_cylindricalTestProfile W.H (-W.C - 2)
    change ContDiff ℝ ∞ (fun x ↦ W.outgoingProfile x +
      movingBoundaryClock forward t * (W.incomingProfile x - W.outgoingProfile x))
    exact ho.add (contDiff_const.mul (hi.sub ho))
  let L := lowerBrane G φ edge P hSmooth
  let hBL : L.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let hM : IsManifold L.model ∞ L.carrier := lowerBrane_isManifold G φ edge P _
  have hLag : (hC).isNondegenerate.IsLagrangianEmbedding L.model L.embedding :=
    lowerBrane_isLagrangian G φ edge P _
  have hClosed : IsClosed L.support :=
    (lowerBrane_isProperMap G φ edge P hSmooth).isClosedMap.isClosed_range
  refine ⟨L,hM,hBL,hLag,hClosed,?_⟩
  rw [lowerBrane_support]
  erw [← originalMovedLower_eq_finalLower G hRef upper hUpper axes (∅,false)]
  rfl

/-- The original unchanged upper support is the embedded Lagrangian
used by the frozen physical boundary payload. -/
theorem frozen_cylindrical_payload_closed_upper (s : Finset E) :
    FrozenPayloadClosedBrane (hC).isNondegenerate (upperBrane edge hR s).support := by
  let U := upperBrane edge hR s
  let hBL : U.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let hM : IsManifold U.model ∞ U.carrier := upperBrane_isManifold edge hR s
  have hLag : (hC).isNondegenerate.IsLagrangianEmbedding U.model U.embedding :=
    upperBrane_isLagrangian edge hR s
  have hClosed : IsClosed U.support :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  exact ⟨U,hM,hBL,hLag,hClosed,rfl⟩

/-- Central and signed escaping roots retain different actual lower
times; no base-coordinate translation changes these original labels. -/
def cylindricalFrozenPayloadTime (p : R2) (signedEnd : Option Bool) : ChordInterval :=
  match signedEnd with
  | none => stripParameter p.1
  | some positive => if positive then chordFinish else chordStart

include φ in
/-- There is one gap for all possible nonconstant descendants over the
finite retained cylindrical roots. The native bounded physical cube and
the exact central/signed branes supply the analytic input. -/
theorem exists_common_retained_cylindrical_frozen_payload_gap
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (axes : Dart E → Vec3)
    (forward : Bool) {ι : Type} [Fintype ι]
    (D : ι → ContinuationData formC) (p : ι → R2) (signedEnd : ι → Option Bool) :
    let WB := NativeCylindricalAdmissible.bufferedWindow W
    let K := cylindricalCompactPerturbationRegion edge WB
    let lo i := movingLowerTrack G edge hRef upper hUpper WB axes forward
      (cylindricalFrozenPayloadTime (p i) (signedEnd i))
    let hi := (upperBrane edge hR s).support
    ∃ η > 0, ∀ i (b : NativeFrozenBubblePayload (D i) (p i) (lo i) hi),
      b.Confined K → η ≤ b.area := by
  let WB := NativeCylindricalAdmissible.bufferedWindow W
  let K := cylindricalCompactPerturbationRegion edge WB
  let lo i := movingLowerTrack G edge hRef upper hUpper WB axes forward
    (cylindricalFrozenPayloadTime (p i) (signedEnd i))
  let hi := (upperBrane edge hR s).support
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  change ∃ η > 0, ∀ i (b : NativeFrozenBubblePayload (D i) (p i) (lo i) hi),
    b.Confined K → η ≤ b.area
  apply exists_common_frozen_payload_area_gap D p (hC).isNondegenerate
    e.isSmoothEmbedding_toFun.isEmbedding e.isSmoothEmbedding_toFun.isImmersion.contMDiff
    (fun _ ↦ K) lo (fun _ ↦ hi)
    (fun _ ↦ isCompact_cylindricalCompactPerturbationRegion edge WB)
  intro i top _
  cases top
  · exact frozen_cylindrical_payload_closed_lower G φ edge hRef upper hUpper hR WB axes forward _
  · exact frozen_cylindrical_payload_closed_upper edge hR s

end Cylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_payload_brane_of_compact_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_payload_brane_of_compact_removal

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_compact_frozen_payload_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_compact_frozen_payload_gap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_cylindrical_payload_closed_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_cylindrical_payload_closed_lower

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_cylindrical_payload_closed_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_cylindrical_payload_closed_upper

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_retained_cylindrical_frozen_payload_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_retained_cylindrical_frozen_payload_gap
