module

public import JainFirst.Unconditional.ContinuationRemovable.MovingBoundaryGerms
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-! The actual selected ordinary cylindrical comparison supplies all of its
boundary geometry for removal. The Lagrangian embedding of the outgoing
lower gauge label is the retained native vertex brane, and the upper label
is precisely the native selected stage brane. No auxiliary branes are
chosen, and transforming the graph back restores its original moving label. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  NativeCylindricalGraph NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalSelectedComparison CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 550000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R2" => (ℝ × ℝ)
local notation "form" => (NativeCylindricalEdgeFirst.edgeForm RD)

include φ in
/-- Either edge of the actual selected cylindrical continuation has a native
boundary germ. The retained datum may be any actual chosen comparison member:
it is neither altered nor replaced in the proof. This works in both original
directions and returns the literal physical lower or upper label at the puncture. -/
theorem selected_moving_cylindrical_boundary_germ
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (axes : Dart E → Vec3) (D : ContinuationData form) (forward : Bool)
    {K : Set M} {Z : Finset R2} {v : R2 → M}
    (hInput : NativePunctureRemovalInput D
      (movingLowerTrack G edge hRef upper hUpper W axes forward ∘ stripParameter)
      (fun _ ↦ (upperBrane edge hR s).support) K Z v)
    (top : Bool) {z : R2} (hz : z.2 = if top then 1 else 0) :
    NativePunctureRemovalGerm D
      (movingLowerTrack G edge hRef upper hUpper W axes forward ∘ stripParameter)
      (fun _ ↦ (upperBrane edge hR s).support) K v z := by
  let hf : SmoothTwoForm.IsNondegenerate form :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let P := originalHeightData hRef upper hUpper axes (∅,false)
  let Q := compactSupport edge (originalMovedLower G hRef upper hUpper axes)
  let L₀ := lowerBrane G φ edge P (contDiff_cylindricalTestProfile W.H (W.C+1))
  let U := upperBrane edge hR s
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : U.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold U.model ∞ U.carrier := upperBrane_isManifold edge hR s
  have hLo : hf.IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge P _
  have hUp : hf.IsLagrangianEmbedding U.model U.embedding := upperBrane_isLagrangian edge hR s
  have hcLo : IsClosed (range L₀.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile W.H (W.C+1))).isClosedMap.isClosed_range
  have hcUp : IsClosed (range U.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRange : range L₀.embedding = cobordismFixedBoundaryLower W.outgoingProfile Q := by
    rw [show range L₀.embedding = L₀.support from rfl,lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper axes (∅,false)]
    rfl
  exact moving_cylindrical_native_boundary_germ W forward hf D hLo hUp hcLo hcUp hRange hInput top hz

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.selected_moving_cylindrical_boundary_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.selected_moving_cylindrical_boundary_germ
