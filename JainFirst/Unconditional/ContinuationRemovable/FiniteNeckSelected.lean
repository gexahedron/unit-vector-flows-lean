module

public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckBoundary

/-! The original finite-neck graph labels are the actual retained lower
and upper Lagrangian embeddings, not auxiliary fixed boundary hypotheses.
This applies to the exact datum supplied by the relative homotopy, with
all of its original parameters unchanged. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  NativeCylindricalGraph NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalSelectedComparison CylindricalGraphBraneAttachment
  NativeRelativeContinuationMoving ContinuationCentralSmallEnergy
  GraphTrace JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ,ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ,R2)
local notation "form" => (NativeCylindricalEdgeFirst.edgeForm RD)

include φ in
/-- Every finite-neck homotopy boundary puncture can be filled smoothly
on its exact original moving lower track or actual retained upper brane.
Neither the datum, parameter member, nor compact confinement is changed. -/
theorem selected_finiteNeck_continuation_boundary_removable
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (axes : Dart E → Vec3) (D : ContinuationData form)
    (forward : Bool) (T : ℝ)
    {K : Set M} (hK : IsCompact K) (top : Bool) {p : R2}
    (hp : p.2 = if top then 1 else 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {v : R2 → M}
    (hv : ContMDiffOn Ib I ∞ v ((Floer.closedStrip ∩ ball p ρ) \ {p}))
    (hEq : ∀ z ∈ openStrip ∩ ball p ρ, LocalContinuationEquation D v z)
    (hEn : IntegrableOn (localContinuationDensity D v) (Floer.closedStrip ∩ ball p ρ))
    (hvK : MapsTo v ((Floer.closedStrip ∩ ball p ρ) \ {p}) K)
    (hTrace : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 → v z ∈
      if top then (upperBrane edge hR s).support else
        lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter z.1)) :
    ∃ x ∈ (if top then (upperBrane edge hR s).support else
      lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter p.1)),
      x ∈ K ∧ ∃ r ∈ Ioo 0 ρ,
        ContMDiffOn Ib I ∞ (Function.update v p x) (Floer.closedStrip ∩ ball p r) := by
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
  exact finiteNeck_continuation_boundary_removable W forward T hf D hLo hUp hcLo hcUp hRange
    hK top hp hρ hρ1 hv hEq hEn hvK hTrace

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.selected_finiteNeck_continuation_boundary_removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.selected_finiteNeck_continuation_boundary_removable
