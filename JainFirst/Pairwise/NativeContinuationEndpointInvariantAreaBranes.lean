module

public import JainFirst.Pairwise.NativeContinuationEndpointInvariantArea
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPairArea
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment

/-!
# Actual native branes in the capped-chain area identity

The existing native pair area character supplies the support atlases, smooth
inclusions, sigma-compactness and zero pullbacks. The actual lower graph and
completed upper trace embeddings discharge all of these geometric inputs for
the original fixed cylindrical boundary. The resulting area character is
fixed before a continuation member, parameter, solution, cap or cut is chosen.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeContinuationEndpointInvariantArea

open Floer GraphTrace NativeContinuationEndpointChain
  NativeCylindricalIndexTwoBoundary.LocalPairArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

section NativePair

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod
  cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
  (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
  (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)

/-- The established native pair area evaluates the actual capped chain.
Its support atlases and vanishing pullbacks are derived from the embeddings. -/
theorem pairArea_polygonClass_eq (C : SmoothCappedWindow (Iₘ D) (stripLabels L₀ L₁)) :
    pairArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ C.polygonClass =
      (integrationIntCochain (nativeForm D).val).hom C.ambientChain := by
  let (j : Fin 2) : ChartedSpace (pairBrane D j₀ j₁ j).chartSpace
      (nativeTwoLabels L₀ L₁ j) := pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
  have (j : Fin 2) : IsManifold (pairBrane D j₀ j₁ j).model ∞
      (nativeTwoLabels L₀ L₁ j) := pairLabel_isManifold D j₀ j₁ hRange₀ hRange₁ j
  have (j : Fin 2) : SigmaCompactSpace (nativeTwoLabels L₀ L₁ j) :=
    pairLabel_sigmaCompact D j₀ j₁ hRange₀ hRange₁ j
  exact C.nativeClassAreaFamily_polygonClass_eq
    (fun j ↦ (pairBrane D j₀ j₁ j).model) (nativeForm D) (nativeForm_closed D)
    (pairLabel_isSmoothEmbedding D j₀ j₁ hRange₀ hRange₁)
    (pairLabel_pullback_zero D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁)

end NativePair

end JainFirst.Pairwise.NativeContinuationEndpointInvariantArea

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
  NativeContinuationEndpointChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (axes : Dart E → Vec3)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "P" => originalHeightData hRef upper hUpper axes (∅, false)
local notation "hprofile" => contDiff_cylindricalTestProfile W.H (W.C + 1)
local notation "L₀" => cobordismFixedBoundaryLower W.outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper axes))
local notation "L₁" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)

local instance cappedAreaTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance cappedAreaTraceSmooth : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The invariant area character of the literal original fixed lower and
upper branes. Every geometric condition is supplied by their native construction. -/
def fixedBoundaryArea : PolygonClass (TopCat.of M) (stripLabels L₀ L₁) →ₗ[ℤ] ℝ :=
  NativeCylindricalIndexTwoBoundary.LocalPairArea.pairArea RD
    (lowerEmbedding G φ edge P hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P hprofile) rfl
    (lowerEmbedding_isLagrangian G φ edge P hprofile)
    (upperEmbedding_isLagrangian edge hR s)

/-- Every actual smooth capped window on those original fixed branes has
invariant area equal to integration over its identical ambient chain. No new
brane atlas, smooth lift, isotropy or area-equality premise is supplied. -/
theorem fixedBoundaryArea_polygonClass_eq
    (C : SmoothCappedWindow I (stripLabels L₀ L₁)) :
    fixedBoundaryArea G φ edge hRef upper hUpper W s axes C.polygonClass =
      (integrationIntCochain (σ).val).hom C.ambientChain := by
  exact NativeContinuationEndpointInvariantArea.pairArea_polygonClass_eq RD
    (lowerEmbedding G φ edge P hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P hprofile) rfl
    (lowerEmbedding_isLagrangian G φ edge P hprofile)
    (upperEmbedding_isLagrangian edge hR s) C

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
