module

public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
public import JainFirst.Unconditional.ContinuationBoundaryWeights.FixedUpperOrbitReadback

/-! Native compact physical continuation coefficients in the *already
installed* trace-end evaluation. The analytic brane support is read in the
canonical trace-end labels by equality, on the same compactified square and
complete endpoint paths. The autonomous readout is the actual named orbit
evaluation, not a separately chosen character or Hamiltonian gauge. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBoundaryWeights

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.GraphTrace
open JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section CompactPhysical

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {R : ℝ} (hR : 0 < R) (hSmall : R < 1 / 8) (edge : E) (i : Finset E × Bool)

local notation "Target" => Ambient E
local notation "Form" => sphereProductForm (Dart E)
local notation "Label" => nativeTraceEndUpperSupport hR hSmall edge i

/-- The actual compact physical coefficient weight. The upper support
equality is the already verified analytic-to-trace readout; it never
replaces a brane, an equation or a native map. -/
def compactPhysicalClassWeight
    {K : Type} [Field K] (f : E → Kˣ)
    {U : Set Target} (hU : U = Label)
    (B : ↥(PolygonClass (TopCat.of Target) (stripLabels G.vertexConstraint U))) : Kˣ :=
  stripWeight f (-(nativeTraceEndPolygonDegrees G φ hR hSmall edge
    (nativeTraceEndPairClassMap G hR hSmall edge i
      (fixedUpperCoefficientClassEquiv G.vertexConstraint hU B))))

/-- The original compact continuation evaluation agrees with the actual
autonomous trace-end orbit weight. The transport is exactly changing the
equal upper support of the same original endpoints and same strip. -/
theorem compactPhysicalAutonomousWeight_eq_nativeTraceEnd
    {K : Type} [Field K] (f : E → Kˣ)
    {U : Set Target} (hU : U = Label)
    (P : StripData Form) {x y : HamiltonianChord P G.vertexConstraint U}
    (u : Strip P x y) (hu : u.Nonstationary) :
    compactPhysicalClassWeight G φ hR hSmall edge i f hU u.toContinuation.polygonClass =
    stripWeight f (-(nativeTraceEndModuliEvaluation G φ hR hSmall edge P i
      (moduliTransport (P₁ := P) (P₂ := P)
        (L₀ := G.vertexConstraint) (L₀' := G.vertexConstraint) (L₁ := U) (L₁' := Label)
        rfl rfl hU (Quotient.mk (stripTranslation x y) ⟨u,hu⟩ : StripModuli x y)))) := by
  exact congrArg (fun B : ↥(PolygonClass (TopCat.of Target)
    (stripLabels G.vertexConstraint Label)) ↦ stripWeight f
      (-(nativeTraceEndPolygonDegrees G φ hR hSmall edge
        (nativeTraceEndPairClassMap G hR hSmall edge i B))))
    (fixedUpperAutonomousOrbit_polygonClass hU u hu).symm

end CompactPhysical

end JainFirst.Unconditional.ContinuationBoundaryWeights

/-- info: 'JainFirst.Unconditional.ContinuationBoundaryWeights.compactPhysicalAutonomousWeight_eq_nativeTraceEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBoundaryWeights.compactPhysicalAutonomousWeight_eq_nativeTraceEnd
