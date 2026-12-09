module

public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
public import JainFirst.Unconditional.ContinuationBoundaryWeights.FixedUpperOrbitReadback
public import JainFirst.Unconditional.ContinuationBoundaryWeights.FinalFrameOrbitReadback

/-! Native compact final-frame continuation coefficients in the already
installed trace-end *image* evaluation. The literal lower brane is the
original Hamiltonian time-one image; only the equal upper support is
re-presented. The named orbit is still the very same final native strip. -/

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

section CompactFinal

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {R : ℝ} (hR : 0 < R) (hSmall : R < 1 / 8) (edge : E) (i : Finset E × Bool)

local notation "Target" => Ambient E
local notation "Form" => sphereProductForm (Dart E)
local notation "Label" => nativeTraceEndUpperSupport hR hSmall edge i

local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "Lower(" P ")" => chordFinalLower P G.vertexConstraint
local notation "Final(" P ")" => chordFinalFrameData P hω

/-- The literal final-time continuation weight uses the canonical image
pair map and the same inverse-circulation character. The known upper
support equality does not alter the physical final square. -/
def compactFinalClassWeight
    {K : Type} [Field K] (f : E → Kˣ) (P : StripData Form)
    {U : Set Target} (hU : U = Label)
    (B : ↥(PolygonClass (TopCat.of Target) (stripLabels Lower(P) U))) : Kˣ :=
  stripWeight f (-(nativeTraceEndImagePolygonDegrees G φ hR hSmall edge
    (chordTimeOneHomeomorph P hω) (chordTimeOneHomotopic P hω)
    (nativeTraceEndImagePairClassMap G hR hSmall edge P i
      (fixedUpperCoefficientClassEquiv Lower(P) hU B))))

/-- The actual autonomous original final-frame strip, viewed as a
continuation solution, has the exact native trace image orbit weight.
The canonical inverse of the chord equivalence merely indexes that same
final orbit for the named evaluator. -/
theorem compactFinalAutonomousWeight_eq_nativeTraceEndImage
    {K : Type} [Field K] (f : E → Kˣ) (P : StripData Form)
    {U : Set Target} (hU : U = Label)
    {x y : HamiltonianChord Final(P) Lower(P) U}
    (u : Strip Final(P) x y) (hu : u.Nonstationary) :
    compactFinalClassWeight G φ hR hSmall edge i f P hU u.toContinuation.polygonClass =
    stripWeight f (-(nativeTraceEndImageModuliEvaluation G φ hR hSmall edge P i
      (finalFrameOrbitReadback (L := G.vertexConstraint) (U := Label) P hω
        (moduliTransport (P₁ := Final(P)) (P₂ := Final(P))
          (L₀ := Lower(P)) (L₀' := Lower(P)) (L₁ := U) (L₁' := Label)
          rfl rfl hU (Quotient.mk (stripTranslation x y) ⟨u,hu⟩ : StripModuli x y))))) := by
  have hC := fixedUpperAutonomousOrbit_polygonClass (L := Lower(P)) hU u hu
  have hQ := finalFrameOrbitReadback_polygonClass (L := G.vertexConstraint) (U := Label) P hω
    (moduliTransport (P₁ := Final(P)) (P₂ := Final(P))
      (L₀ := Lower(P)) (L₀' := Lower(P)) (L₁ := U) (L₁' := Label)
      rfl rfl hU (Quotient.mk (stripTranslation x y) ⟨u,hu⟩ : StripModuli x y))
  exact congrArg (fun B : ↥(PolygonClass (TopCat.of Target) (stripLabels Lower(P) Label)) ↦
    stripWeight f (-(nativeTraceEndImagePolygonDegrees G φ hR hSmall edge
      (chordTimeOneHomeomorph P hω) (chordTimeOneHomotopic P hω)
      (nativeTraceEndImagePairClassMap G hR hSmall edge P i B)))) (hQ.trans hC).symm

end CompactFinal

end JainFirst.Unconditional.ContinuationBoundaryWeights

/-- info: 'JainFirst.Unconditional.ContinuationBoundaryWeights.compactFinalAutonomousWeight_eq_nativeTraceEndImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBoundaryWeights.compactFinalAutonomousWeight_eq_nativeTraceEndImage
