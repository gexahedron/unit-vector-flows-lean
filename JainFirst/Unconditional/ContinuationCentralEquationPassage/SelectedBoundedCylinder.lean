module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedCylinder
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.BoundedCentralLevel

/-! The exact moving cylindrical central level of each bounded-energy
sequence; concentration, equation, tracks and jets share one subsequence. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open ContinuationCentralSmallEnergy ContinuationEndWindowPassage Extraction.SmallEnergy StripCompactness Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "form" => (NativeCylindricalEdgeFirst.edgeForm RD)

theorem selected_cylindrical_bounded_central_level
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (a_cyl : Dart E → Vec3) (A : StripData form)
    (forward : Bool) (K : Family G φ edge hRef upper hUpper hR W s a_cyl A forward)
    (b : HilbertParameters) :
    ∃ δ > 0, ∀
      {input : HamiltonianChord A
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
        (upperBrane edge hR s).support}
      {output : HamiltonianChord A
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
        (upperBrane edge hR s).support}
      (u : ℕ → ContinuationStrip (K.family.data b)
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) → BoundedCentralContinuationLevel u δ B := by
  obtain ⟨δ,hδ,h⟩ :=
    selected_cylindrical_central_limits G φ edge hRef upper hUpper hR W s a_cyl A forward K b
  refine ⟨δ,hδ,?_⟩
  intro input output u B hB
  exact bounded_central_continuation_level u hδ hB (fun σ _ Z hE ↦ h (u ∘ σ) Z hE)

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_bounded_central_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_bounded_central_level
