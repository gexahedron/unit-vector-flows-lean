module

public import JainFirst.PaperFaithful.FinalGeometry
public import JainFirst.NativeInterface.V2.AffineCenteredAtlasCoherence
import all JainFirst.PaperFaithful.FinalGeometry
import all JainFirst.PaperFaithful.FinalNative
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V3.Coherence

/-! The final native coherence witness using the realized harmonic atlas. -/

open Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.PaperFaithful

open NativeInterface.V2

section

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : FloerGeometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}

/-- Coherent coefficients on the realized harmonic patches give the
literal final native coherence witness. -/
theorem finalNativeCoherence_of_harmonicCoefficients
    (hD : NativeInterface.Coherent D (affineNormalizedCenteredAtlas O) J) :
    FinalNativeCoherence D J :=
  ⟨affineNormalizedCenteredAtlas O, affineNormalizedCenteredCornerTransition O,
    affineNormalizedCenteredAtlas_coherent hD⟩

/-- The native coefficient conditions furnish the original coherence. -/
theorem perturbationCoherence_of_harmonicCoefficients
    (hD : NativeInterface.Coherent D (affineNormalizedCenteredAtlas O) J) :
    V4.PerturbationCoherence D :=
  ⟨⟨hD.1, hD.2.1, hD.2.2.2.1⟩, hD.2.2.2.2.1, hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.1⟩

/-- Read the fixed boundary structure at the canonical free node. -/
theorem boundaryStructureAt_of_harmonicCoefficients
    (hD : NativeInterface.Coherent D (affineNormalizedCenteredAtlas O) J)
    (a : O) : V4.BoundaryStructureAt D a (J a) := by
  intro n X d i z h
  change (D.polygonData (n+1) X d).complexStructure z.val = J a
  exact (hD.2.2.1.2.2 (n+1) X d i z.val z.property).trans (congrArg J h)

end

/-- Install the three native atlas witnesses on the exact decorated,
source and torus geometries of the final datum. -/
theorem finalGeometryAdaptation_of_harmonicCoefficients
    (i : ClassesInput) (d : FinalGeometryData i)
    (hDisjoint : V4.DisjointPairHamiltonian i.graph d.geometry)
    (hDecorated : NativeInterface.Coherent d.geometry (affineNormalizedCenteredAtlas _)
      (fun _ ↦ V4.potentialProductStructure (Dart i.Edge)))
    (hSource : NativeInterface.Coherent
      (Floer.V2.pullbackGeometry d.geometry (some : Floer.V2.Label → Option Floer.V2.Label))
      (affineNormalizedCenteredAtlas _) (fun _ ↦ V4.potentialProductStructure (Dart i.Edge)))
    (hUnit : NativeInterface.Coherent
      (Floer.V2.pullbackGeometry d.geometry (fun _ : Unit ↦ (none : Option Floer.V2.Label)))
      (affineNormalizedCenteredAtlas _) (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))) :
    FinalGeometryAdaptation i d :=
  ⟨perturbationCoherence_of_harmonicCoefficients hDecorated,
    boundaryStructureAt_of_harmonicCoefficients hDecorated (some .vertex),
    boundaryStructureAt_of_harmonicCoefficients hDecorated (some .edge),
    boundaryStructureAt_of_harmonicCoefficients hDecorated (some .torus),
    boundaryStructureAt_of_harmonicCoefficients hDecorated none, hDisjoint,
    finalNativeCoherence_of_harmonicCoefficients hDecorated,
    finalNativeCoherence_of_harmonicCoefficients hSource,
    finalNativeCoherence_of_harmonicCoefficients hUnit⟩

end JainFirst.PaperFaithful
