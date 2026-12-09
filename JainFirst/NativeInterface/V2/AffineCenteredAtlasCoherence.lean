module

public import JainFirst.NativeInterface.V2.AffineCenteredAtlasGeometry
public import JainFirst.NativeInterface.V2.AffineSingleComponentCoverage
public import JainFirst.NativeInterface.V2.AffineCenteredCornerOverlap
import all JainFirst.NativeInterface.V2.Coherence

/-! The geometric and coefficient clauses on the same prepared atlas. -/

open Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

/-- The selected harmonic atlas realizes the entire stable-disc geometry
and uses one transition for both the positive and corner overlaps. -/
theorem affineNormalizedCenteredAtlas_geometry (O : Type) :
    let atlas := affineNormalizedCenteredAtlas O
    let transition := affineNormalizedCenteredCornerTransition O
    PlumbingRealization atlas ∧ PlumbingCoordinateRealization atlas ∧
      PlumbingOverlapRealization atlas transition ∧ TreePlumbingRealization atlas ∧
      CornerOverlapRealization atlas transition :=
  ⟨affineNormalizedCenteredAtlas_realization O,
    affineNormalizedCenteredAtlas_coordinateRealization O,
    affineNormalizedCenteredAtlas_overlap_withCorners O,
    affineNormalizedCenteredAtlas_treeRealization O,
    affineNormalizedCenteredAtlas_cornerOverlap O⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}

/-- Install coefficients already proved coherent on the actual harmonic
patches into the full normalized native atlas. -/
theorem affineNormalizedCenteredAtlas_coherent
    (hD : NativeInterface.Coherent D (affineNormalizedCenteredAtlas O) J) :
    Coherent D (affineNormalizedCenteredAtlas O)
      (affineNormalizedCenteredCornerTransition O) J := by
  obtain ⟨hRealization, hCoordinates, hOverlap, hTree, hCorners⟩ :=
    affineNormalizedCenteredAtlas_geometry O
  exact ⟨hRealization, hCoordinates, hOverlap, hD, hTree, hCorners⟩

end JainFirst.NativeInterface.V2
