module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain

/-!
# Attach raw compact geometry to exactly the constructed section packet

The richer reference readout is selected first.  Its inherited readout is
then supplied to the given-reference G/F constructor.  Only the resulting
reflexive reference equality transports the retained geometry to the
packet.  No geometry is extracted from an arbitrary old packet, and no
independently selected tube, completion or linearization is identified.

This research source is uncompiled and outside the active manifest.  It
constructs no ellipticity, spectral, Fredholm or index certificate.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

section Geometry

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Fibre" => D → R²
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} {K : ContinuationData form}
  {input output : C(ChordInterval, D → UnitSphere)}
  {u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ R : ℝ}

/-- Data about this exact inherited readout, not about a newly chosen
chart.  In particular its trace planes and compact tube are identified. -/
structure FixedSphereProductReadoutGeometry
    (C : FixedSphereProductReadout j₀ j₁ u δ R) where
  compactFeature : C(Square, CompactReadoutFeature D)
  feature_eq_stripMap : C.feature = stripMap compactFeature
  ambientFrame : CobordismFixedBoundaryAmbientFrame incl u.map
  physicalCompactTube : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map ambientFrame.matrix
  planes_eq_original : C.planes =
    cobordismFixedBoundaryTracePlanes j₀ j₁ u.map ambientFrame.frame u.atLower u.atUpper
  physicalFeature_firstJetBound : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
    ‖fderivWithin ℝ (stripMap (cobordismFixedBoundaryFeature incl u.map ambientFrame.matrix))
      Floer.closedStrip z‖ ≤ B
  tube_compact_eq : C.tube.compactTube = physicalCompactTube.tube
  tube_radius_le_compact : C.tube.radius ≤ physicalCompactTube.radius
  tube_frame_zero : ∀ z ξ (h0 : (0 : Fibre) ∈ ball 0 C.tube.radius),
    ((C.tube.tube_frame z 0 h0).symm ξ : Fibre) =
      (ambientFrame.frame (stripParameter z.1, chordParameter z.2) ξ : Fibre)

/-- Forget no raw witness when projecting the richer original readout. -/
def RetainedFixedSphereProductReadout.retainedGeometry
    (C : RetainedFixedSphereProductReadout j₀ j₁ u δ R) :
    FixedSphereProductReadoutGeometry C.toFixedSphereProductReadout where
  compactFeature := C.compactFeature
  feature_eq_stripMap := C.feature_eq_stripMap
  ambientFrame := C.ambientFrame
  physicalCompactTube := C.physicalCompactTube
  planes_eq_original := C.planes_eq_original
  physicalFeature_firstJetBound := C.physicalFeature_firstJetBound
  tube_compact_eq := C.tube_compact_eq
  tube_radius_le_compact := C.tube_radius_le_compact
  tube_frame_zero := C.tube_frame_zero

end Geometry

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Parameter" => ℝ × HilbertParameters

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

omit [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Start with the richer original C, then construct the section from its
inherited readout.  The reference equality is the one supplied by the
given-reference constructor, whose proof is reflexivity. -/
theorem exists_retainedCompactSectionConstruction_at_geometry
    (C : RetainedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2)) :
    ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ,
      P.reference = C.toFixedSphereProductReadout ∧
      Nonempty (FixedSphereProductReadoutGeometry P.reference) := by
  obtain ⟨P, hP⟩ := exists_retainedCompactSectionConstruction_with_reference
    (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀) (u := u)
    C.toFixedSphereProductReadout
  refine ⟨P, hP, ?_⟩
  exact ⟨hP.symm ▸ C.retainedGeometry⟩

/-- The original raw geometry and G/F are retained by one construction.
Both the richer C and its equality with the section's reference remain
visible in the conclusion. -/
theorem exists_retainedCompactSectionConstruction_with_geometry
    (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ C : RetainedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2),
      ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ,
        P.reference = C.toFixedSphereProductReadout ∧
        Nonempty (FixedSphereProductReadoutGeometry P.reference) := by
  obtain ⟨C⟩ := exists_retainedFixedSphereProductReadout j₀ j₁ u hδ hEnd
    (|p₀.1| + 2) (by positivity)
  obtain ⟨P, hP, hGeometry⟩ := exists_retainedCompactSectionConstruction_at_geometry
    (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀) (u := u) C
  exact ⟨C, P, hP, hGeometry⟩

end Compact
end JainFirst.Pairwise.NativeRelativeContinuationSection
