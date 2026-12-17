module

public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactVerticalFrame
public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalVerticalFrameFormMatrix
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactPrincipalReadback
public import JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground

/-! Read the compactified ACS on the literal selected physical frame,
independent of the representation of the completed section. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology ENNReal

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "mid" => stripTransportMidpoint
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))
/-- The compatible compact principal comes from the literal physical
finite tube readout, using the chart's original geometry and clocks. -/
theorem retainedMovingCompactPrincipal_geometry
    (hω : (ωE).IsNondegenerate) (D₀ : ContinuationData ωE)
    (u : C(Square,Target))
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s) :
    let v := planarGaugePullbackCenter W forward u
    let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
    let vₚ : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ a, F.matrix a =
      (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    ∃ J : C(Square,AlmostComplexStructure Fibre),
      (∀ q, (hω.symplecticFormAt (v (mid,mid))).Compatible (J q)) ∧
      (∀ q, J q =
        (D₀.targetStructure (χ q).1 (u q)).transport
          (retainedMovingPhysicalVerticalFrame W forward u F q).symm.toLinearEquiv) ∧
      ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip := by
  dsimp only
  intro T₀ T₁ Td hMat
  let v := planarGaugePullbackCenter W forward u
  let base := cobordismFixedBoundaryFeature i v F.matrix
  let χ := compactContinuationPhysicalFeature forward c base
  let q := continuationPhysicalReadout W T.smoothReadout
  let cl : Feature → Point := Prod.fst
  let _ : Nonempty Target := ⟨u (chordStart,chordStart)⟩
  obtain ⟨U,hU,hiU,_,normalize,hN,hLeft⟩ := (i).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  have hV := planarGaugePullbackCenter_smooth W forward u hu
  have hχ : ContDiffOn ℝ ∞ (stripMap χ) closedStrip :=
    contDiffOn_compactContinuationPhysicalFeature forward c hc base
      (contDiffOn_cobordismFixedBoundary_physicalFeatures i v F hV)
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W T.readout_smooth
  have hVert (a : Square) := retainedMovingPhysicalVerticalFrame_readout W forward u F T c a
  let σ := hω.symplecticFormAt (v (mid,mid))
  obtain ⟨J,hJ,hEq,_hValue,hJs⟩ := exists_actualCompactPrincipal_of_literalReadout D₀ hω i normalize hU hN
    (fun x _ ↦ hiU (mem_range_self x)) hLeft u χ cl contDiff_fst q hq (fun a ↦ (hVert a).1)
    (retainedMovingPhysicalVerticalFrame W forward u F) (fun a w ↦ (hVert a).2 w)
    σ (fun a ↦ retainedMovingPhysicalVerticalFrame_form_of_exactMatrix W forward u F hω a
      T₀ T₁ Td hMat) hχ
  exact ⟨J,hJ,hEq,hJs⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingCompactPrincipal_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingCompactPrincipal_geometry
