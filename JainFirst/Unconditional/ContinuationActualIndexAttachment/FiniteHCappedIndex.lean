module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHChosenRelativeIndex
public import JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedRelativeApplication
import all JainFirst.Pairwise.ContinuationChartCaps

/-!
# State index on the actual collared and capped class

One endpoint chart pair serves the two full paths at every nonnegative
neck. The retained cap records and their late cuts work simultaneously
for every choice of original moving section at the given solutions.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredMaslov

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.GraphTrace
  _root_.JainFirst.Pairwise.CylindricalGraphBraneAttachment
  _root_.JainFirst.Pairwise.NativeCylindricalOriginalEnds
  _root_.JainFirst.Pairwise.NativeCylindricalReindex _root_.JainFirst.Pairwise.NativeCylindricalGraph
  _root_.JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  _root_.JainFirst.Pairwise.NativeCylindricalSelectedComparison
  _root_.JainFirst.Pairwise.NativeRelativeContinuationMoving
  _root_.JainFirst.Pairwise.NativeContinuationBoundaryCollar
  Unconditional.ContinuationData Unconditional.ContinuationCollaredClass
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 12000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "FixedUpper" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels
  (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) FixedUpper
local notation "C" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s


open NativeInterface.V2 Native.StripAnalysis JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
open scoped ENNReal

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Relative index of the actual fixed-parameter state derivatives, with
the Maslov character on the signed difference of the retained caps. -/
theorem selectedRelativeContinuation_stateIndex_cappedMaslov
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (hδ : 0 < δ) (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
        G edge hRef Up hUp WB axes forward chordStart) FixedUpper) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
            G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
            G edge hRef Up hUp WB axes forward chordStart) FixedUpper),
      ∀ (T T' : ℝ) (_hT : 0 ≤ T) (_hT' : 0 ≤ T')
        (c d : HilbertParameters × HilbertParameters)
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val)
        (v : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T' d)
          (lowerTrack G edge hRef Up hUp WB axes forward T')
          (fun _ ↦ FixedUpper) input.val output.val),
        ∃ (capsU : SameEndFullProductEndpointCaps WB forward u LowerFibre FixedUpper
            ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1))
          (capsV : SameEndFullProductEndpointCaps WB forward v LowerFibre FixedUpper
            ψminus ψplus (fun r ↦ compactClock forward T' (stripParameter r)) (-T') (T' + 1)),
        ∃ (hSewnU : capsU.SewnReadbacks WB) (hSewnV : capsV.SewnReadbacks WB),
        let hPhysicalClock : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
        let hPhysicalClock' : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T' (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
          ∃ hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
              ((capsU.cappedWindow WB hPhysicalClock
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB hPhysicalClock'
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass) = 0,
            ∀ (P : NativeSectionChosen hQ W s p b Kfirst Ksecond bfirst bsecond (T,c) u δ)
              (P' : NativeSectionChosen hQ W s p b Kfirst Ksecond bfirst bsecond (T',d) v δ),
            (fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(T,c))) 0).index -
              (fderiv ℝ (fun x : StripW1p δ P'.reference.planes 4 ↦ P'.sectionMap (x,(T',d))) 0).index =
            (C).maslov
              ⟨(capsU.cappedWindow WB hPhysicalClock
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB hPhysicalClock'
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass, hclosed⟩ := by
  obtain ⟨n,ψminus,ψplus,Gminus,Gplus,hCaps⟩ :=
    selectedRelativeContinuation_geometricMaslov_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  refine ⟨n,ψminus,ψplus,Gminus,Gplus,?_⟩
  intro T T' hT hT' c d u v
  obtain ⟨capsU,capsV,hU,hV,N,hN⟩ := hCaps T T' hT hT' c d u v
  refine ⟨capsU,capsV,hU,hV,N,?_⟩
  intro j hj k hk
  obtain ⟨hc,heq⟩ := hN j hj k hk
  refine ⟨hc,?_⟩
  intro P P'
  let r : Bool → ℝ := fun i ↦ if i then T' else T
  let a : Bool → HilbertParameters × HilbertParameters := fun i ↦ if i then d else c
  have hr (i : Bool) : 0 ≤ r i := by
    cases i
    · exact hT
    exact hT'
  let w : ∀ i : Bool, ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond (r i) (a i))
      (lowerTrack G edge hRef Up hUp WB axes forward (r i))
      (fun _ ↦ FixedUpper) input.val output.val := by
    intro i
    cases i
    · exact u
    exact v
  let D : ∀ i : Bool,
      NativeSectionChosen hQ W s p b Kfirst Ksecond bfirst bsecond (r i,a i) (w i) δ := by
    intro i
    cases i
    · exact P
    exact P'
  exact (finiteH_chosen_relative_index hQ W s p b ordinaryAxes F aL hWeight hδ he
    (fun _ ↦ Kfirst) (fun _ ↦ Ksecond) (fun _ ↦ bfirst) (fun _ ↦ bsecond) r hr a
    (input := input) (output := output) w D).trans heq.symm

end JainFirst.Unconditional.ContinuationCollaredMaslov
