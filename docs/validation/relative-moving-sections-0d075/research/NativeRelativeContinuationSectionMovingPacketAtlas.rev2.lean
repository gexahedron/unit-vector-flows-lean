module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingProducer
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNativeAtlas

/-!
# Research revision 2: native atlas of the retained construction packet

This is a NEW uncompiled revision, outside the active implementation manifest.
It was reconstructed from the published native-atlas supplier and the new
Producer revision. It is not a byte-for-byte recovery of the earlier packet
adapter with SHA-256 08f29ffeac813b4bb394fdca816d887ae74ebc846347edfa213b156545062e58.

The sole extra analytic hypotheses concern this packet's literal linearization:
closed range and finite-dimensional kernel. The packet already retains its one
reference chart, full coefficients, exact section and original endpoint rates.
No shared certified frame, Fredholm operator or new completion is selected here.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "TargetLp" => StripLp (E := Fibre) 4
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingPacketAtlasRevisionTwoTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingPacketAtlasRevisionTwoTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

variable {δ : ℝ}
  (P : RetainedMovingSectionConstruction hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ)

/-- Assemble the original local native-zero atlas from this exact packet.
The supplied closed range and finite kernel concern P.linearization itself.
The homeomorphism preserves both parameter and the full original physical map. -/
theorem RetainedMovingSectionConstruction.nativeAtlas
    (hClosed : IsClosed (P.linearization.range : Set TargetLp))
    (hFinite : FiniteDimensional ℝ P.linearization.ker) :
    ∃ (N : Set (StripW1p δ P.reference.planes 4 × Parameter))
      (O : Set (Parameter × C(Square, Target))),
      IsOpen N ∧ (0,p₀) ∈ N ∧ IsOpen O ∧ (p₀,u.map) ∈ O ∧
      ∃ e : {x : StripW1p δ P.reference.planes 4 × Parameter // x ∈ N ∧ P.sectionMap x = 0} ≃ₜ
        {q : Parameter × C(Square, Target) // q ∈ O ∧
          ∃ v : ContinuationStrip
            (translatedData Kplus.family Kminus.family bplus bminus q.1.1 q.1.2)
            (lowerTrack G edge hRef Up hUp WB a forward q.1.1)
            (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
            v.map = q.2},
        ∀ x, (e x).val =
          (x.val.2,(relativeMovingTube WB forward P.reference.tube p₀.1 x.val.2.1).map x.val.1) := by
  exact RetainedMovingSectionCoefficients.exists_joint_nativeZero_homeomorph
    hQ W s p b Kplus Kminus bplus bminus p₀ u P.reference P.coefficients
    P.outgoingRates P.incomingRates hClosed hFinite

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
