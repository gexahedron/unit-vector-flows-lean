module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Boundary
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingTrack

/-!
# Recovery on the original moving continuation frames

Every supplied negative and positive breaking frame is retained literally.
The lower boundary graph is the prescribed planar shear at the original
longitudinal clock, and the upper boundary is the original fixed brane.
The geometric supplier covers both directions of the selected comparison.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationSmoothRecovery

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
open JainFirst.Pairwise.NativeCylindricalReindex
open JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

section Generic

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod Ic (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => Point × (ℝ × Base)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance movingRecoveryBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingRecoveryBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingRecoveryFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingRecoveryFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingRecoveryJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingRecoveryJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {rW : ℝ} {hrW : 0 < rW}
  {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod Ic (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod Ic (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Every regional zero in both breaking directions, for the supplied
original moving continuation frames and every full matched chord pair. -/
def MovingSmoothRecovery
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
      FamilySmoothRecovery (T.negative input x y w u).toBreakingFrameFamily) ∧
  (∀ (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
      FamilySmoothRecovery (T.positive output x y w u).toBreakingFrameFamily)

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Smooth recovery for arbitrary retained moving frames with the actual
lower track graph and upper Lagrangian embedding. The weak equation,
interior regularity and both boundary bootstraps are proved for the same
state; the preglue supplies its original compactified corner values. -/
theorem movingSmoothRecovery_of_geometry
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hω : form.IsNondegenerate)
    (g : ℝ × N₀ → Target) (hg : ContMDiff (𝓘(ℝ).prod I₀) IM ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
      (ModelWithCorners.prod Ic IM) ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s, p)))
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hLower : ∀ s : ℝ, lower (stripParameter s) = range (fun p ↦ g (s, p)))
    (hUpper : ∀ s : ℝ, upper (stripParameter s) = range j₁) :
    MovingSmoothRecovery T := by
  constructor
  · intro input x y w u R hR b hb hZero
    let S := (T.negative input x y w u).frames R hR
    exact ⟨S.zero_smooth_closedStrip_moving hδ hb hZero hω g hg hEmb hLag j₁ hj₁
        hLower hUpper,
      (T.negative input x y w u).toNegativeBreakingFrames.full_boundary R hR hb,
      S.full_ends b, S.full_chord_limits b⟩
  · intro output x y w u R hR b hb hZero
    let S := (T.positive output x y w u).frames R hR
    exact ⟨S.zero_smooth_closedStrip_moving hδ hb hZero hω g hg hEmb hLag j₁ hj₁
        hLower hUpper,
      (T.positive output x y w u).toPositiveBreakingFrames.full_boundary R hR hb,
      S.full_ends b, S.full_chord_limits b⟩

end Generic

section Selected

attribute [local instance] movingRecoveryBaseNormedGroup movingRecoveryBaseNormedSpace
  movingRecoveryFeatureNormedSpace movingRecoveryFeatureDerivativeNormedSpace
  movingRecoveryJetNormedSpace movingRecoveryJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P₀ : StripData (sphereProductForm (Dart E)))
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (forward : Bool) (s : Finset E)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod Ic (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Lower" => (fun c : ChordInterval ↦
  cobordismFixedBoundaryLower (JainFirst.Unconditional.ContinuationData.movingProfile W forward c)
    (compactSupport edge (chordFinalLower P₀ G.vertexConstraint)))
local notation "Upper" => (fun _ : ChordInterval ↦ BraneData.support (upperBrane edge hR s))

variable {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {δ : ℝ} {Pm Pp : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {LB UB : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod Ic (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel (RemainingDart edge)))
    (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

include φ

/-- The literal selected moving graph has the required boundary geometry,
for both values of `forward`. The supplied datum, arbitrary retained frame
families, full chord paths, original weight and complete regions stay fixed.
For `PaperContinuation.selectedMoving`, instantiate `P₀` at the original
base height datum; its `movingLowerTrack` is exactly `Lower` by definition. -/
theorem selectedMovingSmoothRecovery (hδ : 0 ≤ δ)
    (T : RetainedMovingBreakingFrames W forward K Lower Upper LB UB
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) :
    MovingSmoothRecovery T := by
  let hω : SmoothTwoForm.IsNondegenerate Form := SmoothTwoForm.IsSymplectic.isNondegenerate
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD))
  have hGeometry := physicalLowerContinuationTrack_hasGeometry G φ edge P₀ W forward
  obtain ⟨hg, hEmb, hLag, hTrack⟩ := hGeometry
  apply movingSmoothRecovery_of_geometry T hδ hω
    (physicalLowerContinuationTrack G φ edge P₀ W forward) hg hEmb hLag
    (upperEmbedding edge hR s) (upperBrane_isLagrangian edge hR s)
  · intro r
    exact (hTrack r).symm
  · intro r
    rfl

end Selected

end JainFirst.Unconditional.ContinuationSmoothRecovery
