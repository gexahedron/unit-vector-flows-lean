module

public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore

/-! Read an actual endpoint strip with its unchanged map as a zero-neck solution in the same comparison. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance chainZeroSelectionStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance chainZeroSelectionStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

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
local notation "Feature" => ReferenceFeature RD
local notation "Jet" => ReferenceJet RD

-- These are the original finite product structures of the retained readout.
public local instance chainZeroFredholmFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
public local instance chainZeroFredholmDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
public local instance chainZeroFredholmJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
-- Register the same scalar projections for the two finite-dimensional targets.
public local instance chainZeroFredholmDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (chainZeroFredholmDerivativeNormedSpace (edge := edge)).toModule
public local instance chainZeroFredholmJetModule : Module ℝ Jet :=
  (chainZeroFredholmJetNormedSpace (edge := edge)).toModule
private local instance chainZeroFredholmJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance chainZeroSelectionTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance chainZeroSelectionTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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


local notation "LoReg" => profile_smooth WB forward 0 chordStart
local notation "Ord" => Strip Datum (zeroNeckChord hQ W s p b input) (zeroNeckChord hQ W s p b output)
local notation "idx" t:max v:max => CrossBlock.levelIndex RD
  (lowerEmbedding G φ edge P₀ LoReg) (upperEmbedding edge hR s)
  (lowerEmbedding_range G φ edge P₀ LoReg) (upperEmbedding_range edge hR s) t v

def asZeroNeck (c : Λ × Λ) (v : Ord) :
    ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus 0 c)
      (lowerTrack G edge hRef Up hUp WB a forward 0)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val where
  map := v.map
  atOutput := v.atOutput
  atInput := v.atInput
  atLower t := by
    have hp : profile WB forward 0 t = profile WB forward 0 chordStart := by
      simp only [profile,compactClock_zero]
    simpa only [lowerTrack,hp] using v.atLower t
  atUpper t := by
    simpa only [upperBrane_support] using v.atUpper t
  smooth := v.smooth
  equation z hz := by
    change continuationNativeResidual
      (translatedData Kplus.family Kminus.family bplus bminus 0 c) v.map z = 0
    rw [translatedData_zero,identity_residual]
    exact v.equation z hz
  finiteEnergy := by
    have hDensity :
        continuationDensity (ContinuationData.ofStripData Datum) v.map =
          stripDensity Datum v.map :=
      funext (identity_density Datum v.map)
    rw [translatedData_zero,hDensity]
    exact v.finiteEnergy

theorem asZeroNeck_roundtrip (c : Λ × Λ) (v : Ord) :
    zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c
      (asZeroNeck hQ W s p b Kplus Kminus bplus bminus c v) = v := rfl

end JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
