module

public import JainFirst.Unconditional.MovingEndInverse.Subsequence
public import JainFirst.Unconditional.MovingEndInverse.FiniteFamily
public import JainFirst.Unconditional.MovingEndInverse.RegularMember
public import JainFirst.Unconditional.FixedContinuationChain.HActual
public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationChain.Sewn

/-! Compactness at index −1 and isolation in the original fibre imply finiteness of the actual positive-length solutions, including the length coordinate. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Unconditional.FixedContinuationChain
open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

open JainFirst.Unconditional.ContinuationCollaredClass
  JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 240000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingEndInvMemberFiniteFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance movingEndInvMemberFiniteRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance movingEndInvMemberFiniteAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance movingEndInvMemberFiniteSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance movingEndInvMemberFiniteTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingEndInvMemberFiniteSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance movingEndInvMemberFiniteFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEndInvMemberFiniteFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEndInvMemberFiniteFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingEndInvMemberFiniteFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingEndInvMemberFiniteFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingEndInvMemberFiniteFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s
local notation "Track" v:max => movingLowerTrack G edge hRef Up hUp WB axes v


open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned

variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)

local notation "P₀" => originalHeightData hRef Up hUp axes (∅,false)
local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "Lo" => cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge P₀ hW)
local notation "Hi" => cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)
local notation "Key" => ℝ × (ChordInterval → Target)
local notation "Cl" => PolygonClass (TopCat.of Target) Labels
local notation "Clock" d:max => if d then (0 : ℝ) else 1
local notation "End" d:max => HamiltonianChord Datum ((Track d) chordStart) High

variable (c : HilbertParameters × HilbertParameters)


local notation "solH" d:max T:max x:max y:max => ContinuationStrip
  (translatedData (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) T c)
  (lowerTrack G edge hRef Up hUp WB axes d T) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "secH" d:max T:max v:max => NativeSectionChosen hQ W s p b
  (K d) (K (!d)) (a d) (a (!d)) (T,c) v δ


open JainFirst.Unconditional.MovingEndInverse
open JainFirst.Unconditional.RelativeParameterRegularity
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

local notation "hidx" d:max => AtMovingIndex hQ W s p b K a δ c d
local notation "regK" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
local notation "regH" d:max i:max o:max => MovingFibreRegular hQ W s p b (K d) (K (!d)) (a d) (a (!d))
  (input := i) (output := o)

local notation "negMembers" d:max i:max o:max => Σ t : ℝ, {w : solH d t i o //
  0 < t ∧ (hidx d) t i o w (-1)}
set_option quotPrecheck false
local notation "famD" d:max => (fun r : ℝ × (HilbertParameters × HilbertParameters) ↦
  translatedData (K d).family (K (!d)).family (a d) (a (!d)) (Prod.fst r) (Prod.snd r))
local notation "famL" d:max => (fun r : ℝ × (HilbertParameters × HilbertParameters) ↦
  lowerTrack G edge hRef Up hUp WB axes d (Prod.fst r))
local notation "famH" => (fun (_ : ℝ × (HilbertParameters × HilbertParameters))
  (_ : ChordInterval) ↦ High)

theorem negative_members_finite
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (hδ : 0 < δ) (d : Bool)
    (S₀ : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S₀ s b)
    (hK : ∀ v, regK v)
    (hreg : ∀ i o : End d, (regH d i o) S₀ hStage (fun _ ↦ he) hδ
      (hPacket.2.2.2.2.2.1 s) (hPacket.2.2.2.2.2.2.1 s he) c)
    (i o : End d) : Finite (negMembers d i o) := by
  have hlo := lower_index hQ W s p b K a δ c ordinaryAxes H aL hPacket
    he hδ d S₀ hStage hreg
  refine finite_from_limits (famD d) (famL d) famH i.val o.val c
    (fun t w ↦ 0 < t ∧ (hidx d) t i o w (-1)) ?_
  intro T u hu
  obtain ⟨σ,t,w,hσ,ht,⟨P,hP⟩,hlim,hm⟩ :=
    negative_subsequence hQ W s p b K a δ c ordinaryAxes H aL hPacket
      he d S₀ hStage hδ hK hlo i o T u hu
  have h := moving_regular_member hQ W s p b (K d) (K (!d)) (a d) (a (!d)) t δ c
    S₀ hStage (fun _ ↦ he) hδ (hPacket.2.2.2.2.2.1 s) (hPacket.2.2.2.2.2.2.1 s he)
    (hreg i o) ht.le w P
  exact ⟨σ,t,w,hσ,hlim,hm,(h.2 hP).2⟩
end JainFirst.Pairwise.NativeCylindricalSelectedComparison
