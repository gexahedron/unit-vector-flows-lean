module
public import JainFirst.Unconditional.MovingTotalHomotopy.AtProfile
public import JainFirst.Unconditional.MovingTotalHomotopy.FiniteData
public import JainFirst.Unconditional.CylindricalContinuationEnergy.Endpoints

public import JainFirst.Unconditional.MovingEndInverse.AreaLimit
public import JainFirst.Unconditional.MovingEndInverse.FiniteRead
public import JainFirst.Unconditional.MovingEndInverse.SplitRead
public import JainFirst.Unconditional.MovingEndInverse.EnergyBound
public import JainFirst.Unconditional.MovingEndInverse.AreaIndices

public import JainFirst.Unconditional.FixedContinuationFiniteness.EndReading
public import JainFirst.Unconditional.MovingEndInverse.AreaCorrection
public import JainFirst.Unconditional.MovingEndInverse.Link
import all JainFirst.Unconditional.ContinuationChordMatching.Complete
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.StripCore

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.Autonomous
public import JainFirst.Unconditional.FixedContinuationFiniteness.ZeroBalance
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-! The moving round trip on the incoming triangular complex, with both comparison maps and the homotopy given by the actual counts. -/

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

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 460000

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

local instance movingTotalPaperFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance movingTotalPaperRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance movingTotalPaperAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance movingTotalPaperSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance movingTotalPaperTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingTotalPaperSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance movingTotalPaperFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTotalPaperFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTotalPaperFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingTotalPaperFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingTotalPaperFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingTotalPaperFeatureJetProper : ProperSpace Jet := by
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
local notation "LoReg" d:max => profile_smooth WB d 0 chordStart
local notation "Kcl" d:max u:max => actualCollaredClass WB (continuous_movingBoundaryClock d) u
  LowerFibre High (fun _ ↦ rfl) (fun _ ↦ rfl)
local notation "Zcl" d:max v:max => actualCollaredClass WB (continuous_compactClock d 0)
  (asZeroNeck hQ W s p b (K d) (K (!d)) (a d) (a (!d)) 0 v) LowerFibre High
    (fun _ ↦ rfl) (fun _ ↦ rfl)
local notation "idx" d:max t:max v:max => JainFirst.Unconditional.CrossBlock.levelIndex RD
  (lowerEmbedding G φ edge P₀ (LoReg d)) (upperEmbedding edge hR s)
  (lowerEmbedding_range G φ edge P₀ (LoReg d)) (upperEmbedding_range edge hR s) t v

open JainFirst.Unconditional.FixedContinuationFiniteness
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.MovingTransitionIntegral
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Floer.FixedTransition

set_option linter.unusedSectionVars false

local notation "hUpper" => upperBrane_support edge hR s
local notation "physical" => (JainFirst.Unconditional.CrossBlock.pairArea RD
  (lowerEmbedding G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre)
  (L₁ := High)
  (lowerEmbedding_range G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (Eq.trans (upperEmbedding_range edge hR s) (Eq.symm hUpper))
  (lowerEmbedding_isLagrangian G φ edge P₀
    (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) (stripLabels (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) High) →ₗ[ℤ] ℝ)
set_option linter.unusedSectionVars false

local notation "cost" cap:max => comparisonCost (G := G) (φ := φ) (edge := edge)
  (axes := axes) W s cap

local notation "key" d:max e:max x:max => (side (ite (e = true) (!d) d),fun t ↦ x t)
local notation "fields" d:max => (fun (e : Bool) (x : C(ChordInterval, Target)) ↦ key d e x)

open JainFirst.Unconditional.MovingEndInverse JainFirst.Unconditional.ContinuationChordMatching

set_option quotPrecheck false
local notation "collar" => collaredArea (tracePlane RD) (WB).outgoingProfile (WB).incomingProfile
local notation "Level" => Layer (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "leftKey" X:max => (Layer.start X,fun t ↦ Layer.output X t)
local notation "rightKey" X:max => (Layer.finish X,fun t ↦ Layer.input X t)
local notation "levelArea" X:max => (collar) (Layer.clock X) (Layer.strip X)
local notation "capped" cap:max X:max B:max => physical B +
  physical (cap (rightKey X)) - physical (cap (leftKey X))


variable (c : HilbertParameters × HilbertParameters)

local notation "solH" d:max T:max x:max y:max => ContinuationStrip
  (translatedData (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) T c)
  (lowerTrack G edge hRef Up hUp WB axes d T) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "regK" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
local notation "hidx" d:max => AtMovingIndex hQ W s p b K a δ c d
local notation "endKey" d:max i:max => (side d,fun t ↦ Subtype.val i t)
local notation "hclass" d:max t:max w:max => actualCollaredClass WB (continuous_compactClock d t)
  w LowerFibre High (fun _ ↦ rfl) (fun _ ↦ rfl)
local notation "hLeg" d:max t:max => LegAt
  (translatedData (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) t c)
  (lowerTrack G edge hRef Up hUp WB axes d t) Datum ((Track d) chordStart) ((Track d) chordStart)
  High (roundClock d t) (side d) (side d)
local notation "kLeg" d:max => LegAt ((K d).family.data (a d)) (Track d) Datum
  ((Track d) chordStart) ((Track d) chordFinish) High (single d) (side d) (side (!d))
local notation "flatLeg" d:max e:max => EndAt Datum ((Track d) (if e then chordFinish else chordStart))
  High (side (if e then !d else d))


local notation "roundLevels" d:max X:max => RoundTripLevels hQ W s p b K a δ c d
  (fun i ↦ leftKey (X i)) (fun i ↦ rightKey (X i))
local notation "autLevel" X:max => AutonomousMovingLevel hQ W s p b K a δ
  (leftKey X) (rightKey X)
local notation "fixLevel" d:max X:max => FixedMovingLevel hQ W s p b K a δ d
  (leftKey X) (rightKey X)
local notation "varLevel" d:max t:max X:max => FiniteMovingLevel hQ W s p b K a δ c d t
  (leftKey X) (rightKey X)
local notation "negLevel" d:max t:max => NegativeLevel hQ W s p b K a δ c d t
local notation "finiteList" d:max => FiniteList hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c
local notation "splitList" d:max => SplitList hQ W s p b (K d) (K (!d)) (a d) (a (!d))

local notation "origList" d:max T:max i:max o:max => OriginalList hQ W s p b
  (K d) (K (!d)) (a d) (a (!d)) c (T := T) (input := i) (output := o)
local notation "seqD" d:max => translatedData (Family.family (K d)) (Family.family (K (!d)))
  (a d) (a (!d))
local notation "seqLo" d:max => lowerTrack G edge hRef Up hUp WB axes d
local notation "seenD" d:max T:max => (fun m ↦ (seqD d) (T m) c)

local notation "paysAt" d:max T:max i:max o:max => JainFirst.Unconditional.MovingHomotopyLevels.Pays
  (D := seenD d T) (low := (seqLo d) ∘ T) (high := fun _ _ ↦ High)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)


local notation "opposite" d:max => HamiltonianChord Datum ((Track d) chordFinish) High
local notation "solK" d:max x:max y:max => ContinuationStrip
  ((K d).family.data (a d)) (Track d) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "kidx" d:max => MovingAtIndex hQ W s p b (K d) δ (a d)
local notation "chosenProfile" d:max => RetainedMemberSelection hQ W (LoReg d) p s b
local notation "goodProfile" d:max sel:max => RetainedProfileRegular hQ W (LoReg d) p s b sel δ
local notation "correspond" x:max => zeroNeckChord hQ W s p b x

local notation "nearList" d:max T:max => NearBetween (D := seenD d T) (low := (seqLo d) ∘ T)
local notation "full" => fullPaths hQ W s p b
local notation "readsAt" d:max T:max i:max o:max => Reads (D := seenD d T) (low := (seqLo d) ∘ T)
  (i := Subtype.val i) (o := Subtype.val o) (U := High)

local notation "classified" d:max sel:max => IndexZeroLimit hQ W s p b K a δ c d sel

open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.RelativeHomotopyChartCover
  JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
  JainFirst.Unconditional.MovingTotalHomotopy

local notation "par" => ℝ × (HilbertParameters × HilbertParameters)
local notation "familyD" d:max => (fun r : par ↦ (seqD d) (Prod.fst r) (Prod.snd r))
local notation "lowerD" d:max => (fun r : par ↦ (seqLo d) (Prod.fst r))
local notation "upperD" => (fun (_ : par) (_ : ChordInterval) ↦ High)
local notation "FibreAt" d:max i:max o:max => NativeAt (nativeParameter (familyD d) (lowerD d)
  upperD (Subtype.val i) (Subtype.val o)) c
local notation "member" d:max i:max o:max => frozenPoint hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c i o
local notation "zeroAt" d:max i:max o:max => zeroLocus hQ W s p b (K d) (K (!d)) (a d) (a (!d)) δ c i o
local notation "positiveAt" d:max i:max o:max => positiveZeroLocus hQ W s p b (K d) (K (!d)) (a d) (a (!d)) δ c i o
local notation "readTime" z:max => Prod.fst (Prod.fst (Subtype.val (Subtype.val z)))
local notation "readMap" z:max => Prod.snd (Subtype.val (Subtype.val z))
local notation "hRegAt" d:max i:max o:max => MovingFibreRegular hQ W s p b (K d) (K (!d)) (a d) (a (!d))
  (input := i) (output := o)


open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Unconditional.MovingTotalHomotopy
  JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Unconditional.CrossBlock.RetainedMember
  JainFirst.Unconditional.CylindricalEndBlocks

local notation "prior" d:max i:max => otherFinish hQ W s p b d i
local notation "nextPath" d:max g:max => nextStart hQ W s p b d g
local notation "oneD" d:max sel:max => FlowLines hQ W s p b d sel
local notation "zeroG" d:max => FromOther hQ W s p b K a δ d
local notation "zeroF" d:max => ToOther hQ W s p b K a δ d
local notation "minusH" d:max => MinusOne hQ W s p b K a δ c d
local notation "four" d:max sel:max => Ends (oneD d sel) (zeroF d) (zeroG d) (minusH d)
local notation "pairAt" d:max i:max o:max => Σ g : opposite d, (zeroG d) g o × (zeroF d) i g
local notation "outAt" d:max sel:max i:max o:max => Σ z : End d, (minusH d) i z × (oneD d sel) z o
local notation "inAt" d:max sel:max i:max o:max => Σ z : End d, (minusH d) z o × (oneD d sel) i z

open JainFirst.Unconditional.ContinuationLimitUniqueness

local notation "choices" d:max sel:max => RepresentativeChoice hQ W s p b d sel
local notation "chosen" d:max sel:max => IsRepresentativeChoice hQ W s p b d sel
local notation "endForm" sel:max v:max => endShape hQ W s p b K a δ c sel v
local notation "visitsEnd" sel:max => Visits hQ W s p b K a δ c sel
local notation "carries" d:max i:max o:max => Carries hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c i o
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
  JainFirst.Unconditional.ContinuationLevelClass
  JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
  JainFirst.Unconditional.CylindricalEndData.Selection

local notation "Bottom" => movingCoefficientLower G edge hRef Up hUp axes
local notation "wc" f:max => installedContinuationWeight G φ edge hRef Up hUp hR s axes f
local notation "viewH" d:max t:max u:max => relativeStripCoefficientView G edge hRef Up hUp hR WB s axes d t u
local notation "viewK" d:max u:max => movingStripCoefficientView G edge hRef Up hUp hR WB s axes d u
local notation "intoH" d:max t:max => relativeTrack_subset_movingCoefficientLower G edge hRef Up hUp axes WB d t
local notation "intoK" d:max => selectedTrack_subset_movingCoefficientLower G edge hRef Up hUp axes WB d
local notation "zeroOf" d:max u:max => asZeroNeck hQ W s p b (K d) (K (!d)) (a d) (a (!d)) 0 u
local notation "points" g:max => (fun r : ℝ ↦ readMap (g r))
local notation "times" g:max => (fun r : ℝ ↦ readTime (g r))
local notation "cm" j:max => composeIndex hQ W s p b K a δ j
local notation "heldPair" d:max j:max => MovingFrames hQ W s p b K a δ d c (cm j)
local notation "supplies" sel:max v:max w:max => Supplies hQ W s p b K a δ c sel v w

local notation "dWt" f:max sel:max => differentialWeight hQ W s p b f sel
local notation "toWt" f:max d:max => toOtherWeight hQ W s p b K a δ f d
local notation "fromWt" f:max d:max => fromOtherWeight hQ W s p b K a δ f d
local notation "hWt" f:max d:max => homotopyWeight hQ W s p b K a δ c f d
local notation "finalWeight" f:max d:max sel:max =>
  endWeight (oneD d sel) (zeroF d) (zeroG d) (minusH d)
    (fun q ↦ (dWt f sel) q) (fun u ↦ (toWt f d) u) (fun u ↦ (fromWt f d) u)
    (fun u ↦ (hWt f d) u)

local notation "opD" d:max sel:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (oneD d sel) (fun u ↦ (dWt f sel) u)).mulVecLin
local notation "opI" d:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (zeroF d) (fun u ↦ (toWt f d) u)).mulVecLin
local notation "opP" d:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (zeroG d) (fun u ↦ (fromWt f d) u)).mulVecLin
local notation "opH" d:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (minusH d) (fun u ↦ (hWt f d) u)).mulVecLin
open JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.AutonomousContinuationWeights

local notation "profileEnd" f:max => HamiltonianChord Datum (cobordismFixedBoundaryLower f LowerFibre)
  (cobordismFixedBoundaryUpper hR (remainingStage edge s))
local notation "atProfile" hf:max => RetainedMemberSelection hQ W hf p s b
local notation "profileCount" hf:max sel:max => indexOneQuotient RD
  (lowerEmbedding G φ edge P₀ hf) (upperEmbedding edge hR s)
  (lowerEmbedding_range G φ edge P₀ hf) (upperEmbedding_range edge hR s) sel
local notation "withWeight" f:max P:max => retainedMovingWeight
  (G := G) (φ := φ) (edge := edge) («hRef» := hRef) (upper := Up) («hUpper» := hUp)
  (hR := hR) (a := axes) s P f
local notation "neckProfile" d:max => profile WB d 0 chordStart

local notation "cylOrbits" hf:max sel:max => (fun x y ↦ ↥((profileCount hf sel) x y))
local notation "toCyl" d:max hp:max => profileEquiv hQ W s p b d hp
local notation "relab" d:max hp:max F:max => chordRelabelEquiv (K := F) (toCyl d hp)
local notation "cylOp" hf:max sel:max P:max f:max F:max =>
  weightedDifferential (K := F) (α := profileEnd P)
    (cylOrbits hf sel) (fun u ↦ ((withWeight f P) (Subtype.val u).polygonClass : F))

open JainFirst.Pairwise.GraphCoefficients
  JainFirst.Unconditional.CylindricalContinuationEnergy
  JainFirst.Pairwise.NativeCylindricalBroken.Characters
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.TwoBlockAcyclicity
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalRegularity
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity
  JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.RetainedMember

local notation "stageChord" s':max => HamiltonianChord (Q.data p (s',false)) G.vertexConstraint (edgeStage s')
local notation "inSmooth" => contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)

/-- Retain the three operators occurring in the given triangular identification. -/
def identifiedTriangle {F A B C : Type} [Field F] {e : A ⊕ B ≃ C}
    {dA : (A → F) →ₗ[F] (A → F)} {x : (B → F) →ₗ[F] (A → F)}
    {dB : (B → F) →ₗ[F] (B → F)} {d : (C → F) →ₗ[F] (C → F)}
    (_ : ∀ z, sumProdEquiv e (triangular dA x dB z) = d (sumProdEquiv e z)) :
    ((A → F) × (B → F)) →ₗ[F] ((A → F) × (B → F)) :=
  triangular dA x dB

/-- The diagonal blocks use the two original incoming paper weights. The cross
block counts the incoming cylindrical strips. The change of coordinates just splits
the full chords and identifies their equal zero-neck paths. -/
theorem moving_total_homotopy
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)
    (S₀ : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S₀ s b)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hreg : ∀ v, regK v)
    (hrel : ∀ i o : End false, (hRegAt false i o) S₀ hStage (fun _ ↦ he) hδ
      (hPacket.2.2.2.2.2.1 s) (hPacket.2.2.2.2.2.2.1 s he) c)
    {F : Type} [Field F] [CharP F 2] (f : E → Fˣ) :
    let hFin :=
      ((selectedStageRigidFinite_all hQ W S₀ s b
        (selectedStageRigidFinite hQ W S₀ s b hStage)).2.2 he).1
    let e := incomingChordSumEquiv hQ W p s he b
    let _fA : Fintype (stageChord (insert edge s)) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (insert edge s, false))
    let _fT : Fintype (stageChord s) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (s, false))
    let _fC : Fintype (profileEnd (WB).incomingProfile) := Fintype.ofEquiv _ e
    let _fi : ∀ x y : profileEnd (WB).incomingProfile, Fintype ((cylOrbits inSmooth (S₀.inSelect s he b)) x y) :=
      fun x y ↦ @Fintype.ofFinite _ (hFin x y).to_subtype
    let _dC := Classical.decEq (profileEnd (WB).incomingProfile)
    let D₀ := identifiedTriangle (F := F) (e := e)
      (incoming_indexOne_triangular_identification hQ W p s he b f (S₀.inSelect s he b) hFin).1
    let hp : neckProfile false = (WB).incomingProfile := actual_profile W false
    let E₀ := (sumProdEquiv (K := F) e).trans (relab false hp F).symm
    let hC := counts_finite hQ W s p b K a δ c ordinaryAxes H aL hPacket he false
      S₀ hStage hδ hreg hrel
    let _f₀ : Fintype (End false) := @Fintype.ofFinite _
      (retained_moving_start_chords_finite hQ W s p b he false)
    let _f₁ : Fintype (opposite false) := @Fintype.ofFinite _
      (retained_moving_finish_chords_finite hQ W s p b he false)
    let _f₂ : ∀ (i : End false) (g : opposite false), Fintype ((zeroF false) i g) := fun i g ↦ @Fintype.ofFinite _ (hC.1 i g)
    let _f₃ : ∀ (g : opposite false) (o : End false), Fintype ((zeroG false) g o) := fun g o ↦ @Fintype.ofFinite _ (hC.2.1 g o)
    let _f₄ : ∀ i o : End false, Fintype ((minusH false) i o) := fun i o ↦ @Fintype.ofFinite _ (hC.2.2 i o)
    let inclusion := (opI false f).comp E₀.toLinearMap
    let projection := E₀.symm.toLinearMap.comp (opP false f)
    let h := E₀.symm.toLinearMap.comp ((opH false f).comp E₀.toLinearMap)
    ∀ x, x = projection (inclusion x) + (D₀ (h x) + h (D₀ x)) := by
  intro hFin e fA fT fC fi dC D₀ hp E₀ hC f₀ f₁ f₂ f₃ f₄ inclusion projection h
  have he' := incoming_indexOne_triangular_identification hQ W p s he b f (S₀.inSelect s he b) hFin
  exact @homotopy_in_coordinates V E _ _ _ G φ edge R hR _ axes U Q hQ W s p b K a δ c
    ordinaryAxes ε H aL hPacket he false (WB).incomingProfile inSmooth hp _ _
    (S₀.inSelect s he b) (hStage.2 he) S₀ hStage hδ hδ₁ hreg hrel F _ _ f
    f₀ f₁ f₂ f₃ f₄ fC dC fi _ _ _ (sumProdEquiv (K := F) e) D₀ he'.1

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
