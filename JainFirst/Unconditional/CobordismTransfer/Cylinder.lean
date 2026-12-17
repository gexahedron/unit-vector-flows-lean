module
public import JainFirst.Unconditional.MovingChainMaps.Paper
public import JainFirst.Unconditional.CobordismTransfer.Retract
public import JainFirst.Unconditional.MovingTotalHomotopy.Orbit
public import JainFirst.Unconditional.MovingTotalHomotopy.Parity
public import JainFirst.Unconditional.MovingTotalHomotopy.Reads
public import JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite
public import JainFirst.Unconditional.MovingChainMaps.Coordinates
public import JainFirst.Unconditional.MovingTotalHomotopy.Paper

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel
public import JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea

/-! The two moving counts and their based homotopy on the prescribed profile coordinates. -/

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
set_option maxHeartbeats 15500000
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

local instance cylinderCylinderFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance cylinderCylinderRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance cylinderCylinderAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance cylinderCylinderSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance cylinderCylinderTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance cylinderCylinderSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance cylinderCylinderFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cylinderCylinderFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cylinderCylinderFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance cylinderCylinderFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance cylinderCylinderFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance cylinderCylinderFeatureJetProper : ProperSpace Jet := by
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


local notation "Start" d:max => HamiltonianChord Datum ((Track d) chordStart) High
local notation "Finish" d:max => HamiltonianChord Datum ((Track d) chordFinish) High
local notation "Sol" d:max x:max y:max => ContinuationStrip
  (AdmissibleContinuationFamily.data (Family.family (K d)) (a d))
    (Track d) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "Reg" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
local notation "At" d:max x:max y:max u:max k:max => MovingAtIndex hQ W s p b (K d) δ (a d) x y u k

open JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Pairwise.NativeFloerConfinement
  JainFirst.StripCompactness
local notation "region" => cylindricalCompactPerturbationRegion edge WB
local notation "sideL" d:max e:max => (Track d) (ite (e = true) chordFinish chordStart)
local notation "key" d:max e:max x:max => (side (ite (e = true) (!d) d),fun t ↦ x t)
local notation "fields" d:max => (fun (e : Bool) (x : C(ChordInterval, Target)) ↦ key d e x)

local notation "negK" C:max d:max => left C (fields d)
local notation "posK" C:max d:max => right C (fields d)

open JainFirst.Unconditional.MovingEndInverse
  JainFirst.Unconditional.CrossBlock
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option quotPrecheck false
local notation "Level" => Layer (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "chosenProfile" d:max => RetainedMemberSelection hQ W (LoReg d) p s b
local notation "goodProfile" d:max sel:max => RetainedProfileRegular hQ W (LoReg d) p s b sel δ
local notation "selectAt" d:max e:max => (if e then !d else d)
local notation "flatMark" d:max e:max sel:max u:max =>
  MarkedOrbit hQ W s p b (selectAt d e) (sel (selectAt d e))
    (bundle (Strip.toContinuation u) (fun _ ↦ side (selectAt d e)) (side (selectAt d e)) (side (selectAt d e)))
local notation "collar" => collaredArea (tracePlane RD) (WB).outgoingProfile (WB).incomingProfile
local notation "markAt" d:max sel:max L:max => flatMark d (CompletedEscapingLevel.sign L) sel (CompletedEscapingLevel.strip L)
local notation "centreAt" d:max C:max k:max => MovingAtIndex hQ W s p b (K d) δ (a d)
  (CompletedCentralLevel.inChord (MatchedLevelChain.central C))
  (CompletedCentralLevel.outChord (MatchedLevelChain.central C))
  (CompletedCentralLevel.strip (MatchedLevelChain.central C)) k

open JainFirst.Unconditional.MovingChainMaps
  JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Unconditional.MovingTotalHomotopy
  JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Unconditional.CrossBlock.RetainedMember
  JainFirst.Unconditional.CylindricalEndBlocks

local notation "correspond" x:max => zeroNeckChord hQ W s p b x
local notation "nextPath" d:max g:max => nextStart hQ W s p b d g
local notation "oneD" d:max sel:max => FlowLines hQ W s p b d sel
local notation "zeroG" d:max => FromOther hQ W s p b K a δ d
local notation "oneIn" d:max sel:max => (fun i z : Finish d ↦
  (oneD (!d) (sel (!d))) (nextPath d i) (nextPath d z))
local notation "both" d:max sel:max =>
  Breaks (oneIn d sel) (oneD d (sel d)) (zeroG d)
local notation "belongs" d:max sel:max => InOrbit hQ W s p b d sel
local notation "choices" d:max sel:max => RepresentativeChoice hQ W s p b d sel
local notation "chosen" d:max sel:max => IsRepresentativeChoice hQ W s p b d sel

open JainFirst.Unconditional.ContinuationLocalFullness
  JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
  JainFirst.Unconditional.ContinuationMovingCoefficientLabels
  JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
  JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

local notation "carrier" d:max i:max o:max => NativeFibre (Family.family (K d)) (a d)
  (Track d) (fun _ ↦ High) (Subtype.val i) (Subtype.val o)
local notation "loBr" d:max => regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge)
  (a := axes) hRef Up hUp WB d
local notation "hiBr" d:max => regularityMovingUpperBrane (edge := edge) WB s d
local notation "wc" f:max => installedContinuationWeight G φ edge hRef Up hUp hR s axes f
local notation "viewK" d:max u:max => movingStripCoefficientView G edge hRef Up hUp hR WB s axes d u

local notation "cpt" d:max i:max o:max => comparisonPoint hQ W s p b K a d i o
local notation "ones" d:max i:max o:max => comparisonLocus hQ W s p b K a δ d i o

local notation "carriesK" d:max i:max o:max => ComparisonWeight hQ W s p b K a d i o

local notation "visitsK" d:max sel:max i:max o:max => VisitsComparison hQ W s p b K a δ
  (d := d) sel (i := i) (o := o)
local notation "dirOut" d:max sel:max i:max o:max =>
  Σ z : Start d, (zeroG d) i z × (oneD d (sel d)) z o
local notation "dirIn" d:max sel:max i:max o:max =>
  Σ z : Finish d, (zeroG d) z o × (oneIn d sel) i z
local notation "Kshape" d:max sel:max v:max i:max o:max =>
  comparisonShape hQ W s p b K a δ (d := d) sel v (i := i) (o := o)

local notation "seesK" d:max sel:max i:max o:max => SeesBreak hQ W s p b K a δ
  (d := d) sel (i := i) (o := o)

local notation "tailsK" d:max sel:max v:max i:max o:max w:max =>
  HasBreakingTail hQ W s p b K a δ (d := d) sel v (i := i) (o := o) w


open JainFirst.Unconditional.ContinuationLevelClass
  JainFirst.Unconditional.CylindricalEndData.Selection

local notation "Bottom" => movingCoefficientLower G edge hRef Up hUp axes
local notation "intoK" d:max => selectedTrack_subset_movingCoefficientLower G edge hRef Up hUp axes WB d
local notation "zeroOf" d:max u:max => asZeroNeck hQ W s p b (K d) (K (!d)) (a d) (a (!d)) 0 u
local notation "Kpoints" g:max => (fun r : ℝ ↦ Subtype.val (g r))

open JainFirst.Unconditional.AutonomousContinuationWeights

local notation "intoH" d:max t:max => relativeTrack_subset_movingCoefficientLower G edge hRef Up hUp axes WB d t
local notation "profAt" d:max => profile WB d 0 chordStart
local notation "lineW" d:max f:max => nativeContinuationModuliWeight G φ edge hRef Up hUp hR s axes (profAt d) f
local notation "flowWt" d:max f:max q:max => (lineW d f) (Subtype.val q)
local notation "moveWt" d:max f:max u:max => (wc f) (viewK d (Subtype.val u))

local notation "rayFor" d:max i:max o:max => CoveredRay ((K d).family.data (a d))
    (Track d) (fun _ ↦ High) (Subtype.val i) (Subtype.val o)

local notation "rOut" d:max sel:max v:max i:max o:max =>
  NegativeComparisonRay hQ W s p b K a δ (d := d) sel v (i := i) (o := o)
local notation "rIn" d:max sel:max v:max i:max o:max =>
  PositiveComparisonRay hQ W s p b K a δ (d := d) sel v (i := i) (o := o)

local notation "dWt" f:max sel:max => differentialWeight hQ W s p b f sel
local notation "fromWt" f:max d:max => fromOtherWeight hQ W s p b K a δ f d
local notation "toWt" f:max d:max => toOtherWeight hQ W s p b K a δ f d
local notation "zeroF" d:max => ToOther hQ W s p b K a δ d
local notation "prior" d:max i:max => otherFinish hQ W s p b d i
local notation "bothWeight" f:max d:max sel:max =>
  JainFirst.Unconditional.MovingChainMaps.weight (oneIn d sel) (oneD d (sel d)) (zeroG d)
    (fun q ↦ (dWt f (sel (!d))) q) (fun q ↦ (dWt f (sel d)) q) (fun u ↦ (fromWt f d) u)
local notation "opD" d:max sel:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (oneD d sel) (fun u ↦ (dWt f sel) u)).mulVecLin
local notation "opI" d:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (zeroF d) (fun u ↦ (toWt f d) u)).mulVecLin
local notation "opP" d:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (zeroG d) (fun u ↦ (fromWt f d) u)).mulVecLin
local notation "opIn" d:max sel:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (oneIn d sel)
    (fun u ↦ (dWt f (sel (!d))) u)).mulVecLin
local notation "hasRays" d:max sel:max v:max => HasRays hQ W s p b K a δ d sel v

local notation "ea" => inputRelabel hQ W s p b
local notation "eb" => outputRelabel hQ W s p b
local notation "ca" F:max => chordRelabelEquiv (K := F) ea
local notation "cb" F:max => chordRelabelEquiv (K := F) eb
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


local notation "outSmooth" => contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
local notation "outEnd" => HamiltonianChord (Q.data p (endIndex edge s 0))
  G.vertexConstraint (nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0))

open JainFirst.Unconditional.CobordismTransfer
  JainFirst.Unconditional.RelativeParameterRegularity

variable (c : HilbertParameters × HilbertParameters)

local notation "hRegAt" d:max i:max o:max => MovingFibreRegular hQ W s p b (K d) (K (!d)) (a d) (a (!d))
  (input := i) (output := o)
local notation "minusH" d:max => MinusOne hQ W s p b K a δ c d
local notation "hWt" f:max d:max => homotopyWeight hQ W s p b K a δ c f d
local notation "opH" d:max f:max =>
  (JainFirst.Unconditional.MovingTotalHomotopy.count (minusH d) (fun u ↦ (hWt f d) u)).mulVecLin

theorem cylinder_retract
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)
    (S₀ : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S₀ s b)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hreg : ∀ v, Reg v)
    (hrel : ∀ i o : End false, (hRegAt false i o) S₀ hStage (fun _ ↦ he) hδ
      (hPacket.2.2.2.2.2.1 s) (hPacket.2.2.2.2.2.2.1 s he) c)
    {F : Type} [Field F] [CharP F 2] (f : E → Fˣ) :
    let hFin := selectedStageRigidFinite_all hQ W S₀ s b
      (selectedStageRigidFinite hQ W S₀ s b hStage)
    let e := incomingChordSumEquiv hQ W p s he b
    let g := outgoingFullChordEquiv hQ W p s b
    let _fA : Fintype (stageChord (insert edge s)) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (insert edge s, false))
    let _fT : Fintype (stageChord s) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (s, false))
    let _fO : Fintype outEnd :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (endIndex edge s 0))
    let _fC : Fintype (profileEnd (WB).incomingProfile) := Fintype.ofEquiv _ e
    let _fQ : Fintype (profileEnd (WB).outgoingProfile) := Fintype.ofEquiv _ g
    let _fi : ∀ x y : profileEnd (WB).incomingProfile,
        Fintype ((cylOrbits inSmooth (S₀.inSelect s he b)) x y) :=
      fun x y ↦ @Fintype.ofFinite _ ((hFin.2.2 he).1 x y).to_subtype
    let _fo : ∀ x y : profileEnd (WB).outgoingProfile,
        Fintype ((cylOrbits outSmooth (S₀.outSelect s b)) x y) :=
      fun x y ↦ @Fintype.ofFinite _ (hFin.1 x y).to_subtype
    let _dC := Classical.decEq (profileEnd (WB).incomingProfile)
    let _dQ := Classical.decEq (profileEnd (WB).outgoingProfile)
    let D₀ := identifiedTriangle (F := F) (e := e)
      (incoming_indexOne_triangular_identification hQ W p s he b f (S₀.inSelect s he b)
        (hFin.2.2 he).1).1
    let D₁ := identifiedOutgoing (F := F) (e := g)
      (outgoing_indexOne_block_identification hQ W p s b f (S₀.outSelect s b) hFin.1).1
    Nonempty (ChainRetract D₀ D₁) := by
  intro hFin e g fA fT fO fC fQ fi fo dC dQ D₀ D₁
  let hp : neckProfile false = (WB).incomingProfile := actual_profile W false
  let hq : neckProfile true = (WB).outgoingProfile := actual_profile W true
  let E₀ := (sumProdEquiv (K := F) e).trans (relab false hp F).symm
  let E₁ := ((chordRelabelEquiv (K := F) g).trans (relab true hq F).symm).trans (cb F).symm
  let _f₀ : Fintype (End false) := @Fintype.ofFinite _
    (retained_moving_start_chords_finite hQ W s p b he false)
  let _f₁ : Fintype (Finish false) := @Fintype.ofFinite _
    (retained_moving_finish_chords_finite hQ W s p b he false)
  let _f₂ : ∀ i g', Fintype ((zeroF false) i g') := fun i g' ↦
    @Fintype.ofFinite _ (finite_selected_comparison hQ W s p b K a δ ordinaryAxes H aL
      hPacket hPacket.1.1.1 he true S₀ hStage (hreg true) (prior false i) (nextPath false g'))
  let _f₃ : ∀ g' o, Fintype ((zeroG false) g' o) := fun g' o ↦
    @Fintype.ofFinite _ (finite_selected_comparison hQ W s p b K a δ ordinaryAxes H aL
      hPacket hPacket.1.1.1 he false S₀ hStage (hreg false) g' o)
  let hC := counts_finite hQ W s p b K a δ c ordinaryAxes H aL hPacket he false
    S₀ hStage hδ hreg hrel
  let _f₄ : ∀ i o : End false, Fintype ((minusH false) i o) := fun i o ↦
    @Fintype.ofFinite _ (hC.2.2 i o)
  exact retract_of_counts D₀ D₁ E₁ ((opI false f).comp E₀.toLinearMap)
    (E₀.symm.toLinearMap.comp (opP false f))
    (E₀.symm.toLinearMap.comp ((opH false f).comp E₀.toLinearMap))
    (moving_chain_maps hQ W s p b K a δ ordinaryAxes H aL hPacket he S₀ hStage hreg f)
    (moving_total_homotopy hQ W s p b K a δ c ordinaryAxes H aL hPacket he S₀ hStage
      hδ hδ₁ hreg hrel f)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
