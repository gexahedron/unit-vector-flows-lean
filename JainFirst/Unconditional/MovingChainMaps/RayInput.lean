module
public import JainFirst.Unconditional.MovingTotalHomotopy.Orbit
public import JainFirst.Unconditional.MovingTotalHomotopy.Parity
public import JainFirst.Unconditional.MovingTotalHomotopy.Reads
public import JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite
public import JainFirst.Unconditional.MovingChainMaps.Profile
public import JainFirst.Unconditional.MovingChainMaps.Matrix
public import JainFirst.Unconditional.MovingChainMaps.Rays
public import JainFirst.Unconditional.FixedContinuationInverse.Paper

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel
public import JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea

/-! Use the selected physical slice at the input end of the moving comparison. -/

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

local instance cmMovingRayInputFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance cmMovingRayInputRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance cmMovingRayInputAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance cmMovingRayInputSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance cmMovingRayInputTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance cmMovingRayInputSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance cmMovingRayInputFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cmMovingRayInputFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cmMovingRayInputFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance cmMovingRayInputFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance cmMovingRayInputFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance cmMovingRayInputFeatureJetProper : ProperSpace Jet := by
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

open JainFirst.Unconditional.CrossBlock
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck

local notation "profileEnd" f:max => HamiltonianChord Datum (cobordismFixedBoundaryLower f LowerFibre)
  (cobordismFixedBoundaryUpper hR (remainingStage edge s))
local notation "atProfile" hf:max => RetainedMemberSelection hQ W hf p s b
local notation "idxFor" hf:max sel:max v:max => JainFirst.Unconditional.CrossBlock.levelIndex RD
  (lowerEmbedding G φ edge P₀ hf) (upperEmbedding edge hR s)
  (lowerEmbedding_range G φ edge P₀ hf) (upperEmbedding_range edge hR s) sel v

open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
  JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness
  JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
  JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData

set_option synthInstance.maxSize 2000

local notation "endTime" j:max => (if j then chordFinish else chordStart)
local notation "smoothAt" d:max j:max => contDiff_movingProfile_at_boundary WB d (endTime j)
local notation "asLevel" u:max => upperStrip (upperBrane_support edge hR s) u
local notation "hForm" =>
  (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

local notation "Fms" d:max Cm:max Cp:max =>
  RetainedMovingBreakingFrames WB d ((K d).family.data (a d)) (Track d)
    (fun _ ↦ High) (loBr d) (hiBr d) δ Datum Datum ((Track d) chordStart)
    High ((Track d) chordFinish) High Cm Cp

variable {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]

theorem compare_positive_ray
    (d : Bool) {r η : Bool → ℝ} (sel : ∀ t : Bool, (chosenProfile t) (r t) (η t))
    (hSel : ∀ t, goodProfile t (sel t))
    (v : ∀ t : Bool, choices t (sel t)) (hv : ∀ t, (chosen t (sel t)) (v t))
    {Cm : ∀ x : Start d, ChordFlowCoordinates Datum ((Track d) chordStart) High x.val Wm}
    {Cp : ∀ x : Finish d, ChordFlowCoordinates Datum ((Track d) chordFinish) High x.val Wp}
    (T : Fms d Cm Cp) {hδ : 0 ≤ δ} (hd : MovingRayData T hδ)
    (phase : RetainedMovingPhaseContract T hδ)
    (hp : MovingFor hQ W s p b (K d) (a d) δ T phase)
    {i : Finish d} {o : Start d} (j : dirIn d sel i o) : (rIn d sel v i o) j := by
  obtain ⟨v₀,hn,hm,hk,_⟩ := hv (!d) (nextPath d i) (nextPath d j.1) j.2.2
  let u := atInputStrip hQ W s p b i j.1 (v (!d) (nextPath d i) (nextPath d j.1) j.2.2)
  have hu : u.Nonstationary := by
    change Moves u.map
    have e : v₀.map = u.map := hm
    rw [← e]
    exact hn
  have heq : profile WB (!d) 0 chordStart =
      NativeCylindricalSelectedComparison.movingProfile WB d (endTime true) := by
    have swap (t : Bool) (x y : ℝ → ℝ) :
        (if !t then x else y) = (if t then y else x) := by
      cases t <;> rfl
    exact (actual_profile W (!d)).trans ((swap d _ _).trans (movingProfile_finish_eq WB d).symm)
  obtain ⟨sel',hr,hk'⟩ := compare_profile_index hQ W s p b δ (LoReg (!d)) (smoothAt d true)
    heq (sel (!d)) (hSel (!d)) v₀ (asLevel u) hm hk
  obtain ⟨B,hB,hInv⟩ := (hp j.1 o j.2.1.val j.2.1.property).2 i u hu sel' hr hk'
  exact positive_ray_data hForm hd o j.1 i j.2.1.val u
    (phase.positive o.val j.1 i j.2.1.val u hu)
    (framed_inverse (side := true)
      (T := (T.positive o.val j.1 i j.2.1.val u).toBreakingFrameFamily)
      (phase.positive o.val j.1 i j.2.1.val u hu) hB hInv)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
