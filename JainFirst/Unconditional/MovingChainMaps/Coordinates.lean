module
public import JainFirst.Unconditional.MovingTotalHomotopy.Orbit
public import JainFirst.Unconditional.MovingTotalHomotopy.Parity
public import JainFirst.Unconditional.MovingTotalHomotopy.Reads
public import JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite
public import JainFirst.Unconditional.MovingChainMaps.Direct
public import JainFirst.Unconditional.MovingChainMaps.Change
public import JainFirst.Unconditional.MovingTotalHomotopy.AtProfile

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel
public import JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea

/-! Keep both comparison maps on the incoming sum and the outgoing end identified by the given profile maps. -/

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

local instance cmMovingCoordinatesFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance cmMovingCoordinatesRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance cmMovingCoordinatesAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance cmMovingCoordinatesSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance cmMovingCoordinatesTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance cmMovingCoordinatesSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance cmMovingCoordinatesFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cmMovingCoordinatesFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cmMovingCoordinatesFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance cmMovingCoordinatesFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance cmMovingCoordinatesFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance cmMovingCoordinatesFeatureJetProper : ProperSpace Jet := by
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


theorem compare_in_coordinates
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)
    (S₀ : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S₀ s b)
    (hreg : ∀ t : Bool, Reg t)
    {P₀' P₁' : ℝ → ℝ} (hf : ContDiff ℝ ∞ P₀') (hg : ContDiff ℝ ∞ P₁')
    (hp : neckProfile false = P₀') (hq : neckProfile true = P₁')
    {r₀ r₁ η₀ η₁ : ℝ} (s₀ : (atProfile hf) r₀ η₀) (s₁ : (atProfile hg) r₁ η₁)
    (h₀ : RetainedProfileRegular hQ W hf p s b s₀ δ)
    (h₁ : RetainedProfileRegular hQ W hg p s b s₁ δ)
    {F : Type} [Field F] [CharP F 2] (f : E → Fˣ)
    [Fintype (End false)] [Fintype (Finish false)]
    [∀ i o, Fintype ((zeroF false) i o)] [∀ i o, Fintype ((zeroG false) i o)]
    [Fintype (profileEnd P₀')] [DecidableEq (profileEnd P₀')]
    [Fintype (profileEnd P₁')] [DecidableEq (profileEnd P₁')]
    [∀ x y : profileEnd P₀', Fintype ((cylOrbits hf s₀) x y)]
    [∀ x y : profileEnd P₁', Fintype ((cylOrbits hg s₁) x y)]
    {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (e : A ≃ₗ[F] (profileEnd P₀' → F)) (g : B ≃ₗ[F] (profileEnd P₁' → F))
    (D₀ : A →ₗ[F] A) (D₁ : B →ₗ[F] B)
    (he' : ∀ z, e (D₀ z) = (cylOp hf s₀ P₀' f F) (e z))
    (hg' : ∀ z, g (D₁ z) = (cylOp hg s₁ P₁' f F) (g z)) :
    let E₀ := e.trans (relab false hp F).symm
    let E₁ := (g.trans (relab true hq F).symm).trans (cb F).symm
    let inclusion := E₁.symm.toLinearMap.comp ((opI false f).comp E₀.toLinearMap)
    let projection := E₀.symm.toLinearMap.comp ((opP false f).comp E₁.toLinearMap)
    (∀ x, D₁ (inclusion x) = inclusion (D₀ x)) ∧
    (∀ y, D₀ (projection y) = projection (D₁ y)) := by
  classical
  subst P₀' P₁'
  let X := relab false rfl F
  let Y := relab true rfl F
  let _ : Fintype (End true) := Fintype.ofEquiv _ eb
  let _ : ∀ i o, Fintype ((oneD false s₀) i o) := fun i o ↦
    (inferInstance : Fintype ((cylOrbits hf s₀) ((toCyl false rfl) i) ((toCyl false rfl) o)))
  let _ : ∀ i o, Fintype ((oneD true s₁) i o) := fun i o ↦
    (inferInstance : Fintype ((cylOrbits hg s₁) ((toCyl true rfl) i) ((toCyl true rfl) o)))
  have ha (x : End false → F) : X ((opD false s₀ f) x) =
      (cylOp hf s₀ (neckProfile false) f F) (X x) :=
    compare_profile_differential hQ W s p b false hf rfl s₀ f x
  have hb (x : End true → F) : Y ((opD true s₁ f) x) =
      (cylOp hg s₁ (neckProfile true) f F) (Y x) :=
    compare_profile_differential hQ W s p b true hg rfl s₁ f x
  refine change_pair (e.trans X.symm) (g.trans Y.symm) D₀ D₁ (opD false s₀ f)
    (opD true s₁ f) ((cb F).toLinearMap.comp (opI false f))
    ((opP false f).comp (cb F).symm.toLinearMap) ?_ ?_
    (compare_two_profiles hQ W s p b K a δ ordinaryAxes H aL hPacket he S₀ hStage hreg
      s₀ s₁ h₀ h₁ f)
  · intro z
    apply X.injective
    change X (X.symm (e (D₀ z))) = X ((opD false s₀ f) (X.symm (e z)))
    rw [ha,X.apply_symm_apply,X.apply_symm_apply,he']
  · intro z
    apply Y.injective
    change Y (Y.symm (g (D₁ z))) = Y ((opD true s₁ f) (Y.symm (g z)))
    rw [hb,Y.apply_symm_apply,Y.apply_symm_apply,hg']

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
