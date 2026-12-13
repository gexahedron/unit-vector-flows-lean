module
public import JainFirst.Unconditional.MovingTotalHomotopy.ChosenPair
public import JainFirst.Unconditional.MovingTotalHomotopy.Screen
public import JainFirst.Unconditional.MovingTotalHomotopy.Ready
public import JainFirst.Unconditional.MovingTotalHomotopy.TwoSides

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

/-! Use the exact map of the given end tail as a curve in the original fixed-parameter fibre. -/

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

local instance movingTotalArrivesFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance movingTotalArrivesRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance movingTotalArrivesAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance movingTotalArrivesSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance movingTotalArrivesTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingTotalArrivesSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance movingTotalArrivesFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTotalArrivesFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTotalArrivesFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingTotalArrivesFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingTotalArrivesFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingTotalArrivesFeatureJetProper : ProperSpace Jet := by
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
local notation "screens" i:max o:max => Screens hQ W s p b K a c i o
local notation "LoAt" d:max => lowerEmbedding G φ edge P₀ (LoReg d)
local notation "HiAt" => upperEmbedding edge hR s
local notation "frm" d:max t:max => EndFamilyAt WB d (LoAt d) HiAt LowerFibre t δ
  (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) c
local notation "ready" d:max t:max => EndFamilyAt.Ready hQ W s p b (K d) (K (!d)) (a d) (a (!d)) t δ c
local notation "realTail" d:max t:max => EndTail.Realized WB d (LoAt d) HiAt LowerFibre t δ
  (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) c

def Arrives {d : Bool} (i o : End d) (g : ℝ → FibreAt d i o)
    (b' : Bool) (t : ℝ) (w u : C(Square,Target)) : Prop :=
  (∀ᶠ R in atTop, 0 < readTime (g R)) ∧ Tendsto (times g) atTop (𝓝 t) ∧
  Follows (points g) b' w u ∧ UniqueCluster (positiveAt d i o) g ∧
  (screens i o) g b' t w u

local notation "arrives" i:max o:max => Arrives hQ W s p b K a δ c i o

theorem choose_signed (hδ : 0 ≤ δ) {d : Bool} {i o x y : End d}
    {f' g' : C(Square,Target)} {U : ℝ → C(Square,Target)} {κ : ℝ → ℝ}
    {t k : ℝ} {w : C(Square,Target)} {u : Strip Datum x y} {b' : Bool}
    {X : (frm d t) f' g' U κ}
    (h : (ready d t) u X b' k i o w) :
    ∃ g, (arrives i o) g b' t w u.map := by
  obtain ⟨_,_,_,q,hq⟩ := h
  have hh : ∃ g : ℝ → FibreAt d i o, (realTail d t) q (times g) (points g) := by
    refine late_choice (P := fun R (z : FibreAt d i o) ↦ ∃ h : q.start ≤ R, readTime z =
      EndTail.length WB d (LoAt d) HiAt LowerFibre t δ (K d).family (K (!d)).family
        (a d) (a (!d)) c q R h ∧ readMap z =
      EndTail.read WB d (LoAt d) HiAt LowerFibre t δ (K d).family (K (!d)).family
        (a d) (a (!d)) c q R h) ?_
    filter_upwards [hq.1,eventually_ge_atTop q.start] with R hn hr
    obtain ⟨v,hv⟩ := hn hr
    exact ⟨(member d i o) _ v,hr,rfl,hv⟩
  obtain ⟨g,hg⟩ := hh
  have ht := q.time_limit WB d (LoAt d) HiAt LowerFibre t δ (K d).family (K (!d)).family
    (a d) (a (!d)) c hg
  have hp := q.positive_length WB d (LoAt d) HiAt LowerFibre t δ (K d).family (K (!d)).family
    (a d) (a (!d)) c hg
  have hf := hq.2.1.close (q.close WB d (LoAt d) HiAt LowerFibre t δ (K d).family
    (K (!d)).family (a d) (a (!d)) c hδ hg)
  refine ⟨g,hp,ht,hf,?_,?_⟩
  · refine hq.2.2.2 (γ := g)
      (frozen_time_continuous hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c i o)
      (frozen_map_continuous hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c i o)
      (fun _ _ ↦ frozen_ext hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c
        (i := i) (o := o)) ?_ hg hf
    intro z hz
    refine ⟨hz.1,?_⟩
    obtain ⟨_,v,rfl⟩ := point_of_frozen hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c
      (i := i) (o := o) z
    exact ⟨v,rfl⟩
  intro T hT ht' v l hl hc ha hb B
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  filter_upwards [hq.2.2.1 T hT ht' v l hl hc ha hb (max B N)] with n hn
  obtain ⟨R,hR,_,hr,hr'⟩ := hn
  obtain ⟨_,hg₁,hg₂⟩ := hN R (max_le_iff.mp hR).2
  exact ⟨R,(max_le_iff.mp hR).1,frozen_ext hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c
    (i := i) (o := o) (hg₁.trans hr) (hg₂.trans hr')⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
