module
import all JainFirst.Unconditional.MovingEndCoverage.NativeRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery
public import JainFirst.Unconditional.MovingTotalHomotopy.Smooth

public import JainFirst.Unconditional.MovingCompositionCoverage.Branch
public import JainFirst.Unconditional.MovingCompositionCoverage.Compare
public import JainFirst.Unconditional.MovingCompositionCoverage.Exhaust
public import JainFirst.Unconditional.MovingCompositionCoverage.Density
public import JainFirst.Unconditional.MovingEndInverse.ReadFar
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationSelection
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Unconditional.MovingCompositionFrames.Retained

/-! Recover the chosen composition correction with its unmodified map, full ends and finite physical energy. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open MeasureTheory
open scoped ENNReal
open JainFirst.Private.OriginalCompositionHeldSingleRestoration
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Validation.CompositionHeldInput

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 14000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "J" => (Bool ⊕ DartR)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance movingTotalPairNativeTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingTotalPairNativeTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)


local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes


local notation "RoundTrack" d:max => lowerTrack G edge hRef Up hUp WB axes d
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "Jlow" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Jup" => upperEmbedding edge hR s
local notation "Jet" => (F × (Point →L[ℝ] F))

local instance movingTotalPairNativeBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingTotalPairNativeJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)
local notation "Pairs" d:max => RigidPairs hQ W s p b K a δ d
local notation "Reg" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
set_option quotPrecheck false
local notation "High" => (upperBrane edge hR s).support
local notation "S₀" => JainFirst.Floer.closedStrip
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)
local notation "Problem" d:max c:max T:max => translatedData (K d).family (K (!d)).family
  (a d) (a (!d)) T c
local notation "Middle" j:max => sphereCoords ((j).1.val chordStart)
local notation "Left" j:max => (j).2.2.2.1.val.map
local notation "Right" j:max => (j).2.2.2.2.val.map

local instance movingTotalPairNativeL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Pairwise.NativeSelectedContinuationSection
open Module

variable {d : Bool} {c : Λ × Λ} {j : RigidPairs hQ W s p b K a δ d}
  (Z : MovingFrames hQ W s p b K a δ d c j)


open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Pairwise.NativeRelativeContinuation

local notation "u₁" => j.2.2.2.1.val
local notation "u₂" => j.2.2.2.2.val
local notation "solution" t:max => ContinuationStrip (Problem d c t) ((RoundTrack d) t)
  (fun _ ↦ High) j.2.2.1.val j.2.1.val
local notation "dataAt" => (fun t ↦ Problem d c t)
local notation "extraAt" => fullPaths hQ W s p b


open JainFirst.Unconditional.MovingTotalHomotopy
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
  JainFirst.Unconditional.ContinuationFiniteEnergy
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Native.StripAnalysis

theorem MovingFrames.anchor
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)

    (hδ : 0 ≤ δ) :
    ∀ᶠ T in atTop, MemLp (fun z : Point ↦
      fderiv ℝ (incl ∘ stripMap (Z.preglue T)) z (1,0)) 2 ν := by
  obtain ⟨ψ,Q₀,Q₁,_,_,_,_,hg⟩ := Z.splice
  have outgoing := hPacket.2.2.2.2.2.1 s
  have incoming := hPacket.2.2.2.2.2.2.1 s he
  have h₁ := selectedContinuation_fullEndJets_of_retainedRates
    hQ W s p b outgoing incoming (K d) (a d) (input := j.1) (output := j.2.1) j.2.2.2.1.val
  have h₂ := selectedContinuation_fullEndJets_of_retainedRates
    hQ W s p b outgoing incoming (K (!d)) (a (!d)) (input := j.2.2.1)
    (output := nextStart hQ W s p b d j.1) j.2.2.2.2.val
  filter_upwards [hg,eventually_ge_atTop Z.start] with T ht hT
  have hs : ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Z.preglue T)) S₀ := by
    let S := Z.equation T hT
    rw [← S.centre_map]
    exact S.tube.map_smooth_on_core S.tube.zero_mem_core
  apply signed_preglue_longitudinal_two (δ := δ) u₁ u₂ hδ h₁ h₂
    j.2.1.property.2.2.1 j.2.2.1.property.2.2.1 _ hs T (-T) 1 1
  · intro z hz h
    exact (ht.1 hz).trans (JainFirst.StripGluing.chartPreglue_left _ _ _ h)
  intro z hz h
  have hh := (ht.1 hz).trans (JainFirst.StripGluing.chartPreglue_right _ _ _ h)
  simp only [sub_eq_add_neg,Prod.neg_mk,neg_zero] at hh
  exact hh

theorem MovingFrames.corrected_native
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)

    (hδ : 0 < δ) (q : Z.CorrectionTail) :
    ∀ᶠ T in atTop, ∀ h : q.start ≤ T, ∃ u : solution T, u.map = q.read T h := by
  filter_upwards [Z.anchor hQ W s p b K a δ ordinaryAxes H aL hPacket he hδ.le]
    with T ha h
  let S := Z.equation T (q.start_le.trans h)
  let x := q.state T h
  have hm := (q.capture T h).2.1
  have hx : x ∈ S.tube.region := (q.capture T h).1.1
  have hz : S.sectionMap x = 0 := (q.capture T h).1.2.1
  have hω : (NativeCylindricalEdgeFirst.edgeForm DartR).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic DartR)).isNondegenerate
  have hEq := equation_of_smooth_zero S hω hδ.le hx hz hm.smooth
  have hL2 := framedSection_physicalLongitudinal_memLp_two S hδ x hx hm.smooth ha
  have hEnergy := ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at
    (Problem d c T) incl fullAmbientNormalize isOpen_ambientSphereOpen
    contMDiffOn_fullAmbientNormalize (by
      rintro _ ⟨y,rfl⟩
      exact inclusion_mem_ambientSphereOpen y)
    fullAmbientNormalize_inclusion (|T| + 2) (by positivity)
    (moving_structure_at_boundedLength (K d).family (K (!d)).family (a d) (a (!d)) T c)
    (S.tube.map x) hm.smooth hEq hL2
  exact ⟨⟨S.tube.map x,fun t ↦ (hm.ends t).1,fun t ↦ (hm.ends t).2,
    fun t ↦ (hm.boundary t).1,fun t ↦ (hm.boundary t).2,hm.smooth,hEq,hEnergy⟩,rfl⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
