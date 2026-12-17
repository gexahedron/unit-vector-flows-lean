module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingJointSection
public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointChart
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-!
# The selected moving native zero charts

Apply the local result to the original graph tracks and retained solution.
It applies to each of the choices of the joint section at that solution.
The original native carrier allows restriction to the half-line and to
overlaps while retaining the complete native point.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise JainFirst.Unconditional.RelativeHomotopyChartCover
open JainFirst.Pairwise.NativeRelativeContinuationUniversal
open JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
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
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance movingLocalZerosStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingLocalZerosStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

private local instance movingLocalZerosStateNeckNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × ℝ) :=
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
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingLocalZerosTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingLocalZerosTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

variable {δ : ℝ} (hδ : 0 < δ)
  (outgoing : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
  (incoming : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)

include hδ outgoing incoming in
/-- The selected chart has a jointly open native domain containing the
given solution. Both directions use the same actual data and weight. -/
theorem moving_joint_local_zeros
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ) :
    P.reference.JointZeroChart Kplus.family Kminus.family bplus bminus p₀ P.sectionMap := by
  have hlo (c : ChordInterval) :
      range (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)) =
        cobordismFixedBoundaryLower (profile WB forward 0 c) K₀ := by
    rw [lowerEmbedding_range]
    have hprofile : profile WB forward 0 chordStart = profile WB forward 0 c := by
      simp only [profile, compactClock_zero]
    rw [hprofile, originalMovedLower]
  have hω := (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨hSmooth,_,hD,_,_,_,hCore,hZero,hWeak⟩ := P.properties
  exact P.reference.jointZeroChart Kplus.family Kminus.family bplus bminus p₀
    hω P.sectionMap P.stateDerivative hSmooth.continuousOn hD
    (fun x hx q hq ↦ (hCore x hx q hq).2) hZero hWeak P.stateFredholm hδ
    input.property.2.2.1 output.property.2.2.1
    (fun q v ↦ movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
      outgoing incoming Kplus Kminus bplus bminus q.1 q.2 v)
    hlo (upperEmbedding_isLagrangian edge hR s)
    (fun T ↦ ⟨jointLowerTrack G φ edge P₀ WB forward T,
      jointLowerTrack_hasGeometry G φ edge P₀ WB forward T⟩)

include hδ outgoing incoming in
/-- This is an original zero chart of the moving native carrier. In
particular OriginalZeroChart.restrictTime and OriginalZeroChart.overlap
act on this same neighbourhood and the supplied section. -/
theorem moving_original_zero_chart
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ) :
    let family := fun q : Parameter ↦
      translatedData Kplus.family Kminus.family bplus bminus q.1 q.2
    let lo := fun q : Parameter ↦ lowerTrack G edge hRef Up hUp WB a forward q.1
    let hi := fun (_ : Parameter) (_ : ChordInterval) ↦ (upperBrane edge hR s).support
    let read := fun x : StripW1p δ P.reference.planes 4 × Parameter ↦
      (relativeMovingTube WB forward P.reference.tube p₀.1 x.2.1).map x.1
    ∃ (N : Set (StripW1p δ P.reference.planes 4 × Parameter)),
      (0,p₀) ∈ N ∧ N ⊆ P.reference.tube.region ×ˢ movingNeckNeighborhood p₀.1 ∧
      ∃ C : OriginalZeroChart (nativeTime family lo hi input.val output.val)
          (nativeParameter family lo hi input.val output.val)
          (nativeMap family lo hi input.val output.val) P.sectionMap read N,
        ∀ z, z.val = (p₀,u.map) → z ∈ C.nativeDomain := by
  intro family lo hi read
  obtain ⟨N,O,hN,h0,hSub,hO,hCentre,e,he⟩ :=
    moving_joint_local_zeros hQ W s p b Kplus Kminus bplus bminus p₀ u hδ outgoing incoming P
  obtain ⟨C,hC⟩ := exists_originalZeroChart_of_open_map_space
    (read := read) hN hO e he
  refine ⟨N,h0,hSub,C,fun z hz ↦ ?_⟩
  rw [hC]
  exact show z.val ∈ O from hz.symm ▸ hCentre

end JainFirst.Unconditional.RelativeContinuationFredholm
