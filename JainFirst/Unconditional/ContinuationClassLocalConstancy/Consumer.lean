module

public import JainFirst.Unconditional.ContinuationClassLocalConstancy.Main

/-!
# Independent consumers of the original continuation-class action

The first consumer uses the Fredholm index of the actual represented state in
the retained native atlas. Its carrier retains every clause of the original
regularity witness. It introduces no chart-independent index formula: the
class theorem holds on the whole native fibre before this restriction.

The paper consumer calls the existing common-parameter theorem once and keeps
that same parameter, its regularity and its class constancy together. The
moving consumer reads the literal installed class and the original full ends.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local instance consumerFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section OriginalIndex

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
  (lower upper : ChordInterval → Set M)
  (lowerBrane upperBrane : ChordInterval → BraneData I M)
  (input output : C(ChordInterval, M)) (c : HilbertParameters)

/-- Index one in an actual retained regularity witness. Every original
represented-state clause is kept, including the same derivative and its
comparison to the centre derivative. No independent index is substituted. -/
def HasRetainedIndexOneWitness
    (u : ContinuationStrip (family.data c) lower upper input output) : Prop :=
  ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
    ∃ x : StripW1p δ C.planes 4,
      (x, c) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = u.map ∧
      C.sectionMap (x, c) = 0 ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x).IsFredholm ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x).index = C.stateLinearization.index ∧
      Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x) ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x).index = 1

variable {family δ lowerBrane upperBrane input output c}

/-- The literal original polygon class on the index-one subspace of the
same native fixed-pair fibre, with both complete chord paths unchanged. -/
theorem original_fixedPair_indexOne_fibre {low high : Set M}
    (hRegular : ∀ u : ContinuationStrip (family.data c)
      (fun _ ↦ low) (fun _ ↦ high) input output,
      NativeRegularAt (Z := Z) family δ (fun _ ↦ low) (fun _ ↦ high)
        lowerBrane upperBrane input output (c, u.map)) :
    letI := nativeTopology (family.data c) (fun _ ↦ low) (fun _ ↦ high) input output
    IsLocallyConstant fun u :
      {u : ContinuationStrip (family.data c) (fun _ ↦ low) (fun _ ↦ high) input output //
        HasRetainedIndexOneWitness (Z := Z) family δ (fun _ ↦ low) (fun _ ↦ high)
          lowerBrane upperBrane input output c u} ↦ u.val.polygonClass := by
  exact nativeClassLocallyConstant_restrict (fixedPair_polygonClass_locallyConstant hRegular) _

end OriginalIndex

section Paper

local instance consumerSphereDimension : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance consumerSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance consumerSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => HilbertParameters

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)

/-- The existing original selector supplies one parameter, and that exact
parameter simultaneously retains regularity and local class constancy for
every problem fixed in advance. No extra regularity premise is added. -/
theorem exists_original_regular_parameter_with_class_constancy
    {ι : Type} [Countable ι] {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {B : Set Λ} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ c ∈ B, (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperClassLocallyConstant hQ W ordinaryAxes F aL (problems i) c) := by
  obtain ⟨c, hc, hRegular⟩ := exists_oneParameter_for_paperContinuations_mem_open
    hQ W ordinaryAxes F aL hWeight problems hB hne
  exact ⟨c, hc, hRegular,
    same_selected_parameter_has_localConstant_classes hQ W ordinaryAxes F aL problems hRegular⟩

local notation "Target" => JainFirst.Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge
local notation "RD" => RemainingDart edge
local notation "MovingModel" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "MovingFibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "MovingAmbient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MovingBase" => CobordismFixedBoundaryFeatures MovingFibre MovingAmbient
local notation "MovingFeature" => Point × (ℝ × MovingBase)
local notation "MovingJet" => MovingFeature × (Point →L[ℝ] MovingFeature)

local instance consumerMovingBaseNormedGroup : NormedAddCommGroup MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance consumerMovingBaseNormedSpace : NormedSpace ℝ MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance consumerMovingFeatureNormedSpace : NormedSpace ℝ MovingFeature := Prod.normedSpace
local instance consumerMovingFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] MovingFeature) := by
  let _ : SMulCommClass ℝ ℝ MovingFeature := smulCommClass_self ℝ MovingFeature
  exact ContinuousLinearMap.toNormedSpace
local instance consumerMovingJetNormedSpace : NormedSpace ℝ MovingJet := Prod.normedSpace
local instance consumerMovingJetProper : ProperSpace MovingJet := by
  let _ : FiniteDimensional ℝ (MovingFibre →L[ℝ] MovingAmbient) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MovingFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MovingFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MovingJet

variable (s : Finset E) (he : edge ∉ s) (p b : Λ) {forward : Bool}
  (K : NativeCylindricalSelectedComparison.Family G φ edge
    (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a
    (retainedData hQ W p s b) forward)
  {δ : ℝ} {c : Λ}

local notation "Low" => NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef Up hUp WB a forward
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support
  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s)

/-- The original installed moving class is locally constant after the
index-one restriction of its actual retained native atlas. Both directions,
the original datum and parameter, and full endpoint paths are explicit. -/
theorem original_selected_moving_indexOne_fibre
    (hRegular : PaperFamilyRegular hQ W ordinaryAxes F aL
      (.selectedMoving s he p b forward K) δ c)
    (input : HamiltonianChord (retainedData hQ W p s b) (Low chordFinish) High)
    (output : HamiltonianChord (retainedData hQ W p s b) (Low chordStart) High) :
    letI : TopologicalSpace
      (ContinuationStrip (K.family.data c) Low (fun _ ↦ High) input.val output.val) :=
      nativeTopology (I := MovingModel) (M := Target)
        (K.family.data c) Low (fun _ ↦ High) input.val output.val
    IsLocallyConstant fun u :
      {u : ContinuationStrip (K.family.data c) Low (fun _ ↦ High) input.val output.val //
        HasRetainedIndexOneWitness (Z := MovingJet) K.family δ Low (fun _ ↦ High)
          (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
            hRef Up hUp WB forward)
          (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val c u} ↦
      retainedK_coefficientClass hQ W K c u.val := by
  have hClass := paperClassLocallyConstant_of_same_regularMember hQ W ordinaryAxes F aL
    (.selectedMoving s he p b forward K) hRegular
  exact nativeClassLocallyConstant_restrict (hClass input output) _

/-- Reading the installed moving coefficient class retains the exact
original compactified map, both full end paths and the physical density. -/
theorem original_selected_moving_full_readback
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (K.family.data c) Low (fun _ ↦ High) input output) :
    (retainedK_coefficientView hQ W K c u).map = u.map ∧
      (∀ t, (retainedK_coefficientView hQ W K c u).map (chordStart, t) = output t ∧
        (retainedK_coefficientView hQ W K c u).map (chordFinish, t) = input t) ∧
      continuationDensity (K.family.data c) (retainedK_coefficientView hQ W K c u).map =
        continuationDensity (K.family.data c) u.map := by
  have hMap := retainedK_coefficientView_map hQ W K c u
  exact And.intro hMap (And.intro
    (fun t : ChordInterval ↦ And.intro
      ((retainedK_coefficientView hQ W K c u).atOutput t)
      ((retainedK_coefficientView hQ W K c u).atInput t))
    (congrArg (fun v : C(ChordInterval × ChordInterval, Target) ↦
      continuationDensity (K.family.data c) v) hMap))

end Paper

end JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer
