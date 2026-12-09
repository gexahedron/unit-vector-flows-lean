module

public import JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessMoving
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper

/-!
# The original labelled class on every required continuation fibre

This attaches the existing native radial-homotopy construction to the complete
`PaperContinuation` carrier. Every one of its nine constructors is covered,
including both selected moving directions and the empty ordinary stage.

The original compact problems use `ContinuationStrip.polygonClass`. The moving
problem uses the exact installed `retainedK_coefficientClass`, with its existing
lower-label inclusion and original upper support. The parameter, full chords,
native map, datum, weight and retained regularity witnesses are unchanged.

The only geometric input to the final attachment is `PaperFamilyRegular` at
the already selected member. Local constancy is proved on its entire native
fibre, so restricting to the original index-one fibre requires no new analytic
index formula, smaller weight, regular selection or class comparison.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationClassLocalConstancy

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
open JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local instance mainSphereDim : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance mainSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance mainSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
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
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Λ" => HilbertParameters
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)

/-- The literal original labelled class is locally constant on all full
native fibres of each required paper problem, in the original map topology.
The moving branch is the installed common-label class, not an auxiliary
fixed-brane replacement of its original equation or boundary tracks. -/
def PaperClassLocallyConstant
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (c : Λ) : Prop :=
  match problem with
  | .ordinary Pminus Pplus s comparison =>
      ∀ (input : mixedStageChord G (Pplus.data s) s)
        (output : mixedStageChord G (Pminus.data s) s),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c) (fun _ ↦ G.vertexConstraint)
            (fun _ ↦ edgeStage s) input.val output.val ↦ u.polygonClass)
  | .compactPhysical i comparison =>
      ∀ (input output : nativeTraceEndFamilyChord G hR small edge (Physical i) i),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c) (fun _ ↦ G.vertexConstraint)
            (fun _ ↦ (Y i).support) input.val output.val ↦ u.polygonClass)
  | .compactFinal i comparison =>
      ∀ (input output : HamiltonianChord (Final i)
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c)
            (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint)
            (fun _ ↦ (Y i).support) input.val output.val ↦ u.polygonClass)
  | .ordinaryToIncoming P s comparison =>
      ∀ (input : nativeTraceEndFamilyChord G hR small edge (Physical (s, false)) (s, false))
        (output : mixedStageChord G (P.data s) s),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c) (fun _ ↦ G.vertexConstraint)
            (fun _ ↦ (Y (s, false)).support) input.val output.val ↦ u.polygonClass)
  | .incomingToOrdinary P s comparison =>
      ∀ (input : mixedStageChord G (P.data s) s)
        (output : nativeTraceEndFamilyChord G hR small edge (Physical (s, false)) (s, false)),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c) (fun _ ↦ G.vertexConstraint)
            (fun _ ↦ (Y (s, false)).support) input.val output.val ↦ u.polygonClass)
  | .selectedCompact pminus pplus i comparison =>
      ∀ (input : nativeTraceEndFamilyChord G hR small edge (Q.data pplus i) i)
        (output : nativeTraceEndFamilyChord G hR small edge (Q.data pminus i) i),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c) (fun _ ↦ G.vertexConstraint)
            (fun _ ↦ (Y i).support) input.val output.val ↦ u.polygonClass)
  | .ordinaryToSelectedIncoming P s p comparison =>
      ∀ (input : nativeTraceEndFamilyChord G hR small edge (Q.data p (s, false)) (s, false))
        (output : mixedStageChord G (P.data s) s),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c) (fun _ ↦ G.vertexConstraint)
            (fun _ ↦ (Y (s, false)).support) input.val output.val ↦ u.polygonClass)
  | .selectedIncomingToOrdinary P s p comparison =>
      ∀ (input : mixedStageChord G (P.data s) s)
        (output : nativeTraceEndFamilyChord G hR small edge (Q.data p (s, false)) (s, false)),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c) (fun _ ↦ G.vertexConstraint)
            (fun _ ↦ (Y (s, false)).support) input.val output.val ↦ u.polygonClass)
  | .selectedMoving s _ p b forward comparison =>
      ∀ (input : HamiltonianChord (retainedData hQ W p s b)
          (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
            chordFinish)
          (CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
        (output : HamiltonianChord (retainedData hQ W p s b)
          (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
            chordStart)
          (CylindricalGraphBraneAttachment.upperBrane edge hR s).support),
        NativeClassLocallyConstant
          (fun u : ContinuationStrip (comparison.family.data c)
            (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
            (fun _ ↦ (CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
            input.val output.val ↦ retainedK_coefficientClass hQ W comparison c u)

local notation "Point" => ℝ × ℝ
local notation "CompactFibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "CompactAmbient" => Dart E → Vec3
local notation "CompactFeature" => ℝ × CobordismFixedBoundaryFeatures CompactFibre CompactAmbient
local notation "CompactJet" => CompactFeature × (Point →L[ℝ] CompactFeature)

local instance compactJetProper : ProperSpace CompactJet := by
  let _ : FiniteDimensional ℝ (CompactFibre →L[ℝ] CompactAmbient) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ CompactFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CompactFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ CompactJet

local notation "RD" => RemainingDart edge
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "MovingFibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "MovingAmbient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MovingBase" => CobordismFixedBoundaryFeatures MovingFibre MovingAmbient
local notation "MovingFeature" => Point × (ℝ × MovingBase)
local notation "MovingJet" => MovingFeature × (Point →L[ℝ] MovingFeature)

local instance movingBaseNormedGroup : NormedAddCommGroup MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingBaseNormedSpace : NormedSpace ℝ MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingFeatureNormedSpace : NormedSpace ℝ MovingFeature := Prod.normedSpace
local instance movingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] MovingFeature) := by
  let _ : SMulCommClass ℝ ℝ MovingFeature := smulCommClass_self ℝ MovingFeature
  exact ContinuousLinearMap.toNormedSpace
local instance movingJetNormedSpace : NormedSpace ℝ MovingJet := Prod.normedSpace
local instance movingJetProper : ProperSpace MovingJet := by
  let _ : FiniteDimensional ℝ (MovingFibre →L[ℝ] MovingAmbient) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MovingFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MovingFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MovingJet

/-- The complete original action: attach local constancy to all nine
required problems at their same retained regular member. Every original
full chord pair and every native strip is included, before restriction
to the index-one fibre. No endpoint, member, datum, chart or weight is chosen. -/
theorem paperClassLocallyConstant_of_same_regularMember
    (problem : PaperContinuation hQ W ordinaryAxes F aL) {δ : ℝ} {c : Λ}
    (hRegular : PaperFamilyRegular hQ W ordinaryAxes F aL problem δ c) :
    PaperClassLocallyConstant hQ W ordinaryAxes F aL problem c := by
  cases problem with
  | ordinary Pminus Pplus s comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | compactPhysical i comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | compactFinal i comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | ordinaryToIncoming P s comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | incomingToOrdinary P s comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | selectedCompact pminus pplus i comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | ordinaryToSelectedIncoming P s p comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | selectedIncomingToOrdinary P s p comparison =>
      exact fun input output ↦ fixedPair_polygonClass_locallyConstant (hRegular input output)
  | selectedMoving s he p b forward comparison =>
      intro input output
      apply nativeClassLocallyConstant_of_neighborhoods
      intro u
      exact exists_retainedK_coefficientClass_neighborhood_of_regularAt hQ W s p b comparison c u
        (hRegular input output u)

/-- Simultaneous local constancy uses the identical common parameter
already retained by the regularity selector. No second choice is made. -/
theorem same_selected_parameter_has_localConstant_classes
    {ι : Type} (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {δ : ℝ} {c : Λ}
    (hSelected : ∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) :
    ∀ i, PaperClassLocallyConstant hQ W ordinaryAxes F aL (problems i) c :=
  fun i ↦ paperClassLocallyConstant_of_same_regularMember hQ W ordinaryAxes F aL
    (problems i) (hSelected i)

end JainFirst.Unconditional.ContinuationClassLocalConstancy
