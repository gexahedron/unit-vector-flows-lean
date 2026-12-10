module

public import JainFirst.Unconditional.ContinuationLocalFullness.Recovery
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper

/-!
# Local fullness for every retained paper continuation problem

The nine constructors below are the original `PaperContinuation` carrier.
Each clause uses the stored family, its actual boundary tracks and branes,
and the complete original input and output chord paths. The selected
parameter and original weight are supplied once and never changed.

This is the local-fullness deduction from the named original inputs:
continuity, injectivity, and index one in an actual retained regularity
witness of the same recovery map. It does not construct those inputs.
`retainedCorrections_localFullness` separately identifies the image with
the literal maps of the retained frames and their already supplied states.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationLocalFullness

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
open JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section FixedFibre

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

/-- The exact local-fullness deduction on one original full-endpoint fibre.
An arbitrary ray is allowed, so this applies without alteration to every
member of the complete already selected breaking carrier. -/
def FixedFibreLocalFullness
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) (a : HilbertParameters) : Prop :=
  ∀ (N : ℝ) (u : Ioi N → ContinuationStrip (family.data a) lower upper input output),
    Continuous (fun r ↦ (u r).map) → Injective (fun r ↦ (u r).map) →
    ∀ hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r)),
      IsOpenEmbedding (indexOneRay u hIndex)

/-- A fixed continuation family has local fullness whenever its original
recovery inputs hold; the actual one-dimensional native charts are proved
in `RealCoordinate`, rather than assumed in this statement. -/
theorem fixedFibre_localFullness
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) (a : HilbertParameters) :
    FixedFibreLocalFullness (Z := Z) family δ lower upper lowerBrane upperBrane input output a := by
  intro N u hContinuous hInjective hIndex
  exact indexOneRay_isOpenEmbedding u hContinuous hInjective hIndex

end FixedFibre

section OriginalPaper

local instance paperSphereDimension : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance paperSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance paperSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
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
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "CompactFibre" => Dart E → R²
local notation "CompactAmbient" => Dart E → Vec3
local notation "CompactFeature" => ℝ × CobordismFixedBoundaryFeatures CompactFibre CompactAmbient
local notation "CompactJet" => CompactFeature × (Point →L[ℝ] CompactFeature)

local instance paperCompactJetProper : ProperSpace CompactJet := by
  let _ : FiniteDimensional ℝ (CompactFibre →L[ℝ] CompactAmbient) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ CompactFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CompactFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ CompactJet

local notation "RD" => RemainingDart edge
local notation "MovingFibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "MovingAmbient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MovingBase" => CobordismFixedBoundaryFeatures MovingFibre MovingAmbient
local notation "MovingFeature" => Point × (ℝ × MovingBase)
local notation "MovingJet" => MovingFeature × (Point →L[ℝ] MovingFeature)

local instance paperMovingBaseNormedGroup : NormedAddCommGroup MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance paperMovingBaseNormedSpace : NormedSpace ℝ MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance paperMovingFeatureNormedSpace : NormedSpace ℝ MovingFeature := Prod.normedSpace
local instance paperMovingFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] MovingFeature) := by
  let _ : SMulCommClass ℝ ℝ MovingFeature := smulCommClass_self ℝ MovingFeature
  exact ContinuousLinearMap.toNormedSpace
local instance paperMovingJetNormedSpace : NormedSpace ℝ MovingJet := Prod.normedSpace
local instance paperMovingJetProper : ProperSpace MovingJet := by
  let _ : FiniteDimensional ℝ (MovingFibre →L[ℝ] MovingAmbient) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MovingFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MovingFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MovingJet

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)

/-- Local fullness on every complete original chord fibre of the nine
stored continuation constructors. Both moving directions, the empty stage
and distinct selected compact endpoints retain their original data. -/
def PaperLocalFullness
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (δ : ℝ) (c : Λ) : Prop :=
  match problem with
  | .ordinary Pminus Pplus s comparison =>
      ∀ (input : mixedStageChord G (Pplus.data s) s)
        (output : mixedStageChord G (Pminus.data s) s),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s)
          (fun _ ↦ Vertex) (fun _ ↦ nativeStageBrane s) input.val output.val c
  | .compactPhysical i comparison =>
      ∀ (input output : nativeTraceEndFamilyChord G hR small edge (Physical i) i),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y i).support)
          (fun _ ↦ Vertex) (fun _ ↦ Y i) input.val output.val c
  | .compactFinal i comparison =>
      ∀ (input output : HamiltonianChord (Final i)
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
          (fun _ ↦ JainFirst.Unconditional.ContinuationWeight.chordFinalLowerBrane
            (Physical i) Vertex) (fun _ ↦ Y i)
          input.val output.val c
  | .ordinaryToIncoming P s comparison =>
      ∀ (input : nativeTraceEndFamilyChord G hR small edge (Physical (s, false)) (s, false))
        (output : mixedStageChord G (P.data s) s),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support)
          (fun _ ↦ Vertex) (fun _ ↦ Y (s, false)) input.val output.val c
  | .incomingToOrdinary P s comparison =>
      ∀ (input : mixedStageChord G (P.data s) s)
        (output : nativeTraceEndFamilyChord G hR small edge (Physical (s, false)) (s, false)),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support)
          (fun _ ↦ Vertex) (fun _ ↦ Y (s, false)) input.val output.val c
  | .selectedCompact pminus pplus i comparison =>
      ∀ (input : nativeTraceEndFamilyChord G hR small edge (Q.data pplus i) i)
        (output : nativeTraceEndFamilyChord G hR small edge (Q.data pminus i) i),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y i).support)
          (fun _ ↦ Vertex) (fun _ ↦ Y i) input.val output.val c
  | .ordinaryToSelectedIncoming P s p comparison =>
      ∀ (input : nativeTraceEndFamilyChord G hR small edge (Q.data p (s, false)) (s, false))
        (output : mixedStageChord G (P.data s) s),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support)
          (fun _ ↦ Vertex) (fun _ ↦ Y (s, false)) input.val output.val c
  | .selectedIncomingToOrdinary P s p comparison =>
      ∀ (input : mixedStageChord G (P.data s) s)
        (output : nativeTraceEndFamilyChord G hR small edge (Q.data p (s, false)) (s, false)),
        FixedFibreLocalFullness (Z := CompactJet) comparison.family δ
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y (s, false)).support)
          (fun _ ↦ Vertex) (fun _ ↦ Y (s, false)) input.val output.val c
  | .selectedMoving s _ p b forward comparison =>
      ∀ (input : HamiltonianChord (retainedData hQ W p s b)
          (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
          (CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
        (output : HamiltonianChord (retainedData hQ W p s b)
          (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
          (CylindricalGraphBraneAttachment.upperBrane edge hR s).support),
        FixedFibreLocalFullness (Z := MovingJet) comparison.family δ
          (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
          (fun _ ↦ (CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
          (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
            hRef Up hUp WB forward)
          (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val c

/-- All nine original paper constructors satisfy the full local-fullness
deduction at the caller's unchanged parameter and weight. Their actual
coherent correction, continuity, injectivity and index witnesses remain
exactly the inputs named by the original action. -/
theorem paper_localFullness
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (δ : ℝ) (c : Λ) :
    PaperLocalFullness hQ W ordinaryAxes F aL problem δ c := by
  cases problem <;> intro input output <;> exact fixedFibre_localFullness _ _ _ _ _ _ _ _ _

end OriginalPaper

end JainFirst.Unconditional.ContinuationLocalFullness
