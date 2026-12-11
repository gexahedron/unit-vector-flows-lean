module

public import JainFirst.Pairwise.NativePrescribedTransportCompletedOperator
public import JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
import all JainFirst.Unconditional.ContinuationEndJets.Interfaces
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Application

/-!
# The retained compact endpoint operator in the prescribed breaking frame

For the actual selected compact member, the original endpoint chart and
represented state supply surjectivity to one initially constructed retained
packet. The supplied negative or positive compact-frame package fixes Tu
independently. This file uses that literal certified transport and the full
physical-map equality to move the same packet's completed operator to Tu.

The target operator's Fredholmness and surjectivity are conclusions. Its
index is the index of the same source P.linearization; no index-one or
translation-kernel theorem is inferred. The original phase is not replaced.
The retained-target and prescribed-gauge ancestors remain separately
compiler-pending. This source is not a whole sliced-inverse attachment.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Analysis
open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget
open JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex
open JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Pairwise.GraphTrace
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationNearbyCoordinates
open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Unconditional.ContinuationWeight
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalEndData.Boundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance prescribedEndpointFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Use the original finite-feature normed structures. -/
private local instance prescribedEndpointJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance prescribedEndpointJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance prescribedEndpointStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (planes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

section OriginalPacket

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Fibre" => Dart Edge → R²
local notation "FeatureJet" => CompactReadoutJet (Dart Edge)
local notation "Coefficient" => ((Fibre × Fibre × Fibre) →L[ℝ] Fibre)

/-- Casting a certified transport along equality of the physical map
retains its actual ambient matrix. No two independent transports are
identified. -/
private theorem prescribedTransport_cast
    {A : StripData (sphereProductForm (Dart Edge))}
    {L₀ L₁ : Set Target} {γ : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates A L₀ L₁ γ Z}
    (flow : ChordRotationFlow coordinates)
    {m n : C(Square, Target)} (h : m = n)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC m) d))
    (hTu : ∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (coordinates.straightC m) d) (Tu d).matrix) :
    let Tn : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC n) d) :=
      h ▸ Tu
    (∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (coordinates.straightC n) d) (Tn d).matrix) ∧
    (flow.prescribedPhysicalRotationField n Tn).ambientFrame.matrix =
      (flow.prescribedPhysicalRotationField m Tu).ambientFrame.matrix ∧
    (∀ q v, ((flow.prescribedPhysicalRotationField n Tn).ambientFrame.frame q v : Fibre) =
      ((flow.prescribedPhysicalRotationField m Tu).ambientFrame.frame q v : Fibre)) := by
  subst n
  exact ⟨hTu, rfl, fun _ _ ↦ rfl⟩

/-- A single retained packet, including its restricted realization and
literal source operator, together with the completed operator in the
given physical transport. The physical matrix on the right is that of
the prescribed Tu, not an independently chosen endpoint frame. -/
def RetainedPrescribedAutonomousOperatorAt
    (low high : BraneData (sphereProductModel (Dart Edge)) Target)
    {A B : StripData (sphereProductForm (Dart Edge))}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (δ : ℝ)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {γ : C(ChordInterval, Target)}
    {coordinates : ChordFlowCoordinates A L₀ L₁ γ Z}
    (flow : ChordRotationFlow coordinates)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC u.map) d)) :
    Prop :=
  ∃ (j₀ : SmoothEmbedding low.model (sphereProductModel (Dart Edge)) ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model (sphereProductModel (Dart Edge)) ∞ high.carrier Target)
    (v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0, c) j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (r : ℝ) (hr : 0 < r) (hrP : r ≤ P.reference.tube.radius)
    (hPhysical : v.map = u.map),
    let T₀ := P.reference.tube.withSmallerRadius r hr hrP
    let G : FeatureJet × Fibre → Fibre →L[ℝ] Fibre := fun x ↦ P.principal ((0, c), x)
    let F₀ : FeatureJet × Fibre → Fibre := fun x ↦ P.zeroth ((0, c), x)
    let hG := (contDiffOn_coeff_freeze (0, c) P.principal_smooth).mono
      (prod_mono le_rfl (ball_subset_ball hrP))
    let hF := (contDiffOn_coeff_freeze (0, c) P.zeroth_smooth).mono
      (prod_mono le_rfl (ball_subset_ball hrP))
    let Tv : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC v.map) d) :=
      hPhysical.symm ▸ Tu
    let F := (flow.prescribedPhysicalRotationField v.map Tv).ambientFrame
    let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ v.map F.frame v.atLower v.atUpper
    selectedCompactRelativeData Qf Qr bf br 0 c = ContinuationData.ofStripData A ∧
    cobordismFixedBoundary_embeddingBrane j₀ = low ∧
    cobordismFixedBoundary_embeddingBrane j₁ = high ∧
    (T₀.spatialSectionChart P.reference.background P.reference.backgroundDomain
      P.reference.backgroundDomain_open G F₀ hG hF A input output).SectionRealized
        A input output low high ∧
    T₀.map 0 = u.map ∧
    T₀.spatialLinearization P.reference.background P.reference.backgroundDomain
      P.reference.backgroundDomain_open G F₀ hG hF = P.linearization ∧
    P.linearization.IsFredholm ∧
    Surjective P.linearization ∧
    ContinuationStripFullEndJets v δ ∧
    F.matrix = (flow.prescribedPhysicalRotationField u.map Tu).ambientFrame.matrix ∧
    ∃ (M : Lp Coefficient ∞ μStrip)
      (S : SpatialStripTube (sphereProductModel (Dart Edge)) (M := Target) δ Q)
      (forward : StripFibreMap P.reference.planes Q)
      (reverse : StripFibreMap Q P.reference.planes)
      (e : StripW1p δ P.reference.planes 4 ≃L[ℝ] StripW1p δ Q 4)
      (t : StripLp (E := Fibre) 4 ≃L[ℝ] StripLp (E := Fibre) 4),
      let N := forward.transportedSymbol reverse M
      stripJetOperator δ P.reference.planes 4 M = P.linearization ∧
      (∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
        M z j = P.reference.tube.shiftedPairFirstJet A
          (fun _ : Point ↦ (0 : Fibre)) z j) ∧
      S.map 0 = u.map ∧
      (∀ z v₀ (h0 : (0 : Fibre) ∈ ball 0 S.radius),
        ((S.tube_frame z 0 h0).symm v₀ : Fibre) =
          ((flow.prescribedPhysicalRotationField u.map Tu).ambientFrame.frame
            (stripParameter z.1, chordParameter z.2) v₀ : Fibre)) ∧
      (∀ b s, S.map b (chordStart, s) = output s ∧
        S.map b (chordFinish, s) = input s) ∧
      (∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈ range j₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁) ∧
      forward.toFun = ambientFrameChange g.ambientFrame F ∧
      reverse.toFun = ambientFrameChange F g.ambientFrame ∧
      e.toContinuousLinearMap = forward.sourceMap δ 4 ∧
      e.symm.toContinuousLinearMap = reverse.sourceMap δ 4 ∧
      t.toContinuousLinearMap = forward.targetMap 4 ∧
      t.symm.toContinuousLinearMap = reverse.targetMap 4 ∧
      (∀ z v₀, reverse.toFun z (forward.toFun z v₀) = v₀) ∧
      (∀ z v₀, forward.toFun z (reverse.toFun z v₀) = v₀) ∧
      (∀ᵐ z ∂μStrip, ∀ j : Fibre × Fibre × Fibre,
        N z j = S.shiftedPairFirstJet A (fun _ : Point ↦ (0 : Fibre)) z j) ∧
      stripJetOperator δ Q 4 N =
        t.toContinuousLinearMap.comp (P.linearization.comp e.symm.toContinuousLinearMap) ∧
      (stripJetOperator δ Q 4 N).IsFredholm ∧
      (stripJetOperator δ Q 4 N).index = P.linearization.index ∧
      Surjective (stripJetOperator δ Q 4 N)

/-- Use the original endpoint supplier to recover full jets for the
same physical map, then transport the same retained P to the given Tu.
Realization, Fredholmness and onto are predecessor properties of P;
public callers construct them from the original source chart below. -/
private theorem retainedPrescribedOperator_of_target
    (low high : BraneData (sphereProductModel (Dart Edge)) Target)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    {A B : StripData (sphereProductForm (Dart Edge))}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) {δ : ℝ} (hδ : 0 ≤ δ)
    (hEndpoint : EndpointEndJets A L₀ L₁ δ)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {γ : C(ChordInterval, Target)}
    {coordinates : ChordFlowCoordinates A L₀ L₁ γ Z}
    (flow : ChordRotationFlow coordinates)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC u.map) d))
    (hTu : ∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (coordinates.straightC u.map) d) (Tu d).matrix)
    (hTarget : RetainedAutonomousOntoTargetAt low high Qf Qr bf br c u δ) :
    RetainedPrescribedAutonomousOperatorAt low high Qf Qr bf br c u δ flow Tu := by
  obtain ⟨j₀, j₁, v, P, r, hr, hrP, hData, hLow, hHigh, hPhysical,
    ⟨g⟩, hReal, hCentre, hLinearization, hFred, hOnto⟩ := hTarget
  let Tv : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC v.map) d) :=
    hPhysical.symm ▸ Tu
  obtain ⟨hTv, hMatrix, hFrames⟩ := prescribedTransport_cast flow hPhysical.symm Tu hTu
  let v₀ : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val :=
    { map := u.map
      atOutput := u.atOutput
      atInput := u.atInput
      atLower := u.atLower
      atUpper := u.atUpper
      smooth := u.smooth
      equation := by
        rw [hData]
        exact u.toContinuation.equation
      finiteEnergy := by
        rw [hData]
        exact u.toContinuation.finiteEnergy }
  have hEnd₀ : ContinuationStripFullEndJets v₀ δ :=
    compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br (0, c) hEndpoint v₀
  have hEnd : ContinuationStripFullEndJets v δ := by
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, hPhysical, v₀] using hEnd₀
  obtain ⟨M, S, forward, reverse, e, t, hOriginal, hM, hS, hFrame,
    hEnds, hSides, hForward, hReverse, he, heInv, ht, htInv, hBA, hAB,
    hN, hFactor, hFredTransfer, hOntoTransfer⟩ :=
    exists_retainedCompact_prescribedTransport_operator P g hData flow Tv hTv hEnd hδ
  have hActualFrame (z : Point) (v₁ : Fibre) (h0 : (0 : Fibre) ∈ ball 0 S.radius) :
      ((S.tube_frame z 0 h0).symm v₁ : Fibre) =
        ((flow.prescribedPhysicalRotationField u.map Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2) v₁ : Fibre) := by
    exact (hFrame z v₁ h0).trans
      (hFrames (stripParameter z.1, chordParameter z.2) v₁)
  refine ⟨j₀, j₁, v, P, g, r, hr, hrP, hPhysical,
    hData, hLow, hHigh, hReal, hCentre, hLinearization, hFred, hOnto,
    hEnd, hMatrix, M, S, forward, reverse, e, t, hOriginal, hM,
    hS.trans hPhysical, hActualFrame, hEnds, hSides, hForward, hReverse,
    he, heInv, ht, htInv, hBA, hAB, hN, hFactor,
    (hFredTransfer hFred).1, (hFredTransfer hFred).2, hOntoTransfer.mpr hOnto⟩

end OriginalPacket

section SelectedCompact

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The negative compact breaking uses the original selected autonomous
member, chart C/state x and its actual prescribed Tu. All target
Fredholm/onto facts are derived for one retained P and then transported. -/
theorem NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_operator
    (edge : E) {R₀ : ℝ} {hR₀ : 0 < R₀} [Fact (R₀ < 1 / 8)]
    {a : D → Vec3} {U : Set Target}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
      (manuscriptUpper hR₀ edge) (manuscriptUpper_compatible hR₀ edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData (sphereProductForm D)}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR₀ (Fact.out (p := R₀ < 1 / 8)) edge
      (Q.data p i) i}
    (u : Strip (Q.data p i) input output)
    (C : StripSectionChart (Q.data p i) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (Q.data p i) input output Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i))
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    {K : ContinuationData (sphereProductForm D)}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) Target}
    {wInput : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).support input.val Z}
    {w : ContinuationStrip K lower upper wInput input.val}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u) :
    RetainedPrescribedAutonomousOperatorAt Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
      Qf Qr bf br c u δ T.flow T.spliced.Tu := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).carrier :=
    (nativeTraceEndStageBrane_valid hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).1
  obtain ⟨gap, hGap⟩ := hSpec p
  have hδ : 0 ≤ δ := (hGap i input).1.1.le
  exact retainedPrescribedOperator_of_target Vertex
    (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
    Qf Qr bf br c u hδ (selectedCompactEndpointEndJets G φ edge hRate p i)
    T.flow T.spliced.Tu T.spliced.Tu_certified
    (exists_selectedCompactAutonomousRetainedOntoTarget G φ edge hSpec hRate p i
      Qf Qr bf br c u C x hC hx hMap hZero hOnto)

/-- The positive breaking uses the same construction at the other literal
chord anchor. The original component and its Tu remain unchanged. -/
theorem PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_operator
    (edge : E) {R₀ : ℝ} {hR₀ : 0 < R₀} [Fact (R₀ < 1 / 8)]
    {a : D → Vec3} {U : Set Target}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
      (manuscriptUpper hR₀ edge) (manuscriptUpper_compatible hR₀ edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData (sphereProductForm D)}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR₀ (Fact.out (p := R₀ < 1 / 8)) edge
      (Q.data p i) i}
    (u : Strip (Q.data p i) input output)
    (C : StripSectionChart (Q.data p i) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (Q.data p i) input output Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i))
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    {K : ContinuationData (sphereProductForm D)}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) Target}
    {wOutput : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).support output.val Z}
    {w : ContinuationStrip K lower upper output.val wOutput}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u) :
    RetainedPrescribedAutonomousOperatorAt Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
      Qf Qr bf br c u δ T.flow T.spliced.Tu := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).carrier :=
    (nativeTraceEndStageBrane_valid hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).1
  obtain ⟨gap, hGap⟩ := hSpec p
  have hδ : 0 ≤ δ := (hGap i input).1.1.le
  exact retainedPrescribedOperator_of_target Vertex
    (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
    Qf Qr bf br c u hδ (selectedCompactEndpointEndJets G φ edge hRate p i)
    T.flow T.spliced.Tu T.spliced.Tu_certified
    (exists_selectedCompactAutonomousRetainedOntoTarget G φ edge hSpec hRate p i
      Qf Qr bf br c u C x hC hx hMap hZero hOnto)

end SelectedCompact

end JainFirst.Unconditional.ContinuationBreakingFrames
