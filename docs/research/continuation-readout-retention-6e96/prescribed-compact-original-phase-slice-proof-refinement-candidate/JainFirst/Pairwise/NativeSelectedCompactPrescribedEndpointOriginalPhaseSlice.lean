module

public import JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase
public import JainFirst.Native.StripAnalysis.SliceIndex
public import TauCeti.Analysis.Fredholm.Basic
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Inverting the prescribed endpoint derivative on its original phase slice

The original phase attachment is used once for each sign. Its same
retained packet, prescribed transport, completed operator and physical
translation supply the normalized-kernel restriction theorem already
in production. The restriction has index zero and remains onto, hence
is a continuous linear equivalence.

The returned inverse has exact range equal to the original phase
kernel. Its correction formula subtracts the same normalized physical
translation, and its bound uses the norm of this actual slice inverse.
All earlier geometric witnesses and the original nonlinear physical
translation derivative are returned unchanged.

This is the endpoint slice at shift zero. It does not identify a
current-neck cut/patched column, discard its weight-density factors,
assert a full nonlinear Frechet derivative on arbitrary completed
states, or provide a uniform inverse bound over a family. The input
phase is the fixed paper phase, never the auxiliary phase used in the
index argument. All pending research ancestors still require compilation.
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
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Unconditional.ContinuationPhaseNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance prescribedEndpointPhaseSliceFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Use the original finite-feature normed structures. -/
private local instance prescribedEndpointPhaseSliceJetNormedSpace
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

private local instance prescribedEndpointPhaseSliceJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance prescribedEndpointPhaseSliceStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (planes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

/-- The production normalized-kernel restriction theorem applies to
the already supplied operator and phase. Index one and surjectivity
make this exact restriction a continuous linear equivalence. -/
private theorem exists_inverse_on_originalPhase
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (orbit : X)
    (hNorm : phase orbit = 1) (hKernel : D orbit = 0)
    (hFred : D.IsFredholm) (hOnto : Surjective D) (hIndex : D.index = 1) :
    ∃ (I : phase.ker ≃L[ℝ] Y) (R : Y →L[ℝ] X),
      I.toContinuousLinearMap = D.comp phase.ker.subtypeL ∧
      R = phase.ker.subtypeL.comp I.symm.toContinuousLinearMap ∧
      D.comp R = ContinuousLinearMap.id ℝ Y ∧
      R.range = phase.ker ∧
      InjOn D (phase.ker : Set X) ∧
      (∀ z, R (D z) = z - phase z • orbit) ∧
      (∀ y, ‖R y‖ ≤ ‖I.symm.toContinuousLinearMap‖ * ‖y‖) := by
  obtain ⟨hSlice, hOntoSlice⟩ :=
    stripIndexRealization_of_normalized_kernel D phase orbit hNorm hKernel hFred
  rcases hSlice with ⟨_, _, _, _, hSliceFred, hSliceIndex, _⟩
  have hZero : (D.comp phase.ker.subtypeL).index = 0 := by
    simpa only [hIndex, sub_self] using hSliceIndex
  have hBij := (D.comp phase.ker.subtypeL).bijective_of_surjective_of_index_eq_zero
    hSliceFred.finite_ker (hOntoSlice hOnto) hZero
  obtain ⟨I, hI⟩ :=
    (ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective).2
      ⟨hSliceFred, hBij⟩
  change I.toContinuousLinearMap = D.comp phase.ker.subtypeL at hI
  let R : Y →L[ℝ] X := phase.ker.subtypeL.comp I.symm.toContinuousLinearMap
  have hIApply (z : phase.ker) : I z = D z := by
    change I.toContinuousLinearMap z = (D.comp phase.ker.subtypeL) z
    rw [hI]
  have hR (y : Y) : D (R y) = y := by
    change D (I.symm y : X) = y
    exact (hIApply (I.symm y)).symm.trans (I.apply_symm_apply y)
  have hInj : InjOn D (phase.ker : Set X) := by
    intro z hz z' hz' hEq
    have hEqI : I ⟨z, hz⟩ = I ⟨z', hz'⟩ :=
      (hIApply ⟨z, hz⟩).trans (hEq.trans (hIApply ⟨z', hz'⟩).symm)
    exact congrArg Subtype.val (I.injective hEqI)
  have hRange : R.range = phase.ker := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact (I.symm y).property
    · intro hz
      refine ⟨D z, ?_⟩
      exact hInj (I.symm (D z)).property hz (hR (D z))
  have hProjection (z : X) : R (D z) = z - phase z • orbit := by
    apply hInj
    · exact (I.symm (D z)).property
    · change phase (z - phase z • orbit) = 0
      simp only [map_sub, map_smul, hNorm, smul_eq_mul, mul_one, sub_self]
    · rw [hR, map_sub, map_smul, hKernel, smul_zero, sub_zero]
  refine ⟨I, R, hI, rfl, ?_, hRange, hInj, hProjection, ?_⟩
  · ext y
    exact hR y
  · intro y
    change ‖I.symm y‖ ≤ ‖I.symm.toContinuousLinearMap‖ * ‖y‖
    exact I.symm.toContinuousLinearMap.le_opNorm y

section OriginalPacket

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Fibre" => Dart Edge → R²
local notation "FeatureJet" => CompactReadoutJet (Dart Edge)
local notation "Coefficient" => ((Fibre × Fibre × Fibre) →L[ℝ] Fibre)

/-- The complete retained original-phase tuple, with its actual
completed endpoint slice equivalence and inverse appended. -/
def RetainedPrescribedAutonomousOriginalPhaseSliceAt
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
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC u.map) d))
    (phase : (planes : Bool → ℝ → Submodule ℝ Fibre) →
      StripW1p δ planes 4 →L[ℝ] ℝ) : Prop :=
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
      Surjective (stripJetOperator δ Q 4 N) ∧
      P.linearization.index = 1 ∧
      Module.finrank ℝ P.linearization.ker = 1 ∧
      (stripJetOperator δ Q 4 N).index = 1 ∧
      Module.finrank ℝ (stripJetOperator δ Q 4 N).ker = 1 ∧
      ∃ (orbit₀ : StripW1p δ P.reference.planes 4) (orbit : StripW1p δ Q 4),
        orbit = e orbit₀ ∧
        ((orbit₀.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
          stripJet δ (fun z ↦
            (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
              (mfderiv 𝓘(ℝ, Point) (sphereProductModel (Dart Edge))
                (stripMap v.map) z (1, 0)))) ∧
        orbit₀ ≠ 0 ∧ P.linearization orbit₀ = 0 ∧
        ((orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
          stripJet δ (fun z ↦
            ((flow.prescribedPhysicalRotationField u.map Tu).ambientFrame.frame
              (stripParameter z.1, chordParameter z.2)).symm
              (mfderiv 𝓘(ℝ, Point) (sphereProductModel (Dart Edge))
                (stripMap u.map) z (1, 0)))) ∧
        orbit ≠ 0 ∧ (stripJetOperator δ Q 4 N) orbit = 0 ∧
        phase Q orbit = 1 ∧
        ∃ (I : (phase Q).ker ≃L[ℝ] StripLp (E := Fibre) 4)
          (R : StripLp (E := Fibre) 4 →L[ℝ] StripW1p δ Q 4),
          I.toContinuousLinearMap =
            (stripJetOperator δ Q 4 N).comp (phase Q).ker.subtypeL ∧
          R = (phase Q).ker.subtypeL.comp I.symm.toContinuousLinearMap ∧
          (stripJetOperator δ Q 4 N).comp R =
            ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4) ∧
          R.range = (phase Q).ker ∧
          InjOn (stripJetOperator δ Q 4 N) ((phase Q).ker : Set (StripW1p δ Q 4)) ∧
          (∀ z, R ((stripJetOperator δ Q 4 N) z) = z - phase Q z • orbit) ∧
          (∀ y, ‖R y‖ ≤ ‖I.symm.toContinuousLinearMap‖ * ‖y‖)

end OriginalPacket

section SelectedCompact

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The original negative endpoint derivative restricted to the
kernel of the fixed original physical phase is a continuous linear
equivalence. Every witness of the preceding tuple is retained. -/
theorem NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhaseSlice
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
    (hu : u.Nonstationary)
    (hIso : IsOpen ({stripPoint (Q.data p i) input output ⟨u, hu⟩} :
      Set (StripModuli input output)))
    {K : ContinuationData (sphereProductForm D)}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) Target}
    {wInput : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).support input.val Z}
    {w : ContinuationStrip K lower upper wInput input.val}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (phase : NegativeCompactPhase T) :
    ∃ hδ : 0 ≤ δ,
      RetainedPrescribedAutonomousOriginalPhaseSliceAt Vertex
        (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
        Qf Qr bf br c u δ T.flow T.spliced.Tu
        (fun planes ↦ phase.phase.functional (planes := planes)
          hδ 0 phase.prescribedEndpointComparison) ∧
      HasDerivAt (fun a : ℝ ↦ phase.phase.phase
        (physicalTranslate (-a) (physicalReadback u.map))) 1 0 := by
  obtain ⟨hδ, hRetained, hPhysicalPhase⟩ :=
    NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhase
      G φ edge hSpec hRate p i Qf Qr bf br c u C x hC hx hMap hZero hOnto hu hIso T phase
  rcases hRetained with ⟨j₀, j₁, v, P, g, r, hr, hrP, hPhysical,
    hData, hLow, hHigh, hReal, hCentre, hLinearization, hFred, hOnto,
    hEnd, hMatrix, M, S, forward, reverse, e, t, hOriginal, hM,
    hS, hFrame, hEnds, hSides, hForward, hReverse, he, heInv, ht, htInv,
    hBA, hAB, hN, hFactor, hTargetFred, hTargetIndex, hTargetOnto,
    hSourceIndex, hSourceRank, hTargetOne, hTargetRank,
    orbit₀, orbit, hOrbit, hRaw, hNonzero, hKernel,
    hRawTarget, hTargetNonzero, hTargetKernel, hPhase⟩
  refine ⟨hδ, ?_, hPhysicalPhase⟩
  refine ⟨j₀, j₁, v, P, g, r, hr, hrP, hPhysical,
    hData, hLow, hHigh, hReal, hCentre, hLinearization, hFred, hOnto,
    hEnd, hMatrix, M, S, forward, reverse, e, t, hOriginal, hM,
    hS, hFrame, hEnds, hSides, hForward, hReverse, he, heInv, ht, htInv,
    hBA, hAB, hN, hFactor, hTargetFred, hTargetIndex, hTargetOnto,
    hSourceIndex, hSourceRank, hTargetOne, hTargetRank,
    orbit₀, orbit, hOrbit, hRaw, hNonzero, hKernel,
    hRawTarget, hTargetNonzero, hTargetKernel, hPhase, ?_⟩
  exact exists_inverse_on_originalPhase _ _ orbit hPhase hTargetKernel
    hTargetFred hTargetOnto hTargetOne

/-- The original positive endpoint derivative restricted to the
kernel of the fixed original physical phase is a continuous linear
equivalence. Every witness of the preceding tuple is retained. -/
theorem PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhaseSlice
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
    (hu : u.Nonstationary)
    (hIso : IsOpen ({stripPoint (Q.data p i) input output ⟨u, hu⟩} :
      Set (StripModuli input output)))
    {K : ContinuationData (sphereProductForm D)}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) Target}
    {wOutput : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).support output.val Z}
    {w : ContinuationStrip K lower upper output.val wOutput}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (phase : PositiveCompactPhase T) :
    ∃ hδ : 0 ≤ δ,
      RetainedPrescribedAutonomousOriginalPhaseSliceAt Vertex
        (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
        Qf Qr bf br c u δ T.flow T.spliced.Tu
        (fun planes ↦ phase.phase.functional (planes := planes)
          hδ 0 phase.prescribedEndpointComparison) ∧
      HasDerivAt (fun a : ℝ ↦ phase.phase.phase
        (physicalTranslate (-a) (physicalReadback u.map))) 1 0 := by
  obtain ⟨hδ, hRetained, hPhysicalPhase⟩ :=
    PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhase
      G φ edge hSpec hRate p i Qf Qr bf br c u C x hC hx hMap hZero hOnto hu hIso T phase
  rcases hRetained with ⟨j₀, j₁, v, P, g, r, hr, hrP, hPhysical,
    hData, hLow, hHigh, hReal, hCentre, hLinearization, hFred, hOnto,
    hEnd, hMatrix, M, S, forward, reverse, e, t, hOriginal, hM,
    hS, hFrame, hEnds, hSides, hForward, hReverse, he, heInv, ht, htInv,
    hBA, hAB, hN, hFactor, hTargetFred, hTargetIndex, hTargetOnto,
    hSourceIndex, hSourceRank, hTargetOne, hTargetRank,
    orbit₀, orbit, hOrbit, hRaw, hNonzero, hKernel,
    hRawTarget, hTargetNonzero, hTargetKernel, hPhase⟩
  refine ⟨hδ, ?_, hPhysicalPhase⟩
  refine ⟨j₀, j₁, v, P, g, r, hr, hrP, hPhysical,
    hData, hLow, hHigh, hReal, hCentre, hLinearization, hFred, hOnto,
    hEnd, hMatrix, M, S, forward, reverse, e, t, hOriginal, hM,
    hS, hFrame, hEnds, hSides, hForward, hReverse, he, heInv, ht, htInv,
    hBA, hAB, hN, hFactor, hTargetFred, hTargetIndex, hTargetOnto,
    hSourceIndex, hSourceRank, hTargetOne, hTargetRank,
    orbit₀, orbit, hOrbit, hRaw, hNonzero, hKernel,
    hRawTarget, hTargetNonzero, hTargetKernel, hPhase, ?_⟩
  exact exists_inverse_on_originalPhase _ _ orbit hPhase hTargetKernel
    hTargetFred hTargetOnto hTargetOne

end SelectedCompact

end JainFirst.Unconditional.ContinuationBreakingFrames
