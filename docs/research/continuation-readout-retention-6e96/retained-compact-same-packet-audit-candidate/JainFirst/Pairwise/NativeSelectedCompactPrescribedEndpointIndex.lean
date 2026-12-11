module

public import JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator
public import JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.NativeInterface.V2.Application

/-!
# Index and physical translation in the original prescribed compact frame

One tuple is unpacked from the existing prescribed endpoint operator
supplier. Its original P, g, complete chords, full embedding branes,
weight and prescribed Tu are retained. Original quotient isolation and
nonstationarity give index one for that P; the tuple's exact completed
factorization then gives index one for its actual prescribed operator.

The nonzero kernel vector is the existing source physical translation
sent through the same completed source equivalence. Its complete weighted
raw jet is identified with the actual physical translation in Tu. The
within-derivative representative is smooth up to the strip boundary, and
local equality on the open strip supplies every derivative slot.

The original paper phase is not selected or changed here. The two
geometric inputs added to the older operator caller are nonstationarity
and isolation of the original quotient point. No target index, kernel,
Fredholmness, phase inverse or nearby-zero realization is assumed.
All research ancestors remain separately uncompiled.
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
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae
  stripFibreJetField_stripJet)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance prescribedEndpointIndexFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Use the original finite-feature normed structures. -/
private local instance prescribedEndpointIndexJetNormedSpace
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

private local instance prescribedEndpointIndexJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance prescribedEndpointIndexStateNormedSpace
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

/-- The coordinate representative of the physical translation is
unchanged by the literal equality cast of the prescribed transport.
This does not compare independently chosen packets or frames. -/
private theorem prescribedPhysicalTranslation_cast
    {A : StripData (sphereProductForm (Dart Edge))}
    {L₀ L₁ : Set Target} {γ : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates A L₀ L₁ γ Z}
    (flow : ChordRotationFlow coordinates)
    {m n : C(Square, Target)} (h : m = n)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC m) d)) :
    (fun z : Point ↦
      ((flow.prescribedPhysicalRotationField n (h ▸ Tu)).ambientFrame.frame
        (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) (sphereProductModel (Dart Edge))
          (stripMap n) z (1, 0))) =
    (fun z : Point ↦
      ((flow.prescribedPhysicalRotationField m Tu).ambientFrame.frame
        (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) (sphereProductModel (Dart Edge))
          (stripMap m) z (1, 0))) := by
  subst n
  rfl

/-- The complete original prescribed-operator tuple, strengthened with
the index and rank of that same source and target, and with the full raw
physical translation kernel in both frames. -/
def RetainedPrescribedAutonomousIndexAt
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
        orbit ≠ 0 ∧ (stripJetOperator δ Q 4 N) orbit = 0

/-- Strengthen one retained endpoint tuple. The source index is derived
from actual quotient isolation, then transported by its existing exact
completed equivalences. The raw target translation uses the full product
rule and a genuine smooth within-derivative representative near each
interior point; it is not inferred from equality of value slots. -/
private theorem retainedPrescribedIndex_of_operator
    (low high : BraneData (sphereProductModel (Dart Edge)) Target)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLowValid : low.Valid (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate)
    (hHighValid : high.Valid (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate)
    {A B : StripData (sphereProductForm (Dart Edge))}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
    (hLowSupport : low.support = L₀) (hHighSupport : high.support = L₁)
    (u : Strip A input output) {δ : ℝ} (hδ : 0 < δ)
    (hu : u.Nonstationary)
    (hIso : IsOpen ({stripPoint A input output ⟨u, hu⟩} : Set (StripModuli input output)))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {γ : C(ChordInterval, Target)}
    {coordinates : ChordFlowCoordinates A L₀ L₁ γ Z}
    (flow : ChordRotationFlow coordinates)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC u.map) d))
    (hOperator : RetainedPrescribedAutonomousOperatorAt low high Qf Qr bf br c u δ flow Tu) :
    RetainedPrescribedAutonomousIndexAt low high Qf Qr bf br c u δ flow Tu := by
  obtain ⟨j₀, j₁, v, P, g, r, hr, hrP, hPhysical,
    hData, hLow, hHigh, hReal, hCentre, hLinearization, hFred, hOnto,
    hEnd, hMatrix, M, S, forward, reverse, e, t, hOriginal, hM,
    hS, hFrame, hEnds, hSides, hForward, hReverse, he, heInv, ht, htInv,
    hBA, hAB, hN, hFactor, hTargetFred, hTargetIndex, hTargetOnto⟩ := hOperator
  have hValid₀ :
      (cobordismFixedBoundary_embeddingBrane j₀).Valid
        (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate := by
    rw [hLow]
    exact hLowValid
  have hValid₁ :
      (cobordismFixedBoundary_embeddingBrane j₁).Valid
        (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate := by
    rw [hHigh]
    exact hHighValid
  have hLag₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      low.model j₀ := hValid₀.2.1
  have hLag₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      high.model j₁ := hValid₁.2.1
  have hLower : range j₀ ⊆ L₀ := by
    have hEq : range j₀ = L₀ := by
      change (cobordismFixedBoundary_embeddingBrane j₀).support = L₀
      rw [hLow, hLowSupport]
    exact hEq.le
  have hUpper : range j₁ ⊆ L₁ := by
    have hEq : range j₁ = L₁ := by
      change (cobordismFixedBoundary_embeddingBrane j₁).support = L₁
      rw [hHigh, hHighSupport]
    exact hEq.le
  obtain ⟨hSourceIndex, hSourceRank⟩ :=
    P.index_one_of_isolated_autonomous g hData hLag₀ hLag₁ hLower hUpper
      hδ u hPhysical hu hEnd hFred hOnto hIso
  obtain ⟨orbit₀, _slice, hRaw, hNonzero, _, hKernel⟩ :=
    P.exists_actualWeightedTranslationKernel g hData u hPhysical hu hEnd
  let Tv : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC v.map) d) :=
    hPhysical.symm ▸ Tu
  let F := (flow.prescribedPhysicalRotationField v.map Tv).ambientFrame
  let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ v.map F.frame v.atLower v.atUpper
  let N := forward.transportedSymbol reverse M
  let orbit : StripW1p δ Q 4 := e orbit₀
  have hTargetOne : (stripJetOperator δ Q 4 N).index = 1 :=
    hTargetIndex.trans hSourceIndex
  have hTargetRank : Module.finrank ℝ (stripJetOperator δ Q 4 N).ker = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq
      (stripJetOperator δ Q 4 N) hTargetOnto).2 (by simpa using hTargetOne)
  have hTargetNonzero : orbit ≠ 0 := by
    intro hz
    apply hNonzero
    apply e.injective
    simpa only [map_zero] using hz
  have hTargetKernel : (stripJetOperator δ Q 4 N) orbit = 0 := by
    rw [hFactor]
    change t (P.linearization (e.symm (e orbit₀))) = 0
    rw [ContinuousLinearEquiv.symm_apply_apply, hKernel, map_zero]
  let ξ := cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame
  let ξfree (z : Point) : Fibre :=
    (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
      (mfderiv 𝓘(ℝ, Point) (sphereProductModel (Dart Edge)) (stripMap v.map) z (1, 0))
  let ζ (z : Point) : Fibre :=
    ((flow.prescribedPhysicalRotationField u.map Tu).ambientFrame.frame
      (stripParameter z.1, chordParameter z.2)).symm
      (mfderiv 𝓘(ℝ, Point) (sphereProductModel (Dart Edge)) (stripMap u.map) z (1, 0))
  have hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_longitudinalField
      (cobordismFixedBoundary_sphereProductInclusion (Dart Edge))
      v.map g.ambientFrame v.smooth
  have hCast : (fun z : Point ↦
      (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) (sphereProductModel (Dart Edge)) (stripMap v.map) z (1, 0))) = ζ :=
    prescribedPhysicalTranslation_cast flow hPhysical.symm Tu
  have heOrbit : e orbit₀ = forward.sourceMap δ 4 orbit₀ := by
    change e.toContinuousLinearMap orbit₀ = _
    rw [he]
  have hRawMap : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
      fun z ↦ stripFibreJetField forward.toFun z (orbit₀.val z) := by
    change ((e orbit₀).val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip] _
    rw [heOrbit]
    exact stripFibreFieldTransport_ae forward.toFun forward.smooth forward.jetBound
      δ P.reference.planes Q forward.mapsPlanes 4 orbit₀
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hRawTarget : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
      stripJet δ ζ := by
    filter_upwards [hRawMap, hRaw, ae_restrict_mem hopen.measurableSet] with z hz hj hs
    rw [hz, hj]
    have hNear : ξfree =ᶠ[𝓝 z] ξ := by
      filter_upwards [hopen.mem_nhds hs] with q hq
      exact (cobordismFixedBoundary_longitudinalField_eq_open
        v.map g.ambientFrame.frame hq).symm
    have hJet : stripJet δ ξfree z = stripJet δ ξ z := by
      rw [stripJet, stripJet, hNear.self_of_nhds, hNear.fderivWithin_eq_of_nhds]
    change stripFibreJetField forward.toFun z (stripJet δ ξfree z) = stripJet δ ζ z
    rw [hJet, stripFibreJetField_stripJet forward.toFun forward.smooth δ hξ hs]
    have hTargetNear : (fun q ↦ forward.toFun q (ξ q)) =ᶠ[𝓝 z] ζ := by
      filter_upwards [hopen.mem_nhds hs] with q hq
      change forward.toFun q (cobordismFixedBoundary_longitudinalField v.map
        g.ambientFrame.frame q) = ζ q
      rw [cobordismFixedBoundary_longitudinalField_eq_open
        v.map g.ambientFrame.frame hq, hForward, ambientFrameChange_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      exact congrFun hCast q
    rw [stripJet, stripJet, hTargetNear.self_of_nhds,
      hTargetNear.fderivWithin_eq_of_nhds]
  refine ⟨j₀, j₁, v, P, g, r, hr, hrP, hPhysical,
    hData, hLow, hHigh, hReal, hCentre, hLinearization, hFred, hOnto,
    hEnd, hMatrix, M, S, forward, reverse, e, t, hOriginal, hM,
    hS, hFrame, hEnds, hSides, hForward, hReverse, he, heInv, ht, htInv,
    hBA, hAB, hN, hFactor, hTargetFred, hTargetIndex, hTargetOnto,
    hSourceIndex, hSourceRank, hTargetOne, hTargetRank,
    orbit₀, orbit, rfl, hRaw, hNonzero, hKernel, hRawTarget, hTargetNonzero, hTargetKernel⟩

end OriginalPacket

section SelectedCompact

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The negative compact endpoint has index one and a nonzero actual
translation kernel in its literal prescribed transport. Quotient
isolation and nonstationarity are properties of the original strip;
the source packet and all completed transport data are chosen once. -/
theorem NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_index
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
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u) :
    RetainedPrescribedAutonomousIndexAt Vertex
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
  have hδ : 0 < δ := (hGap i input).1.1
  exact retainedPrescribedIndex_of_operator Vertex
    (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
    (Floer.V4.graphBranes_valid G φ _)
    (nativeTraceEndStageBrane_valid hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
    Qf Qr bf br c (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    u hδ hu hIso T.flow T.spliced.Tu
    (NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_operator
      G φ edge hSpec hRate p i Qf Qr bf br c u C x hC hx hMap hZero hOnto T)

/-- The positive compact endpoint has index one and a nonzero actual
translation kernel in its literal prescribed transport. Quotient
isolation and nonstationarity are properties of the original strip;
the source packet and all completed transport data are chosen once. -/
theorem PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_index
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
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u) :
    RetainedPrescribedAutonomousIndexAt Vertex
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
  have hδ : 0 < δ := (hGap i input).1.1
  exact retainedPrescribedIndex_of_operator Vertex
    (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
    (Floer.V4.graphBranes_valid G φ _)
    (nativeTraceEndStageBrane_valid hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
    Qf Qr bf br c (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    u hδ hu hIso T.flow T.spliced.Tu
    (PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_operator
      G φ edge hSpec hRate p i Qf Qr bf br c u C x hC hx hMap hZero hOnto T)

end SelectedCompact

end JainFirst.Unconditional.ContinuationBreakingFrames
