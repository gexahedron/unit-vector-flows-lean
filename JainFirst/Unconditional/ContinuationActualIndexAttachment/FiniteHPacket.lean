module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHStateIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeEndPackage

/-! Apply the nonnegative finite-neck state-index reduction to the actual selected
relative family at the original packet weight. The exact two selected comparison
families, parameters, full chords and relative directions determine the datum.
Its end jets and both spectral tests are derived from that same packet; they
are not caller-supplied analytic assumptions. Physical chart realization and
absolute Maslov calibration remain separate obligations. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 GraphTrace
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalGraph GraphCoefficients.NativeVertexSupport NativeCylindricalCommonWeightPicker
  NativeRelativeContinuationMoving NativeSelectedContinuationSection
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport
  JainFirst.Unconditional.ContinuationActualIndexAttachment
  JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {Ggraph : Graph V E} {φ : ∀ v, Fin 3 ≃ Ggraph.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {Uheight : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel (RemainingDart edge)))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RemainingDart edge → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RemainingDart edge → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "FeatureJet" => Feature × (Point →L[ℝ] Feature)
local notation "RawJet" => Fibre × Fibre × Fibre
local notation "Zcl" => Floer.closedStrip
local notation "mid" => stripTransportMidpoint
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm (RemainingDart edge)))

set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finiteHAttachmentTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finiteHAttachmentTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Qfamily : EndFamily hRef Up hUp axes Uheight}
  (hQ : EndMembers Ggraph φ edge hRef Up hUp hR axes Uheight Qfamily)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b

/-- The selected original packet supplies all finite-H endpoint jets and
spectral tests. The resulting packet belongs to the actual derivative of the
same supplied finite-neck physical section and retains its exact residual.
No alternate family, datum, chord, weight, frame or state is selected. -/
theorem finiteH_stateIndex_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (Hbase : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family Ggraph φ edge hRef Up hUp hR WB s axes A forward)
    (Ksecond : Family Ggraph φ edge hRef Up hUp hR WB s axes A (!forward))
    (bfirst bsecond : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord A
      (movingLowerTrack Ggraph edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack Ggraph edge hRef Up hUp WB axes forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    (hω : (ωE).IsNondegenerate) :
    let P := originalHeightData hRef Up hUp axes (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let j₀ := lowerEmbedding Ggraph φ edge P σ₀
    let j₁ := upperEmbedding edge hR s
    ∀ (cClock : C(ChordInterval, ℝ))
      (hc : ∀ z, cClock (stripParameter z) = continuationBoundedLength (T+1) z)
      (τ : C(Square, ℝ))
      (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
      (v : C(Square, Target))
      (hvRead : EqOn (stripMap v)
        (fun z ↦ (finiteNeckInverseGraph WB forward T (stripMap u.map) z).2) Zcl)
      (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
      (hj₀ : hω.IsLagrangianEmbedding ((𝓘(ℝ)).prod (nativeVertexModel V)) j₀)
      (hj₁ : hω.IsLagrangianEmbedding ((IT).prod (nativeStageModel (remainingActive edge s))) j₁)
      (hv₀ : ∀ z, v (z,chordStart) ∈ range j₀)
      (hv₁ : ∀ z, v (z,chordFinish) ∈ range j₁)
      (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
      {planes : Bool → ℝ → Submodule ℝ Fibre}
      (S : SpatialStripTube I (M := Target) δ planes) (hMap : S.map 0 = u.map)
      (hPlanes : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)
      (normalize : Ambient → Target) {Oa : Set Ambient} (hOa : IsOpen Oa)
      (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize Oa)
      (hiOa : MapsTo incl univ Oa) (hleft : LeftInverse normalize incl)
      (tag : HilbertParameters) (bg : Point →ᵇ FeatureJet) (U : Set FeatureJet)
      (hU : IsOpen U) (hBg : bg ∈ boundedCompositionDomain U),
    let D₀ := translatedData Kfirst.family Ksecond.family bfirst bsecond T c
    let f := clockedPhysicalFeature cClock τ (cobordismFixedBoundaryFeature incl v F.matrix)
    let χ := stripMap f
    let q := continuationPhysicalReadout WB C.smoothReadout
    let Ja := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
    let H : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := ωE) incl normalize D₀.hamiltonian (p.1.2,p.2)
    let G (p : FeatureJet × Fibre) := principal q (Prod.fst : Feature → Point) Ja (tag,p)
    let Z (p : FeatureJet × Fibre) := zeroth q (Prod.fst : Feature → Point) Ja H (tag,p)
    let Q (d b : Bool) : Submodule ℝ Fibre := if b = true then
      (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) I j₁ (hv₁ (face d)).choose).range.comap
        (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
      else (mfderiv ((𝓘(ℝ)).prod (nativeVertexModel V)) I j₀ (hv₀ (face d)).choose).range.comap
        (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
    let gain (d : Bool) := compactClock forward T (face d) *
      selectedPlanarProfileDerivative WB
        (planarGaugeMotion WB (-compactClock forward T (face d))
          (u.map (face d,chordStart))).1.1
    let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u.map a) :=
      ((F.frame a).trans ((planarGaugeDiffeomorph (D := RemainingDart edge) WB (τ a)).mfderivToContinuousLinearEquiv
        (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
    (∀ z ∈ Zcl, bg z = (χ z, fderivWithin ℝ χ Zcl z)) →
    U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q Oa →
    (∀ z ∈ Zcl, ∀ x ∈ ball (0 : Fibre) S.radius, q (χ z,x) = incl (S.tube (z,x))) →
    ∃ J : C(Square, AlmostComplexStructure Fibre),
      (∀ a, J a = (D₀.targetStructure (f a).1 (u.map a)).transport (E a).symm.toLinearEquiv) ∧
      ∃ (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
        (hZ : ContDiffOn ℝ ∞ Z (U ×ˢ ball (0 : Fibre) S.radius)),
        let Ψ := S.spatialSection bg U hU G Z hG hZ
        ∃ M₀ : Lp (RawJet →L[ℝ] Fibre) ∞ ν,
          ContDiffOn ℝ ∞ Ψ S.region ∧
          HasFDerivAt Ψ (stripJetOperator δ planes 4 M₀) 0 ∧
          fderiv ℝ Ψ 0 = stripJetOperator δ planes 4 M₀ ∧
          Nonempty (FiniteHNormalizedAnalyticPacket δ planes Q gain
            (hω.symplecticFormAt (v (mid,mid))) (J (mid,mid)) (fderiv ℝ Ψ 0)) ∧
          (∀ b ∈ S.core, Ψ b =ᵐ[ν] fun z ↦
            Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual D₀ (S.map b) z)) := by
  intro P σ₀ j₀ j₁ cClock hc τ hτ v hvRead F hRot hj₀ hj₁ hv₀ hv₁ C planes S hMap hPlanes
    normalize Oa hOa hN hiOa hleft tag bg U hU hBg
  let lo := lowerBrane Ggraph φ edge P (contDiff_movingProfile_at_boundary WB forward chordStart)
  let hi := upperBrane edge hR s
  obtain ⟨_hNeg,_hPos,hEndBranes,hEnds,hJets⟩ :=
    finiteTranslatedSelectedH_endPackage_of_originalPacketWeight_nonnegative hQ W s p b
      ordinaryAxes Hbase aL hPacket he Kfirst Ksecond bfirst bsecond hT c u
  obtain ⟨gIn,gOut,_hInMap,_hOutMap,hIn,hOut,_hInConst,_hOutConst,
    gapIn,gapOut,hAdIn,hAdOut,hSpecIn,hSpecOut⟩ := hEnds
  let g (d : Bool) : Chord A lo.support hi.support := if d then gIn else gOut
  let gap (d : Bool) := if d then gapIn else gapOut
  have hChord (d : Bool) (t : ChordInterval) : u.map (face d,t) = (g d).val t := by
    cases d
    · exact hOut t
    · exact hIn t
  have hWeight (d : Bool) : AdmissibleWeight δ (gap d) := by
    cases d
    · exact hAdOut
    · exact hAdIn
  have hSpectrum (d : Bool) : EndSpectralRealization A lo hi (fun _ x ↦ x) (g d) (gap d) := by
    cases d
    · exact hSpecOut
    · exact hSpecIn
  have hLo (d : Bool) : (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (planarGaugeDiffeomorph (D := RemainingDart edge) WB (τ (face d,chordStart))) = lo := by
    rw [hτ]
    exact (hEndBranes d).1
  have hHi (d : Bool) : (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (planarGaugeDiffeomorph (D := RemainingDart edge) WB (τ (face d,chordFinish))) = hi := by
    rw [hτ]
    exact (hEndBranes d).2
  exact finiteH_stateIndex_of_originalGeometry WB forward Kfirst.family Ksecond.family
    bfirst bsecond hT c (retainedData_hamiltonian_zero hQ W s p b) u hJets hω cClock hc τ hτ
    v hvRead F hRot j₀ j₁ hj₀ hj₁ hv₀ hv₁ C S hMap hPlanes normalize hOa hN hiOa hleft
    tag bg U hU hBg lo hi hLo hHi g hChord gap hWeight hSpectrum

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.finiteH_stateIndex_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_stateIndex_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
