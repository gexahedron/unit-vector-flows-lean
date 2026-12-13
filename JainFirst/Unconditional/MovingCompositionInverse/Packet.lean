module

public import JainFirst.Unconditional.MovingCompositionInverse.Reference
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry

/-! The selected moving members retain their original two spectra and all directional slopes.
The endpoint identifications follow RetainedNativeSelectedGeometry for both physical boundary traces. -/

@[expose] public noncomputable section

open MeasureTheory JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.ContinuationEndJets
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.NativeSelectedContinuationRegularity
open NativeCylindricalEdgeFirst GraphTrace NativeSelectedContinuationFredholm
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
  NativeCylindricalSelectedComparison

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "RD" => RemainingDart edge
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance movingSelectedReferenceFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingSelectedReferenceFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingSelectedReferenceFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingSelectedReferenceFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingSelectedReferenceFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance movingSelectedReferenceContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance movingSelectedReferenceContinuationTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingSelectedReferenceContinuationTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

section Generic

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}

local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD

theorem moving_reference_at_spectra
    {δ : ℝ} (hZero : ∀ t y, Datum.hamiltonian (t,y) = 0)
    (outgoing : ActualContinuationSpectra (G := G) (φ := φ) (edge := edge) (a := a) (hR := hR) hRef Up hUp s (Datum := Datum)
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) δ)
    (incoming : ActualContinuationSpectra (G := G) (φ := φ) (edge := edge) (a := a) (hR := hR) hRef Up hUp s (Datum := Datum)
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) δ)
    {forward : Bool} (K : Family G φ edge hRef Up hUp hR W s a Datum forward)
    (c : HilbertParameters)
    {input : HamiltonianChord Datum (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord Datum (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c) (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    (hAllEnd : ∀ c (v : ContinuationStrip (K.family.data c)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
      ContinuationStripFullEndJets v δ) :
    ∃ C : RetainedNativeChart (Z := Jet) K.family δ
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward)
      (fun _ ↦ (upperBrane edge hR s).support)
      (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp W forward)
      (regularityMovingUpperBrane (edge := edge) W s forward) input.val output.val,
      C.centreParameter = c ∧ C.centre.map = u.map ∧
        Nonempty (ChartReadoutGeometry incl C) ∧
      (Surjective C.stateLinearization →
        ∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞
            (volume.restrict Floer.openStrip : Measure Point),
          (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
            ∀ j : Fibre × Fibre × Fibre,
              N z j = j.2.1 + C.coefficients.statePrincipal z j.2.2 +
                C.coefficients.statePotential z j.1) ∧
          stripJetOperator δ C.planes 4 N = C.stateLinearization ∧
          (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
            ∀ v : Fibre, N z (0,v,0) = v) ∧
          ∀ α, |α| ≤ δ →
            (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
            ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C.planes 4,
              (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).comp Q =
                ContinuousLinearMap.id ℝ _) := by
  let P := originalHeightData hRef Up hUp a (∅, false)
  let σ₀ : ContDiff ℝ ∞ W.outgoingProfile := contDiff_cylindricalTestProfile W.H (W.C + 1)
  let σ₁ : ContDiff ℝ ∞ W.incomingProfile := contDiff_cylindricalTestProfile W.H (-W.C - 2)
  let lo := lowerEmbedding G φ edge P σ₀
  let hi := upperEmbedding edge hR s
  let K₀ := compactSupport edge (originalMovedLower G hRef Up hUp a)
  let lb (t : ChordInterval) := movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane lo) chordStart t
  let ub (t : ChordInterval) := movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane hi) chordFinish t
  let outBrane := lowerBrane G φ edge P σ₀
  let inBrane := lowerBrane G φ edge P σ₁
  let high := upperBrane edge hR s
  have hSymp : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic RD)
  have hlo : range lo = cobordismFixedBoundaryLower W.outgoingProfile K₀ := lowerEmbedding_range G φ edge P σ₀
  have hEqL (t : ChordInterval) : lb t = lowerBrane G φ edge P (contDiff_movingProfile_at_boundary W forward t) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward σ₀ t
  have hEqH (t : ChordInterval) : ub t = high := gaugeImage_upper_eq_upper edge W forward s t
  have hSuppL (t : ChordInterval) : (lb t).support = NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward t := by
    rw [hEqL]
    exact lowerBrane_support G φ edge P (contDiff_movingProfile_at_boundary W forward t)
  have hSuppH (t : ChordInterval) : (ub t).support = range hi := by rw [hEqH]; rfl
  have hLagL (t : ChordInterval) : hSymp.isNondegenerate.IsLagrangianEmbedding (lb t).model (lb t).embedding := by
    rw [hEqL]
    exact lowerBrane_isLagrangian G φ edge P (contDiff_movingProfile_at_boundary W forward t)
  have hLagH (t : ChordInterval) : hSymp.isNondegenerate.IsLagrangianEmbedding (ub t).model (ub t).embedding := by
    rw [hEqH]
    exact upperBrane_isLagrangian edge hR s
  let input' : HamiltonianChord Datum (lb chordFinish).support (ub chordFinish).support :=
    ⟨input.val, (hSuppL chordFinish).symm ▸ input.property.1,
      (congrArg BraneData.support (hEqH chordFinish)).symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord Datum (lb chordStart).support (ub chordStart).support :=
    ⟨output.val, (hSuppL chordStart).symm ▸ output.property.1,
      (congrArg BraneData.support (hEqH chordStart)).symm ▸ output.property.2.1, output.property.2.2⟩
  have hStartProfile : NativeCylindricalSelectedComparison.movingProfile W forward chordStart =
      if forward then W.outgoingProfile else W.incomingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hFinishProfile : NativeCylindricalSelectedComparison.movingProfile W forward chordFinish =
      if forward then W.incomingProfile else W.outgoingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,NativeCylindricalSelectedComparison.movingBoundaryClock_chordFinish]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hRetained₀ : ∃ gap, AdmissibleWeight δ gap ∧
      EndSpectralRealization Datum (lb chordStart) (ub chordStart) (fun _ x ↦ x) output' gap := by
    cases forward
    · have h : lb chordStart = inBrane := (hEqL chordStart).trans
        (equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W false chordStart) σ₁ hStartProfile)
      let g : HamiltonianChord Datum inBrane.support high.support :=
        ⟨output'.val, (congrArg BraneData.support h) ▸ output'.property.1,
          (congrArg BraneData.support (hEqH chordStart)) ▸ output'.property.2.1, output'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := incoming g
      exact ⟨gap,hGap,movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordStart).symm hSpec⟩
    · have h : lb chordStart = outBrane := (hEqL chordStart).trans
        (equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W true chordStart) σ₀ hStartProfile)
      let g : HamiltonianChord Datum outBrane.support high.support :=
        ⟨output'.val, (congrArg BraneData.support h) ▸ output'.property.1,
          (congrArg BraneData.support (hEqH chordStart)) ▸ output'.property.2.1, output'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := outgoing g
      exact ⟨gap,hGap,movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordStart).symm hSpec⟩
  have hRetained₁ : ∃ gap, AdmissibleWeight δ gap ∧
      EndSpectralRealization Datum (lb chordFinish) (ub chordFinish) (fun _ x ↦ x) input' gap := by
    cases forward
    · have h : lb chordFinish = outBrane := (hEqL chordFinish).trans
        (equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W false chordFinish) σ₀ hFinishProfile)
      let g : HamiltonianChord Datum outBrane.support high.support :=
        ⟨input'.val, (congrArg BraneData.support h) ▸ input'.property.1,
          (congrArg BraneData.support (hEqH chordFinish)) ▸ input'.property.2.1, input'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := outgoing g
      exact ⟨gap,hGap,movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordFinish).symm hSpec⟩
    · have h : lb chordFinish = inBrane := (hEqL chordFinish).trans
        (equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary W true chordFinish) σ₁ hFinishProfile)
      let g : HamiltonianChord Datum inBrane.support high.support :=
        ⟨input'.val, (congrArg BraneData.support h) ▸ input'.property.1,
          (congrArg BraneData.support (hEqH chordFinish)) ▸ input'.property.2.1, input'.property.2.2⟩
      obtain ⟨gap,hGap,hSpec⟩ := incoming g
      exact ⟨gap,hGap,movingSpectra_congr_braneAndChord rfl h.symm (hEqH chordFinish).symm hSpec⟩
  obtain ⟨_,hδ₀,hSpec₀⟩ := hRetained₀
  obtain ⟨_,hδ₁,hSpec₁⟩ := hRetained₁
  obtain ⟨Vfree,hFree,hFreeNonempty,hFreeCore,hVisit⟩ := K.free_region_visit c u
  exact moving_reference W forward hSymp K.family c
    lo hi K₀ hlo hSuppL hSuppH hLagL hLagH hZero hZero input' output' u
    hδ₁ hδ₀ hSpec₁ hSpec₀ (hAllEnd c u) hAllEnd
    hFree hFreeNonempty hFreeCore hVisit

end Generic

section Selected

open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b


local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD

theorem moving_reference_at_packet
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (c : HilbertParameters)
    {input : HamiltonianChord Datum (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord Datum (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c) (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ C : RetainedNativeChart (Z := Jet) K.family δ
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ (upperBrane edge hR s).support)
      (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp WB forward)
      (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val,
      C.centreParameter = c ∧ C.centre.map = u.map ∧
        Nonempty (ChartReadoutGeometry incl C) ∧
      (Surjective C.stateLinearization →
        ∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞
            (volume.restrict Floer.openStrip : Measure Point),
          (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
            ∀ j : Fibre × Fibre × Fibre,
              N z j = j.2.1 + C.coefficients.statePrincipal z j.2.2 +
                C.coefficients.statePotential z j.1) ∧
          stripJetOperator δ C.planes 4 N = C.stateLinearization ∧
          (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
            ∀ v : Fibre, N z (0,v,0) = v) ∧
          ∀ α, |α| ≤ δ →
            (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
            ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C.planes 4,
              (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).comp Q =
                ContinuousLinearMap.id ℝ _) := by
  obtain ⟨_,_,_,_,_,hOutgoing,hIncoming,_,_,_,_⟩ := hWeight
  have hAllEnd (d : HilbertParameters)
      (v : ContinuationStrip (K.family.data d) (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
      ContinuationStripFullEndJets v δ :=
    selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
      (hOutgoing s) (hIncoming s he) K d v
  exact moving_reference_at_spectra hRef Up hUp WB s
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g ↦ ((hOutgoing s) p b g).1) (fun g ↦ ((hIncoming s he) p b g).1)
    K c u hAllEnd

end Selected

end JainFirst.Unconditional.ContinuationActualIndexAttachment
