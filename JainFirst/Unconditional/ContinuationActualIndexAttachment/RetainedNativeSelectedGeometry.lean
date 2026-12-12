module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected
public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingSpectra
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedCap
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBaseline
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# Original selected packet produces a retained native chart with its geometry

The maintained selected-moving argument discharges all full-end spectra,
all-parameter end jets and free-visit inputs from the same original packet
and family. This additive strengthening retains the exact physical geometry
with the very same native chart and actual centre derivative.

The global selector must carry this extra certificate with its chosen C;
this theorem does not upgrade an arbitrary already erased chart or assert
regularity of the state derivative at every parameter.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.ContinuationEndJets
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.NativeSelectedContinuationRegularity
open NativeCylindricalEdgeFirst GraphTrace NativeSelectedContinuationFredholm
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
  NativeCylindricalSelectedComparison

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

local instance retainedSelectedGeometryFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance retainedSelectedGeometryFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance retainedSelectedGeometryFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance retainedSelectedGeometryFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance retainedSelectedGeometryFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance retainedSelectedGeometryContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance retainedSelectedGeometryContinuationTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance retainedSelectedGeometryContinuationTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

section Generic

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}

private theorem equal_lowerBrane_of_equalProfiles
    (P : StripData (sphereProductForm (Dart E))) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : f = g) :
    lowerBrane G φ edge P hf = lowerBrane G φ edge P hg := by
  subst g
  rfl

/-- The selected spectral realization uses the complete chord map, not the
proof that its endpoints belong to a particular presentation of the branes. -/
private theorem movingSpectra_congr_braneAndChord
    {L₀ L₁ L₀' L₁' : Set Target}
    {g : HamiltonianChord Datum L₀ L₁} {g' : HamiltonianChord Datum L₀' L₁'}
    {lo lo' hi hi' : BraneData I Target} {gap : ℝ}
    (hMap : g.val = g'.val) (hLo : lo = lo') (hHi : hi = hi')
    (hSpec : EndSpectralRealization Datum lo hi (fun _ x ↦ x) g gap) :
    EndSpectralRealization Datum lo' hi' (fun _ x ↦ x) g' gap := by
  unfold EndSpectralRealization at hSpec ⊢
  rw [← hMap, ← hLo, ← hHi]
  exact hSpec

/-- The actual endpoint spectra and the same family's all-parameter end jets
construct a retained native atlas chart. Permitted perturbation surjectivity
is derived from the family's already proved free-region visit. -/
theorem selectedMoving_retainedRegularChart_of_actualSpectra_withGeometry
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
        RetainedNativeMovingGeometry W forward
          (lowerEmbedding G φ edge (originalHeightData hRef Up hUp a (∅,false))
            (contDiff_cylindricalTestProfile W.H (W.C+1)))
          (upperEmbedding edge hR s)
          (compactSupport edge (originalMovedLower G hRef Up hUp a)) u.map C := by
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
  exact exists_actualMovingContinuation_retainedRegularChart_withGeometry W forward hSymp K.family c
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

/-- One actual native chart at every solution of either original selected
comparison direction. All end-jet, spectral and permitted-visit inputs come
from the same retained packet and family, at its unchanged positive weight. -/
theorem selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry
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
        RetainedNativeMovingGeometry WB forward
          (lowerEmbedding G φ edge (originalHeightData hRef Up hUp a (∅,false))
            (contDiff_cylindricalTestProfile (WB).H ((WB).C+1)))
          (upperEmbedding edge hR s)
          (compactSupport edge (originalMovedLower G hRef Up hUp a)) u.map C := by
  obtain ⟨_,_,_,_,_,hOutgoing,hIncoming,_,_,_,_⟩ := hWeight
  have hAllEnd (d : HilbertParameters)
      (v : ContinuationStrip (K.family.data d) (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
      ContinuationStripFullEndJets v δ :=
    selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
      (hOutgoing s) (hIncoming s he) K d v
  exact selectedMoving_retainedRegularChart_of_actualSpectra_withGeometry hRef Up hUp WB s
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g ↦ ((hOutgoing s) p b g).1) (fun g ↦ ((hIncoming s he) p b g).1)
    K c u hAllEnd

end Selected

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_actualSpectra_withGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedMoving_retainedRegularChart_of_actualSpectra_withGeometry

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry

end JainFirst.Unconditional.ContinuationActualIndexAttachment
