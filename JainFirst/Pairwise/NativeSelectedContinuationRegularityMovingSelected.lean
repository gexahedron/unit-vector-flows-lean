module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMoving
public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingSpectra
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedCap
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBaseline
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# Global regularity for the original selected moving comparisons

The selected cylindrical member, its original positive weight, complete
chord paths, and prescribed moving tracks remain fixed. The packet supplies
both endpoint spectra and every solution's full end jets; the actual family
supplies the free perturbation visit. One original native chart at each
centre then gives residual regularity on the full fixed-ended carrier.
The original finite chord theorems permit one selection for all endpoints.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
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

local instance regularityMovingSelectedRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance regularityMovingSelectedRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance regularityMovingSelectedRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance regularityMovingSelectedRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance regularityMovingSelectedRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance regularityMovingSelectedContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance regularityMovingSelectedContinuationTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance regularityMovingSelectedContinuationTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

section Generic

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}

/-- The actual lower brane along the prescribed moving test curve, with the
same original embedding and the same planar gauge used by the native chart. -/
def regularityMovingLowerBrane (forward : Bool) : ChordInterval → BraneData I Target :=
  movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane
    (lowerEmbedding G φ edge (originalHeightData hRef Up hUp a (∅,false))
      (contDiff_cylindricalTestProfile W.H (W.C + 1)))) chordStart

/-- The actual upper brane track as read by the same tapered physical gauge.
The taper fixes this boundary pointwise. -/
def regularityMovingUpperBrane (forward : Bool) : ChordInterval → BraneData I Target :=
  movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane
    (upperEmbedding edge hR s)) chordFinish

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
theorem selectedMoving_retainedRegularChart_of_actualSpectra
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
      C.centreParameter = c ∧ C.centre.map = u.map := by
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
  exact exists_actualMovingContinuation_retainedRegularChart W forward hSymp K.family c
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
theorem selectedMoving_retainedRegularChart_of_originalPacketWeight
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
      C.centreParameter = c ∧ C.centre.map = u.map := by
  obtain ⟨_,_,_,_,_,hOutgoing,hIncoming,_,_,_,_⟩ := hWeight
  have hAllEnd (d : HilbertParameters)
      (v : ContinuationStrip (K.family.data d) (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
      ContinuationStripFullEndJets v δ :=
    selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
      (hOutgoing s) (hIncoming s he) K d v
  exact selectedMoving_retainedRegularChart_of_actualSpectra hRef Up hUp WB s
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g ↦ ((hOutgoing s) p b g).1) (fun g ↦ ((hIncoming s he) p b g).1)
    K c u hAllEnd

/-- A residual set of original auxiliary parameters makes every native
solution with these complete ordered endpoints regular, in either moving
comparison direction, with no energy or index cutoff. -/
theorem selectedMoving_residualRegular_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (input : HamiltonianChord Datum (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support)
    (output : HamiltonianChord Datum (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support) :
    ∀ᶠ c in residual HilbertParameters,
      ∀ u : ContinuationStrip (K.family.data c) (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
        NativeRegularAt (Z := Jet) K.family δ
          (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
          (fun _ ↦ (upperBrane edge hR s).support)
          (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
            hRef Up hUp WB forward)
          (regularityMovingUpperBrane (edge := edge) WB s forward)
          input.val output.val (c,u.map) := by
  exact residual_nativeRegularAt_of_retainedCharts
    (fun c u ↦ selectedMoving_retainedRegularChart_of_originalPacketWeight
      hQ W s p b ordinaryAxes F aL hWeight he K c u)

/-- The full original moving input carrier is finite; this is inherited
from the same retained outgoing/incoming carriers, not assumed anew. -/
theorem selectedMoving_input_chords_finite (he : edge ∉ s) (forward : Bool) :
    Finite (HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support) := by
  have hProfile : NativeCylindricalSelectedComparison.movingProfile WB forward chordFinish =
      if forward then (WB).incomingProfile else (WB).outgoingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,
      NativeCylindricalSelectedComparison.movingBoundaryClock_chordFinish]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  rw [upperBrane_support edge hR s]
  change Finite (HamiltonianChord Datum
    (cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile WB forward chordFinish)
      (compactSupport edge (originalMovedLower G hRef Up hUp a)))
    (cobordismFixedBoundaryUpper hR (remainingStage edge s)))
  rw [hProfile]
  cases forward
  · exact retainedData_outgoing_chords_finite hQ W s p b
  · exact retainedData_incoming_chords_finite hQ W s p b he

/-- The full original moving output carrier is finite at the same
retained member and full boundary labels. -/
theorem selectedMoving_output_chords_finite (he : edge ∉ s) (forward : Bool) :
    Finite (HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support) := by
  have hProfile : NativeCylindricalSelectedComparison.movingProfile WB forward chordStart =
      if forward then (WB).outgoingProfile else (WB).incomingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,
      NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  rw [upperBrane_support edge hR s]
  change Finite (HamiltonianChord Datum
    (cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile WB forward chordStart)
      (compactSupport edge (originalMovedLower G hRef Up hUp a)))
    (cobordismFixedBoundaryUpper hR (remainingStage edge s)))
  rw [hProfile]
  cases forward
  · exact retainedData_incoming_chords_finite hQ W s p b he
  · exact retainedData_outgoing_chords_finite hQ W s p b

/-- All full native endpoint fibres of the same selected moving family are
regular for one residual set of parameters, without an extra chord-finiteness
premise. The original chosen member and positive weight stay fixed. -/
theorem selectedMoving_residualAllChords_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s a Datum forward) :
    ∀ᶠ c in residual HilbertParameters,
      ∀ (input : HamiltonianChord Datum
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
        (upperBrane edge hR s).support)
        (output : HamiltonianChord Datum
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
        (upperBrane edge hR s).support)
        (u : ContinuationStrip (K.family.data c) (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        NativeRegularAt (Z := Jet) K.family δ
          (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
          (fun _ ↦ (upperBrane edge hR s).support)
          (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
            hRef Up hUp WB forward)
          (regularityMovingUpperBrane (edge := edge) WB s forward)
          input.val output.val (c,u.map) := by
  let _ : Finite (HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support) := selectedMoving_input_chords_finite hQ W s p b he forward
  let _ : Finite (HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support) := selectedMoving_output_chords_finite hQ W s p b he forward
  apply eventually_countable_forall.mpr
  intro input
  apply eventually_countable_forall.mpr
  intro output
  exact selectedMoving_residualRegular_of_originalPacketWeight hQ W s p b
    ordinaryAxes F aL hWeight he K input output

/-- Full native regularity for one already fixed original moving comparison,
with every complete ordered endpoint pair and no index or energy cutoff. -/
def SelectedMovingFamilyRegular {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (δ : ℝ) (c : HilbertParameters) : Prop :=
  ∀ (input : HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support)
    (output : HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support)
    (u : ContinuationStrip (K.family.data c)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
    NativeRegularAt (Z := Jet) K.family δ
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ (upperBrane edge hR s).support)
      (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp WB forward)
      (regularityMovingUpperBrane (edge := edge) WB s forward)
      input.val output.val (c,u.map)

/-- The retained original packet discharges every analytic and finite-carrier
input to the complete selected-moving regularity predicate. -/
theorem residual_SelectedMovingFamilyRegular
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s a Datum forward) :
    ∀ᶠ c in residual HilbertParameters,
      SelectedMovingFamilyRegular hQ W s p b K δ c :=
  selectedMoving_residualAllChords_of_originalPacketWeight hQ W s p b
    ordinaryAxes F aL hWeight he K

end Selected

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
