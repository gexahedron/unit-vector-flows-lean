module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHSelectedDualLocalChart
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRelativeIndex
public import JainFirst.Native.GluingConstantStrip

/-! The original packet constructs both finite-H physical charts and proves
the relative index formula for their actual derivatives. Both necks may be
zero and need not agree. No frame, tube, spectral realization, analytic loop
or numerical index certificate is a premise. The original chosen families,
all parameters, the full endpoint paths and the positive weight are retained.
Each final physical tube also retains its complete larger-clock joint readout
on that identical radius. The supplied-tube coefficient producer can therefore
use these same two tubes, and the existing same-S joint-section equality
transfers this very relative formula to their literal joint state blocks.
No independently chosen peer chart or joint producer is assumed. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndexAttachment
  NativeRelativeContinuationMoving
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance finiteHDualPhysicalRelativeIndexTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finiteHDualPhysicalRelativeIndexTraceSmooth : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s
local notation "Track" f:max T:max => lowerTrack G edge hRef Up hUp WB axes f T

/-- For every pair of original finite-H solutions with full common ends,
construct their physical weighted state sections and prove the literal
relative Fredholm--Maslov identity. The two necks, the four chosen comparison
families and all displayed Hilbert parameters remain independent. Both
large-clock readouts are retained on exactly the S used in the displayed
derivatives and original relative class comparison. -/
theorem exists_finiteH_originalPhysicalRelativeIndex_withJointReadouts_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (Hbase : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : Bool → HilbertParameters)
    (T : Bool → ℝ) (hT : ∀ i, 0 ≤ T i)
    (c : Bool → HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) High}
    (u : ∀ i, ContinuationStrip
      (translatedData (Kfirst i).family (Ksecond i).family (bfirst i) (bsecond i) (T i) (c i))
      (Track forward (T i)) (fun _ ↦ High) input.val output.val) :
    let Pheight := originalHeightData hRef Up hUp axes (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_compactClock forward (T false))
        (continuous_compactClock forward (T true)) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [compactClock_chordStart,compactClock_chordStart])
        (by rw [compactClock_chordFinish,compactClock_chordFinish])
    ∃ (planes : Bool → Bool → ℝ → Submodule ℝ Fibre)
      (S : ∀ i, SpatialStripTube Model (M := Target) δ (planes i))
      (Ψ : ∀ i, StripW1p δ (planes i) 4 → StripLp (E := Fibre) 4),
      (∀ i, (S i).map 0 = (u i).map ∧
        (∀ x t, (S i).map x (chordStart,t) = output.val t ∧
          (S i).map x (chordFinish,t) = input.val t) ∧
        (∀ x ∈ (S i).region, ∀ t,
          (S i).map x (stripParameter t,chordStart) ∈ (Track forward (T i)) (stripParameter t) ∧
          (S i).map x (stripParameter t,chordFinish) ∈ High) ∧
        (∀ x ∈ (S i).core, ∀ t w, (S i).frame x (t,0) w ∈ planes i false t ↔
          ((cobordismFixedBoundary_embeddingBrane jlo).continuationGaugeImage
            (planarGaugeDiffeomorph (D := RD) WB
              (finiteHTaperedClock forward (T i) (stripParameter t,chordStart)))).TangentAt
                (stripMap ((S i).map x) (t,0)) w) ∧
        (∀ x ∈ (S i).core, ∀ t w, (S i).frame x (t,1) w ∈ planes i true t ↔
          ((cobordismFixedBoundary_embeddingBrane jhi).continuationGaugeImage
            (planarGaugeDiffeomorph (D := RD) WB
              (finiteHTaperedClock forward (T i) (stripParameter t,chordFinish)))).TangentAt
                (stripMap ((S i).map x) (t,1)) w) ∧
        ContDiffOn ℝ ∞ (Ψ i) (S i).region ∧ Ψ i 0 = 0 ∧
        (∃ M : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
          HasFDerivAt (Ψ i) (stripJetOperator δ (planes i) 4 M) 0 ∧
          fderiv ℝ (Ψ i) 0 = stripJetOperator δ (planes i) 4 M) ∧
        (∀ x ∈ (S i).core, Ψ i x =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (S i).frame x z (continuationNativeResidual
            (translatedData (Kfirst i).family (Ksecond i).family (bfirst i) (bsecond i) (T i) (c i))
              ((S i).map x) z))) ∧
      (∀ i, Nonempty (FiniteHJointPhysicalReadout (S i) (T i))) ∧
      (fderiv ℝ (Ψ false) 0).IsFredholm ∧ (fderiv ℝ (Ψ true) 0).IsFredholm ∧
      (fderiv ℝ (Ψ false) 0).index - (fderiv ℝ (Ψ true) 0).index = (Native).maslov BOrig := by
  intro Pheight σ₀ jlo jhi BOrig
  have hCharts (i : Bool) := exists_finiteH_originalPacket_localStateChart_withJointReadout hQ W s p b
    ordinaryAxes Hbase aL hPacket he (Kfirst i) (Ksecond i) (bfirst i) (bsecond i) (hT i) (c i) (u i)
  choose cClock hc F hRotation hvlo hvhi Raw Ψ J M hMap hFullEnds hSides hFrame
    hTrace₀ hTrace₁ hSmooth hDerivative hDerivativeEq hPhysical hAnalytic hNorm hResidual hJoint using hCharts
  let v (i : Bool) := finiteHTaperedCenter WB forward (T i) (u i).map
  let planes (i : Bool) := cobordismFixedBoundaryTracePlanes jlo jhi (v i) (F i).frame (hvlo i) (hvhi i)
  let S (i : Bool) := (Raw i).postcomposeContinuationGauge
    (finiteHAbsoluteTubeGauge (D := RD) WB forward (T i) (finiteHTaperedClock forward (T i)) (fun _ ↦ rfl))
  let D₀ (i : Bool) := translatedData (Kfirst i).family (Ksecond i).family
    (bfirst i) (bsecond i) (T i) (c i)
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  let Qend (i d side : Bool) : Submodule ℝ Fibre := if side = true then
    (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) Model jhi ((hvhi i) (face d)).choose).range.comap
      ((F i).frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
    else (mfderiv ((𝓘(ℝ)).prod (nativeVertexModel V)) Model jlo ((hvlo i) (face d)).choose).range.comap
      ((F i).frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
  let gain (i d : Bool) := compactClock forward (T i) (face d) *
    selectedPlanarProfileDerivative WB
      (planarGaugeMotion WB (-compactClock forward (T i) (face d))
        ((u i).map (face d,chordStart))).1.1
  have hCopies (d : Bool) (t : ChordInterval) :
      (u false).map (face d,t) = (u true).map (face d,t) := by
    cases d
    · exact ((u false).atOutput t).trans ((u true).atOutput t).symm
    · exact ((u false).atInput t).trans ((u true).atInput t).symm
  have hStat (i d : Bool) (t : ChordInterval) :
      (u i).map (face d,t) = (u i).map (face d,chordStart) := by
    cases d
    · exact ((u i).atOutput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) output t).trans ((u i).atOutput chordStart).symm)
    · exact ((u i).atInput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) input t).trans ((u i).atInput chordStart).symm)
  have hGain (i : Bool) : gain i = gain false := by
    funext d
    cases i
    · rfl
    · have hClock : compactClock forward (T true) (face d) = compactClock forward (T false) (face d) := by
        cases d
        · change compactClock forward (T true) chordStart = compactClock forward (T false) chordStart
          rw [compactClock_chordStart,compactClock_chordStart]
        · change compactClock forward (T true) chordFinish = compactClock forward (T false) chordFinish
          rw [compactClock_chordFinish,compactClock_chordFinish]
      dsimp only [gain]
      rw [hClock,← hCopies d chordStart]
  have hPackets (i : Bool) : Nonempty (FiniteHNormalizedAnalyticPacket δ (planes i) (Qend i) (gain false)
      (hω.symplecticFormAt (v i (mid,mid))) (J i (mid,mid)) (fderiv ℝ (Ψ i) 0)) := by
    have h := hAnalytic i
    change Nonempty (FiniteHNormalizedAnalyticPacket δ (planes i) (Qend i) (gain i)
      (hω.symplecticFormAt (v i (mid,mid))) (J i (mid,mid)) (fderiv ℝ (Ψ i) 0)) at h
    simpa only [hGain i] using h
  have hEndTrace (i : Bool) : ∀ d side w,
      w ∈ continuationIndexNormalizedEndPlanes (Qend i) (gain false) d side ↔
        (if side = true then upperBrane edge hR s else
          lowerBrane G φ edge Pheight (contDiff_movingProfile_at_boundary WB forward chordStart)).TangentAt
            ((u i).map (face d,chordStart))
            (finiteHPhysicalVerticalFrame WB forward (T i) (u i).map (F i) (face d,chordStart) w) := by
    have h := hNorm i
    change ∀ d side w,
      w ∈ continuationIndexNormalizedEndPlanes (Qend i) (gain i) d side ↔
        (if side = true then upperBrane edge hR s else
          lowerBrane G φ edge Pheight (contDiff_movingProfile_at_boundary WB forward chordStart)).TangentAt
            ((u i).map (face d,chordStart))
            (finiteHPhysicalVerticalFrame WB forward (T i) (u i).map (F i) (face d,chordStart) w) at h
    simpa only [hGain i] using h
  let a := fun i ↦ Classical.choice (hPackets i)
  have hIndex := finiteH_originalCollaredRelativeIndex_of_normalizedStates
    (G := G) (φ := φ) (edge := edge) (axes := axes) WB s T D₀ u hω hStat F hRotation δ planes
    (fun i ↦ fderiv ℝ (Ψ i) 0) Qend (gain false) (fun i ↦ J i (mid,mid)) a
    hvlo hvhi (fun _ ↦ rfl) hEndTrace
  refine ⟨planes,S,Ψ,?_,hJoint,hIndex⟩
  intro i
  refine ⟨hMap i,hFullEnds i,hSides i,hTrace₀ i,hTrace₁ i,hSmooth i,?_,
    ⟨M i,hDerivative i,hDerivativeEq i⟩,hResidual i⟩
  apply Lp.ext
  filter_upwards [hResidual i 0 (S i).zero_mem_core, Lp.coeFn_zero Fibre 4 ν,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hZero hz
  have hres : continuationNativeResidual (D₀ i) ((S i).map 0) z = 0 := by
    rw [hMap i]
    exact (u i).equation z hz
  rw [hFormula,hZero,hres,_root_.map_zero,smul_zero]
  rfl

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_finiteH_originalPhysicalRelativeIndex_withJointReadouts_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_originalPhysicalRelativeIndex_withJointReadouts_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
