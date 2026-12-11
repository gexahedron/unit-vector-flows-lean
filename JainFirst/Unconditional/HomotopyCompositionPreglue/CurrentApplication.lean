module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.Application
public import JainFirst.Unconditional.HomotopyCompositionPreglue.UnbrokenMap
public import JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalIndexZeroClosure
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Application
import all JainFirst.Unconditional.HomotopyCompositionPreglue.UnbrokenMap
import all JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalIndexZeroClosure
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic

/-!
# Fill the original same-packet convergence field from active suppliers

UNCOMPILED ADDITIVE SOURCE PROPOSAL. Combine the exact same-P analytic limit
with the separately reviewed same-v original-index closure theorem. The old
seven generic implementations and all their public heads stay unchanged.
There is no new closure/convergence premise or reselection of packet, family,
parameter, weight, frame, native component or full endpoint path.

This completes a source-level conditional application of the original active
suppliers. It does not construct the still-Open actual-index, energy or
single-level producers, and grants no compiler or blueprint acceptance.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

section CurrentOriginalSelected

private local instance currentCompositionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E Z : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  (p b : HilbertParameters) (forward : Bool)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge
local notation "hUp" => JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b
local notation "Track" =>
  NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
local notation "Upper" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Target" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "BoundedTarget" => cylindricalCompactPerturbationRegion edge WB

private local instance currentCompositionTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

private local instance currentCompositionTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "LowerBrane" d =>
  fun q : ChordInterval ↦
    JainFirst.NativeInterface.V2.BraneData.continuationGaugeImage
      (cobordismFixedBoundary_embeddingBrane
        (lowerEmbedding G φ edge (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData hRef Up hUp a (∅, false))
          (contDiff_cylindricalTestProfile (JainFirst.Pairwise.NativeCylindricalTestWindow.H WB) ((JainFirst.Pairwise.NativeCylindricalTestWindow.C WB) + 1))))
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeDiffeomorph
        (D := RemainingDart edge) WB
        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.taperedGaugeClock
          d (q, chordStart)))
local notation "UpperBrane" d =>
  fun q : ChordInterval ↦
    JainFirst.NativeInterface.V2.BraneData.continuationGaugeImage
      (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s))
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeDiffeomorph
        (D := RemainingDart edge) WB
        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.taperedGaugeClock
          d (q, chordFinish)))

variable
  (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (c : HilbertParameters)
  (he : edge ∉ s) (δ : ℝ)
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish)
    (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))}

local notation "Native" =>
  ContinuationStrip (K.family.data c) (Track forward) (fun _ ↦ Upper) i.val o.val

/-- The existing unbroken predicate follows for the same selected packet:
complete its central map, then apply the reviewed original-index closure
theorem to that literal native limit. No second limit or extraction is chosen. -/
theorem selectedIndexZeroUnbrokenConvergence_of_original_regularity
    (T : SelectedOrderedThresholds hQ W s p b forward K c)
    (index : Native → ℤ)
    (hRegular : ∀ u : Native,
      NativeRegularAt (Z := Z) K.family δ (Track forward) (fun _ ↦ Upper)
        (LowerBrane forward) (UpperBrane forward) i.val o.val (c, u.map))
    (hIndex : ∀ u : Native, OriginalRegularIndexAt (hRegular u) (index u)) :
    SelectedIndexZeroUnbrokenConvergence hQ W s p b forward K c T index := by
  intro w B hB
  let P := selectedOrderedPacket hQ W s p b forward K c T
    (fun n ↦ (w n).val) hB
  exact fun hCount hConcentration ↦ by
    obtain ⟨v, _hCentralAgreement, hUniform⟩ :=
      selectedOrderedPacket_uniformlyConverges hQ W s p b forward K c T
        he (fun n ↦ (w n).val) hB P hCount hConcentration
    have hFullMap : Tendsto
        (fun n ↦ (w (P.refinement.subsequence n)).val.map)
        atTop (𝓝 v.map) :=
      (ContinuousMap.tendsto_iff_tendstoUniformly).mpr hUniform
    have hZero : index v = 0 :=
      native_index_zero_of_fullMap_tendsto_original
        (Z := Z) (δ := δ) (family := K.family)
        (lowerBrane := LowerBrane forward) (upperBrane := UpperBrane forward)
        index hRegular hIndex
        (fun n ↦ (w (P.refinement.subsequence n)).val)
        (fun n ↦ (w (P.refinement.subsequence n)).property) v hFullMap
    exact ⟨v, hZero, hUniform⟩

/-- Fill the original fifth field from the original first four suppliers.
The old record, original regularity/index witnesses and all its generic
intermediate APIs are unchanged. No convergence or closure premise is added. -/
theorem originalSelectedFibreInputs_of_active_suppliers
    (index : Native → ℤ)
    (hRegular : ∀ u : Native,
      NativeRegularAt (Z := Z) K.family δ (Track forward) (fun _ ↦ Upper)
        (LowerBrane forward) (UpperBrane forward) i.val o.val (c, u.map))
    (hIndex : ∀ u : Native, OriginalRegularIndexAt (hRegular u) (index u))
    (hEnergy : ∃ B : ℝ, ∀ u : Native, index u = 0 → u.energy ≤ B)
    (hSingle : SelectedIndexZeroSingleLevel hQ W s p b forward K c
      (selectedOrderedThresholds hQ W s p b forward K c he) index) :
    OriginalSelectedFibreInputs (Z := Z) hQ W s p b forward K c he δ index := by
  refine
    { regularity := hRegular
      index_agreement := hIndex
      energy_bound := hEnergy
      single_level := hSingle
      unbroken_convergence := ?_ }
  exact selectedIndexZeroUnbrokenConvergence_of_original_regularity
    (Z := Z) hQ W s p b forward K c he δ
    (selectedOrderedThresholds hQ W s p b forward K c he) index hRegular hIndex

variable
  (Kleft : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kright : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (cLeft cRight : HilbertParameters)

local notation "OuterChord" => HamiltonianChord A (Track forward chordStart) Upper
local notation "MiddleChord" => HamiltonianChord A (Track forward chordFinish) Upper
local notation "Left" z:max x:max =>
  ContinuationStrip (Kleft.family.data cLeft) (Track forward) (fun _ ↦ Upper)
    (Subtype.val z) (Subtype.val x)
local notation "Right" y:max z:max =>
  ContinuationStrip (Kright.family.data cRight) (Track (!forward)) (fun _ ↦ Upper)
    (Subtype.val y) (Subtype.val z)

/-- The complete original composition preglue from the active native
regularity, actual-index, energy and single-level suppliers. Unbroken
convergence is proved on the same packet and same limit, not supplied.

One threshold still precedes every original outer/middle chord and every
pair in the entire original index-zero component fibres. -/
theorem exists_uniformSelectedPreglues_of_active_suppliers
    (leftGeometricIndex : ∀ (x : OuterChord) (z : MiddleChord), Left z x → ℤ)
    (rightGeometricIndex : ∀ (y : OuterChord) (z : MiddleChord), Right y z → ℤ)
    (hLeftRegular : ∀ (x : OuterChord) (z : MiddleChord), ∀ u : Left z x,
      NativeRegularAt (Z := Z) Kleft.family δ (Track forward) (fun _ ↦ Upper)
        (LowerBrane forward) (UpperBrane forward) z.val x.val (cLeft, u.map))
    (hRightRegular : ∀ (y : OuterChord) (z : MiddleChord), ∀ u : Right y z,
      NativeRegularAt (Z := Z) Kright.family δ (Track (!forward)) (fun _ ↦ Upper)
        (LowerBrane (!forward)) (UpperBrane (!forward)) y.val z.val (cRight, u.map))
    (hLeftIndex : ∀ (x : OuterChord) (z : MiddleChord), ∀ u : Left z x,
      OriginalRegularIndexAt (hLeftRegular x z u) (leftGeometricIndex x z u))
    (hRightIndex : ∀ (y : OuterChord) (z : MiddleChord), ∀ u : Right y z,
      OriginalRegularIndexAt (hRightRegular y z u) (rightGeometricIndex y z u))
    (hLeftEnergy : ∀ (x : OuterChord) (z : MiddleChord),
      ∃ B : ℝ, ∀ u : Left z x, leftGeometricIndex x z u = 0 → u.energy ≤ B)
    (hRightEnergy : ∀ (y : OuterChord) (z : MiddleChord),
      ∃ B : ℝ, ∀ u : Right y z, rightGeometricIndex y z u = 0 → u.energy ≤ B)
    (hLeftSingle : ∀ (x : OuterChord) (z : MiddleChord),
      SelectedIndexZeroSingleLevel hQ W s p b forward Kleft cLeft
        (selectedOrderedThresholds hQ W s p b forward Kleft cLeft he)
        (leftGeometricIndex x z))
    (hRightSingle : ∀ (y : OuterChord) (z : MiddleChord),
      SelectedIndexZeroSingleLevel hQ W s p b (!forward) Kright cRight
        (selectedOrderedThresholds hQ W s p b (!forward) Kright cRight he)
        (i := oppositeCompositionInput hQ W s p b forward y)
        (o := oppositeCompositionOutput hQ W s p b forward z)
        (rightGeometricIndex y z)) :
    ∃ τ₀ : ℝ, 2 ≤ τ₀ ∧
      ∀ q : FullZeroIndexPairs hQ W s p b forward Kleft Kright cLeft cRight
        leftGeometricIndex rightGeometricIndex, ∀ τ ≥ τ₀,
        SelectedPreglueAt hQ W s p b forward Kleft Kright cLeft cRight he q.1 q.2.1
          (fullZeroIndexPair hQ W s p b forward Kleft Kright cLeft cRight
            leftGeometricIndex rightGeometricIndex q) τ := by
  apply exists_uniformSelectedPreglues_of_original_limits
    (Z := Z) (hQ := hQ) (W := W) (s := s) (p := p) (b := b)
    (forward := forward) (Kleft := Kleft) (Kright := Kright)
    (cLeft := cLeft) (cRight := cRight) (he := he) (δ := δ)
    (leftGeometricIndex := leftGeometricIndex) (rightGeometricIndex := rightGeometricIndex)
  · intro x z
    exact originalSelectedFibreInputs_of_active_suppliers
      (Z := Z) hQ W s p b forward Kleft cLeft he δ
      (i := z) (o := x) (leftGeometricIndex x z)
      (hLeftRegular x z) (hLeftIndex x z) (hLeftEnergy x z) (hLeftSingle x z)
  · intro y z
    exact originalSelectedFibreInputs_of_active_suppliers
      (Z := Z) hQ W s p b (!forward) Kright cRight he δ
      (i := oppositeCompositionInput hQ W s p b forward y)
      (o := oppositeCompositionOutput hQ W s p b forward z)
      (rightGeometricIndex y z)
      (hRightRegular y z) (hRightIndex y z) (hRightEnergy y z) (hRightSingle y z)

end CurrentOriginalSelected

end JainFirst.Unconditional.HomotopyCompositionPreglue
