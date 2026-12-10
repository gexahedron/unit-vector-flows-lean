module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.AllProblems
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Selected
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers

/-!
# Countable covers on the actual retained full problem carriers

The two applications below install the proved finiteness of the original
stage/chord carriers before invoking the native aggregate. The ordinary
case includes the empty and final stages. The moving case includes every
edge-not-yet-replaced stage and both directions, with both endpoints on
the same original starting graph.

Every comparison family, selected member, datum, weight, section,
physical readout and local chart is retained. The only selections made
by the result are countable subsets of their existing chart indices.
The local native zero correspondence remains the stated prerequisite.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open Floer Floer.V4 Analysis JainFirst.Pairwise NativeInterface.V2
  Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters
local notation "R²" => EuclideanSpace ℝ (Fin 2)

section Ordinary

open Unconditional.OrdinaryStage

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq D]
  (G : Graph V D) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (axes : Dart D → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
  (P : OrdinaryStageFamily G φ axes F aL)
  (B : Finset D → StripData (sphereProductForm (Dart D)))
  (Qf : ∀ s, CompactContinuationFamily (E := D) (P.data s) (B s))
  (Qr : ∀ s, CompactContinuationFamily (E := D) (B s) (P.data s))
  (bf br : Finset D → Λ)

local notation "Pt" => (Dart D → UnitSphere)
local notation "Fibre₀" => (Dart D → R²)
local notation "Chords" s:max =>
  HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)
local notation "Tag" => (Σ s : Finset D, Chords s × Chords s)
local notation "Fam" => (fun k : Tag ↦ fun p : ℝ × Λ ↦
  NativeRelativeContinuation.selectedCompactRelativeData
    (Qf k.1) (Qr k.1) (bf k.1) (br k.1) p.1 p.2)
local notation "Lo" => (fun _ : Tag ↦ fun _ : ℝ × Λ ↦
  fun _ : ChordInterval ↦ G.vertexConstraint)
local notation "Hi" => (fun k : Tag ↦ fun _ : ℝ × Λ ↦
  fun _ : ChordInterval ↦ edgeStage k.1)
local notation "Inputs" => (fun k : Tag ↦ k.2.1.val)
local notation "Outputs" => (fun k : Tag ↦ k.2.2.val)

variable (ChartIndex : Tag → Type*) (δ : ℝ)
  (planes : ∀ k, ChartIndex k → Bool → ℝ → Submodule ℝ Fibre₀)
  (sections : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × Λ) → StripLp (E := Fibre₀) 4)
  (readouts : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × Λ) → C(ChordInterval × ChordInterval, Pt))
  (domains : ∀ k j, Set (StripW1p δ (planes k j) 4 × (ℝ × Λ)))
  (charts : ∀ k, OriginalWeightedCharts
    (Fam k) (Lo k) (Hi k) (Inputs k) (Outputs k)
    (fun _ : ChartIndex k ↦ Fibre₀) δ (planes k) (sections k) (readouts k) (domains k))

/-- All full original ordinary endpoint pairs, at every stage, share one
countable chart collection for the actual selected compact round trips. -/
theorem ordinary_allStages_countableNativeJointZeroCover
    (hLocal : ∀ k, LocalChartsAtPositiveSolutions
      (Fam k) (Lo k) (Hi k) (Inputs k) (Outputs k)
      (fun _ : ChartIndex k ↦ Fibre₀) δ (planes k) (sections k) (readouts k)
      (domains k) (charts k)) :
    ∃ J : Set (Sigma ChartIndex), J.Countable ∧
      (∀ k j, (⟨k, j⟩ : Sigma ChartIndex) ∈ J →
        SeparableSpace (StripW1p δ (planes k j) 4 × ℝ) ∧
          IsOpen (charts k j).toJointZeroChart.positiveSourceDomain) ∧
      ∀ k p
        (u : ContinuationStrip (Fam k p) (Lo k p) (Hi k p) (Inputs k) (Outputs k))
        (_hp : 0 < p.1), ∃ j,
        (⟨k, j⟩ : Sigma ChartIndex) ∈ J ∧
        ∃ q : (charts k j).toJointZeroChart.PositiveSourceZero,
          ((charts k j).toJointZeroChart.positiveHomeomorph q).val.val =
            nativePoint (Fam k) (Lo k) (Hi k) (Inputs k) (Outputs k) p u ∧
          q.val.1.2 = p.1 ∧ q.val.2 = p.2 ∧
          (q.val.1.1, (q.val.1.2, q.val.2)) ∈ domains k j ∧
          sections k j (q.val.1.1, (q.val.1.2, q.val.2)) = 0 ∧
          readouts k j (q.val.1.1, (q.val.1.2, q.val.2)) = u.map := by
  let : Finite Tag := ordinary_fullPairs_finite G φ axes F aL P
  let : Countable Tag := inferInstance
  let : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  exact countableNativeJointZeroCover_allProblems
    (fun _ : Tag ↦ Fibre₀) (fun _ : Tag ↦ Fibre₀) (fun _ : Tag ↦ Pt)
    (fun _ : Tag ↦ sphereProductModel (Dart D))
    (fun _ : Tag ↦ sphereProductForm (Dart D)) (fun _ : Tag ↦ Λ)
    Fam Lo Hi Inputs Outputs ChartIndex (fun _ _ ↦ Fibre₀) δ planes
    sections readouts domains charts hLocal

end Ordinary

section Moving

open NativeCylindricalEdgeFirst CylindricalGraphBraneAttachment
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
  NativeCylindricalSelectedComparison
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq D]
  {G : Graph V D} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : D}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart D → Vec3} {U : Set (Dart D → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart D)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "RD" => RemainingDart edge
local notation "Pt" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Fibre₀" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart D))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart D))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (pstar : Λ) (bstar : Finset D → Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Stage" => {s : Finset D // edge ∉ s}
local notation "Datum" s:max => retainedData hQ W pstar s.val (bstar s.val)
local notation "Ends" s:max d:max => HamiltonianChord (Datum s)
  (NativeCylindricalSelectedComparison.movingLowerTrack
    G edge hRef Up hUp WB a d chordStart) (upperBrane edge hR s.val).support
local notation "Tag" => (Σ s : Stage, Σ d : Bool, Ends s d × Ends s d)

variable
  (K : ∀ s : Stage, ∀ d : Bool,
    Family G φ edge hRef Up hUp hR WB s.val a (Datum s) d)
  (β : Stage → Bool → Λ)

local notation "Fam" => (fun k : Tag ↦ fun p : ℝ × (Λ × Λ) ↦
  NativeRelativeContinuationMoving.translatedData
    (K k.1 k.2.1).family (K k.1 (!k.2.1)).family
    (β k.1 k.2.1) (β k.1 (!k.2.1)) p.1 p.2)
local notation "Lo" => (fun k : Tag ↦ fun p : ℝ × (Λ × Λ) ↦
  NativeRelativeContinuationMoving.lowerTrack G edge hRef Up hUp WB a k.2.1 p.1)
local notation "Hi" => (fun k : Tag ↦ fun _ : ℝ × (Λ × Λ) ↦
  fun _ : ChordInterval ↦ (upperBrane edge hR k.1.val).support)
local notation "Inputs" => (fun k : Tag ↦ k.2.2.1.val)
local notation "Outputs" => (fun k : Tag ↦ k.2.2.2.val)

variable (ChartIndex : Tag → Type*) (δ : ℝ)
  (planes : ∀ k, ChartIndex k → Bool → ℝ → Submodule ℝ Fibre₀)
  (sections : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × (Λ × Λ)) → StripLp (E := Fibre₀) 4)
  (readouts : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × (Λ × Λ)) →
      C(ChordInterval × ChordInterval, Pt))
  (domains : ∀ k j, Set (StripW1p δ (planes k j) 4 × (ℝ × (Λ × Λ))))
  (charts : ∀ k, OriginalWeightedCharts
    (Fam k) (Lo k) (Hi k) (Inputs k) (Outputs k)
    (fun _ : ChartIndex k ↦ Fibre₀) δ (planes k) (sections k) (readouts k) (domains k))

/-- One countable collection covers both directions at every retained
proper stage and every ordered pair of full starting-graph chords, using
the same selected cylindrical members and comparison parameters. -/
theorem retainedMoving_allStages_countableNativeJointZeroCover
    (hLocal : ∀ k, LocalChartsAtPositiveSolutions
      (Fam k) (Lo k) (Hi k) (Inputs k) (Outputs k)
      (fun _ : ChartIndex k ↦ Fibre₀) δ (planes k) (sections k) (readouts k)
      (domains k) (charts k)) :
    ∃ J : Set (Sigma ChartIndex), J.Countable ∧
      (∀ k j, (⟨k, j⟩ : Sigma ChartIndex) ∈ J →
        SeparableSpace (StripW1p δ (planes k j) 4 × ℝ) ∧
          IsOpen (charts k j).toJointZeroChart.positiveSourceDomain) ∧
      ∀ k p
        (u : ContinuationStrip (Fam k p) (Lo k p) (Hi k p) (Inputs k) (Outputs k))
        (_hp : 0 < p.1), ∃ j,
        (⟨k, j⟩ : Sigma ChartIndex) ∈ J ∧
        ∃ q : (charts k j).toJointZeroChart.PositiveSourceZero,
          ((charts k j).toJointZeroChart.positiveHomeomorph q).val.val =
            nativePoint (Fam k) (Lo k) (Hi k) (Inputs k) (Outputs k) p u ∧
          q.val.1.2 = p.1 ∧ q.val.2 = p.2 ∧
          (q.val.1.1, (q.val.1.2, q.val.2)) ∈ domains k j ∧
          sections k j (q.val.1.1, (q.val.1.2, q.val.2)) = 0 ∧
          readouts k j (q.val.1.1, (q.val.1.2, q.val.2)) = u.map := by
  let : Finite Tag := movingRoundTrip_fullPairs_finite hQ W pstar bstar
  let : Countable Tag := inferInstance
  let : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  exact countableNativeJointZeroCover_allProblems
    (fun _ : Tag ↦ Fibre₀) (fun _ : Tag ↦ Fibre₀) (fun _ : Tag ↦ Pt)
    (fun _ : Tag ↦ Model) (fun _ : Tag ↦ edgeForm RD)
    (fun _ : Tag ↦ Λ × Λ)
    Fam Lo Hi Inputs Outputs ChartIndex (fun _ _ ↦ Fibre₀) δ planes
    sections readouts domains charts hLocal

end Moving

end JainFirst.Unconditional.RelativeHomotopyChartCover
