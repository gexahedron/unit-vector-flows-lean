module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.AllProblems
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Selected
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces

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
  HamiltonianChord (OrdinaryStageFamily.data P s) (Graph.vertexConstraint G) (edgeStage s)
local notation "Tag" => (Σ s : Finset D, Chords s × Chords s)
local notation "Fam" => (fun k : Tag ↦ fun p : ℝ × Λ ↦
  NativeRelativeContinuation.selectedCompactRelativeData
    (Qf (Sigma.fst k)) (Qr (Sigma.fst k)) (bf (Sigma.fst k)) (br (Sigma.fst k))
    (Prod.fst p) (Prod.snd p))
local notation "Lo" => (fun _ : Tag ↦ fun _ : ℝ × Λ ↦
  fun _ : ChordInterval ↦ Graph.vertexConstraint G)
local notation "Hi" => (fun k : Tag ↦ fun _ : ℝ × Λ ↦
  fun _ : ChordInterval ↦ edgeStage (Sigma.fst k))
local notation "Inputs" => (fun k : Tag ↦ Subtype.val (Prod.fst (Sigma.snd k)))
local notation "Outputs" => (fun k : Tag ↦ Subtype.val (Prod.snd (Sigma.snd k)))

variable
  (ChartIndex : (Σ s : Finset D,
    HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s) ×
    HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)) → Type*) (δ : ℝ)
  (planes : ∀ k, ChartIndex k → Bool → ℝ → Submodule ℝ (Dart D → R²))
  (sections : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × Λ) → StripLp (E := Dart D → R²) 4)
  (readouts : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × Λ) →
      C(ChordInterval × ChordInterval, Dart D → UnitSphere))
  (domains : ∀ k j, Set (StripW1p δ (planes k j) 4 × (ℝ × Λ)))
  (charts : ∀ k, OriginalWeightedCharts
    (fun p : ℝ × Λ ↦ NativeRelativeContinuation.selectedCompactRelativeData
      (Qf (Sigma.fst k)) (Qr (Sigma.fst k)) (bf (Sigma.fst k)) (br (Sigma.fst k))
      (Prod.fst p) (Prod.snd p))
    (fun _ : ℝ × Λ ↦ fun _ : ChordInterval ↦ G.vertexConstraint)
    (fun _ : ℝ × Λ ↦ fun _ : ChordInterval ↦ edgeStage (Sigma.fst k))
    (Subtype.val (Prod.fst (Sigma.snd k))) (Subtype.val (Prod.snd (Sigma.snd k)))
    (fun _ : ChartIndex k ↦ (Dart D → R²))
    δ (planes k) (sections k) (readouts k) (domains k))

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
    (fun _ : Tag ↦ Fibre₀)
    (fun _ : Tag ↦ ModelPi (fun _ : Dart D ↦ R²)) (fun _ : Tag ↦ Pt)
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
local notation "Datum" s:max =>
  retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s))
local notation "Ends" s:max d:max => HamiltonianChord (Datum s)
  (NativeCylindricalSelectedComparison.movingLowerTrack
    G edge hRef Up hUp WB a d chordStart)
  (BraneData.support (upperBrane edge hR (Subtype.val s)))
local notation "Tag" => (Σ s : Stage, Σ d : Bool, Ends s d × Ends s d)

variable
  (K : ∀ s : {s : Finset D // edge ∉ s}, ∀ d : Bool,
    Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart D))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      (NativeCylindricalAdmissible.bufferedWindow W) (Subtype.val s) a
      (retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s))) d)
  (β : {s : Finset D // edge ∉ s} → Bool → Λ)

local notation "Fam" => (fun k : Tag ↦ fun p : ℝ × (Λ × Λ) ↦
  NativeRelativeContinuationMoving.translatedData
    (Family.family (K (Sigma.fst k) (Sigma.fst (Sigma.snd k))))
    (Family.family (K (Sigma.fst k) (Bool.not (Sigma.fst (Sigma.snd k)))))
    (β (Sigma.fst k) (Sigma.fst (Sigma.snd k)))
    (β (Sigma.fst k) (Bool.not (Sigma.fst (Sigma.snd k))))
    (Prod.fst p) (Prod.snd p))
local notation "Lo" => (fun k : Tag ↦ fun p : ℝ × (Λ × Λ) ↦
  NativeRelativeContinuationMoving.lowerTrack G edge hRef Up hUp WB a
    (Sigma.fst (Sigma.snd k)) (Prod.fst p))
local notation "Hi" => (fun k : Tag ↦ fun _ : ℝ × (Λ × Λ) ↦
  fun _ : ChordInterval ↦
    BraneData.support (upperBrane edge hR (Subtype.val (Sigma.fst k))))
local notation "Inputs" => (fun k : Tag ↦
  Subtype.val (Prod.fst (Sigma.snd (Sigma.snd k))))
local notation "Outputs" => (fun k : Tag ↦
  Subtype.val (Prod.snd (Sigma.snd (Sigma.snd k))))

variable
  (ChartIndex : (Σ s : {s : Finset D // edge ∉ s}, Σ d : Bool,
    HamiltonianChord (retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s)))
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (Native.Slice.Block.productStructure_compatible (Dart D))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a d chordStart)
      (BraneData.support (upperBrane edge hR (Subtype.val s))) ×
    HamiltonianChord (retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s)))
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (Native.Slice.Block.productStructure_compatible (Dart D))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a d chordStart)
      (BraneData.support (upperBrane edge hR (Subtype.val s)))) → Type*) (δ : ℝ)
  (planes : ∀ k, ChartIndex k → Bool → ℝ →
    Submodule ℝ ((ℂ × (R² × R²)) × (RemainingDart edge → R²)))
  (sections : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × (Λ × Λ)) →
      StripLp (E := ((ℂ × (R² × R²)) × (RemainingDart edge → R²))) 4)
  (readouts : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × (Λ × Λ)) →
      C(ChordInterval × ChordInterval,
        CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)))
  (domains : ∀ k j, Set (StripW1p δ (planes k j) 4 × (ℝ × (Λ × Λ))))
  (charts : ∀ k : (Σ s : {s : Finset D // edge ∉ s}, Σ d : Bool,
    HamiltonianChord (retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s)))
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (Native.Slice.Block.productStructure_compatible (Dart D))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a d chordStart)
      (BraneData.support (upperBrane edge hR (Subtype.val s))) ×
    HamiltonianChord (retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s)))
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (Native.Slice.Block.productStructure_compatible (Dart D))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a d chordStart)
      (BraneData.support (upperBrane edge hR (Subtype.val s)))), OriginalWeightedCharts
    (fun p : ℝ × (Λ × Λ) ↦ NativeRelativeContinuationMoving.translatedData
      (Family.family (K (Sigma.fst k) (Sigma.fst (Sigma.snd k))))
      (Family.family (K (Sigma.fst k) (Bool.not (Sigma.fst (Sigma.snd k)))))
      (β (Sigma.fst k) (Sigma.fst (Sigma.snd k)))
      (β (Sigma.fst k) (Bool.not (Sigma.fst (Sigma.snd k))))
      (Prod.fst p) (Prod.snd p))
    (fun p : ℝ × (Λ × Λ) ↦ NativeRelativeContinuationMoving.lowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart D))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a
      (Sigma.fst (Sigma.snd k)) (Prod.fst p))
    (fun _ : ℝ × (Λ × Λ) ↦ fun _ : ChordInterval ↦
      BraneData.support (upperBrane edge hR (Subtype.val (Sigma.fst k))))
    (Subtype.val (Prod.fst (Sigma.snd (Sigma.snd k))))
    (Subtype.val (Prod.snd (Sigma.snd (Sigma.snd k))))
    (fun _ : ChartIndex k ↦ ((ℂ × (R² × R²)) × (RemainingDart edge → R²)))
    δ (planes k) (sections k) (readouts k) (domains k))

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
    (fun _ : Tag ↦ Fibre₀)
    (fun _ : Tag ↦ ModelProd (ModelProd ℂ (ModelProd R² R²))
      (ModelPi (fun _ : RD ↦ R²))) (fun _ : Tag ↦ Pt)
    (fun _ : Tag ↦ Model) (fun _ : Tag ↦ edgeForm RD)
    (fun _ : Tag ↦ Λ × Λ)
    Fam Lo Hi Inputs Outputs ChartIndex (fun _ _ ↦ Fibre₀) δ planes
    sections readouts domains charts hLocal

end Moving

end JainFirst.Unconditional.RelativeHomotopyChartCover
