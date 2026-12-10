module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.Native
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks

/-!
# The original compact and moving relative families

These applications retain the two supplied selected comparison members.
The compact family has its one original Hilbert direction. The moving
family has its original pair of independent Hilbert directions and the
literal neck-dependent lower track. Both moving endpoints belong to the
same starting-graph carrier of the round trip, rather than opposite
one-way comparison carriers.

Every original residual, tube readout, source domain, weight and trace
plane is an explicit input to the local native zero correspondence.
Countability adds no new geometric choice or regularity premise.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters
local notation "R²" => EuclideanSpace ℝ (Fin 2)

section Compact

variable {D : Type} [Fintype D]
  {A B : StripData (sphereProductForm (Dart D))}
  (Qf : CompactContinuationFamily (E := D) A B)
  (Qr : CompactContinuationFamily (E := D) B A) (bf br : Λ)
  (L₀ L₁ : Set (Dart D → UnitSphere))
  (input output : HamiltonianChord A L₀ L₁)

local notation "Pt" => (Dart D → UnitSphere)
local notation "F" => (Dart D → R²)
local notation "K" => (fun p : ℝ × Λ ↦
  NativeRelativeContinuation.selectedCompactRelativeData Qf Qr bf br
    (Prod.fst p) (Prod.snd p))
local notation "Lo" => (fun _ : ℝ × Λ ↦ fun _ : ChordInterval ↦ L₀)
local notation "Hi" => (fun _ : ℝ × Λ ↦ fun _ : ChordInterval ↦ L₁)

variable {ι : Type*} (δ : ℝ)
  (planes : ι → Bool → ℝ → Submodule ℝ (Dart D → R²))
  (sections : ∀ j, (StripW1p δ (planes j) 4 × (ℝ × Λ)) →
    StripLp (E := Dart D → R²) 4)
  (readouts : ∀ j, (StripW1p δ (planes j) 4 × (ℝ × Λ)) →
    C(ChordInterval × ChordInterval, Dart D → UnitSphere))
  (domains : ∀ j, Set (StripW1p δ (planes j) 4 × (ℝ × Λ)))
  (charts : OriginalWeightedCharts
    (fun p : ℝ × Λ ↦ NativeRelativeContinuation.selectedCompactRelativeData
      Qf Qr bf br (Prod.fst p) (Prod.snd p))
    (fun _ : ℝ × Λ ↦ fun _ : ChordInterval ↦ L₀)
    (fun _ : ℝ × Λ ↦ fun _ : ChordInterval ↦ L₁)
    input.val output.val (fun _ : ι ↦ (Dart D → R²))
    δ planes sections readouts domains)

/-- The countable cover uses the exact compact round trip through bf and br,
including its literal full endpoint paths and one relative Hilbert parameter. -/
theorem compact_countableNativeJointZeroCover
    (hLocal : LocalChartsAtPositiveSolutions K Lo Hi input.val output.val
      (fun _ : ι ↦ F) δ planes sections readouts domains charts) :
    CountableNativeJointZeroCover K Lo Hi input.val output.val
      (fun _ : ι ↦ F) δ planes sections readouts domains charts := by
  let : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  exact countableNativeJointZeroCover_of_localCharts K Lo Hi input.val output.val
    (fun _ : ι ↦ F) δ planes sections readouts domains charts hLocal

end Compact

section Moving

open NativeCylindricalEdgeFirst CylindricalGraphBraneAttachment
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
  NativeCylindricalSelectedComparison

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq D]
  (G : Graph V D) (edge : D)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart D)) (Dart D → UnitSphere)}
  (hRef : (sphereProductForm (Dart D)).Compatible Jref)
  (Up : Finset D × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart D)) (Dart D → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart D)).Compatible (Up i))
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR)
  (a : Dart D → Vec3) (s : Finset D) (forward : Bool)

local notation "RD" => RemainingDart edge
local notation "Pt" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "F" => ((ℂ × (R² × R²)) × (RD → R²))

variable {A : StripData (edgeForm (RemainingDart edge))}
  {O C : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O C)
  (bfirst bsecond : Λ)
  (input output : HamiltonianChord A
    (NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef Up hUp W a forward chordStart)
    (upperBrane edge hR s).support)

local notation "K" => (fun p : ℝ × (Λ × Λ) ↦
  NativeRelativeContinuationMoving.translatedData
    Kfirst Ksecond bfirst bsecond (Prod.fst p) (Prod.snd p))
local notation "Lo" => (fun p : ℝ × (Λ × Λ) ↦
  NativeRelativeContinuationMoving.lowerTrack G edge hRef Up hUp W a forward (Prod.fst p))
local notation "Hi" => (fun _ : ℝ × (Λ × Λ) ↦
  fun _ : ChordInterval ↦ BraneData.support (upperBrane edge hR s))

variable {ι : Type*} (δ : ℝ)
  (planes : ι → Bool → ℝ →
    Submodule ℝ ((ℂ × (R² × R²)) × (RemainingDart edge → R²)))
  (sections : ∀ j, (StripW1p δ (planes j) 4 × (ℝ × (Λ × Λ))) →
    StripLp (E := ((ℂ × (R² × R²)) × (RemainingDart edge → R²))) 4)
  (readouts : ∀ j, (StripW1p δ (planes j) 4 × (ℝ × (Λ × Λ))) →
    C(ChordInterval × ChordInterval,
      CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)))
  (domains : ∀ j, Set (StripW1p δ (planes j) 4 × (ℝ × (Λ × Λ))))
  (charts : OriginalWeightedCharts
    (fun p : ℝ × (Λ × Λ) ↦ NativeRelativeContinuationMoving.translatedData
      Kfirst Ksecond bfirst bsecond (Prod.fst p) (Prod.snd p))
    (fun p : ℝ × (Λ × Λ) ↦ NativeRelativeContinuationMoving.lowerTrack
      G edge hRef Up hUp W a forward (Prod.fst p))
    (fun _ : ℝ × (Λ × Λ) ↦ fun _ : ChordInterval ↦
      BraneData.support (upperBrane edge hR s))
    input.val output.val
    (fun _ : ι ↦ ((ℂ × (R² × R²)) × (RemainingDart edge → R²)))
    δ planes sections readouts domains)

omit [Fintype V] in
/-- The actual moving round trip retains its two selected members,
two relative directions, neck-dependent lower track and unchanged upper
brane. Both full endpoints are on its original starting graph. -/
theorem moving_countableNativeJointZeroCover
    (hLocal : LocalChartsAtPositiveSolutions K Lo Hi input.val output.val
      (fun _ : ι ↦ F) δ planes sections readouts domains charts) :
    CountableNativeJointZeroCover K Lo Hi input.val output.val
      (fun _ : ι ↦ F) δ planes sections readouts domains charts := by
  let : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  exact countableNativeJointZeroCover_of_localCharts K Lo Hi input.val output.val
    (fun _ : ι ↦ F) δ planes sections readouts domains charts hLocal

end Moving

end JainFirst.Unconditional.RelativeHomotopyChartCover
