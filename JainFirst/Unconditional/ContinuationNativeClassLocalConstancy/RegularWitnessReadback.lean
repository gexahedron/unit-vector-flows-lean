module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessClass
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView

/-! Exact polygon-class readbacks of an existing retained regularity witness.
The compact branch keeps its fixed analytic pair; the moving branch changes
only the lower coefficient label, retaining its original native tube. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {low high : Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval,M)} {a : Λ}

/-- The original polygon class is locally constant for a fixed-pair native
continuation, without changing its map, end paths, weight or chart. -/
theorem exists_native_polygonClass_neighborhood_of_regularAt
    (u : ContinuationStrip (family.data a) (fun _ ↦ low) (fun _ ↦ high) input output)
    (hReg : NativeRegularAt (Z := Z) family δ (fun _ ↦ low) (fun _ ↦ high)
      lowerBrane upperBrane input output (a,u.map)) :
    ∃ U : Set C(Square,M), IsOpen U ∧ u.map ∈ U ∧
      ∀ v : ContinuationStrip (family.data a) (fun _ ↦ low) (fun _ ↦ high) input output,
        v.map ∈ U → u.polygonClass = v.polygonClass := by
  obtain ⟨U,hU,hCenter,hClass⟩ := exists_native_signedClass_neighborhood_of_regularAt u hReg
    (fun _ ↦ subset_rfl) (fun _ ↦ subset_rfl)
  refine ⟨U,hU,hCenter,fun v hv ↦ ?_⟩
  simpa only [ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass] using hClass v hv

/-- The actual moving strip's coefficient-only view is read in the original
fixed coefficient pair, while local topology uses the true moving track. -/
theorem exists_native_coefficientView_class_neighborhood_of_regularAt
    {lo : ChordInterval → Set M} (hIncl : ∀ s, lo s ⊆ low)
    (u : ContinuationStrip (family.data a) lo (fun _ ↦ high) input output)
    (hReg : NativeRegularAt (Z := Z) family δ lo (fun _ ↦ high)
      lowerBrane upperBrane input output (a,u.map)) :
    ∃ U : Set C(Square,M), IsOpen U ∧ u.map ∈ U ∧
      ∀ v : ContinuationStrip (family.data a) lo (fun _ ↦ high) input output,
        v.map ∈ U → (coefficientView hIncl u).polygonClass = (coefficientView hIncl v).polygonClass := by
  obtain ⟨U,hU,hCenter,hClass⟩ := exists_native_signedClass_neighborhood_of_regularAt u hReg hIncl
    (fun _ ↦ subset_rfl)
  refine ⟨U,hU,hCenter,fun v hv ↦ ?_⟩
  simpa only [coefficientView_class_readback] using hClass v hv

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_polygonClass_neighborhood_of_regularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_polygonClass_neighborhood_of_regularAt

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_coefficientView_class_neighborhood_of_regularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_coefficientView_class_neighborhood_of_regularAt
