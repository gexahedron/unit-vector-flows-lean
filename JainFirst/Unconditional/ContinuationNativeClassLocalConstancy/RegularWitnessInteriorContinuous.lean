module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback

/-! Coefficient evaluation is continuous on the actual fixed-member native
continuation carrier, by its original compactified-map readout. No index,
quotient, compactification, or boundary weight is constructed here. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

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

/-- Evaluation of the original fixed-pair continuation class is continuous
on any actual fixed-member fibre with continuous original map readout.
In particular this applies unchanged to the selected index-one subtype. -/
theorem continuous_fixedPair_class_evaluation_of_regularAt
    {Y F : Type} [TopologicalSpace Y] [TopologicalSpace F]
    (read : Y → ContinuationStrip (family.data a) (fun _ ↦ low) (fun _ ↦ high) input output)
    (hMap : Continuous fun y ↦ (read y).map)
    (hReg : ∀ y, NativeRegularAt (Z := Z) family δ (fun _ ↦ low) (fun _ ↦ high)
      lowerBrane upperBrane input output (a,(read y).map))
    (eval : ↥(PolygonClass (TopCat.of M) (stripLabels low high)) → F) :
    Continuous fun y ↦ eval (read y).polygonClass := by
  apply continuous_def.2
  intro A hA
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨U,hU,hyU,hEq⟩ :=
    exists_native_polygonClass_neighborhood_of_regularAt (read y) (hReg y)
  have hNear : (fun z ↦ (read z).map) ⁻¹' U ∈ 𝓝 y := (hU.preimage hMap).mem_nhds hyU
  refine Filter.mem_of_superset hNear fun z hz ↦ ?_
  change (read z).map ∈ U at hz
  change eval (read y).polygonClass ∈ A at hy
  change eval (read z).polygonClass ∈ A
  rw [← hEq (read z) hz]
  exact hy

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.continuous_fixedPair_class_evaluation_of_regularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.continuous_fixedPair_class_evaluation_of_regularAt
