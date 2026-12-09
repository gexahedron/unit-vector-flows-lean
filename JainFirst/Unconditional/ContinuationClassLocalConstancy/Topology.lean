module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local constancy in the original native continuation topology

The source is the actual `ContinuationStrip` type, with the topology induced
by its original compactified map. This is the native map topology used by the
retained zero-chart homeomorphisms. No translation quotient, chosen class, or
replacement strip is introduced.

The geometric neighbourhood theorem is supplied by the already tracked
`ContinuationNativeClassLocalConstancy` construction: its radial homotopy
keeps the complete end paths and the two boundary labels fixed. This file
records its topological consequence and restriction to any native subfibre.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Square" => ChordInterval × ChordInterval

section NativeTopology

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (D : ContinuationData form) (lower upper : ChordInterval → Set M)
  (input output : C(ChordInterval, M))

/-- The native topology is induced by the literal original compactified
map; the equation, boundary tracks and full chord paths remain fixed. -/
@[instance_reducible]
def nativeTopology : TopologicalSpace (ContinuationStrip D lower upper input output) :=
  TopologicalSpace.induced (fun u : ContinuationStrip D lower upper input output ↦ u.map)
    inferInstance

variable {D lower upper input output}

/-- Local constancy of an actual native class, in the same compact-map
topology used by the original retained continuation atlas. -/
def NativeClassLocallyConstant {A : Type}
    (cl : ContinuationStrip D lower upper input output → A) : Prop :=
  @IsLocallyConstant _ _ (nativeTopology D lower upper input output) cl

/-- Open neighbourhoods in the original compact-map space give local
constancy on the actual native continuation carrier. -/
theorem nativeClassLocallyConstant_of_neighborhoods {A : Type}
    (cl : ContinuationStrip D lower upper input output → A)
    (h : ∀ u : ContinuationStrip D lower upper input output,
      ∃ U : Set C(Square, M), IsOpen U ∧ u.map ∈ U ∧
      ∀ v : ContinuationStrip D lower upper input output,
        v.map ∈ U → cl u = cl v) :
    NativeClassLocallyConstant cl := by
  let _ := nativeTopology D lower upper input output
  change IsLocallyConstant cl
  apply (IsLocallyConstant.iff_exists_open cl).2
  intro u
  obtain ⟨U, hU, hu, hClass⟩ := h u
  refine ⟨(fun v : ContinuationStrip D lower upper input output ↦ v.map) ⁻¹' U,
    hU.preimage continuous_induced_dom, hu, ?_⟩
  intro v hv
  exact (hClass v hv).symm

/-- A continuous original native map readout preserves local constancy.
This applies to the actual atlas chart and to its native index fibres. -/
theorem locallyConstant_of_continuous_native_readout {A Y : Type}
    [TopologicalSpace Y]
    {cl : ContinuationStrip D lower upper input output → A}
    (h : NativeClassLocallyConstant cl)
    (read : Y → ContinuationStrip D lower upper input output)
    (hMap : Continuous fun y ↦ (read y).map) :
    IsLocallyConstant fun y ↦ cl (read y) := by
  let _ := nativeTopology D lower upper input output
  have hRead : Continuous read := continuous_induced_rng.2 hMap
  have hLoc : IsLocallyConstant cl := h
  exact hLoc.comp_continuous hRead

/-- Every native subfibre, with its original subspace topology, inherits
the same labelled class. In particular no new index or class is selected. -/
theorem nativeClassLocallyConstant_restrict {A : Type}
    {cl : ContinuationStrip D lower upper input output → A}
    (h : NativeClassLocallyConstant cl)
    (P : ContinuationStrip D lower upper input output → Prop) :
    letI := nativeTopology D lower upper input output
    IsLocallyConstant fun u : {u : ContinuationStrip D lower upper input output // P u} ↦
      cl u.val := by
  let _ := nativeTopology D lower upper input output
  have hLoc : IsLocallyConstant cl := h
  exact hLoc.comp_continuous continuous_subtype_val

/-- The index-one restriction retains the caller's identical native index
function. Local constancy holds before any index restriction is made. -/
theorem nativeClassLocallyConstant_indexOne {A : Type}
    {cl : ContinuationStrip D lower upper input output → A}
    (h : NativeClassLocallyConstant cl)
    (index : ContinuationStrip D lower upper input output → ℤ) :
    letI := nativeTopology D lower upper input output
    IsLocallyConstant fun u : {u : ContinuationStrip D lower upper input output // index u = 1} ↦
      cl u.val :=
  nativeClassLocallyConstant_restrict h (fun u ↦ index u = 1)

end NativeTopology

section FixedPair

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
  {input output : C(ChordInterval, M)} {c : HilbertParameters}

/-- The literal original polygon class is locally constant on every
fixed-pair native fibre of a retained regular member, at the same weight. -/
theorem fixedPair_polygonClass_locallyConstant
    (hReg : ∀ u : ContinuationStrip (family.data c)
      (fun _ ↦ low) (fun _ ↦ high) input output,
      NativeRegularAt (Z := Z) family δ (fun _ ↦ low) (fun _ ↦ high)
        lowerBrane upperBrane input output (c, u.map)) :
    NativeClassLocallyConstant
      (fun u : ContinuationStrip (family.data c)
        (fun _ ↦ low) (fun _ ↦ high) input output ↦ u.polygonClass) := by
  apply nativeClassLocallyConstant_of_neighborhoods
  intro u
  exact exists_native_polygonClass_neighborhood_of_regularAt u (hReg u)

end FixedPair

end JainFirst.Unconditional.ContinuationClassLocalConstancy
