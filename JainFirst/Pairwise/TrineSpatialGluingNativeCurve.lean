module

public import JainFirst.Pairwise.TrineSpatialGluingNativeIndexQuotient
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore
import all Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# A genuine local curve in the original native strip quotient

The one-dimensional sliced kernel of an actual native gluing chart
gives real coordinates on its zero set by the Banach implicit function
theorem. Composing with the realized native quotient chart gives an
open partial homeomorphism of the original translation quotient with
the real line. The inverse has a smooth lift to the original slice.

This is a local statement at a recovered strip. It does not assert
existence of a smooth recovery or a collar parametrized by neck length.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 140000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ : ℝ}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- The inherited norm with the topology already used by the literal
native slice and its realized quotient chart. -/
@[expose, instance_reducible] def nativeCurveSliceNormedAddCommGroup
    (C : StripChart D input output 4 δ) : NormedAddCommGroup C.slice.ker := by
  let N := C.slice.ker.normedAddCommGroup
  have htop : (inferInstance : TopologicalSpace C.slice.ker) =
      N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
  exact
    { toNorm := N.toNorm
      toAddCommGroup := C.slice.ker.addCommGroup
      toMetricSpace := N.toMetricSpace.replaceTopology htop
      dist_eq := N.dist_eq }

attribute [local instance] nativeCurveSliceNormedAddCommGroup

/-- The inherited real action on the same native slice. -/
@[expose, instance_reducible] def nativeCurveSliceNormedSpace
    (C : StripChart D input output 4 δ) : NormedSpace ℝ C.slice.ker := by
  exact
    { __ := C.slice.ker.module
      norm_smul_le a x := norm_smul_le a (x.val : StripW1p δ C.planes 4) }

attribute [local instance] nativeCurveSliceNormedSpace

/-- The original quotient packet together with a real-coordinate
implicit-function model of its actual sliced equation. -/
structure TrineSpatialGluingNativeCurveData (g : Strip D input output) (δ : ℝ) where
  quotient : TrineSpatialGluingNativeQuotientData g δ
  model : @GluingNativeCurve.ImplicitCurveData
    quotient.chart.slice.ker (StripLp (E := TrineArcFibre) 4)
    (nativeCurveSliceNormedAddCommGroup quotient.chart)
    (nativeCurveSliceNormedSpace quotient.chart) _ _
    (fun x : quotient.chart.slice.ker ↦ quotient.chart.sectionMap x.val)
    ((fderiv ℝ quotient.chart.sectionMap 0).comp quotient.chart.slice.ker.subtypeL)
    0 quotient.section_zero (Subtype.val ⁻¹' quotient.chart.region)

/-- The zero of a realized chart is the original strip's translation
class, using its literal compactified map. -/
theorem TrineSpatialGluingNativeQuotientData.quotient_zero
    {g : Strip D input output} (Q : TrineSpatialGluingNativeQuotientData g δ) :
    Q.chart.quotientChart ⟨0, Q.section_zero⟩ =
      stripPoint D input output ⟨g, Q.native.nonstationary⟩ := by
  let b : {x : Q.chart.slice.ker //
      x.val ∈ Q.chart.region ∧ Q.chart.sectionMap x.val = 0} :=
    ⟨0, Q.zero_mem, Q.section_zero⟩
  rw [Q.realized.2.2.2.1 b]
  apply Quotient.sound
  refine ⟨0, fun s t ↦ ?_⟩
  rw [add_zero]
  exact congrArg (fun m ↦ m (stripParameter s, t))
    ((Q.realized.2.1 b).trans Q.map_zero)

/-- Construct the local curve from the smooth native section, preserving
the supplied quotient packet exactly. No parametrization is an input. -/
theorem TrineSpatialGluingNativeQuotientData.exists_curveData
    {g : Strip D input output} (Q : TrineSpatialGluingNativeQuotientData g δ) :
    ∃ A : TrineSpatialGluingNativeCurveData g δ, A.quotient = Q := by
  let C := Q.chart
  let : CompleteSpace (StripW1p δ C.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace C.slice.ker := C.slice.isClosed_ker.completeSpace_coe
  obtain ⟨_, _, _, _, hOpen, _, _, hSmooth, _⟩ := Q.realized.1
  let f : C.slice.ker → StripLp (E := TrineArcFibre) 4 := fun x ↦ C.sectionMap x.val
  let L : C.slice.ker →L[ℝ] StripLp (E := TrineArcFibre) 4 :=
    (fderiv ℝ C.sectionMap 0).comp C.slice.ker.subtypeL
  let U : Set C.slice.ker := Subtype.val ⁻¹' C.region
  have hU : IsOpen U := hOpen.preimage continuous_subtype_val
  have hf : ContDiffOn ℝ ∞ f U :=
    hSmooth.comp C.slice.ker.subtypeL.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hFull : HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap 0) 0 :=
    ((hSmooth.contDiffAt (hOpen.mem_nhds Q.zero_mem)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt f L 0 := hFull.comp 0 C.slice.ker.subtypeL.hasFDerivAt
  obtain ⟨model⟩ := GluingNativeCurve.exists_implicitCurveData f L 0 Q.section_zero U hU
    Q.zero_mem hf hL Q.sliced_fredholm Q.sliced_surjective Q.sliced_kernel_dim
  exact ⟨⟨Q, model⟩, rfl⟩

namespace TrineSpatialGluingNativeCurveData

variable {g : Strip D input output} (A : TrineSpatialGluingNativeCurveData g δ)

/-- Real coordinates on the original native translation quotient. -/
@[expose] def coordinate : OpenPartialHomeomorph (StripModuli input output) ℝ :=
  A.quotient.chart.quotientChart.symm.trans A.model.chart

/-- The implicit zero-set chart lies in the realized native chart. -/
theorem model_source_subset : A.model.chart.source ⊆ A.quotient.chart.quotientChart.source := by
  intro z hz
  rw [A.quotient.realized.2.2.1]
  exact A.model.source_subset z hz

/-- The real coordinate has precisely the open target furnished by the
implicit function theorem. -/
theorem coordinate_target : A.coordinate.target = A.model.chart.target := by
  rw [coordinate, OpenPartialHomeomorph.trans_target]
  apply inter_eq_left.mpr
  intro t ht
  exact A.model_source_subset (A.model.chart.map_target ht)

/-- The class of the original recovered strip lies in the coordinate
neighbourhood. -/
theorem point_mem_coordinate_source :
    stripPoint D input output ⟨g, A.quotient.native.nonstationary⟩ ∈ A.coordinate.source := by
  have hz : (⟨0, A.quotient.section_zero⟩ :
      {x : A.quotient.chart.slice.ker // A.quotient.chart.sectionMap x.val = 0}) ∈
      A.quotient.chart.quotientChart.source := A.model_source_subset A.model.center_mem
  rw [← A.quotient.quotient_zero]
  refine ⟨A.quotient.chart.quotientChart.map_source hz, ?_⟩
  change A.quotient.chart.quotientChart.symm
    (A.quotient.chart.quotientChart ⟨0, A.quotient.section_zero⟩) ∈ A.model.chart.source
  rw [A.quotient.chart.quotientChart.left_inv hz]
  exact A.model.center_mem

/-- The recovered strip has real coordinate zero. -/
theorem coordinate_point :
    A.coordinate (stripPoint D input output ⟨g, A.quotient.native.nonstationary⟩) = 0 := by
  have hz := A.model_source_subset A.model.center_mem
  rw [← A.quotient.quotient_zero]
  change A.model.chart (A.quotient.chart.quotientChart.symm
    (A.quotient.chart.quotientChart ⟨0, A.quotient.section_zero⟩)) = 0
  rw [A.quotient.chart.quotientChart.left_inv hz]
  exact A.model.center_zero

/-- The coordinate origin lies in its open target. -/
theorem zero_mem_coordinate_target : (0 : ℝ) ∈ A.coordinate.target := by
  rw [← A.coordinate_point]
  exact A.coordinate.map_source A.point_mem_coordinate_source

/-- The inverse coordinate takes zero to the original translation class. -/
theorem coordinate_symm_zero :
    A.coordinate.symm 0 = stripPoint D input output ⟨g, A.quotient.native.nonstationary⟩ := by
  rw [← A.coordinate_point]
  exact A.coordinate.left_inv A.point_mem_coordinate_source

/-- The smooth lift of the inverse quotient coordinate into the actual
translation slice of the native weighted completion. -/
@[expose] def sliceCurve (t : ℝ) : A.quotient.chart.slice.ker :=
  (A.model.chart.symm t).val

theorem sliceCurve_smooth : ContDiffOn ℝ ∞ A.sliceCurve A.coordinate.target := by
  rw [A.coordinate_target]
  exact A.model.inverse_smooth

theorem sliceCurve_zero : A.sliceCurve 0 = 0 := by
  rw [sliceCurve, ← A.model.center_zero, A.model.chart.left_inv A.model.center_mem]

theorem sliceCurve_derivative : HasFDerivAt A.sliceCurve A.model.tangent 0 :=
  A.model.inverse_derivative

theorem sliceCurve_region (t : ℝ) (ht : t ∈ A.coordinate.target) :
    (A.sliceCurve t).val ∈ A.quotient.chart.region :=
  A.model.source_subset _ (A.model.chart.map_target (A.coordinate_target ▸ ht))

theorem sliceCurve_section_zero (t : ℝ) :
    A.quotient.chart.sectionMap (A.sliceCurve t).val = 0 := (A.model.chart.symm t).property

/-- Each inverse coordinate is represented by the realized strip at
the corresponding smooth slice point. -/
theorem coordinate_symm_eq_represent (t : ℝ) (ht : t ∈ A.coordinate.target) :
    A.coordinate.symm t = stripPoint D input output
      (A.quotient.chart.represent
        ⟨A.sliceCurve t, A.sliceCurve_region t ht, A.sliceCurve_section_zero t⟩) := by
  change A.quotient.chart.quotientChart (A.model.chart.symm t) = _
  exact A.quotient.realized.2.2.2.1
    ⟨A.sliceCurve t, A.sliceCurve_region t ht, A.sliceCurve_section_zero t⟩

end TrineSpatialGluingNativeCurveData

end JainFirst.Pairwise.TrineAmbient
