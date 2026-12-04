module

public import JainFirst.Floer.GraphDiscNativeMarkedSection
public import JainFirst.Floer.GraphActiveDiscPhysicalOrbit
public import JainFirst.Floer.RoundTrineDiscMarkedReturnQuotient
public import JainFirst.Floer.RoundTrineDiscAmbientMarkedQuotient
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscMarkedReturnQuotient
import all JainFirst.Floer.RoundTrineDiscAmbientMarkedQuotient
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-!
# The actual moving trine section and its original native marked quotient

One off-shell trine chart is selected first. Its physical section,
actual source automorphism directions, full and sliced derivatives, and
native marked conformal quotient all use that same chart. The final
restriction changes only the open source neighbourhood and dense core.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The selected off-shell trine chart supplies its own original native
marked conformal chart on the same physical normalized section. -/
theorem exists_graphActiveTrineNativeMarkedSection_of_chart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleRotatedReference i g) 5,
      D.map = d.map ∧ D.residual = roundTrineDiscAmbientResidual hq i d.e ∧
      D.linearization = roundTrineAmbientResidualL i ∧
      D.normalization.slice = roundTrineDiscAmbientSlice hq i := by
  let d₀ := graphActiveTrinePhysicalSlicedSectionOfChart hq i g d
  obtain ⟨hzero, Q, hQ₀, hQ, hQR⟩ :=
    exists_roundTrineDiscMarkedReturnQuotientChart hq i g d.e d.e_zero_mem d.e_zero d.e_flat
  obtain ⟨W, C, hW, hW₀, hWU, hCS, hC₀, hClose⟩ :=
    exists_roundTrineDiscAmbientMarkedQuotient_of_weakChart
      hq i g d.e (roundTrineDiscAmbientResidual hq i d.e) d.residual_zero hzero
      d.U d.open_U (d.core_subset d.zero_core) d.map d.residual_zero_iff
      d.map_readout Q hQ₀ hQ (fun x hx ↦ (hQR x hx).2)
  let D := d₀.restrictOpen W hW hW₀ hWU
  let result : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleRotatedReference i g) 5 := {
    toGraphDiscPhysicalSlicedSection := D
    reference_mark := Subtype.ext (triangleRotatedReference_mark i g)
    zeroChart := C
    zeroChart_source := hCS
    zeroChart_at_zero := hC₀
    zeroChart_physical := by
      intro x hx
      obtain ⟨u, hm, hp, hq⟩ := hClose x hx
      exact ⟨u, Subtype.ext hm, hp, hq⟩ }
  exact ⟨result, rfl, rfl, rfl, rfl⟩

/-- Every actual active trine branch has one physical regular section
with both original source orbits and the original marked conformal chart. -/
theorem exists_graphActiveTrineNativeMarkedSection (hq : 2 < q)
    (i : Fin 3) (a : TrineLevel) :
    Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleClassMarkedSection i a) 5) := by
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i (trineEvaluationRotation i a)
  obtain ⟨D, _, _, _, _⟩ := exists_graphActiveTrineNativeMarkedSection_of_chart hq i
    (trineEvaluationRotation i a) d
  exact ⟨D⟩

end JainFirst.NativeInterface.V2
