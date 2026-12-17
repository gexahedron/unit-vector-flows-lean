module

public import JainFirst.Unconditional.NativeInteriorCharts.LocalDimension
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Restrict the original quotient homeomorphism twice: first to the
actual class and then to the original native one-dimensional stratum. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y K C : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]

private theorem localOpenModel_map (e : X ≃ₜ Y) (x : X) (h : LocalOpenModel x K) :
    LocalOpenModel (e x) K := by
  obtain ⟨U,hU,V,hV,⟨k⟩⟩ := h
  exact ⟨e '' U,e.isOpenEmbedding.image_mem_nhds.mpr hU,V,hV,
    ⟨(e.isEmbedding.homeomorphImage U).symm.trans k⟩⟩

/-- The original neighborhood-based predicate is invariant under the
given homeomorphism, including when the chosen neighborhood is not open. -/
theorem localOpenModel_homeomorph (e : X ≃ₜ Y) (x : X) :
    LocalOpenModel (e x) K ↔ LocalOpenModel x K :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using localOpenModel_map e.symm (e x) h,
    localOpenModel_map e x⟩

/-- The homeomorphism is the exact given quotient map on representatives
and the exact induced topology on the two class-B strata. -/
def classwiseLocalIntervalHomeomorph
    (e : X ≃ₜ Y) (g : X → C) (B : C) (P : {y : Y // g (e.symm y) = B} → Prop)
    (hP : ∀ q, LocalOpenModel q ℝ ↔ P q) :
    {p : {x : X // g x = B} // LocalOpenModel p ℝ} ≃ₜ
      {q : {y : Y // g (e.symm y) = B} // P q} :=
  (e.subtype (fun x ↦ by simp only [e.symm_apply_apply])).subtype
    (fun p ↦ (localOpenModel_homeomorph _ p).symm.trans (hP _))

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_homeomorph

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.classwiseLocalIntervalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.classwiseLocalIntervalHomeomorph
