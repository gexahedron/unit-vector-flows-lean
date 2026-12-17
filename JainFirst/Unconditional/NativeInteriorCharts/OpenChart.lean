module

public import JainFirst.Unconditional.NativeInteriorCharts.LocalDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public noncomputable section

open Set Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

set_option autoImplicit false

/-- Restrict the actual composite chart to any open class subspace containing
the image of the same marked zero. The source carries its induced topology. -/
theorem localOpenModel_of_actual_chart_composite
    {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    (f : OpenPartialHomeomorph X Y) (g : OpenPartialHomeomorph X K)
    (x : X) (hf : x ∈ f.source) (hg : x ∈ g.source)
    {B : Set Y} (hB : IsOpen B) (hq : f x ∈ B) :
    LocalOpenModel (⟨f x,hq⟩ : B) K := by
  let q : B := ⟨f x,hq⟩
  let O : TopologicalSpace.Opens Y := ⟨B,hB⟩
  let incl : OpenPartialHomeomorph B Y := O.openPartialHomeomorphSubtypeCoe ⟨q⟩
  let k := f.symm.trans g
  have hk : f x ∈ k.source := by
    refine ⟨f.map_source hf,?_⟩
    change f.symm (f x) ∈ g.source
    rw [f.left_inv hf]
    exact hg
  let C := incl.trans k
  have hC : q ∈ C.source := by
    change q ∈ incl.source ∧ incl q ∈ k.source
    constructor
    · simp only [incl,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,mem_univ]
    · have hi : (incl : B → Y) = Subtype.val :=
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe O ⟨q⟩
      change (incl : B → Y) q ∈ k.source
      rw [hi]
      exact hk
  exact ⟨C.source,C.open_source.mem_nhds hC,C.target,C.open_target,⟨C.toHomeomorphSourceTarget⟩⟩

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_of_actual_chart_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_of_actual_chart_composite
