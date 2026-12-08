module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning
public import JainFirst.Unconditional.DiscLimits.RootedLimits
import all JainFirst.Unconditional.DiscLimits.RootedLimits

/-! The existing full-building quotient is rooted. Only when the
actual main component is the root can this exact representative be
read as the original main-then-disc node of the designated face. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.DiscLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- If the root carries the literal outgoing puncture, it is the actual
stationary main rather than the disc. This is the input supplied by a
carrier that records the correct outgoing-root convention. -/
theorem NativeOneDiscShape.main_eq_root_of_outgoing_slot
    {B : ParametrizedBuilding D J} {a b k : O} {d : HolomorphicDisc I (L k) (J k)}
    {vDisc : Fin (B.val.edges+1)} (A : NativeOneDiscShape B a b k d vDisc)
    {c : C(Floer.ChordInterval,M)}
    (hOutgoing : ((B.val.component 0).ends D J)[0]? = some c) :
    A.principal = 0 := by
  rcases A.only_vertices 0 with h | h
  · exact h.symm
  · rw [h,A.disc_component,BuildingComponent.ends] at hOutgoing
    cases hOutgoing

/-- The one-edge representative is literally the required two-node datum
when its actual main vertex, carrying both exterior punctures, is root.
A possible wrongly rooted disc is deliberately not quotiented away. -/
theorem NativeOneDiscShape.rooted_nodeData
    {B : ParametrizedBuilding D J} {a b k : O} {d : HolomorphicDisc I (L k) (J k)}
    {vDisc : Fin (B.val.edges+1)} (A : NativeOneDiscShape B a b k d vDisc)
    (hRoot : A.principal = 0) :
    B.val = nodeData D J
      (.main 1 ![a,b] (unaryInputs D a b A.strip.input) A.strip.output A.strip.domain A.strip.filled)
      (.disc k d) A.main_mark A.disc_mark := by
  obtain ⟨c₀,c₁,l,hV,rfl⟩ := exists_eq_twoLinked B A.one_edge
  have hRootRead : c₀ = (twoLinked D J c₀ c₁ l).component A.principal :=
    congrArg (twoLinked D J c₀ c₁ l).component hRoot.symm
  have h₀ := hRootRead.trans A.strip.actual
  have hv := A.original_orientation
  rcases hv with ⟨_,hDiscIndex,hLink⟩ | ⟨_,hBad,_⟩
  · have hIndex : A.edge = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance A.edge 0
    rw [hIndex] at hDiscIndex
    have h₁ := A.disc_component
    rw [← hDiscIndex] at h₁
    change c₁ = _ at h₁
    change l = _ at hLink
    exact (congrArg (twoLinked D J c₀ c₁) hLink).trans
      (congrArg₂ (fun x y ↦ nodeData D J x y A.main_mark A.disc_mark) h₀ h₁)
  · rw [hRoot] at hBad
    exact (Fin.succ_ne_zero A.edge hBad).elim

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.rooted_nodeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.rooted_nodeData
