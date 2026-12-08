module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.Exterior

/-! The unique stationary component has the actual originally prescribed
exterior chords, not merely equal endpoints or any stationary chord. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem NativeOneDiscShape.original_outgoing_incoming
    {a b k : O} (hab : a ≠ b) {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    {d : HolomorphicDisc I (L k) (J k)} {vDisc : Fin (B.val.edges+1)}
    (A : NativeOneDiscShape B a b k d vDisc) :
    A.strip.input = input ∧ A.strip.output = output := by
  have hNoBreak (e : Fin B.val.edges) : e ∉ breakingEdges B.val := by
    intro he
    have hEq : e = A.edge := Fin.ext (by
      have h₁ := e.isLt
      have h₂ := A.edge.isLt
      have hN := A.one_edge
      omega)
    obtain ⟨i,j,hL⟩ := (mem_breakingEdges B.val e).1 he
    rw [hEq] at hL
    rcases A.original_orientation with ⟨_,_,hN⟩ | ⟨_,_,hN⟩
    · exact BuildingLink.noConfusion (hN.symm.trans hL)
    · exact BuildingLink.noConfusion (hN.symm.trans hL)
  obtain ⟨hO,hI⟩ := native_bubbled_exterior_full_chords hab h A.principal A.principal A.strip A.strip
    (fun e he ↦ (hNoBreak e he).elim) (fun e he ↦ (hNoBreak e he).elim)
    (fun e he ↦ (hNoBreak e he).elim)
  exact ⟨hI,hO.symm⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.original_outgoing_incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.original_outgoing_incoming
