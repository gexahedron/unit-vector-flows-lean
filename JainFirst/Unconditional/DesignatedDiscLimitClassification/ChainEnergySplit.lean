module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OrderedRawMain
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbleMass
import all JainFirst.NativeInterface.V2.Boundary

/-! Partition the actual original building energy into its actual
ordered raw strip energies and its actual zero-ended vertices. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem NativeBubbledMainChain.original_energy_split
    {B : ParametrizedBuilding D J} {a b : O} {input output : D.Generators a b}
    (C : NativeBubbledMainChain B input output)
    (hLen : ∀ v, ((B.val.component v).ends D J).length = 0 ∨
      ((B.val.component v).ends D J).length = 2) :
    B.energy D J = (∑ j,(C.strip j).energy) + nativeBubbleMass B := by
  classical
  let Main := Finset.univ.image C.index
  let S := nativeBubbleVertices B
  have hMain (v : Fin (B.val.edges+1)) :
      v ∈ Main ↔ ((B.val.component v).ends D J).length = 2 := by
    rw [← C.contains_all]
    simp [Main]
  have hDisjoint : Disjoint Main S := Finset.disjoint_left.2 (fun v hm hb ↦ by
    have h₀ := (mem_nativeBubbleVertices B v).1 hb
    have h₂ := (hMain v).1 hm
    omega)
  have hPartition : Main ∪ S = Finset.univ := by
    ext v
    simp only [Finset.mem_union,Finset.mem_univ,iff_true,hMain,S,mem_nativeBubbleVertices]
    exact (hLen v).symm
  unfold ParametrizedBuilding.energy nativeBubbleMass
  rw [← hPartition,Finset.sum_union hDisjoint]
  congr 1
  unfold Main
  rw [Finset.sum_image (fun _ _ _ _ h ↦ C.index.injective h)]
  exact Finset.sum_congr rfl fun i _ ↦ (C.physical_energy i).symm

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbledMainChain.original_energy_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbledMainChain.original_energy_split
