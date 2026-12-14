module

public import JainFirst.Pairwise.CrossingEnergy
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Unconditional.OrdinaryStage.BaseStage

/-! Use the whole selected local fibres for the ordinary energy assertion. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedTorusError

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4096

variable {V E k : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field k]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {a : HilbertParameters} (P : OrdinaryStageFamily G φ axes F a)
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

local notation "Ch" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

theorem split_energy [CharP k 2] (hp : OriginalLocalPacket ε hε hπ rate δ F a)
    (f : E → kˣ) (x y : Ch) [Fintype (IsolatedStrip x y)]
    (hne : (∑ q : IsolatedStrip x y, (stageModuliWeight G φ f q.val : k)) ≠ 0) :
    ∃ q : IsolatedStrip x y, q.val.energy = Real.pi := by
  obtain ⟨_,_,_,_,_,_,_,_,hE,_,hPar,_,rigid,_⟩ := hp
  let _ := rigid
  refine nativeBaseCounts_nonzero_energy G φ (F.data a) ε (F.height a) (P.data ∅)
    (baseHamiltonian G φ axes F a P) (baseComplexStructure G φ axes F a P)
    hε hπ rigid f ?_ hE x y hne
  intro v j i hn
  exact nativeHeightFiniteMatrix_support ε (F.data a) (F.height a) (F.antipode a)
    hε hπ hPar (fun l ↦ (f (φ v l).val.1)⁻¹) j i hn


end JainFirst.Unconditional.SelectedTorusError
