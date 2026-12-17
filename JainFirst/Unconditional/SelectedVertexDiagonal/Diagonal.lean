module

public import JainFirst.Unconditional.FirstTorusOrder.Order
public import JainFirst.Unconditional.SelectedVertexQuadratic.Numerator
public import JainFirst.Pairwise.VertexDualNumbers

/-! Apply the dual number test to the two whole crossing fibres of the selected matrix. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedVertexDiagonal

open SelectedVertexQuadratic

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

set_option quotPrecheck false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4096

open JainFirst.Unconditional.FirstTorusOrder JainFirst.Pairwise.GenericCirculation
  JainFirst.Pairwise.VertexQuadratic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (hb : G.Bridgeless) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
  [rigid : ∀ i o : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true),
    Fintype (IsolatedStrip i o)]


variable {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (hp : OriginalLocalPacket ε hε hπ rate δ F a)

local notation "ch" x:max => nativeHeightFourChord ε (F.data a) (F.height a) x
local notation "forward" => IsolatedStrip (ch (true,false)) (ch (false,false))
local notation "back" => IsolatedStrip (ch (false,false)) (ch (true,false))
local notation "swappedChord" => nativeHeightSwappedChord ε (F.data a) (F.height a) (F.antipode a) (F.swap a)

theorem swap_orbits : ∃ e : forward ≃ back, ∀ q,
    (e q).val.polygonClass = nativeSwapLabelledClassMap q.val.polygonClass := by
  have H : ∃ e : forward ≃ IsolatedStrip (swappedChord (ch (true,false))) (swappedChord (ch (false,false))),
      ∀ q, (e q).val.polygonClass = nativeSwapLabelledClassMap q.val.polygonClass :=
    ⟨(nativeHeightSwapIsolated ε (F.data a) (F.height a) (F.antipode a) (F.swap a)).toEquiv,
      fun q ↦ nativeHeightSwapIsolated_polygonClass ε (F.data a) (F.height a)
        (F.antipode a) (F.swap a) q⟩
  rw [nativeHeightFourChord_swap,nativeHeightFourChord_swap] at H
  exact H

include hp in
theorem crossing_product {k : Type} [Field k] [CharP k 2] (x : Fin 3 → kˣ) :
    let l := fun j ↦ (x j)⁻¹
    diagonal F a x =
      (∑ q : forward, (nativeModuliWeight l q.val : k)) *
      (∑ q : back, (nativeModuliWeight l q.val : k)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpar,_⟩ := hp
  intro l
  let M := nativeHeightFiniteMatrix ε (F.data a) (F.height a) l
  change (M * M) (false,false) (false,false) = _
  rw [Matrix.mul_apply,Finset.sum_eq_single (true,false)]
  · rfl
  · intro j _ hj
    have hz : M j (false,false) = 0 :=
      nativeHeightFiniteMatrix_support ε (F.data a) (F.height a) (F.antipode a)
        hε hπ hpar l j (false,false) hj
    rw [hz,mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

def Vanishes : Prop := ∀ v, diagonal F a (incident G hb φ v) = 0

include hp in
theorem diagonal_zero (h : Alternative G hb φ F a) :
    Vanishes G hb φ F a := by
  obtain ⟨e,he⟩ := swap_orbits F a
  intro v
  have alt := h v
  dsimp only at alt
  rw [crossing_product F a hp] at alt ⊢
  exact VertexDualNumbers.native_diagonal_zero G hb v (φ v) e he alt

end JainFirst.Unconditional.SelectedVertexDiagonal
