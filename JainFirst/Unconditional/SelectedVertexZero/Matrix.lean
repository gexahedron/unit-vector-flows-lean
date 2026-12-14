module

public import JainFirst.Unconditional.FirstTorusOrder.Order
public import JainFirst.Unconditional.SelectedVertexQuadratic.Numerator
public import JainFirst.Pairwise.SplitSquareVertex
public import JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal
import all JainFirst.Pairwise.NativeVertexSwapDegrees
import Mathlib.Tactic.FinCases

/-! The complete selected matrix at each original vertex is zero. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedVertexZero

open SelectedVertexQuadratic SelectedVertexDiagonal
open JainFirst.Pairwise.NativeTrineWeights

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

local notation "values" v:max => fun i ↦ (incident G hb φ v i)⁻¹
local notation "M" v:max => nativeHeightFiniteMatrix ε (F.data a) (F.height a) (values v)

theorem swap_units (v : V) :
    ∃ σ : Coeff E ≃+* Coeff E, ∀ i, Units.map σ.toMonoidHom ((values v) i) =
      (values v) (trineSwapIndex i) := by
  obtain ⟨σ,_,h₀,h₁,h₂⟩ := exists_vertex_involution G hb v (φ v)
  have he (i : Fin 3) : Units.map σ.toMonoidHom (incident G hb φ v i) =
      incident G hb φ v (trineSwapIndex i) := by
    apply Units.ext
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact ⟨σ,fun i ↦ (map_inv _ _).trans (congrArg Inv.inv (he i))⟩

include hp in
theorem matrix_zero (h : Vanishes G hb φ F a) (v : V) : M v = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpar,_⟩ := hp
  obtain ⟨σ,hσ⟩ := swap_units G hb φ v
  apply nativeHeightFiniteMatrix_eq_zero ε (F.data a) (F.height a) (F.antipode a)
    (F.swap a) hε hπ hpar (values v) σ hσ
  have hd : (M v * M v) (false,false) (false,false) = 0 := h v
  ext y x
  have hq := selectedHeight_scalar_square F a hε hπ hpar (values v) y x
  dsimp only at hq
  rw [hq,hd,ite_self]
  rfl

end JainFirst.Unconditional.SelectedVertexZero
