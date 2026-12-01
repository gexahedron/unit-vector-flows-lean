module

public import JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripClassCore
public import JainFirst.StripRelativeClassSquareCore
import all JainFirst.StripRelativeClassSquareCore

/-! Barycentric edges and their singular boundary. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity TauCeti
open scoped Simplicial
namespace JainFirst.Floer
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

/-- Parametrize a singular edge by the barycentric coordinate of its terminal vertex. -/
def orientedEdge : C(StdSimplex ℝ (Fin 2), ChordInterval) :=
  ⟨fun s ↦ ⟨s.weights 1, s.weights_nonneg 1, s.weights_apply_le_one 1⟩,
    (StdSimplex.continuous_weights_apply ℝ 1).subtype_mk _⟩

private theorem orientedEdge_face_zero :
    orientedEdge.comp (simplexFace 0) = ContinuousMap.const _ 1 := by
  ext s
  change (simplexFace 0 s).weights 1 = (1 : ℝ)
  exact (StdSimplex.weights_map_succAbove_of_eq
    (show (0 : Fin 2).succAbove 0 = 1 from rfl) s).trans (by simp)

private theorem orientedEdge_face_one :
    orientedEdge.comp (simplexFace 1) = ContinuousMap.const _ 0 := by
  ext s
  exact StdSimplex.weights_map_succAbove_self 1 s

/-- The boundary of a parametrized edge is its terminal point minus its initial point. -/
theorem d_simplexChain_path {Y : Type} [TopologicalSpace Y] (a : C(ChordInterval, Y)) :
    (Cₛ Y).d 1 0 (simplexChain (a.comp orientedEdge)) =
      simplexChain (ContinuousMap.const _ (a 1)) -
        simplexChain (ContinuousMap.const _ (a 0)) := by
  change (Cₛ Y).d 1 0 (squareSimplexChain (a.comp orientedEdge)) = _
  rw [d_squareSimplexChain_one, ContinuousMap.comp_assoc, orientedEdge_face_zero,
    ContinuousMap.comp_assoc, orientedEdge_face_one]
  rfl

end JainFirst.Floer
