module

public import JainFirst.Native.BlockG2ClassSubdivision
public import JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.Native.BlockG2ClassSubdivision
import all JainFirst.StripRelativeClassSquare
import all JainFirst.RelativeEvaluation

/-!
# The integral class of an open boundary-preserving square

The universal square-subdivision filling is pushed into the actual target,
retaining both horizontal labels. Vertical edges need not be constant.
This generic topological module is independent of the block-strip analytic model.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open scoped unitInterval Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "SI" => unitInterval
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

variable {M : Type} [TopologicalSpace M] (L : Fin 2 → Set M)

/-- The full integral labelled class of any continuous square with the given sides. -/
def squareMapClass (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    PolygonClass (TopCat.of M) L :=
  PolygonClass.ofChains (X := TopCat.of M) L
    ((𝔐 (TopCat.ofHom F)).f 2 areaChain)
    (PolygonClass.side (X := TopCat.of M) L 0 1
        ((𝔐 (LabelledSquare.edgeHom F 0 0 h₀)).f 1 (edgeChain 0)) -
      PolygonClass.side (X := TopCat.of M) L 1 1
        ((𝔐 (LabelledSquare.edgeHom F 1 1 h₁)).f 1 (edgeChain 1)))

/-- On a native labelled square this is exactly its existing integral polygon class. -/
theorem squareMapClass_of_labelledSquare {xm xp : M} (u : LabelledSquare L xm xp) :
    squareMapClass L u.toContinuousMap u.mem_bottom u.mem_top = u.polygonClass := by
  exact u.polygonClass_eq_map.symm

/-- The actual half-square source inclusion preserves the lower boundary label. -/
theorem halfMap_lower (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (b : Bool) (s : SI) :
    (F.comp (halfSquare b)) (s, 0) ∈ L 0 := h₀ (halfInterval b s)

/-- The actual half-square source inclusion preserves the upper boundary label. -/
theorem halfMap_upper (F : C(SI × SI, M))
    (h₁ : ∀ s, F (s, 1) ∈ L 1) (b : Bool) (s : SI) :
    (F.comp (halfSquare b)) (s, 1) ∈ L 1 := h₁ (halfInterval b s)

private theorem squareMap_preserves (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    ∀ j, MapsTo F (stripSquareLabels j) (L j) := by
  intro j x hx
  rcases x with ⟨s, r⟩
  fin_cases j
  · change r = 0 at hx
    subst r
    exact h₀ s
  · change r = 1 at hx
    subst r
    exact h₁ s

private def squareClassMap (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    PolygonClass (TopCat.of (SI × SI)) stripSquareLabels ⟶
      PolygonClass (TopCat.of M) L :=
  PolygonClass.map (X := TopCat.of (SI × SI)) (Y := TopCat.of M)
    stripSquareLabels L (TopCat.ofHom F) id (squareMap_preserves L F h₀ h₁)

private theorem squareClassMap_subdivision (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    squareClassMap L F h₀ h₁ squareSubdivisionClass = squareMapClass L F h₀ h₁ -
      squareMapClass L (F.comp (halfSquare false))
        (halfMap_lower L F h₀ false) (halfMap_upper L F h₁ false) -
      squareMapClass L (F.comp (halfSquare true))
        (halfMap_lower L F h₀ true) (halfMap_upper L F h₁ true) := by
  unfold squareClassMap squareSubdivisionClass squareMapClass
  rw [PolygonClass.map_ofChains]
  simp only [map_add, map_neg, PolygonClass.labelledMap_side
    (X := TopCat.of (SI × SI)) (Y := TopCat.of M)]
  simp only [subdivisionAmbientChain, subdivisionEdgeChain, areaChain, edgeChain,
    halfChain, halfEdgeChain, map_sub,
    chainComplexMap_squareSimplexChain]
  simp only [PolygonClass.ofChains, map_sub, map_add, map_neg,
    PolygonClass.labelRestriction, LabelledSquare.edgeHom, id_eq]
  -- The boundary-map atoms agree after unfolding their continuous-map wrappers.
  set_option warn.abelTransparency false in
    abel!

/-- Cutting an actual continuous boundary-preserving square into its two half-squares
adds its full integral labelled class. No analytic or class-conservation premise occurs. -/
theorem squareMapClass_subdivision (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    squareMapClass L F h₀ h₁ =
      squareMapClass L (F.comp (halfSquare false))
        (halfMap_lower L F h₀ false) (halfMap_upper L F h₁ false) +
      squareMapClass L (F.comp (halfSquare true))
        (halfMap_lower L F h₀ true) (halfMap_upper L F h₁ true) := by
  have hc := congrArg (fun c ↦ squareClassMap L F h₀ h₁ c) squareSubdivisionClass_eq_zero
  rw [map_zero, squareClassMap_subdivision] at hc
  apply sub_eq_zero.mp
  simpa only [sub_add_eq_sub_sub] using hc

end JainFirst.Native.BlockG2
