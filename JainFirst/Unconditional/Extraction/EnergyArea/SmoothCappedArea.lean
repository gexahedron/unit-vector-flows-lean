module

public import JainFirst.Unconditional.Extraction.EnergyArea.SmoothCappedIntegral
public import JainFirst.Unconditional.Extraction.EnergyArea.SelectedArea
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.StripRelativeClassSmooth

/-!
# Selected area of the coned class of a smooth capped disc

The ambient integral is computed on a smooth representative with the exact ordered
side and end boundary. A smooth lift to a selected label contributes zero to the area
evaluation.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Simplicial

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fₛ" => sphereProductForm (Dart E)

include φ in
/-- A side curve extends smoothly across both endpoints in its selected label atlas. -/
@[expose] def SelectedSideHasSmoothExtension (X : Option V2.Label)
    (side : C(ChordInterval, V2.decoratedLabels G X)) : Prop :=
  letI := labelCharts G φ X
  ∃ (γ : ℝ → V2.decoratedLabels G X) (W : Set ℝ), IsOpen W ∧ Icc 0 1 ⊆ W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) (labelBrane G φ X).model ∞ γ W ∧
    ∀ t : ChordInterval, γ t = side t

private def selectedAreaOnSides : (labelledChains (TopCat.of Mₛ) (V2.decoratedLabels G)).X 1 →+ ℝ where
  toFun l := selectedArea G φ (PolygonClass.ofChains (X := TopCat.of Mₛ) (V2.decoratedLabels G) 0 l)
  map_zero' := by simp [PolygonClass.ofChains]
  map_add' l l' := by rw [← map_add, ← PolygonClass.ofChains_add, zero_add]

private theorem selectedAreaOnSides_eq_zero (X : Option V2.Label)
    (side : C(ChordInterval, V2.decoratedLabels G X))
    (hSide : SelectedSideHasSmoothExtension G φ X side) :
    selectedAreaOnSides G φ (PolygonClass.side (X := TopCat.of Mₛ) (V2.decoratedLabels G) X 1
      (simplexChain (side.comp orientedEdge))) = 0 := by
  let := labelCharts G φ X
  obtain ⟨γ, W, hW, hI, hγ, hRead⟩ := hSide
  let l : (Cₘ (labelBrane G φ X).model (V2.decoratedLabels G X)).X 1 :=
    ((smoothSingularSubcomplex (labelBrane G φ X).model (V2.decoratedLabels G X) : SSet
      ).ιChainComplex (R := Zₘ) (intervalEdge hW hI hγ)).hom 1
  have hIncl : (PolygonClass.smoothChainInclusion (N := V2.decoratedLabels G X)
      (labelBrane G φ X).model).f 1 l = simplexChain (side.comp orientedEdge) :=
    smoothChainInclusion_intervalEdge hW hI hγ (side.comp orientedEdge)
      (fun z ↦ (hRead (orientedEdge z)).symm)
  rw [← hIncl]
  exact selectedArea_side G φ X l

/-- The selected area of a smooth closed-source recap is the open-disc integral, for
any alternating angular partition whose labelled sides admit smooth extensions. -/
theorem selectedArea_angularConedClass_eq_integral_openDisc {n : ℕ}
    (beginAngle endAngle : Fin (n + 1) → ℝ) (X : Fin (n + 1) → Option V2.Label)
    (F : C(closedDisc, Mₛ)) (side : ∀ i, C(ChordInterval, V2.decoratedLabels G (X i)))
    (U : ℂ → Mₛ) (hF : ∀ z : closedDisc, F z = U z)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ U closedDisc)
    (hSide : ∀ i, SelectedSideHasSmoothExtension G φ (X i) (side i)) :
    selectedArea G φ (angularConedClass beginAngle endAngle (V2.decoratedLabels G) X F side) =
      ∫ z in openDisc, NativeCompactness.areaDensity Fₛ U z := by
  obtain ⟨c, cₛ, hc, hInc, hInt⟩ :=
    exists_smoothAngularRepresentative beginAngle endAngle Fₛ F U hF hU
  let l := ∑ i, PolygonClass.side (X := TopCat.of Mₛ) (V2.decoratedLabels G) (X i) 1
    (simplexChain ((side i).comp orientedEdge))
  have hEq := angularOfChains_eq_of_sourceBoundary (V2.decoratedLabels G) F
    (angularFundamentalChain beginAngle endAngle) c l
    ((d_angularFundamentalChain beginAngle endAngle).trans hc.symm)
  have hc' :
      angularConedClass beginAngle endAngle (V2.decoratedLabels G) X F side =
        PolygonClass.ofChains (X := TopCat.of Mₛ) (V2.decoratedLabels G)
          ((PolygonClass.smoothChainInclusion (N := Mₛ) Iₛ).f 2 cₛ) l := by
    rw [hInc]
    exact hEq
  have hs : selectedAreaOnSides G φ l = 0 := by
    unfold l
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      selectedAreaOnSides_eq_zero G φ (X i) (side i) (hSide i)
  rw [hc', ← add_zero ((PolygonClass.smoothChainInclusion (N := Mₛ) Iₛ).f 2 cₛ), ← zero_add l,
    PolygonClass.ofChains_add, map_add, selectedArea_ambient, hInt]
  change _ + selectedAreaOnSides G φ l = _
  rw [hs, add_zero]

end JainFirst.Unconditional.Extraction.EnergyArea
