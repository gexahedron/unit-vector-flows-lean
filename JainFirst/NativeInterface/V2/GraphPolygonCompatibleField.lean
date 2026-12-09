module

public import JainFirst.NativeInterface.V2.GraphPolygonCentreCompatibility
public import JainFirst.NativeInterface.PolygonValueTubeVertical

/-! The actual centered graph coefficient, as a compatible complex structure
on the original closed polygon surface. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (X : Fin (n+1) → O)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "Jfr" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ

include degree in
/-- Compatibility is proved for the exact native coefficient. Outside the
actual surface a fixed compatible value only supplies a total function. -/
theorem exists_graphPolygonCompatibleField
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Fin (n+1) → ℂ → Submodule ℝ Fibre}
    (T : PolygonValueTube (I := sphereProductModel (Dart E))
      (M := Dart E → UnitSphere) d₀.val (S) F p)
    (hTube : T.tube = A.tube G φ labels)
    {a : B} (ha : a ∈ (Mₐ).transportParameters)
    (Jc : ℂ → Fibre →L[ℝ] Fibre)
    (hJc : ContDiffOn ℝ ∞ Jc d₀.val.surface)
    (hEq : EqOn Jc (fun w ↦ (Jfr) (graphPolygonResidualInput hn d₀ δ A a w 0))
      d₀.val.surface) :
    ∃ C : ℂ → AlmostComplexStructure Fibre,
      (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u).Compatible (C w)) ∧
      EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
      ContDiffOn ℝ ∞ (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) d₀.val.surface := by
  classical
  have h (w : ℂ) (hw : w ∈ d₀.val.surface) :
      ∃ C : AlmostComplexStructure Fibre,
        (GraphPolygonReferenceField.modelSymplecticForm u).Compatible C ∧
          C.toLinearMap.toContinuousLinearMap = Jc w := by
    obtain ⟨e,he⟩ := T.exists_vertical_of_tube_eq hTube w 0 (mem_ball_self T.radius_pos)
    obtain ⟨C,hC,hCEq⟩ := graphPolygonResidualComplex_zero_compatible
      G φ labels hn d₀ δ A P J hJ degree X ha hw e he
    exact ⟨C,hC,hCEq.trans (hEq hw).symm⟩
  have h₀ : (0 : ℂ) ∈ d₀.val.surface :=
    DiscBoundaryExpansion.openDisc_subset_surface d₀.val (by simp [openDisc])
  let C (w : ℂ) : AlmostComplexStructure Fibre :=
    if hw : w ∈ d₀.val.surface then Classical.choose (h w hw) else Classical.choose (h 0 h₀)
  have hCEq : EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface := by
    intro w hw
    dsimp only [C]
    rw [dite_eq_left hw]
    exact (Classical.choose_spec (h w hw)).2
  refine ⟨C,?_,hCEq,hJc.congr (fun w hw ↦ hCEq hw)⟩
  intro w
  by_cases hw : w ∈ d₀.val.surface
  · dsimp only [C]
    rw [dite_eq_left hw]
    exact (Classical.choose_spec (h w hw)).1
  · dsimp only [C]
    rw [dite_eq_right hw]
    exact (Classical.choose_spec (h 0 h₀)).1

end JainFirst.NativeInterface.V2
