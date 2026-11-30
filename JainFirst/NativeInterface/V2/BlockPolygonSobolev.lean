module

public import JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
public import JainFirst.NativeInterface.PolygonEndMeasure
public import JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry

/-! The weighted norm and its end measure for the actual block Floer geometry. -/

open MeasureTheory Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.StripLikeEnd MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n : ℕ}

variable (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O) (d : Domain n) (hn : 2 ≤ n) (δ : ℝ)

local notation "D" => (FloerGeometry.polygonData (blockFloerGeometry P J hJ degree) n X d)
local notation "S" => harmonicPolygonSobolevData d hn δ

/-- The literal weighted completion of the chosen block polygon has
smooth positive source data and the prescribed cylinder on every end. -/
theorem blockFloerGeometry_harmonicSobolev :
    (S).Valid d ∧ CylindricalOnEnds (D) (S) δ := by
  refine ⟨harmonicPolygonSobolevData_valid d hn δ,?_⟩
  rw [blockFloerGeometry_stable P J hJ degree hn]
  unfold blockStablePolygonData
  apply harmonicPolygonSobolevData_descend
  intro a i
  unfold blockNormalizedPolygonData
  exact blockPolygonData_chart P X hJ a.val hn i

/-- Change of variables from Euclidean cylinder coordinates to the exact
source measure of the completion on the selected block polygon. -/
theorem blockFloerGeometry_harmonicSobolev_endMeasure (i : Fin (n+1)) :
    MeasurePreserving ((D).endChart i).measurableEndMap
      ((volume : Measure ℂ).restrict (coordinateInterior i))
      ((S).measure.restrict (((D).endChart i).complexFun '' coordinateInterior i)) := by
  obtain ⟨hS,hC⟩ := blockFloerGeometry_harmonicSobolev P J hJ degree X d hn δ
  exact measurePreserving_polygonEnd (D) hS hC i

end JainFirst.NativeInterface.V2
