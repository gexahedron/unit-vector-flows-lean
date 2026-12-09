module

public import JainFirst.NativeInterface.V2.AffinePolygonSobolev
public import JainFirst.Floer.ConsecutiveBlockPolygonData
public import JainFirst.Floer.HarmonicPreparedFloerGeometry
public import JainFirst.Floer.AffineHarmonicNormalization
import all JainFirst.Floer.HarmonicPreparedFloerGeometry
import all JainFirst.Floer.StablePerturbationDescent

/-! Actual native Sobolev norm data for the chosen harmonic marked polygon ends. -/

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Use the same stable harmonic radii as the perturbation's full half-strips. -/
def harmonicPolygonSobolevData (d : Domain n) (hn : 2 ≤ n) (δ : ℝ) : SobolevData :=
  (harmonicAffineEndRadii d hn).polygonSobolevData δ

theorem harmonicPolygonSobolevData_valid (d : Domain n) (hn : 2 ≤ n) (δ : ℝ) :
    (harmonicPolygonSobolevData d hn δ).Valid d :=
  (harmonicAffineEndRadii d hn).polygonSobolevData_valid δ

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- A perturbation selecting the literal harmonic charts uses the same norm witness. -/
theorem harmonicPolygonSobolevData_cylindricalOnEnds {d : Domain n} (hn : 2 ≤ n)
    (D : Perturbation (form := form) d) (δ : ℝ)
    (hD : ∀ i, EqOn (D.endChart i).toFun ((harmonicAffineEndRadii d hn).chart i).toFun
      (endHalfStrip (decide (i = 0)))) :
    CylindricalOnEnds D (harmonicPolygonSobolevData d hn δ) δ :=
  (harmonicAffineEndRadii d hn).polygonSobolevData_cylindricalOnEnds D δ hD

/-- Descending the selected normalized polygon preserves the same literal
harmonic cylinder and gives its norm in the original disc. -/
theorem harmonicPolygonSobolevData_descend (d : Domain n) (hn : 2 ≤ n) (δ : ℝ)
    (F : ∀ a : NormalizedDomain n, PolygonData a.val form)
    (hEnds : ∀ a i, (F a).endChart i = (harmonicAffineEndRadii a.val hn).chart i) :
    CylindricalOnEnds (descendStablePolygonData hn F d) (harmonicPolygonSobolevData d hn δ) δ := by
  apply harmonicPolygonSobolevData_cylindricalOnEnds
  intro i p hp
  unfold descendStablePolygonData
  rw [PolygonData.pullback_endChart_apply,hEnds,← stableNormalizer_harmonicChart d hn i hp.2]
  exact (stableNormalizer hn d).inverse.1 (((harmonicAffineEndRadii d hn).chart i).mapsTo_surface hp).1

variable [FiniteDimensional ℝ E]
  (P : O → O → StripData form) {J : SmoothAlmostComplexStructure I M}
  (hJ : form.Compatible J) (X : Fin (n+1) → O) (d : Domain n) (hn : 2 ≤ n) (δ : ℝ)

/-- The norm and the actual block polygon share their selected harmonic ends. -/
theorem blockPolygonData_harmonicSobolev :
    (harmonicPolygonSobolevData d hn δ).Valid d ∧
      CylindricalOnEnds (blockPolygonData P X hJ d hn) (harmonicPolygonSobolevData d hn δ) δ := by
  refine ⟨harmonicPolygonSobolevData_valid d hn δ,?_⟩
  apply harmonicPolygonSobolevData_cylindricalOnEnds
  intro i p _
  rw [blockPolygonData_chart]

/-- The actual harmonic prepared family has the same witness after marked normalization. -/
theorem harmonicPreparedStablePolygonData_harmonicSobolev :
    (harmonicPolygonSobolevData d hn δ).Valid d ∧
      CylindricalOnEnds (harmonicPreparedStablePolygonData P J hJ hn X d)
        (harmonicPolygonSobolevData d hn δ) δ := by
  refine ⟨harmonicPolygonSobolevData_valid d hn δ,?_⟩
  unfold harmonicPreparedStablePolygonData
  apply harmonicPolygonSobolevData_descend
  intro a i
  unfold harmonicPreparedNormalizedPolygonData
  exact (harmonicAffineEndRadii a.val hn).polygonDataWithPairStructures_chart _ hJ i

end JainFirst.NativeInterface.V2
