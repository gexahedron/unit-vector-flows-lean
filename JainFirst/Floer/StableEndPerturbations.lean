module

public import JainFirst.Floer.StableEndHamiltonians
public import JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Floer.StableStripEnds

/-!
The actual stable end charts admit the radial Hamiltonian extension with a
common compatible target structure.
-/

public noncomputable section

open Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.StableEndHamiltonians

open StableStrip

/-- The concrete stable charts and their radial support bounds. -/
def stableRadialEnds {n : ℕ} (d : PolygonDomain n) : RadialEnds d where
  radius := stableEndRadius d
  radius_pos := stableEndRadius_pos d
  radius_lt := stableEndRadius_three_mul_lt_two d
  cutoff := stableEndCutoff d
  chart := stableEndChart d
  map_eq i p := by
    rw [stableEndChart_apply]
    by_cases hi : i = 0 <;> simp [rectifiedPair, radialEndMap, hi]
  image_close i p hp := by
    rw [dist_comm]
    exact stableEndChart_dist d i hp
  centres_separated i j hij := by
    have h := stableEndRadius_chord d hij
    linarith [stableEndRadius_pos d]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ}

/-- Actual extensions of the prescribed strip data on the selected stable charts. -/
def stablePolygonData (d : PolygonDomain n) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) : PolygonData d form :=
  polygonData (stableRadialEnds d) P J hJ

@[simp] theorem stablePolygonData_endChart (d : PolygonDomain n)
    (P : Fin (n + 1) → StripData form) (J : SmoothAlmostComplexStructure I M)
    (hJ : form.Compatible J) (i : Fin (n + 1)) :
    (stablePolygonData d P J hJ).endChart i = stableEndChart d i := by
  simp only [stablePolygonData, polygonData_endChart, stableRadialEnds]

@[simp] theorem stablePolygonData_complexStructure (d : PolygonDomain n)
    (P : Fin (n + 1) → StripData form) (J : SmoothAlmostComplexStructure I M)
    (hJ : form.Compatible J) (z : ℂ) : (stablePolygonData d P J hJ).complexStructure z = J := by
  simp only [stablePolygonData, polygonData_complexStructure]

/-- The actual stable data restrict to the prescribed pair one-form and structure. -/
theorem stablePolygonData_matchesEnds (d : PolygonDomain n) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ i t x, (P i).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let aux := stablePolygonData d P J hJ
    let e := aux.endChart i
    let U := endHalfStrip (decide (i = 0))
    (∀ v : ℝ × ℝ,
      let w := fderivWithin ℝ e.toFun U p v
      w.re * aux.hamiltonianReal (e.toFun p) x +
        w.im * aux.hamiltonianImag (e.toFun p) x = v.2 * (P i).hamiltonian (p.2, x)) ∧
    (aux.complexStructure (e.toFun p)).toEndomorphism x =
      (P i).complexStructure.tangentEndomorphism (p.2, x) := by
  unfold stablePolygonData
  exact polygonData_matchesEnds (stableRadialEnds d) P J hJ hP i hp x

theorem stablePolygonData_zeroBoundary (d : PolygonDomain n) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    (Complex.I * z).re * (stablePolygonData d P J hJ).hamiltonianReal z x +
      (Complex.I * z).im * (stablePolygonData d P J hJ).hamiltonianImag z x = 0 := by
  unfold stablePolygonData
  exact polygonData_zeroBoundary (stableRadialEnds d) P J hJ i hz x

end JainFirst.Floer.StableEndHamiltonians
