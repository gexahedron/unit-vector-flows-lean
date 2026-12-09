module

public import JainFirst.Floer.CenteredCayleyEndCharts
public import JainFirst.Floer.TwoInputTriangleHamiltonians
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodeNodalEnds
import all JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd

/-! The selected triangle charts already have the common centered exponential parametrization. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip Floer.CayleyEnds

/-- The common real anchor of the output and the first input, and the center of the second input. -/
def twoInputTriangleEndCenter (i : Fin 3) : ℝ := if i = 2 then b else a

private def nodalEndRadius (j : Fin 2) : ℝ :=
  nodalScale j * Real.exp (-Real.pi * endOffset j)

private theorem nodalEndRadius_pos (j : Fin 2) : 0 < nodalEndRadius j :=
  mul_pos (nodalScale_pos j) (Real.exp_pos _)

/-- The exact positive radii of the three chosen half-strip parametrizations. -/
def twoInputTriangleEndRadius (i : Fin 3) : ℝ :=
  ![nodalEndRadius 0, nodalEndRadius 1, nodalEndRadius 1 / 4] i

theorem twoInputTriangleEndRadius_pos (i : Fin 3) : 0 < twoInputTriangleEndRadius i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · exact nodalEndRadius_pos 0
  · exact nodalEndRadius_pos 1
  · exact div_pos (nodalEndRadius_pos 1) (by norm_num)

private theorem nodeChart_coordinate (i : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    halfPlaneCoordinate ((oneNodeNodalChart i).toFun p) =
      (a : ℂ) + (nodalEndRadius i : ℂ) * stripExp p.1 p.2 := by
  let A := unaryEndChart oneNodeNeckDomain i
  have hz : A.toFun p ∈ oneNodeNeckDomain.surface := A.mapsTo_surface hp
  have h := oneNodeChildGauge_offset (nodalScale i) (nodalScale_pos i) hz.1 (neck_surface_ne_one hz)
  change oneNodeCayleyOffset ((nodalGauge i).toFun (A.toFun p)) =
    (nodalScale i : ℂ) * oneNodeCayleyOffset ((unaryEndChart oneNodeNeckDomain i).toFun p) at h
  rw [neckEnd_offset i hp, stripExp_length_translate, ← mul_assoc, ← Complex.ofReal_mul] at h
  change halfPlaneCoordinate (nodalSource i p) - (a : ℂ) = (nodalEndRadius i : ℂ) * stripExp p.1 p.2 at h
  rw [oneNodeNodalChart_toFun]
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

private theorem secondChart_coordinate {p : ℝ × ℝ} (hp : p ∈ endHalfStrip false) :
    halfPlaneCoordinate (oneNodeSecondNodalChart.toFun p) =
      (b : ℂ) + ((nodalEndRadius 1 / 4 : ℝ) : ℂ) * stripExp p.1 p.2 := by
  let A := oneNodeNodalChart 1
  have hz := A.mapsTo_surface hp
  have h := oneNodeSecondNeckGauge_offset (1 / 4) (by norm_num) hz.1 (contour_ne_one hz)
  change oneNodeSecondRootCoordinate (secondSource p) =
    ((1 / 4 : ℝ) : ℂ) * oneNodeCayleyOffset (A.toFun p) at h
  have hA : oneNodeCayleyOffset (A.toFun p) = (nodalEndRadius 1 : ℂ) * stripExp p.1 p.2 := by
    change halfPlaneCoordinate (A.toFun p) - (a : ℂ) = _
    rw [nodeChart_coordinate 1 hp, add_sub_cancel_left]
  rw [secondRootCoordinate_center, hA, ← mul_assoc, ← Complex.ofReal_mul] at h
  change halfPlaneCoordinate (secondSource p) - (b : ℂ) =
    ((1 / 4 * nodalEndRadius 1 : ℝ) : ℂ) * stripExp p.1 p.2 at h
  rw [secondNodalChart_toFun, sub_eq_iff_eq_add.mp h]
  rw [show (1 / 4) * nodalEndRadius 1 = nodalEndRadius 1 / 4 by ring, add_comm]

/-- In the shared half-plane coordinate, each actual chart has its fixed center and radius. -/
theorem twoInputTriangleEndChart_coordinate (i : Fin 3) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    halfPlaneCoordinate ((twoInputTriangleEndChart i).toFun p) =
      (twoInputTriangleEndCenter i : ℂ) + (twoInputTriangleEndRadius i : ℂ) * stripExp p.1 p.2 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · rw [twoInputTriangleEndChart_zero]
    exact nodeChart_coordinate 0 hp
  · rw [twoInputTriangleEndChart_one]
    exact nodeChart_coordinate 1 hp
  · rw [twoInputTriangleEndChart_two]
    exact secondChart_coordinate hp

/-- The selected triangle charts are literally the centered Cayley strip maps. -/
theorem twoInputTriangleEndChart_centeredStrip (i : Fin 3) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    (twoInputTriangleEndChart i).toFun p =
      centeredStrip (twoInputTriangleEndCenter i) (twoInputTriangleEndRadius i) p := by
  let z := (twoInputTriangleEndChart i).toFun p
  have hz := (twoInputTriangleEndChart i).mapsTo_surface hp
  have he := twoInputTriangleEndChart_coordinate i hp
  change z = cayley ((twoInputTriangleEndCenter i : ℂ) +
    (twoInputTriangleEndRadius i : ℂ) * stripExp p.1 p.2)
  rw [← he]
  exact (cayley_inverseCayley (contour_ne_one hz)).symm

end JainFirst.NativeInterface.V2
