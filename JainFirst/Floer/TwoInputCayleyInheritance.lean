module

public import JainFirst.Floer.TwoInputCayleyEndCharts
public import JainFirst.Floer.FirstInputOuterHamiltonians
public import JainFirst.Floer.SecondInputHamiltonianModel
public import JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula
import all JainFirst.Floer.TwoInputCayleyEndCharts
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.SecondInputHamiltonianModel
import all JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodeWideCollars

/-!
# The centered coordinates of the inherited quadrilateral charts

The inherited maps from both sewings change the positive Cayley radius.
Their real centers are the marks of the common normalized quadrilateral.
-/

public noncomputable section

open Complex Function Set TauCeti

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds

def firstParentCayleyCenter (s : ℝ) (i : Fin 4) : ℝ :=
  ![a, a, a + s * oneNodeCayleyGap, b] i

def firstParentCayleyRadius (s : ℝ) (i : Fin 4) : ℝ :=
  (if oneNodeEndVertex i = 0 then 1 else s) * twoInputTriangleEndRadius (oneNodeEndMark i)

theorem firstParentCayleyRadius_pos {s : ℝ} (hs : 0 < s) (i : Fin 4) : 0 < firstParentCayleyRadius s i :=
  mul_pos (by split <;> positivity) (twoInputTriangleEndRadius_pos _)

private theorem map_eq_centered {z : ℂ} (hz : z ≠ 1) {c ρ : ℝ} {p : ℝ × ℝ}
    (he : halfPlaneCoordinate z = (c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2) :
    z = centeredStrip c ρ p := by
  change z = cayley ((c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2)
  rw [← he]
  exact (cayley_inverseCayley hz).symm

/-- The full inherited first-branch half-strip has the displayed common center and radius. -/
theorem firstParentEndChart_centeredStrip (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3)
    (i : Fin 4) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    (oneNodeRawTransportedEndChart s hs hlim (fun _ ↦ twoInputTriangleEndChart)
      (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i).toFun p =
      centeredStrip (firstParentCayleyCenter s i) (firstParentCayleyRadius s i) p := by
  let q := (twoInputTriangleEndChart (oneNodeEndMark i)).toFun p
  let B := oneNodeRawTransportedEndChart s hs hlim (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i
  have hp' : p ∈ endHalfStrip (decide (oneNodeEndMark i = 0)) := by fin_cases i <;> exact hp
  have hq := (twoInputTriangleEndChart (oneNodeEndMark i)).mapsTo_surface hp'
  have hB := oneNodeRawParent_surface_subset_root s hs hlim (B.mapsTo_surface hp)
  have hqC := twoInputTriangleEndChart_coordinate (oneNodeEndMark i) hp'
  have hscale := oneNodeChildGauge_offset s hs hq.1 (contour_ne_one hq)
  change halfPlaneCoordinate ((oneNodeChildGauge s hs).toFun q) - (a : ℂ) =
    (s : ℂ) * (halfPlaneCoordinate q - (a : ℂ)) at hscale
  change B.toFun p = _
  apply map_eq_centered (contour_ne_one hB)
  rw [show B.toFun p = (oneNodeGauge (oneNodeEndVertex i) s hs).toFun q from
    oneNodeRawTransportedEndChart_apply s hs hlim (fun _ ↦ twoInputTriangleEndChart)
      (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i p]
  have he := sub_eq_iff_eq_add.mp hscale
  change halfPlaneCoordinate q = _ at hqC
  rw [hqC] at he
  fin_cases i
  · change halfPlaneCoordinate q = (a : ℂ) + ((1 * twoInputTriangleEndRadius 0 : ℝ) : ℂ) * stripExp p.1 p.2
    rw [one_mul]
    exact hqC
  · change halfPlaneCoordinate ((oneNodeChildGauge s hs).toFun q) =
      (a : ℂ) + ((s * twoInputTriangleEndRadius 1 : ℝ) : ℂ) * stripExp p.1 p.2
    rw [he]
    change ((s : ℂ) * ((a : ℂ) + (twoInputTriangleEndRadius 1 : ℂ) * stripExp p.1 p.2 - (a : ℂ))) + (a : ℂ) = _
    push_cast
    ring
  · change halfPlaneCoordinate ((oneNodeChildGauge s hs).toFun q) =
      ((a + s * oneNodeCayleyGap : ℝ) : ℂ) + ((s * twoInputTriangleEndRadius 2 : ℝ) : ℂ) * stripExp p.1 p.2
    rw [he]
    change ((s : ℂ) * ((b : ℂ) + (twoInputTriangleEndRadius 2 : ℂ) * stripExp p.1 p.2 - (a : ℂ))) + (a : ℂ) = _
    change _ = ((a + s * (b - a) : ℝ) : ℂ) + _
    push_cast
    ring
  · change halfPlaneCoordinate q = (b : ℂ) + ((1 * twoInputTriangleEndRadius 2 : ℝ) : ℂ) * stripExp p.1 p.2
    rw [one_mul]
    exact hqC

namespace CommonOutputSewing

def secondParentCayleyCenter (s : ℝ) (i : Fin 4) : ℝ :=
  ![a, a, (b + s * a) / (1 + s), b] i

def secondParentCayleyRadius (s : ℝ) (i : Fin 4) : ℝ :=
  (if secondInputEndVertex i = 0 then 1 else s) * twoInputTriangleEndRadius (secondInputEndMark i) / (1 + s)

theorem secondParentCayleyRadius_pos {s : ℝ} (hs : 0 < s) (i : Fin 4) : 0 < secondParentCayleyRadius s i :=
  div_pos (mul_pos (by split <;> positivity) (twoInputTriangleEndRadius_pos _)) (by positivity)

theorem secondInputComponentGauge_coordinate (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 2)
    {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    halfPlaneCoordinate ((secondInputComponentGauge r hr hr' i).toFun z) =
      let s := secondInputDilation r hr
      (if i = 0 then halfPlaneCoordinate z + (s : ℂ) * (twoInputTriangleEndCenter 0 : ℂ)
      else (twoInputTriangleEndCenter 2 : ℂ) + (s : ℂ) * halfPlaneCoordinate z) /
        ((1 + s : ℝ) : ℂ) := by
  let s := secondInputDilation r hr
  have hs : 0 < s := secondInputDilation_pos r hr
  have hg : (secondInputComponentGauge r hr hr' i).toFun z = secondInputRationalEmbed s i z := by
    fin_cases i
    · exact (secondInputRationalEmbed_root_eq r hr hr' hz h1).symm
    · exact (secondInputRationalEmbed_child_eq r hr hr' hz h1).symm
  rw [hg]
  have he : secondInputRationalEmbed s i z = cayley (scaledUpper s i z / ((1 + s : ℝ) : ℂ)) := by
    rw [cayley_scaled _ _ (by positivity)]
    rfl
  rw [he]
  have him : 0 ≤ (scaledUpper s i z).im := by
    have h := inverseCayley_im_nonneg hz h1
    fin_cases i
    · change 0 ≤ (inverseCayley z + (s : ℂ) * (a : ℂ)).im
      simpa only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul, add_zero] using h
    · change 0 ≤ ((b : ℂ) + (s : ℂ) * inverseCayley z).im
      simpa only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul, add_zero,
        zero_add] using mul_nonneg hs.le h
  have him' : 0 ≤ (scaledUpper s i z / ((1 + s : ℝ) : ℂ)).im := by
    rw [div_ofReal_im]
    exact div_nonneg him (by positivity)
  change inverseCayley (cayley _) = _
  rw [inverseCayley_cayley him']
  fin_cases i <;> rfl

/-- The common-source parent has the same centers, with both actual affine radii rescaled. -/
theorem secondParentEndChart_centeredStrip (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    (secondInputParentEndChart r hr hr' hs i).toFun p =
      centeredStrip (secondParentCayleyCenter (secondInputDilation r hr) i)
        (secondParentCayleyRadius (secondInputDilation r hr) i) p := by
  let q := (twoInputTriangleEndChart (secondInputEndMark i)).toFun p
  let A := secondInputParentEndChart r hr hr' hs i
  let s := secondInputDilation r hr
  have hp' : p ∈ endHalfStrip (decide (secondInputEndMark i = 0)) := by fin_cases i <;> exact hp
  have hq := (twoInputTriangleEndChart (secondInputEndMark i)).mapsTo_surface hp'
  have hz : A.toFun p ≠ 1 := by
    have h := A.mapsTo_surface hp
    intro he
    have h0 : (secondInputParent r hr hr').val.puncture 0 = 1 := by
      simp [PolygonDomain.puncture, (secondInputParent r hr hr').property.1]
    exact h.2 ⟨0, h0.trans he.symm⟩
  have hqC := twoInputTriangleEndChart_coordinate (secondInputEndMark i) hp'
  change halfPlaneCoordinate q = _ at hqC
  apply map_eq_centered hz
  rw [secondInputParentEndChart_apply, secondInputComponentGauge_coordinate r hr hr' _
    hq.1 (contour_ne_one hq)]
  change (if secondInputEndVertex i = 0 then halfPlaneCoordinate q + (s : ℂ) * (a : ℂ)
    else (b : ℂ) + (s : ℂ) * halfPlaneCoordinate q) / ((1 + s : ℝ) : ℂ) = _
  rw [hqC]
  have hn : ((1 + s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [secondInputDilation_pos r hr])
  fin_cases i
  · change ((a : ℂ) + (twoInputTriangleEndRadius 0 : ℂ) * stripExp p.1 p.2 + (s : ℂ) * (a : ℂ)) /
      ((1 + s : ℝ) : ℂ) = (a : ℂ) + (((1 * twoInputTriangleEndRadius 0 / (1 + s)) : ℝ) : ℂ) * stripExp p.1 p.2
    push_cast at hn ⊢
    field_simp [hn]
    ring
  · change ((a : ℂ) + (twoInputTriangleEndRadius 1 : ℂ) * stripExp p.1 p.2 + (s : ℂ) * (a : ℂ)) /
      ((1 + s : ℝ) : ℂ) = (a : ℂ) + (((1 * twoInputTriangleEndRadius 1 / (1 + s)) : ℝ) : ℂ) * stripExp p.1 p.2
    push_cast at hn ⊢
    field_simp [hn]
    ring
  · change ((b : ℂ) + (s : ℂ) * ((a : ℂ) + (twoInputTriangleEndRadius 1 : ℂ) * stripExp p.1 p.2)) /
      ((1 + s : ℝ) : ℂ) = (((b + s * a) / (1 + s) : ℝ) : ℂ) +
        (((s * twoInputTriangleEndRadius 1 / (1 + s)) : ℝ) : ℂ) * stripExp p.1 p.2
    push_cast at hn ⊢
    field_simp [hn]
    ring
  · change ((b : ℂ) + (s : ℂ) * ((b : ℂ) + (twoInputTriangleEndRadius 2 : ℂ) * stripExp p.1 p.2)) /
      ((1 + s : ℝ) : ℂ) = (b : ℂ) + (((s * twoInputTriangleEndRadius 2 / (1 + s)) : ℝ) : ℂ) * stripExp p.1 p.2
    push_cast at hn ⊢
    field_simp [hn]
    ring

end CommonOutputSewing
end JainFirst.NativeInterface.V2
