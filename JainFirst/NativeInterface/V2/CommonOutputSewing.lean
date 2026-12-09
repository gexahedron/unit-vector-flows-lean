module

public import JainFirst.NativeInterface.V2.MarkedAffineSplice
public import JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-!
# The second input with the common child-output coordinate

The parent uses its second input in the real Cayley chart. The child is still
centered at its own first finite mark. The common final normalization
is composed with both component gauges.
-/

open Complex Function Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer MarkedAffineSplice EdgeContraction

set_option backward.isDefEq.respectTransparency false

private theorem childArity : 1 ≤ (2 : ℕ) := by decide

private def sourceAnchor : ℝ := boundaryCayleyCoordinate (2 * Real.pi / 3)
private def targetAnchor : ℝ := boundaryCayleyCoordinate (4 * Real.pi / 3)

private theorem coordinate_first : finiteCoordinate normalizedTriangle (0 : Fin 2) = sourceAnchor := by
  change boundaryCayleyCoordinate (2 * Real.pi / 3 - 0) = sourceAnchor
  simp [sourceAnchor]

private theorem coordinate_second : finiteCoordinate normalizedTriangle (1 : Fin 2) = targetAnchor := by
  change boundaryCayleyCoordinate (4 * Real.pi / 3 - 0) = targetAnchor
  simp [targetAnchor]

private theorem triangle_outputFrame_toFun (z : ℂ) : (outputFrame normalizedTriangle).toFun z = z := by
  change (normalizedTriangle.puncture 0)⁻¹ * z = z
  rw [triangle_puncture_0, inv_one, one_mul]

private theorem triangle_outputFrame_invFun (z : ℂ) : (outputFrame normalizedTriangle).invFun z = z := by
  change (normalizedTriangle.puncture 0) * z = z
  rw [triangle_puncture_0, one_mul]

private def affine (r : ℝ) (hr : 0 < r) : BoundaryAffine :=
  childAffine normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr

/-- The positive dilation at the second input in the unnormalized root frame. -/
def secondInputDilation (r : ℝ) (hr : 0 < r) : ℝ := (affine r hr).scale

theorem secondInputDilation_pos (r : ℝ) (hr : 0 < r) : 0 < secondInputDilation r hr :=
  (affine r hr).scale_pos

private theorem affine_offset (r : ℝ) (hr : 0 < r) :
    (affine r hr).offset = targetAnchor - secondInputDilation r hr * sourceAnchor := by
  change finiteCoordinate normalizedTriangle (1 : Fin 2) -
    secondInputDilation r hr * finiteCoordinate normalizedTriangle (0 : Fin 2) = _
  rw [coordinate_first, coordinate_second]

private def rawChildGauge (r : ℝ) (hr : 0 < r) : DiscAutomorphism :=
  childGauge normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr

private theorem rawChildGauge_cayley (r : ℝ) (hr : 0 < r) {w : ℂ} (hw : 0 ≤ w.im) :
    (rawChildGauge r hr).toFun (cayley w) =
      cayley ((targetAnchor : ℂ) + (secondInputDilation r hr : ℂ) * (w - (sourceAnchor : ℂ))) := by
  change (affine r hr).gauge.toFun ((outputFrame normalizedTriangle).toFun (cayley w)) = _
  rw [triangle_outputFrame_toFun, BoundaryAffine.gauge_cayley (affine r hr) hw, affine_offset]
  push_cast
  change cayley ((secondInputDilation r hr : ℂ) * w + _) = _
  congr 1
  ring

/-- The sewn parent in the root's output frame before common normalization. -/
def rawSecondInputParent (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : Domain 3 :=
  mergedDomain normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr hr'

/-- The actual normalized four-marked parent at the second input. -/
def secondInputParent (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : NormalizedDomain 3 :=
  stableNormalizedDomain (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr')

/-- The parent component map into the common normalized four-marked domain. -/
def secondInputRootGauge (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : DiscAutomorphism :=
  (outputFrame normalizedTriangle).trans (stableNormalizer (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr'))

/-- The child component map into that same four-marked domain. -/
def secondInputChildGauge (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : DiscAutomorphism :=
  (rawChildGauge r hr).trans (stableNormalizer (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr'))

theorem secondInputRootGauge_input (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (secondInputRootGauge r hr hr').toFun (normalizedTriangle.puncture 1) =
      (secondInputParent r hr hr').val.puncture 1 := by
  let D := rawSecondInputParent r hr hr'
  let i : {i : Fin 2 // i ≠ 1} := ⟨0, by decide⟩
  have h := mergedDomain_parent_input normalizedTriangle normalizedTriangle (1 : Fin 2)
    childArity r hr hr' i
  change D.puncture 1 = (outputFrame normalizedTriangle).toFun (normalizedTriangle.puncture 1) at h
  change (stableNormalizer (by decide : 2 ≤ 3) D).toFun
    ((outputFrame normalizedTriangle).toFun (normalizedTriangle.puncture 1)) = _
  rw [← h]
  exact stableNormalizer_puncture _ _ _

theorem secondInputChildGauge_input (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 2) :
    (secondInputChildGauge r hr hr').toFun (normalizedTriangle.puncture i.succ) =
      (secondInputParent r hr hr').val.puncture (spliceInput (1 : Fin 2) (by decide : 1 ≤ 2) (.inr i)).succ := by
  let D := rawSecondInputParent r hr hr'
  have h := mergedDomain_child_input normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr hr' i
  change D.puncture (spliceInput (1 : Fin 2) childArity (.inr i)).succ =
    (rawChildGauge r hr).toFun (normalizedTriangle.puncture i.succ) at h
  change (stableNormalizer (by decide : 2 ≤ 3) D).toFun
    ((rawChildGauge r hr).toFun (normalizedTriangle.puncture i.succ)) = _
  rw [← h]
  exact stableNormalizer_puncture _ _ _

/-- The old second input and the first child mark occupy the same seam. -/
theorem secondInputRootGauge_node (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (secondInputRootGauge r hr hr').toFun (normalizedTriangle.puncture 2) =
      (secondInputParent r hr hr').val.puncture 2 := by
  have hFirst : (rawChildGauge r hr).toFun (normalizedTriangle.puncture 1) =
      (outputFrame normalizedTriangle).toFun (normalizedTriangle.puncture 2) := by
    change (affine r hr).gauge.toFun ((outputFrame normalizedTriangle).toFun
      (normalizedTriangle.puncture (0 : Fin 2).succ)) =
      (outputFrame normalizedTriangle).toFun (normalizedTriangle.puncture (1 : Fin 2).succ)
    rw [outputFrame_input, outputFrame_input, BoundaryAffine.gauge_real]
    change realBoundaryPoint
      ((childAffine normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr).apply
        (finiteCoordinate normalizedTriangle ⟨0, childArity⟩)) = _
    rw [childAffine_first]
  let N := stableNormalizer (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr')
  have h := secondInputChildGauge_input r hr hr' (0 : Fin 2)
  change N.toFun ((rawChildGauge r hr).toFun (normalizedTriangle.puncture 1)) =
    (secondInputParent r hr hr').val.puncture 2 at h
  change N.toFun ((outputFrame normalizedTriangle).toFun (normalizedTriangle.puncture 2)) = _
  rwa [hFirst] at h

private theorem relative_eq_raw (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    {z : ℂ} (hz : z ∈ closedDisc) :
    (secondInputRootGauge r hr hr').invFun ((secondInputChildGauge r hr hr').toFun z) =
      (rawChildGauge r hr).toFun z := by
  let N := stableNormalizer (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr')
  let G := rawChildGauge r hr
  change (outputFrame normalizedTriangle).invFun (N.invFun (N.toFun (G.toFun z))) = G.toFun z
  rw [N.inverse.1 (G.mapsTo_closed hz), triangle_outputFrame_invFun]

/-- The second root input coordinate in the same half-plane chart as the first input. -/
def secondInputRootCoordinate (z : ℂ) : ℂ :=
  Complex.I * (1 + z) / (1 - z) - (boundaryCayleyCoordinate (4 * Real.pi / 3) : ℂ)

theorem secondInputRootCoordinate_eq_sub (z : ℂ) :
    secondInputRootCoordinate z = oneNodeRootCoordinate z - (oneNodeCayleyGap : ℂ) := by
  change inverseCayley z - (b : ℂ) = inverseCayley z - (a : ℂ) - ((b - a : ℝ) : ℂ)
  push_cast
  ring

/-- The relative gauge uses the same child-output coordinate as the first input. -/
theorem secondInput_plumbing_relation (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    secondInputRootCoordinate
      ((secondInputRootGauge r hr hr').invFun ((secondInputChildGauge r hr hr').toFun z)) *
      oneNodeChildCoordinate z = -(secondInputDilation r hr : ℂ) := by
  rw [relative_eq_raw r hr hr' hz.1]
  let w := inverseCayley z
  have h1 := contour_ne_one hz
  have hw : 0 ≤ w.im := inverseCayley_im_nonneg hz.1 h1
  have h := rawChildGauge_cayley r hr hw
  change (rawChildGauge r hr).toFun (cayley (inverseCayley z)) = _ at h
  rw [cayley_inverseCayley h1] at h
  have hIm : 0 ≤ ((targetAnchor : ℂ) + (secondInputDilation r hr : ℂ) * (w - (sourceAnchor : ℂ))).im := by
    simpa only [add_im, ofReal_im, mul_im, sub_im, ofReal_re, sub_zero, zero_mul, add_zero,
      zero_add] using mul_nonneg (secondInputDilation_pos r hr).le hw
  change (inverseCayley ((rawChildGauge r hr).toFun z) - (targetAnchor : ℂ)) *
    (-1 / (w - (sourceAnchor : ℂ))) = _
  rw [h, inverseCayley_cayley hIm]
  have hd : w - (sourceAnchor : ℂ) ≠ 0 := sub_ne_zero.mpr (inverseCayley_ne_a hz)
  field_simp [hd]
  ring

end JainFirst.NativeInterface.V2.CommonOutputSewing

