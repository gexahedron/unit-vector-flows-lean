module

public import JainFirst.Pairwise.TrineSymplecticShear

@[expose] public section

/-! Explicit six-dimensional coordinates before the sphere parametrization.
The normal variables are `a+ib=-r+ix'` and `c+id=-s+iy'`. -/

noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Pairwise.TrineAmbient

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × (Plane × Plane)

def qL : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane (Plane × Plane))
def pL : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane (Plane × Plane))
def aL : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ Plane (Plane × Plane)))
def bL : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ Plane (Plane × Plane)))
def cL : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ Plane (Plane × Plane)))
def dL : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ Plane (Plane × Plane)))

/-- The two small heights, in the normal complex convention. -/
def momenta : Space →L[ℝ] Plane := (-aL).prod (-cL)

@[simp] theorem momenta_apply (z : Space) : momenta z = (-z.2.1.1, -z.2.2.1) := rfl

/-- The linear change from common and relative angles to the three factors. -/
def linearCoordinates : Space →L[ℝ] Space :=
  (qL.prod (pL + aL + cL)).prod (((qL + bL).prod (-aL)).prod ((qL + dL).prod (-cL)))

@[simp] theorem linearCoordinates_apply (z : Space) :
    linearCoordinates z = ((z.1.1, z.1.2 + z.2.1.1 + z.2.2.1),
      ((z.1.1 + z.2.1.2, -z.2.1.1), (z.1.1 + z.2.2.2, -z.2.2.1))) := rfl

/-- Insert the two angular corrections without altering any height. -/
def insertAngles : Plane →L[ℝ] Space :=
  (0 : Plane →L[ℝ] Plane).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))

@[simp] theorem insertAngles_apply (x : Plane) :
    insertAngles x = ((0, 0), ((x.1, 0), (x.2, 0))) := rfl

/-- The explicit unflattened angular-height coordinates of the three spheres. -/
def coordinates (z : Space) : Space :=
  linearCoordinates z + insertAngles (TrineAngles.angleMap (momenta z)) +
    ((0, 0), ((2 * Real.pi / 3, 0), (-2 * Real.pi / 3, 0)))

theorem coordinates_apply (z : Space) :
    coordinates z =
      ((z.1.1, z.1.2 + z.2.1.1 + z.2.2.1),
       ((z.1.1 + z.2.1.2 + TrineAngles.X (-z.2.1.1) (-z.2.2.1) + 2 * Real.pi / 3,
          -z.2.1.1),
        (z.1.1 + z.2.2.2 + TrineAngles.Y (-z.2.1.1) (-z.2.2.1) - 2 * Real.pi / 3,
          -z.2.2.1))) := by
  simp [coordinates, TrineAngles.angleMap, sub_eq_add_neg, neg_div]

/-- Smoothness on the actual discriminant-positive set. -/
theorem contDiffAt_coordinates {z : Space} (hz : momenta z ∈ TrineAngles.domain) :
    ContDiffAt ℝ ∞ coordinates z := by
  exact ((linearCoordinates.contDiff.contDiffAt.add
    (insertAngles.contDiff.contDiffAt.comp z
      ((TrineAngles.contDiffAt_angleMap hz).comp z momenta.contDiff.contDiffAt))).add
        contDiffAt_const)

/-- Its actual derivative includes the derivative of the angular correction. -/
theorem hasFDerivAt_coordinates {z : Space} (hz : momenta z ∈ TrineAngles.domain) :
    HasFDerivAt coordinates
      (linearCoordinates + insertAngles.comp ((fderiv ℝ TrineAngles.angleMap (momenta z)).comp
        momenta)) z := by
  have hd := (TrineAngles.contDiffAt_angleMap hz).differentiableAt (by simp)
  exact ((linearCoordinates.hasFDerivAt.add
    (insertAngles.hasFDerivAt.comp z (hd.hasFDerivAt.comp z momenta.hasFDerivAt))).add_const _)

/-- The sum of the three standard area pairings. -/
def area (u v : Space) : ℝ :=
  u.1.1 * v.1.2 - u.1.2 * v.1.1 +
    (u.2.1.1 * v.2.1.2 - u.2.1.2 * v.2.1.1) +
    (u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1)

/-- No relative Darboux theorem is needed: the displayed map preserves area
by its actual derivative and the checked equality `X_s=Y_r`. -/
theorem coordinates_area {z : Space} (hz : momenta z ∈ TrineAngles.domain) (u v : Space) :
    area ((fderiv ℝ coordinates z) u) ((fderiv ℝ coordinates z) v) = area u v := by
  rw [(hasFDerivAt_coordinates hz).fderiv]
  have hs := TrineAngles.symmetric_pairing
    (fderiv ℝ TrineAngles.angleMap (momenta z))
    (TrineAngles.fderiv_angleMap_cross hz) (momenta u) (momenta v)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    linearCoordinates_apply, insertAngles_apply, momenta_apply] at *
  dsimp [area] at *
  nlinarith

/-- The standard pairing detects every vector. -/
theorem area_separatingLeft (u : Space) (hu : ∀ v, area u v = 0) : u = 0 := by
  have hq := hu ((0, 1), ((0, 0), (0, 0)))
  have hp := hu ((1, 0), ((0, 0), (0, 0)))
  have ha := hu ((0, 0), ((0, 1), (0, 0)))
  have hb := hu ((0, 0), ((1, 0), (0, 0)))
  have hc := hu ((0, 0), ((0, 0), (0, 1)))
  have hd := hu ((0, 0), ((0, 0), (1, 0)))
  simp [area] at hq hp ha hb hc hd
  exact Prod.ext (Prod.ext hq hp) (Prod.ext (Prod.ext ha hb) (Prod.ext hc hd))

end JainFirst.Pairwise.TrineAmbient
