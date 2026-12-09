module

public import JainFirst.Pairwise.TrineAmbientChart
public import JainFirst.Pairwise.TrineNativeChart

@[expose] public section

/-! Concrete boundary attachment: the real normal plane maps to the native
trine constraint, and the imaginary normal plane maps to the equatorial torus. -/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

/-- Rotation of the displayed Euclidean coordinates about the common height axis. -/
def rotateVector (q : ℝ) (v : Vec3) : Vec3 :=
  !₂[Real.cos q * v 0 - Real.sin q * v 1,
      Real.sin q * v 0 + Real.cos q * v 1, v 2]

@[simp] theorem rotateVector_zero (q : ℝ) : rotateVector q 0 = 0 := by
  ext i; fin_cases i <;> simp [rotateVector]

theorem rotateVector_add (q : ℝ) (u v : Vec3) :
    rotateVector q (u+v) = rotateVector q u + rotateVector q v := by
  ext i; fin_cases i <;> simp [rotateVector] <;> ring

/-- Adding the common angle is the actual Euclidean rotation on the sphere formula. -/
theorem angleVector_add (q θ h : ℝ) :
    SphereCylinder.angleVector (q+θ,h) = rotateVector q (SphereCylinder.angleVector (θ,h)) := by
  ext i; fin_cases i <;>
    simp [rotateVector, SphereCylinder.angleVector, Real.cos_add, Real.sin_add] <;> ring

private theorem first_lower_formula (z : ambientDomain) (hp : z.val.1.2=0) :
    ((ambientMap z).1 : Vec3) = rotateVector z.val.1.1
      (TrineAngles.angularTrine (-z.val.2.1.1) (-z.val.2.2.1) 0) := by
  change SphereCylinder.angleVector ((coordinates z).1) = _
  rw [coordinates_apply]
  dsimp
  rw [hp, zero_add]
  have hr : (-z.val.2.1.1 + -z.val.2.2.1)^2 =
      (z.val.2.1.1 + z.val.2.2.1)^2 := by ring
  ext i; fin_cases i <;>
    simp [TrineAngles.angularTrine, firstPoint, rotateVector, SphereCylinder.angleVector,
      SphereCylinder.radius, hr] <;> ring

private theorem second_lower_formula (z : ambientDomain) (hb : z.val.2.1.2=0) :
    ((ambientMap z).2.1 : Vec3) = rotateVector z.val.1.1
      (TrineAngles.angularTrine (-z.val.2.1.1) (-z.val.2.2.1) 1) := by
  change SphereCylinder.angleVector ((coordinates z).2.1) = _
  rw [coordinates_apply]
  dsimp
  rw [hb, add_zero]
  have he : z.val.1.1 + TrineAngles.X (-z.val.2.1.1) (-z.val.2.2.1) + 2*Real.pi/3 =
      z.val.1.1 + (2*Real.pi/3 + TrineAngles.X (-z.val.2.1.1) (-z.val.2.2.1)) := by ring
  rw [he, angleVector_add]
  rfl

private theorem third_lower_formula (z : ambientDomain) (hd : z.val.2.2.2=0) :
    ((ambientMap z).2.2 : Vec3) = rotateVector z.val.1.1
      (TrineAngles.angularTrine (-z.val.2.1.1) (-z.val.2.2.1) 2) := by
  change SphereCylinder.angleVector ((coordinates z).2.2) = _
  rw [coordinates_apply]
  dsimp
  rw [hd, add_zero]
  have he : z.val.1.1 + TrineAngles.Y (-z.val.2.1.1) (-z.val.2.2.1) - 2*Real.pi/3 =
      z.val.1.1 + (-2*Real.pi/3 + TrineAngles.Y (-z.val.2.1.1) (-z.val.2.2.1)) := by ring
  rw [he, angleVector_add]
  rfl

/-- The lower real boundary satisfies the actual native trine moment equation. -/
theorem ambientMap_real_boundary_trine (z : ambientDomain)
    (hp : z.val.1.2=0) (hb : z.val.2.1.2=0) (hd : z.val.2.2.2=0) :
    trineMoment (ambientMap z) = 0 := by
  apply (trineMoment_eq_zero_iff _).mpr
  rw [first_lower_formula z hp, second_lower_formula z hb, third_lower_formula z hd,
    ← rotateVector_add, ← rotateVector_add]
  have hs := (TrineAngles.angularTrine_is_unit_trine z.property.1).1
  simp only [momenta_apply] at hs
  rw [add_assoc] at hs
  rw [hs, rotateVector_zero]

/-- Reading the native sphere heights characterizes the upper torus boundary exactly. -/
theorem ambientMap_equators_iff (z : ambientDomain) :
    (((ambientMap z).1 : Vec3) 2=0 ∧ ((ambientMap z).2.1 : Vec3) 2=0 ∧
      ((ambientMap z).2.2 : Vec3) 2=0) ↔
    z.val.1.2=0 ∧ z.val.2.1.1=0 ∧ z.val.2.2.1=0 := by
  change ((coordinates z).1.2=0 ∧ (coordinates z).2.1.2=0 ∧ (coordinates z).2.2.2=0) ↔ _
  rw [coordinates_apply]
  dsimp
  constructor
  · rintro ⟨hp,ha,hc⟩
    have ha' := neg_eq_zero.mp ha
    have hc' := neg_eq_zero.mp hc
    exact ⟨by simpa [ha',hc'] using hp, ha', hc'⟩
  · rintro ⟨hp,ha,hc⟩
    simp [hp,ha,hc]

/-- The whole common circle lies in both actual geometric boundary constraints. -/
theorem axisPoint_boundaries (q : ℝ) :
    trineMoment (ambientMap (axisPoint q)) = 0 ∧
    (((ambientMap (axisPoint q)).1 : Vec3) 2=0 ∧
      ((ambientMap (axisPoint q)).2.1 : Vec3) 2=0 ∧
      ((ambientMap (axisPoint q)).2.2 : Vec3) 2=0) :=
  ⟨ambientMap_real_boundary_trine _ rfl rfl rfl,
    (ambientMap_equators_iff _).mpr ⟨rfl,rfl,rfl⟩⟩

end JainFirst.Pairwise.TrineAmbient
