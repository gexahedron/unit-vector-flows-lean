module

public import JainFirst.Pairwise.SphereCylinder

@[expose] public section

/-!
# Explicit trivialization of the edge's reduced annulus lift

The zero-height nonpolar locus in the actual native product of two spheres
is a product of an open cylinder and a circle. Its inverse, torus fibre and
antidiagonal fibre are given by actual coordinates.
-/

namespace JainFirst.Pairwise.EdgeCircleLift

noncomputable section
open Set SphereCylinder

def negHeight (h : Height) : Height := ⟨-(h : ℝ), by
  constructor <;> linarith [h.property.1, h.property.2]⟩

@[simp] theorem negHeight_coe (h : Height) : (negHeight h : ℝ) = -(h : ℝ) := rfl

theorem continuous_negHeight : Continuous negHeight := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.neg

def zeroLevelSet : Set (UnitSphere × UnitSphere) :=
  {p | (p.1 : Vec3) 2 ∈ Ioo (-1 : ℝ) 1 ∧ (p.1 : Vec3) 2 + (p.2 : Vec3) 2 = 0}

abbrev ZeroLevel := zeroLevelSet
abbrev Base := Height × Circle

def lift (b : Base) (v : Circle) : ZeroLevel :=
  ⟨(point b.1 (b.2 * v), point (negHeight b.1) v), by
    constructor
    · exact b.1.property
    · change (b.1 : ℝ) + -(b.1 : ℝ) = 0
      ring⟩

def leftPoint (p : ZeroLevel) : Nonpolar := ⟨p.val.1, p.property.1⟩

def rightPoint (p : ZeroLevel) : Nonpolar := ⟨p.val.2, by
  have h := p.property
  change (p.val.2 : Vec3) 2 ∈ Ioo (-1 : ℝ) 1
  constructor <;> linarith [h.1.1, h.1.2, h.2]⟩

def base (p : ZeroLevel) : Base :=
  (height (leftPoint p), longitude (leftPoint p) / longitude (rightPoint p))

def fibre (p : ZeroLevel) : Circle := longitude (rightPoint p)

@[simp] theorem leftPoint_lift (b : Base) (v : Circle) :
    leftPoint (lift b v) = pointNonpolar b.1 (b.2 * v) := rfl

@[simp] theorem rightPoint_lift (b : Base) (v : Circle) :
    rightPoint (lift b v) = pointNonpolar (negHeight b.1) v := rfl

@[simp] theorem base_lift (b : Base) (v : Circle) : base (lift b v) = b := by
  rcases b with ⟨h, u⟩
  simp [base]

@[simp] theorem fibre_lift (b : Base) (v : Circle) : fibre (lift b v) = v := by
  simp [fibre]

theorem negHeight_left_eq_right (p : ZeroLevel) :
    negHeight (height (leftPoint p)) = height (rightPoint p) := by
  apply Subtype.ext
  change -(p.val.1 : Vec3) 2 = (p.val.2 : Vec3) 2
  linarith [p.property.2]

@[simp] theorem lift_base_fibre (p : ZeroLevel) : lift (base p) (fibre p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change point (height (leftPoint p))
      (longitude (leftPoint p) / longitude (rightPoint p) * longitude (rightPoint p)) = p.val.1
    rw [div_mul_cancel]
    exact congrArg Subtype.val (pointNonpolar_height_longitude (leftPoint p))
  · change point (negHeight (height (leftPoint p))) (longitude (rightPoint p)) = p.val.2
    rw [negHeight_left_eq_right]
    exact congrArg Subtype.val (pointNonpolar_height_longitude (rightPoint p))

theorem continuous_point : Continuous (fun z : Height × Circle ↦ point z.1 z.2) :=
  continuous_subtype_val.comp continuous_pointNonpolar

theorem continuous_lift : Continuous (fun z : Base × Circle ↦ lift z.1 z.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_point.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).mul continuous_snd))
  · apply Continuous.subtype_mk
    change Continuous (fun z : Base × Circle ↦ vector (-(z.1.1 : ℝ)) (z.2 : ℂ))
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [vector] <;> fun_prop

theorem continuous_leftPoint : Continuous leftPoint := by
  exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem continuous_rightPoint : Continuous rightPoint := by
  exact (continuous_snd.comp continuous_subtype_val).subtype_mk _

theorem continuous_base : Continuous base :=
  (continuous_height.comp continuous_leftPoint).prodMk
    ((continuous_longitude.comp continuous_leftPoint).div'
      (continuous_longitude.comp continuous_rightPoint))

theorem continuous_fibre : Continuous fibre :=
  continuous_longitude.comp continuous_rightPoint

/-- Actual global trivialization; the circle coordinate is the second longitude. -/
def bundleHomeomorph : (Base × Circle) ≃ₜ ZeroLevel where
  toFun z := lift z.1 z.2
  invFun p := (base p, fibre p)
  left_inv z := by simp
  right_inv := lift_base_fibre
  continuous_toFun := continuous_lift
  continuous_invFun := continuous_base.prodMk continuous_fibre

theorem lift_injective : Function.Injective (fun z : Base × Circle ↦ lift z.1 z.2) :=
  bundleHomeomorph.injective

theorem lift_surjective : Function.Surjective (fun z : Base × Circle ↦ lift z.1 z.2) :=
  bundleHomeomorph.surjective

/-- The torus is exactly the zero-height fibre of the reduced annulus. -/
theorem lift_equators_iff (b : Base) (v : Circle) :
    ((lift b v).val.1 : Vec3) 2 = 0 ∧ ((lift b v).val.2 : Vec3) 2 = 0 ↔
      (b.1 : ℝ) = 0 := by
  change (b.1 : ℝ) = 0 ∧ -(b.1 : ℝ) = 0 ↔ (b.1 : ℝ) = 0
  simp

theorem point_neg (h : Height) (u : Circle) :
    (point (negHeight h) (-u) : Vec3) = -(point h u : Vec3) := by
  ext i
  fin_cases i <;> simp [point, vector, radius_neg]

theorem point_injective (h : Height) : Function.Injective (point h) := by
  intro u v huv
  have h : pointNonpolar h u = pointNonpolar h v := Subtype.ext huv
  have he := congrArg longitude h
  simpa using he

/-- The antidiagonal is exactly the relative-longitude `-1` fibre. -/
theorem lift_antidiagonal_iff (b : Base) (v : Circle) :
    ((lift b v).val.1 : Vec3) = -((lift b v).val.2 : Vec3) ↔ b.2 = -1 := by
  have hneg : (point b.1 (-v) : Vec3) = -(point (negHeight b.1) v : Vec3) := by
    have h := point_neg (negHeight b.1) v
    simpa [negHeight] using h
  change (point b.1 (b.2 * v) : Vec3) = -(point (negHeight b.1) v : Vec3) ↔ _
  rw [← hneg]
  constructor
  · intro h
    have hp : point b.1 (b.2 * v) = point b.1 (-v) := Subtype.ext h
    have hc := point_injective b.1 hp
    apply Circle.ext
    apply mul_right_cancel₀ (Circle.coe_ne_zero v)
    simpa using congrArg (fun z : Circle ↦ (z : ℂ)) hc
  · intro h
    simp [h]

end
end JainFirst.Pairwise.EdgeCircleLift
