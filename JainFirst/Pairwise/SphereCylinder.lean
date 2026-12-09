module

public import JainFirst.SphereIntersection
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

@[expose] public section

/-!
# Actual height and longitude coordinates on the native sphere

The nonpolar sphere is explicitly the product of the open height interval
and the unit complex circle. The inverse normalizes the actual horizontal
coordinate; no local-coordinate existence hypothesis is used.
-/

namespace JainFirst.Pairwise.SphereCylinder

noncomputable section
open Set
open scoped ContDiff

abbrev Height := Set.Ioo (-1 : ℝ) 1

def radius (h : ℝ) : ℝ := Real.sqrt (1 - h ^ 2)

theorem height_sq_lt_one (h : Height) : (h : ℝ) ^ 2 < 1 := by
  nlinarith [h.property.1, h.property.2]

theorem radius_pos (h : Height) : 0 < radius h :=
  Real.sqrt_pos.mpr (sub_pos.mpr (height_sq_lt_one h))

theorem radius_sq (h : Height) : radius h ^ 2 = 1 - (h : ℝ) ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (height_sq_lt_one h).le)

theorem radius_neg (h : ℝ) : radius (-h) = radius h := by
  simp [radius]

def vector (h : ℝ) (u : ℂ) : Vec3 :=
  !₂[radius h * u.re, radius h * u.im, h]

theorem vector_norm (h : Height) (u : Circle) : ‖vector h u‖ = 1 := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using u.normSq_coe
  have hn : ‖vector h u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [vector, Fin.sum_univ_succ]
    nlinarith [radius_sq h, mul_nonneg (sq_nonneg (radius h)) (sq_nonneg (u : ℂ).re)]
  nlinarith [norm_nonneg (vector h u)]

def point (h : Height) (u : Circle) : UnitSphere :=
  ⟨vector h u, mem_sphere_zero_iff_norm.mpr (vector_norm h u)⟩

@[simp] theorem point_height (h : Height) (u : Circle) :
    (point h u : Vec3) 2 = (h : ℝ) := rfl

abbrev Nonpolar := {p : UnitSphere // (p : Vec3) 2 ∈ Set.Ioo (-1 : ℝ) 1}

def pointNonpolar (h : Height) (u : Circle) : Nonpolar :=
  ⟨point h u, h.property⟩

def height (p : Nonpolar) : Height := ⟨(p.val : Vec3) 2, p.property⟩

def horizontal (p : UnitSphere) : ℂ :=
  ⟨(p : Vec3) 0, (p : Vec3) 1⟩

theorem horizontal_norm_sq (p : UnitSphere) :
    ‖horizontal p‖ ^ 2 = 1 - ((p : Vec3) 2) ^ 2 := by
  have hn : ‖(p : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hv := EuclideanSpace.real_norm_sq_eq (p : Vec3)
  rw [hn] at hv
  simp [Fin.sum_univ_succ] at hv
  rw [← Complex.normSq_eq_norm_sq]
  simp only [horizontal, Complex.normSq_apply]
  nlinarith

theorem horizontal_norm (p : Nonpolar) : ‖horizontal p.val‖ = radius (height p) := by
  have hn := horizontal_norm_sq p.val
  have hr := radius_sq (height p)
  change ‖horizontal p.val‖ ^ 2 = 1 - (height p : ℝ) ^ 2 at hn
  nlinarith [norm_nonneg (horizontal p.val), (radius_pos (height p)).le]

def longitude (p : Nonpolar) : Circle :=
  ⟨horizontal p.val / (radius (height p) : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (radius_pos (height p)), horizontal_norm]
    exact div_self (ne_of_gt (radius_pos (height p))))⟩

theorem horizontal_point (h : Height) (u : Circle) :
    horizontal (point h u) = (radius h : ℂ) * u := by
  apply Complex.ext <;> simp [horizontal, point, vector]

@[simp] theorem height_pointNonpolar (h : Height) (u : Circle) :
    height (pointNonpolar h u) = h := rfl

@[simp] theorem longitude_pointNonpolar (h : Height) (u : Circle) :
    longitude (pointNonpolar h u) = u := by
  apply Circle.ext
  change horizontal (point h u) / (radius h : ℂ) = u
  rw [horizontal_point]
  have hr : (radius h : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (radius_pos h))
  field_simp

@[simp] theorem pointNonpolar_height_longitude (p : Nonpolar) :
    pointNonpolar (height p) (longitude p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [pointNonpolar, point, vector, longitude, horizontal, height,
      Complex.div_re, Complex.normSq_ofReal]
    have hr := ne_of_gt (radius_pos (height p))
    change radius (height p) *
      ((p.val : Vec3) 0 * radius (height p) /
        (radius (height p) * radius (height p))) = _
    field_simp
  · simp [pointNonpolar, point, vector, longitude, horizontal, height,
      Complex.div_im, Complex.normSq_ofReal]
    have hr := ne_of_gt (radius_pos (height p))
    change radius (height p) *
      ((p.val : Vec3) 1 * radius (height p) /
        (radius (height p) * radius (height p))) = _
    field_simp
  · rfl

@[fun_prop] theorem continuous_radius : Continuous radius := by
  change Continuous (fun h : ℝ ↦ Real.sqrt (1 - h ^ 2))
  fun_prop

theorem continuous_vector : Continuous (fun z : ℝ × ℂ ↦ vector z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [vector] <;> fun_prop

theorem continuous_pointNonpolar :
    Continuous (fun z : Height × Circle ↦ pointNonpolar z.1 z.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_vector.comp (continuous_subtype_val.prodMap continuous_subtype_val)

theorem continuous_height : Continuous height := by
  apply Continuous.subtype_mk
  exact (EuclideanSpace.proj 2).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)

theorem continuous_horizontal : Continuous horizontal := by
  have heq : horizontal = fun p : UnitSphere ↦
      ((p : Vec3) 0 : ℂ) + ((p : Vec3) 1 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [horizontal]
  rw [heq]
  fun_prop

theorem continuous_longitude : Continuous longitude := by
  apply Continuous.subtype_mk
  apply Continuous.div
  · exact continuous_horizontal.comp continuous_subtype_val
  · exact Complex.continuous_ofReal.comp
      (continuous_radius.comp (continuous_subtype_val.comp continuous_height))
  · intro p
    exact_mod_cast (ne_of_gt (radius_pos (height p)))

/-- The actual native sphere with its two poles removed. -/
def homeomorph : (Height × Circle) ≃ₜ Nonpolar where
  toFun z := pointNonpolar z.1 z.2
  invFun p := (height p, longitude p)
  left_inv z := by simp
  right_inv := pointNonpolar_height_longitude
  continuous_toFun := continuous_pointNonpolar
  continuous_invFun := continuous_height.prodMk continuous_longitude

end
end JainFirst.Pairwise.SphereCylinder
