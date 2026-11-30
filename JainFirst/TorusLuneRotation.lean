module

public import JainFirst.TiltedTorusExplicit
import all JainFirst.TiltedTorusLocal
import all JainFirst.TiltedTorusTransverse
import Mathlib.Tactic.FieldSimp

/-!
# An explicit separating rotation

A common rotation about the first axis moves a pencil torus off its shared poles.
The parameter is the tangent of half the rotation angle. The intersection in a factor
has direction `(1, -r s, s)`, where `s` is the pencil slope. This gives two actual
intersection points in every factor and `2^N` in the product.
Finite avoidance and the actual tangent kernels are treated in subsequent modules.
Regular values of disc evaluation are a separate analytic obligation.
-/

@[expose] public noncomputable section

open Function Matrix Metric Module Set TauCeti WithLp
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TorusLune

open TiltedTorus

set_option backward.isDefEq.respectTransparency false

/-- Rotation about the first axis, with half-angle tangent `r`. -/
def separatingRotation (r : ℝ) : specialOrthogonalGroup (Fin 3) ℝ := by
  let c := (1 - r ^ 2) / (1 + r ^ 2)
  let a := 2 * r / (1 + r ^ 2)
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have h : c ^ 2 + a ^ 2 = 1 := by dsimp [c, a]; field_simp; ring
  refine ⟨!![1, 0, 0; 0, c, -a; 0, a, c], ?_⟩
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith only [h]
  · simpa [Matrix.det_fin_three, pow_two] using h

/-- Cartesian coordinates of the separating rotation. -/
theorem separatingRotation_apply (r : ℝ) (p : UnitSphere) :
    ofLp (sphereRotation (separatingRotation r) p : Vec3) =
      ![(p : Vec3) 0,
        ((1 - r ^ 2) * (p : Vec3) 1 - 2 * r * (p : Vec3) 2) / (1 + r ^ 2),
        (2 * r * (p : Vec3) 1 + (1 - r ^ 2) * (p : Vec3) 2) / (1 + r ^ 2)] := by
  rw [sphereRotation_coordinates]
  ext i
  fin_cases i <;>
    simp [separatingRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The equation of the rotated great circle, with denominators cleared. -/
def secondCircle (r s : ℝ) : Set UnitSphere :=
  {p | -2 * r * (p : Vec3) 1 + (1 - r ^ 2) * (p : Vec3) 2 =
    (1 + r ^ 2) * s * (p : Vec3) 0}

/-- The second circle is the image of the original circle under the common rotation. -/
theorem image_circle (r s : ℝ) :
    sphereRotation (separatingRotation r) '' circle s = secondCircle r s := by
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have he (p : UnitSphere) :
      sphereRotation (separatingRotation r) p ∈ secondCircle r s ↔ p ∈ circle s := by
    have h := separatingRotation_apply r p
    change -2 * r * (sphereRotation (separatingRotation r) p : Vec3) 1 +
      (1 - r ^ 2) * (sphereRotation (separatingRotation r) p : Vec3) 2 =
      (1 + r ^ 2) * s * (sphereRotation (separatingRotation r) p : Vec3) 0 ↔
      (p : Vec3) 2 = s * (p : Vec3) 0
    rw [congrFun h 0, congrFun h 1, congrFun h 2]
    change -2 * r *
        (((1 - r ^ 2) * (p : Vec3) 1 - 2 * r * (p : Vec3) 2) / (1 + r ^ 2)) +
        (1 - r ^ 2) *
        ((2 * r * (p : Vec3) 1 + (1 - r ^ 2) * (p : Vec3) 2) / (1 + r ^ 2)) =
        (1 + r ^ 2) * s * (p : Vec3) 0 ↔
        (p : Vec3) 2 = s * (p : Vec3) 0
    have hi : -2 * r *
        (((1 - r ^ 2) * (p : Vec3) 1 - 2 * r * (p : Vec3) 2) / (1 + r ^ 2)) +
        (1 - r ^ 2) *
        ((2 * r * (p : Vec3) 1 + (1 - r ^ 2) * (p : Vec3) 2) / (1 + r ^ 2)) =
        (1 + r ^ 2) * (p : Vec3) 2 := by field_simp; ring
    rw [hi, mul_assoc (1 + r ^ 2), mul_right_inj' hd]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (he q).2 hq
  · intro hp
    refine ⟨(sphereRotation (separatingRotation r)).symm p, ?_,
      (sphereRotation (separatingRotation r)).apply_symm_apply p⟩
    apply (he _).1
    simpa using hp

/-- At a common point the extra equation is `y = -r s x`. -/
theorem mem_circle_secondCircle_iff {r : ℝ} (hr : r ≠ 0) (s : ℝ) (p : UnitSphere) :
    p ∈ circle s ∩ secondCircle r s ↔
      (p : Vec3) 2 = s * (p : Vec3) 0 ∧
      (p : Vec3) 1 = -r * s * (p : Vec3) 0 := by
  change ((p : Vec3) 2 = s * (p : Vec3) 0 ∧ _ = _) ↔ _
  constructor
  · rintro ⟨hz, he⟩
    refine ⟨hz, ?_⟩
    have h : 2 * r * ((p : Vec3) 1 + r * s * (p : Vec3) 0) = 0 := by
      nlinarith only [he, hz]
    have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hr)
    linarith only [this]
  · rintro ⟨hz, hy⟩
    refine ⟨hz, ?_⟩
    rw [hz, hy]
    ring

/-- The positive normalization of a common intersection direction. -/
def cornerScale (r s : ℝ) : ℝ := (Real.sqrt (1 + s ^ 2 * (1 + r ^ 2)))⁻¹

private theorem cornerScale_pos (r s : ℝ) : 0 < cornerScale r s := by
  exact inv_pos.mpr (Real.sqrt_pos.2 (by positivity))

private theorem cornerScale_sq (r s : ℝ) :
    cornerScale r s ^ 2 * (1 + s ^ 2 * (1 + r ^ 2)) = 1 := by
  dsimp [cornerScale]
  rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- The two actual sphere points of the transverse circle pair. -/
def corner (r s : ℝ) (b : Bool) : UnitSphere :=
  ⟨toLp 2 ![sign b * cornerScale r s, -r * s * (sign b * cornerScale r s),
    s * (sign b * cornerScale r s)], by
      apply mem_sphere_of_coordinates
      have h := cornerScale_sq r s
      have hb := sign_sq b
      nlinarith only [h, hb, sq_nonneg (sign b * cornerScale r s)]⟩

/-- Every common point is one of the two explicit antipodal corners. -/
theorem mem_circle_secondCircle_iff_corner {r : ℝ} (hr : r ≠ 0) (s : ℝ)
    (p : UnitSphere) :
    p ∈ circle s ∩ secondCircle r s ↔ ∃ b, p = corner r s b := by
  rw [mem_circle_secondCircle_iff hr]
  constructor
  · rintro ⟨hz, hy⟩
    have hn := sphere_coordinates p
    rw [hz, hy] at hn
    have hc := cornerScale_sq r s
    have hx : (p : Vec3) 0 ^ 2 = cornerScale r s ^ 2 := by
      have hd : 0 < 1 + s ^ 2 * (1 + r ^ 2) := by positivity
      nlinarith only [hn, hc, hd]
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hx with hx | hx
    · refine ⟨false, Subtype.ext ?_⟩
      ext i
      fin_cases i <;> simp [corner, sign, hz, hy, hx]
    · refine ⟨true, Subtype.ext ?_⟩
      ext i
      fin_cases i <;> simp [corner, sign, hz, hy, hx]
  · rintro ⟨b, rfl⟩
    simp [corner]

/-- The actual circle intersection is equivalent to the two-element type. -/
def cornerEquiv {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    Bool ≃ (circle s ∩ secondCircle r s : Set UnitSphere) :=
  Equiv.ofBijective
    (fun b ↦ ⟨corner r s b, (mem_circle_secondCircle_iff_corner hr s _).2 ⟨b, rfl⟩⟩)
    ⟨by
      intro a b h
      apply sign_injective
      exact mul_right_cancel₀ (ne_of_gt (cornerScale_pos r s))
        (congrArg (fun p : (circle s ∩ secondCircle r s : Set UnitSphere) ↦
          (p.val : Vec3) 0) h), by
      intro p
      obtain ⟨b, hb⟩ := (mem_circle_secondCircle_iff_corner hr s p.val).1 p.property
      exact ⟨b, Subtype.ext hb.symm⟩⟩

/-- Two distinct rotated circles have exactly two actual intersection points. -/
theorem card_circle_secondCircle {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    Nat.card (circle s ∩ secondCircle r s : Set UnitSphere) = 2 :=
  (Nat.card_congr (cornerEquiv hr s).symm).trans (by simp)

/-- The second product torus, in the original graph sphere coordinates. -/
def secondTorus {D : Type*} (r : ℝ) (s : D → ℝ) : Set (D → UnitSphere) :=
  productSet fun d ↦ secondCircle r (s d)

/-- The defining equations really describe a common rotation of the first torus. -/
theorem image_productTorus {D : Type} [Fintype D] (r : ℝ) (s : D → ℝ) :
    productRotation (fun _ : D ↦ separatingRotation r) ''
      productSet (fun d ↦ circle (s d)) = secondTorus r s := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩ d
    exact (image_circle r (s d)).le ⟨q d, hq d, rfl⟩
  · intro hp
    let g := productRotation (fun _ : D ↦ separatingRotation r)
    refine ⟨g.symm p, ?_, g.apply_symm_apply p⟩
    intro d
    have hd : p d ∈ sphereRotation (separatingRotation r) '' circle (s d) := by
      rw [image_circle]
      exact hp d
    obtain ⟨q, hq, he⟩ := hd
    have hg : sphereRotation (separatingRotation r) ((g.symm p) d) = p d :=
      congrFun (g.apply_symm_apply p) d
    exact (sphereRotation (separatingRotation r)).injective (hg.trans he.symm) ▸ hq

/-- The product intersection contains exactly `2^N` actual points, also when `N = 0`. -/
theorem card_product_corners {D : Type*} [Fintype D] {r : ℝ} (hr : r ≠ 0)
    (s : D → ℝ) :
    Nat.card (productSet (fun d ↦ circle (s d)) ∩ secondTorus r s :
      Set (D → UnitSphere)) = 2 ^ Fintype.card D :=
  card_product_inter _ _ 2 fun d ↦ card_circle_secondCircle hr (s d)

end JainFirst.TorusLune
