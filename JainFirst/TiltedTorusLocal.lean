module

public import JainFirst.SphereIntersection
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit great-circle intersections

The great circles `z = t x` form a pencil through the second coordinate axis. Two distinct
members meet in two points. The triple with slopes `0, t, -t` meets the ordered trine in
four points when `0 < t² < 3`. All coordinates and the linearized equations are explicit.
-/

@[expose] public noncomputable section

open Metric Matrix WithLp
open scoped BigOperators

namespace JainFirst.TiltedTorus

/-- The great circle with equation `z = t x`. -/
def circle (t : ℝ) : Set UnitSphere := {p | (p : Vec3) 2 = t * (p : Vec3) 0}

/-- A sign indexed by a Boolean. -/
def sign : Bool → ℝ
  | false => 1
  | true => -1

@[simp] private theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

private theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by
  cases b <;> norm_num [sign]

private theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b
  · rfl
  · norm_num [sign] at h
  · norm_num [sign] at h
  · rfl

private theorem exists_sign {x : ℝ} (hx : x ^ 2 = 1) : ∃ b, x = sign b := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (show x ^ 2 = (1 : ℝ) ^ 2 by simpa using hx) with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- The sphere equation in the three ambient coordinates. -/
theorem sphere_coordinates (p : UnitSphere) :
    (p : Vec3) 0 ^ 2 + (p : Vec3) 1 ^ 2 + (p : Vec3) 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (p : Vec3)
  rw [mem_sphere_zero_iff_norm.mp p.property] at h
  simpa [Fin.sum_univ_three, add_assoc] using h.symm

private theorem mem_sphere_of_coordinates (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    toLp 2 ![x, y, z] ∈ sphere (0 : Vec3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hs : ‖toLp 2 ![x, y, z]‖ ^ 2 = (1 : ℝ) ^ 2 := by
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hs

/-- The two common points of all distinct circles in the pencil. -/
def axisPoint (b : Bool) : UnitSphere :=
  ⟨toLp 2 ![0, sign b, 0], by exact mem_sphere_of_coordinates _ _ _ (by simp)⟩

/-- Two different slopes meet precisely on the common axis. -/
theorem mem_circle_inter_iff {s t : ℝ} (hst : s ≠ t) (p : UnitSphere) :
    p ∈ circle s ∩ circle t ↔ ∃ b, p = axisPoint b := by
  constructor
  · rintro ⟨hs, ht⟩
    change (p : Vec3) 2 = s * (p : Vec3) 0 at hs
    change (p : Vec3) 2 = t * (p : Vec3) 0 at ht
    have hx : (p : Vec3) 0 = 0 := by
      have : (s - t) * (p : Vec3) 0 = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hst)
    have hz : (p : Vec3) 2 = 0 := by simp [hx] at hs; exact hs
    obtain ⟨b, hb⟩ := exists_sign (show (p : Vec3) 1 ^ 2 = 1 by
      simpa [hx, hz] using sphere_coordinates p)
    refine ⟨b, Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [axisPoint, hx, hz, hb]
  · rintro ⟨b, rfl⟩
    simp [circle, axisPoint]

/-- The intersection of two different members of the pencil has cardinality two. -/
theorem card_circle_inter {s t : ℝ} (hst : s ≠ t) :
    Nat.card (circle s ∩ circle t : Set UnitSphere) = 2 := by
  let e : Bool ≃ (circle s ∩ circle t : Set UnitSphere) :=
    Equiv.ofBijective (fun b ↦ ⟨axisPoint b, (mem_circle_inter_iff hst _).2 ⟨b, rfl⟩⟩) (by
      constructor
      · intro a b h
        have he := congrArg (fun p : (circle s ∩ circle t : Set UnitSphere) ↦
          (p.val : Vec3) 1) h
        apply sign_injective
        exact he
      · intro p
        obtain ⟨b, hb⟩ := (mem_circle_inter_iff hst p.val).1 p.property
        exact ⟨b, Subtype.ext hb.symm⟩)
  exact (Nat.card_congr e.symm).trans (by simp)

/-- The remaining ordinate in the four trine intersection points. -/
def ordinate (t : ℝ) : ℝ := Real.sqrt (3 - t ^ 2) / 2

private theorem ordinate_pos {t : ℝ} (ht : t ^ 2 < 3) : 0 < ordinate t := by
  exact div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num)

private theorem ordinate_sq {t : ℝ} (ht : t ^ 2 < 3) :
    ordinate t ^ 2 = (3 - t ^ 2) / 4 := by
  dsimp [ordinate]
  rw [div_pow, Real.sq_sqrt (by linarith)]
  norm_num

/-- The four explicit triples, written in ambient Euclidean coordinates. -/
def vertexCoordinates (t : ℝ) (a b : Bool) : Fin 3 → Vec3 :=
  ![toLp 2 ![-sign a, 0, 0],
    toLp 2 ![sign a / 2, sign b * ordinate t, t * sign a / 2],
    toLp 2 ![sign a / 2, -(sign b * ordinate t), -(t * sign a / 2)]]

private theorem vertexCoordinates_unit {t : ℝ} (ht : t ^ 2 < 3) (a b : Bool) (i : Fin 3) :
    vertexCoordinates t a b i ∈ sphere (0 : Vec3) 1 := by
  have ha := sign_sq a
  have hb := sign_sq b
  have hr := ordinate_sq ht
  fin_cases i
  · exact mem_sphere_of_coordinates _ _ _ (by simp)
  · apply mem_sphere_of_coordinates
    simp only [div_pow, mul_pow, sign_sq]
    nlinarith only [hr]
  · apply mem_sphere_of_coordinates
    simp only [div_pow, mul_pow, neg_sq, sign_sq]
    nlinarith only [hr]

/-- The explicit trine intersection point with its sphere constraints. -/
def vertexPoint (t : ℝ) (ht : t ^ 2 < 3) (a b : Bool) : Fin 3 → UnitSphere :=
  fun i ↦ ⟨vertexCoordinates t a b i, by exact vertexCoordinates_unit ht a b i⟩

/-- The product of the three great circles with slopes `0, t, -t`. -/
def vertexTorus (t : ℝ) : Set (Fin 3 → UnitSphere) :=
  {p | p 0 ∈ circle 0 ∧ p 1 ∈ circle t ∧ p 2 ∈ circle (-t)}

/-- Each of the four displayed points satisfies all vertex equations. -/
theorem vertexPoint_mem (t : ℝ) (ht : t ^ 2 < 3) (a b : Bool) :
    vertexPoint t ht a b ∈ vertexTorus t ∩ trine := by
  constructor
  · simp [vertexTorus, circle, vertexPoint, vertexCoordinates]
    ring
  · change (∑ i, vertexCoordinates t a b i) = 0
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, vertexCoordinates]
    ring

private theorem vertex_normalForm {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Fin 3 → UnitSphere) (hp : p ∈ vertexTorus t ∩ trine) :
    (p 0 : Vec3) 1 = 0 ∧ (p 0 : Vec3) 0 = -2 * (p 1 : Vec3) 0 ∧
      (p 2 : Vec3) 0 = (p 1 : Vec3) 0 ∧
      (p 2 : Vec3) 1 = -(p 1 : Vec3) 1 ∧
      (p 0 : Vec3) 0 ^ 2 = 1 ∧ (p 1 : Vec3) 1 ^ 2 = ordinate t ^ 2 := by
  obtain ⟨⟨h0, h1, h2⟩, hsum⟩ := hp
  change (p 0 : Vec3) 2 = 0 * (p 0 : Vec3) 0 at h0
  change (p 1 : Vec3) 2 = t * (p 1 : Vec3) 0 at h1
  change (p 2 : Vec3) 2 = -t * (p 2 : Vec3) 0 at h2
  have hs : (p 0 : Vec3) + (p 1 : Vec3) + (p 2 : Vec3) = 0 := by
    simpa [trine, Fin.sum_univ_three, add_assoc] using hsum
  have hs0 := congrArg (fun v : Vec3 ↦ v 0) hs
  have hs1 := congrArg (fun v : Vec3 ↦ v 1) hs
  have hs2 := congrArg (fun v : Vec3 ↦ v 2) hs
  simp only [PiLp.add_apply, PiLp.zero_apply] at hs0 hs1 hs2
  have hx : (p 2 : Vec3) 0 = (p 1 : Vec3) 0 := by
    apply mul_left_cancel₀ ht0
    nlinarith only [hs2, h0, h1, h2]
  have h0' := sphere_coordinates (p 0)
  have h1' := sphere_coordinates (p 1)
  have h2' := sphere_coordinates (p 2)
  rw [h0] at h0'
  rw [h1] at h1'
  rw [h2, hx] at h2'
  have hy : (p 2 : Vec3) 1 ^ 2 = (p 1 : Vec3) 1 ^ 2 := by nlinarith only [h1', h2']
  have hyneg : (p 2 : Vec3) 1 = -(p 1 : Vec3) 1 := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hy with he | he
    · have hx0 : (p 0 : Vec3) 0 = -2 * (p 1 : Vec3) 0 := by linarith only [hs0, hx]
      have hy0 : (p 0 : Vec3) 1 = -2 * (p 1 : Vec3) 1 := by linarith only [hs1, he]
      rw [hx0, hy0] at h0'
      have hxne : (p 1 : Vec3) 0 ≠ 0 := by
        intro heq
        rw [heq] at h0' h1'
        nlinarith only [h0', h1']
      have hn := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hxne)
      nlinarith only [h0', h1', hn]
    · exact he
  have hy0 : (p 0 : Vec3) 1 = 0 := by linarith only [hs1, hyneg]
  have hx0 : (p 0 : Vec3) 0 = -2 * (p 1 : Vec3) 0 := by linarith only [hs0, hx]
  have hx0sq : (p 0 : Vec3) 0 ^ 2 = 1 := by nlinarith only [h0', hy0]
  refine ⟨hy0, hx0, hx, hyneg, hx0sq, ?_⟩
  have hr := ordinate_sq ht
  have hxx : (p 1 : Vec3) 0 ^ 2 = 1 / 4 := by
    rw [hx0] at hx0sq
    nlinarith only [hx0sq]
  rw [mul_pow, hxx] at h1'
  linarith only [hr, h1']

/-- The four displayed points exhaust the actual ordered-trine intersection. -/
theorem mem_vertex_inter_iff {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Fin 3 → UnitSphere) :
    p ∈ vertexTorus t ∩ trine ↔ ∃ a b, p = vertexPoint t ht a b := by
  constructor
  · intro hp
    obtain ⟨hy0, hx0, hx, hy, hx0sq, hysq⟩ := vertex_normalForm ht0 ht p hp
    obtain ⟨a, ha⟩ := exists_sign hx0sq
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hysq with hb | hb
    all_goals
      have hm : ∃ b, (p 1 : Vec3) 1 = sign b * ordinate t := by
        first | exact ⟨false, by simpa [sign] using hb⟩
              | exact ⟨true, by simpa [sign] using hb⟩
      obtain ⟨b, hb⟩ := hm
      refine ⟨!a, b, ?_⟩
      have hsign : sign (!a) = -sign a := by cases a <;> norm_num [sign]
      have hx1 : (p 1 : Vec3) 0 = -sign a / 2 := by linarith only [hx0, ha]
      have hp0 := hp.1.1
      have hp1 := hp.1.2.1
      have hp2 := hp.1.2.2
      change (p 0 : Vec3) 2 = 0 * (p 0 : Vec3) 0 at hp0
      change (p 1 : Vec3) 2 = t * (p 1 : Vec3) 0 at hp1
      change (p 2 : Vec3) 2 = -t * (p 2 : Vec3) 0 at hp2
      funext i
      apply Subtype.ext
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [vertexPoint, vertexCoordinates, hsign, hx, hy, hy0, ha, hb, hp0, hp1, hp2,
          hx1] <;> ring
  · rintro ⟨a, b, rfl⟩
    exact vertexPoint_mem t ht a b

/-- The tilted three-torus and the vertex brane have exactly four intersection points. -/
theorem card_vertex_inter {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    Nat.card (vertexTorus t ∩ trine : Set (Fin 3 → UnitSphere)) = 4 := by
  let f (ab : Bool × Bool) : (vertexTorus t ∩ trine : Set (Fin 3 → UnitSphere)) :=
    ⟨vertexPoint t ht ab.1 ab.2, vertexPoint_mem t ht ab.1 ab.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      have h0 := congrArg (fun p : (vertexTorus t ∩ trine : Set (Fin 3 → UnitSphere)) ↦
        (p.val 0 : Vec3) 0) h
      have h1 := congrArg (fun p : (vertexTorus t ∩ trine : Set (Fin 3 → UnitSphere)) ↦
        (p.val 1 : Vec3) 1) h
      have hac : a = c := by
        apply sign_injective
        change -sign a = -sign c at h0
        exact neg_injective h0
      have hbd : b = d := by
        apply sign_injective
        change sign b * ordinate t = sign d * ordinate t at h1
        exact mul_right_cancel₀ (ne_of_gt (ordinate_pos ht)) h1
      exact Prod.ext hac hbd
    · intro p
      obtain ⟨a, b, h⟩ := (mem_vertex_inter_iff ht0 ht p.val).1 p.property
      exact ⟨(a, b), Subtype.ext h.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (by simp)

/-- The linearized sphere and two-circle equations have only the zero solution. -/
theorem circle_tangent_eq_zero {s t : ℝ} (hst : s ≠ t) (p : UnitSphere)
    (hp : p ∈ circle s ∩ circle t) (v : Vec3)
    (hv : ofLp (p : Vec3) ⬝ᵥ ofLp v = 0)
    (hs : v 2 = s * v 0) (ht : v 2 = t * v 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := (mem_circle_inter_iff hst p).1 hp
  have hx : v 0 = 0 := by
    have he : (s - t) * v 0 = 0 := by nlinarith only [hs, ht]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hst)
  have hz : v 2 = 0 := by rw [hs, hx, mul_zero]
  have hy : v 1 = 0 := by
    have he : sign b * v 1 = 0 := by
      simpa [axisPoint, dotProduct, Fin.sum_univ_three] using hv
    exact (mul_eq_zero.mp he).resolve_left (sign_ne_zero b)
  ext i
  fin_cases i <;> simp [hx, hy, hz]

/-- The complete linearized vertex equations have trivial kernel at every intersection.
The first hypotheses are the derivatives of the three sphere equations; the next three
are the great-circle equations, and the last is the derivative of the vertex sum. -/
theorem vertex_tangent_eq_zero {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Fin 3 → UnitSphere) (hp : p ∈ vertexTorus t ∩ trine) (v : Fin 3 → Vec3)
    (hv : ∀ i, ofLp (p i : Vec3) ⬝ᵥ ofLp (v i) = 0)
    (h0 : v 0 2 = 0) (h1 : v 1 2 = t * v 1 0) (h2 : v 2 2 = -t * v 2 0)
    (hsum : ∑ i, v i = 0) : v = 0 := by
  obtain ⟨a, b, rfl⟩ := (mem_vertex_inter_iff ht0 ht p).1 hp
  have hs0 := congrArg (fun w : Vec3 ↦ w 0) hsum
  have hs1 := congrArg (fun w : Vec3 ↦ w 1) hsum
  have hs2 := congrArg (fun w : Vec3 ↦ w 2) hsum
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.zero_apply] at hs0 hs1 hs2
  have hx0 : v 0 0 = 0 := by
    have he : (-sign a) * v 0 0 = 0 := by
      simpa [vertexPoint, vertexCoordinates, dotProduct, Fin.sum_univ_three] using hv 0
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (sign_ne_zero a))
  have hxeq : v 1 0 = v 2 0 := by
    apply mul_left_cancel₀ ht0
    nlinarith only [hs2, h0, h1, h2]
  have hx1 : v 1 0 = 0 := by linarith only [hs0, hx0, hxeq]
  have hx2 : v 2 0 = 0 := by rw [← hxeq, hx1]
  have hz1 : v 1 2 = 0 := by rw [h1, hx1, mul_zero]
  have hz2 : v 2 2 = 0 := by rw [h2, hx2, mul_zero]
  have hy1 : v 1 1 = 0 := by
    have he : (sign b * ordinate t) * v 1 1 = 0 := by
      simpa [vertexPoint, vertexCoordinates, dotProduct, Fin.sum_univ_three, hx1, hz1]
        using hv 1
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (sign_ne_zero b) (ne_of_gt (ordinate_pos ht)))
  have hy2 : v 2 1 = 0 := by
    have he : -(sign b * ordinate t) * v 2 1 = 0 := by
      simpa [vertexPoint, vertexCoordinates, dotProduct, Fin.sum_univ_three, hx2, hz2]
        using hv 2
    exact (mul_eq_zero.mp he).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (sign_ne_zero b) (ne_of_gt (ordinate_pos ht))))
  have hy0 : v 0 1 = 0 := by linarith only [hs1, hy1, hy2]
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [hx0, hx1, hx2, hy0, hy1, hy2, h0, hz1, hz2]

end JainFirst.TiltedTorus
