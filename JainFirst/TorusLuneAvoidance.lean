module

public import JainFirst.TorusLuneRotation
import Mathlib.Order.Interval.Set.Infinite

/-!
# Finite avoidance for the separating rotation

If at least one circle has nonzero slope, each prescribed point can be a corner
for at most one nonzero parameter. Removing the resulting finite set from any
positive parameter interval gives an arbitrarily small common rotation avoiding
all the prescribed points. The excluded finite set is explicit.
-/

@[expose] public noncomputable section

open Set WithLp

namespace JainFirst.TorusLune

open TiltedTorus

/-- A common corner has a nonzero first coordinate. -/
theorem corner_abscissa_ne_zero {r s : ℝ} (hr : r ≠ 0) (p : UnitSphere)
    (hp : p ∈ circle s ∩ secondCircle r s) : (p : Vec3) 0 ≠ 0 := by
  obtain ⟨hz, hy⟩ := (mem_circle_secondCircle_iff hr s p).1 hp
  intro hx
  have hn := sphere_coordinates p
  simp [hx, hz, hy] at hn

/-- At a factor with nonzero slope, a corner determines the nonzero rotation parameter. -/
theorem parameter_eq_of_corner {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (p : UnitSphere) (hp : p ∈ circle s ∩ secondCircle r s) :
    r = -(p : Vec3) 1 / (s * (p : Vec3) 0) := by
  have hx := corner_abscissa_ne_zero hr p hp
  have hy := ((mem_circle_secondCircle_iff hr s p).1 hp).2
  apply (eq_div_iff (mul_ne_zero hs hx)).2
  nlinarith only [hy]

/-- Arbitrarily small common rotations have corners avoiding any prescribed finite set.
The nonzero-slope hypothesis excludes the fixed first-axis poles of the horizontal pencil. -/
theorem exists_rotation_avoiding_finite {D : Type*} [Fintype D] (s : D → ℝ)
    (d : D) (hs : s d ≠ 0) (F : Set (D → UnitSphere)) (hF : F.Finite)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      Disjoint (productSet (fun i ↦ circle (s i)) ∩ secondTorus r s) F := by
  let bad (p : D → UnitSphere) := -(p d : Vec3) 1 / (s d * (p d : Vec3) 0)
  obtain ⟨r, ⟨hr0, hrε⟩, hrF⟩ :=
    ((Ioo_infinite hε).sdiff (hF.image bad)).nonempty
  refine ⟨r, hr0, hrε, Set.disjoint_left.2 ?_⟩
  intro p hp hpF
  apply hrF
  exact ⟨p, hpF, (parameter_eq_of_corner (ne_of_gt hr0) hs (p d)
    ⟨hp.1 d, hp.2 d⟩).symm⟩

/-- One parameter simultaneously removes every triple with either of two subsets
having finite intersections with the first torus. -/
theorem exists_rotation_no_triples {D : Type*} [Fintype D] (s : D → ℝ)
    (d : D) (hs : s d ≠ 0) (X Y : Set (D → UnitSphere))
    (hX : (productSet (fun i ↦ circle (s i)) ∩ X).Finite)
    (hY : (productSet (fun i ↦ circle (s i)) ∩ Y).Finite)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      productSet (fun i ↦ circle (s i)) ∩ secondTorus r s ∩ X = ∅ ∧
      productSet (fun i ↦ circle (s i)) ∩ secondTorus r s ∩ Y = ∅ := by
  obtain ⟨r, hr0, hrε, hr⟩ := exists_rotation_avoiding_finite s d hs
    ((productSet (fun i ↦ circle (s i)) ∩ X) ∪
      (productSet (fun i ↦ circle (s i)) ∩ Y)) (hX.union hY) ε hε
  refine ⟨r, hr0, hrε, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.2
    rintro p ⟨hp, hx⟩
    exact Set.disjoint_left.1 hr hp (Or.inl ⟨hp.1, hx⟩)
  · apply Set.eq_empty_iff_forall_notMem.2
    rintro p ⟨hp, hy⟩
    exact Set.disjoint_left.1 hr hp (Or.inr ⟨hp.1, hy⟩)

end JainFirst.TorusLune
