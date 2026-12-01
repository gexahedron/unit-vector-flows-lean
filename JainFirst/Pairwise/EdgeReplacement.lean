module

public import JainFirst.Pairwise.TwoBlockAcyclicity

/-! # Transport along the two cylindrical test curves and replacement of one edge -/

@[expose] public section

namespace JainFirst.Pairwise

open TwoBlockAcyclicity

variable {K U W : Type*} [Ring K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- The direction of a chain homotopy equivalence needed to take a primitive
in the sphere-end complex back to the triangular test-curve complex. -/
structure ChainRetract (d : W →ₗ[K] W) (d' : U →ₗ[K] U) where
  i : W →ₗ[K] U
  p : U →ₗ[K] W
  h : W →ₗ[K] W
  inclusion : ∀ x, d' (i x) = i (d x)
  projection : ∀ x, d (p x) = p (d' x)
  homotopy : ∀ x, x = p (i x) + (d (h x) + h (d x))

theorem ChainRetract.acyclic {d : W →ₗ[K] W} {d' : U →ₗ[K] U}
    (c : ChainRetract d d') (hs : Acyclic d') : Acyclic d := by
  intro x hx
  obtain ⟨y, hy⟩ := hs (c.i x) (by rw [c.inclusion, hx, map_zero])
  refine ⟨c.p y + c.h x, ?_⟩
  rw [map_add, c.projection, hy]
  simpa only [hx, map_zero, add_zero] using (c.homotopy x).symm

/-- The two possibilities for the ordering of the sphere and torus ends. -/
inductive EdgeComparison (s : U →ₗ[K] U) (t : W →ₗ[K] W)
  | sphereUpper (a : W →ₗ[K] U) (cross : s.comp a + a.comp t = 0)
      (comparison : ChainRetract (triangular s a t) s)
  | sphereLower (a : U →ₗ[K] W) (cross : t.comp a + a.comp s = 0)
      (comparison : ChainRetract (triangular t a s) s)

theorem EdgeComparison.torus_acyclic {s : U →ₗ[K] U} {t : W →ₗ[K] W}
    (e : EdgeComparison s t) (hs : s.comp s = 0) (ht : t.comp t = 0)
    (h : Acyclic s) : Acyclic t := by
  cases e with
  | sphereUpper a cross c =>
    exact lower_of_total_and_upper s a t (triangular_square_apply_eq_zero s a t hs ht cross)
      (c.acyclic h) h
  | sphereLower a cross c =>
    exact upper_of_total_and_lower t a s (triangular_square_apply_eq_zero t a s ht hs cross)
      (c.acyclic h) h

end JainFirst.Pairwise
