module

public import JainFirst.LaurentCornerParameters
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic.NoncommRing

/-! # Closed projections on finite free curved matrices in characteristic two -/

@[expose] public noncomputable section
namespace JainFirst.LaurentCorners
open Matrix
open scoped Classical

variable {R : Type} [CommRing R] [CharP R 2]
variable {m n o p : ℕ}
abbrev Mat (n m : ℕ) (R : Type) := Matrix (Fin n) (Fin m) R

/-- Total matrices include the even and odd blocks of the internal Hom. -/
def differential (b : Mat n n R) (a : Mat m m R) (x : Mat n m R) := b * x + x * a

omit [CharP R 2] in
theorem differential_add (b : Mat n n R) (a : Mat m m R) (x y : Mat n m R) :
    differential b a (x+y) = differential b a x + differential b a y := by
  simp only [differential, Matrix.mul_add, Matrix.add_mul]
  abel

omit [CharP R 2] in
theorem differential_smul (b : Mat n n R) (a : Mat m m R) (s : R) (x : Mat n m R) :
    differential b a (s • x) = s • differential b a x := by
  simp [differential, Matrix.mul_smul, Matrix.smul_mul, smul_add]

theorem differential_mul (c : Mat o o R) (b : Mat n n R) (a : Mat m m R)
    (y : Mat o n R) (x : Mat n m R) :
    differential c a (y*x) = differential c b y * x + y * differential b a x := by
  simp only [differential, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply]
  have h := CharTwo.add_self_eq_zero ((y * (b*x)) i j)
  linear_combination -h

theorem differential_sq {w : R} {b : Mat n n R} {a : Mat m m R}
    (hb : b*b = w • 1) (ha : a*a = w • 1) (x : Mat n m R) :
    differential b a (differential b a x) = 0 := by
  simp only [differential, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc b b, hb, ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  have h := CharTwo.add_self_eq_zero ((b * (x*a)) i j)
  have h' := CharTwo.add_self_eq_zero ((w • x) i j)
  linear_combination h + h'

abbrev Closed (b : Mat n n R) (a : Mat m m R) (x : Mat n m R) := differential b a x = 0
abbrev Boundary (b : Mat n n R) (a : Mat m m R) (x : Mat n m R) := ∃ u, differential b a u = x

theorem closed_mul {c : Mat o o R} {b : Mat n n R} {a : Mat m m R}
    {y : Mat o n R} {x : Mat n m R} (hy : Closed c b y) (hx : Closed b a x) :
    Closed c a (y*x) := by simp [Closed, differential_mul c b a, hy, hx]

theorem boundary_mul_closed {c : Mat o o R} {b : Mat n n R} {a : Mat m m R}
    {y : Mat o n R} {x : Mat n m R} (hy : Boundary c b y) (hx : Closed b a x) :
    Boundary c a (y*x) := by
  obtain ⟨u, rfl⟩ := hy
  exact ⟨u*x, by simp [differential_mul c b a, hx]⟩

theorem closed_mul_boundary {c : Mat o o R} {b : Mat n n R} {a : Mat m m R}
    {y : Mat o n R} {x : Mat n m R} (hy : Closed c b y) (hx : Boundary b a x) :
    Boundary c a (y*x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨y*u, by simp [differential_mul c b a, hy]⟩

/-- A representative of a cohomological idempotent and its homotopy. -/
def Projection (a e : Mat m m R) : Prop := Closed a a e ∧ Boundary a a (e*e - e)

def VanishingCorner {a : Mat m m R} {b : Mat n n R} (e : Mat m m R) (f : Mat n n R) : Prop :=
  ∀ x : Mat n m R, Closed b a x → Boundary b a (f*x*e)

end JainFirst.LaurentCorners
