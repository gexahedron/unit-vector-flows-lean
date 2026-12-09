module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.CharP.Two

/-!
# Finite DG block identities for complementary-idempotent cones

These are rectangular block-matrix certificates, in characteristic two.
They give Mather's homotopy equivalence between `Cone(1 + i*p)` and
`Cone(1 + p*i)`, followed by the shear that removes a nullhomotopic cone
map. The second block of each cone is understood to carry the shifted
grading. This file certifies the matrix identities; it does not construct
the adapter to an A-infinity category or a triangulated category.
-/

@[expose] public section

namespace ConeMatherDoubling

open Matrix

variable {R : Type*} [Ring R] [CharP R 2]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- In characteristic two the cone differential has no sign in its second
diagonal block. -/
def cone (d f : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks d f 0 d

/-- The same map on the two summands, including for rectangular maps. -/
def diagonal (f : Matrix n m R) : Matrix (n ⊕ n) (m ⊕ m) R :=
  fromBlocks f 0 0 f

/-- The elementary cone homotopy. -/
def lower : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 0 0 1 0

/-- A nullhomotopy acts by an upper-triangular shear on a cone. -/
def shear (h : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 h 0 1

private theorem matrix_add_self {a b : Type*} (M : Matrix a b R) : M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

private theorem matrix_add_self_left {a b : Type*} (M N : Matrix a b R) :
    M + (M + N) = N := by
  rw [← add_assoc, matrix_add_self, zero_add]

omit [CharP R 2] in
/-- A chain map induces a chain map between the two complementary cones. -/
theorem mather_chain_map (dX : Matrix n n R) (dP : Matrix m m R)
    (i : Matrix n m R) (p : Matrix m n R) (hi : dX * i = i * dP) :
    cone dX (1 + i * p) * diagonal i = diagonal i * cone dP (1 + p * i) := by
  simp only [cone, diagonal, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero]
  apply fromBlocks_inj.mpr
  refine ⟨hi, ?_, rfl, hi⟩
  simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

omit [DecidableEq m] in
/-- The composites of the two diagonal cone maps differ from the identity
by an explicit homotopy. No strict or homotopy retract equation is needed. -/
theorem mather_homotopy (d : Matrix n n R) (i : Matrix n m R) (p : Matrix m n R) :
    diagonal i * diagonal p + 1 =
      cone d (1 + i * p) * lower + lower * cone d (1 + i * p) := by
  conv_lhs =>
    rhs
    rw [← fromBlocks_one]
  simp only [diagonal, cone, lower, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero,
    fromBlocks_add, matrix_add_self]
  apply fromBlocks_inj.mpr
  exact ⟨add_comm _ _, rfl, rfl, add_comm _ _⟩

/-- The cone differential squares to zero whenever the underlying
differential squares to zero and the cone map is a chain map. -/
theorem cone_sq_zero (d f : Matrix n n R) (hd : d * d = 0)
    (hf : d * f = f * d) : cone d f * cone d f = 0 := by
  simp [cone, fromBlocks_multiply, hd, hf, matrix_add_self, fromBlocks_zero]

/-- In characteristic two the shear is its own inverse. -/
theorem shear_sq (h : Matrix n n R) : shear h * shear h = 1 := by
  simp [shear, fromBlocks_multiply, matrix_add_self, fromBlocks_one]

/-- If the cone map is nullhomotopic, the shear identifies its cone with
the cone of zero, namely the direct sum of the complex and its shift. -/
theorem nullhomotopy_shear (d f h : Matrix n n R)
    (hf : f = d * h + h * d) :
    cone d f * shear h = shear h * cone d 0 := by
  simp only [cone, shear, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
  apply fromBlocks_inj.mpr
  exact ⟨rfl, by rw [hf, matrix_add_self_left], rfl, rfl⟩

/-- The two maps and two homotopies in Mather's cone equivalence, assembled
for different source and target dimensions. -/
theorem mather_equivalence_data (dX : Matrix n n R) (dP : Matrix m m R)
    (i : Matrix n m R) (p : Matrix m n R)
    (hi : dX * i = i * dP) (hp : dP * p = p * dX) :
    (cone dX (1 + i * p) * diagonal i = diagonal i * cone dP (1 + p * i)) ∧
    (cone dP (1 + p * i) * diagonal p = diagonal p * cone dX (1 + i * p)) ∧
    (diagonal i * diagonal p + 1 =
      cone dX (1 + i * p) * lower + lower * cone dX (1 + i * p)) ∧
    (diagonal p * diagonal i + 1 =
      cone dP (1 + p * i) * lower + lower * cone dP (1 + p * i)) := by
  exact ⟨mather_chain_map dX dP i p hi, mather_chain_map dP dX p i hp,
    mather_homotopy dX i p, mather_homotopy dP p i⟩

end ConeMatherDoubling
