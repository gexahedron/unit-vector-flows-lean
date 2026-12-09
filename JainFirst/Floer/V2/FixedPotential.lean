module

public import JainFirst.LocalizedMirrorFunctorHigher
public import Mathlib.Data.Fin.Rev
import all JainFirst.CurvedAInfinity

/-!
# Finite weak bounding cochains and the FK0.4 unit route

This is the finite, unsigned characteristic-two specialization of FK0.4. It does not
assert strict units for chord counts. The equations below concern a separate homotopy-unit
model. Its construction from Morse/pearl moduli remains a geometric input.

Inputs in this project are in path order. Reversing both the object list and the input list
by `Fin.rev` gives the roadmap order: our `comp f g` is its `m₂(g,f)`. The Hamiltonian stored
by `FloerGeometry` is the negative of the roadmap Hamiltonian, since Tau Ceti uses
`ι_X ω = dH`. No signs survive the characteristic-two specialization.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V2

/-- Reverse a path or a homogeneous list to the FK0 input-order convention. -/
def toRoadmapOrder {α : Type} {n : ℕ} (x : Fin n → α) : Fin n → α :=
  fun i ↦ x i.rev

/-- Reversing the roadmap order twice restores the original path. -/
theorem toRoadmapOrder_involutive {α : Type} {n : ℕ} (x : Fin n → α) :
    toRoadmapOrder (toRoadmapOrder x) = x := by
  funext i
  simp only [toRoadmapOrder, Fin.rev_rev]

/-- The dependent input adapter reverses the arrows as well as the object list.
Thus our path-ordered `comp f g` is the roadmap operation `m₂(g,f)`. -/
def toRoadmapInputs {O : Type} (G : O → O → Type) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) :
    ∀ i : Fin n, G (toRoadmapOrder X i.succ) (toRoadmapOrder X i.castSucc) := by
  intro i
  simpa only [toRoadmapOrder, Fin.rev_succ, Fin.rev_castSucc] using x i.rev

/-- Repeated self-inputs, using the canonical unstable paths in arities zero and one. -/
def selfOperation {R O : Type} [CommRing R] [CharP R 2]
    {Q : ParityLinearQuiver R O} (C : JainFirst.CurvedAInfinityCategory Q)
    (X : O) (b : Q.hom X X) : ℕ → Q.hom X X
  | 0 => C.m.curvature X
  | 1 => C.m.differential X X b
  | n + 2 => C.m (n + 2) (fun _ ↦ X) (fun _ ↦ b)

/-- The finite curvature sum, before making a fixed-potential category. -/
def finiteDeformedCurvature {R O : Type} [CommRing R] [CharP R 2]
    {Q : ParityLinearQuiver R O} (C : JainFirst.CurvedAInfinityCategory Q)
    (X : O) (b : Q.hom X X) (cutoff : ℕ) : Q.hom X X :=
  ∑ n ∈ Finset.range cutoff, selfOperation C X b n

/-- A finite weak bounding cochain records the object, bounding cochain and potential.
The tail condition makes the finite-count route independent of truncation. This does not
assert convergence of a Novikov series. -/
def FixedPotentialObject {R O : Type} [CommRing R] [CharP R 2]
    {Q : ParityLinearQuiver R O} (C : JainFirst.CurvedAInfinityCategory Q)
    (ePlus : ∀ X, Q.hom X X) (potential : R) :=
  {d : Σ X : O, Q.hom X X × ℕ //
    ePlus d.1 ∈ (Q.grading d.1 d.1).piece 0 ∧
    d.2.1 ∈ (Q.grading d.1 d.1).piece 1 ∧
    (∀ n, d.2.2 ≤ n → selfOperation C d.1 d.2.1 n = 0) ∧
      finiteDeformedCurvature C d.1 d.2.1 d.2.2 = potential • ePlus d.1}

/-- In the normalized FK0.4 model, the equations for `f` give curvature `λ e⁺`.
The unary equation is used before any claim about strict units on geometric generators. -/
theorem finiteDeformedCurvature_lambda_f {R O : Type} [CommRing R] [CharP R 2]
    {Q : ParityLinearQuiver R O} (C : JainFirst.CurvedAInfinityCategory Q)
    (X : O) (eOld ePlus f : Q.hom X X) (potential : R)
    (hzero : C.m.curvature X = potential • eOld)
    (hone : C.m.differential X X f = ePlus + eOld) :
    finiteDeformedCurvature C X (potential • f) 2 = potential • ePlus := by
  simp only [finiteDeformedCurvature, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, selfOperation, hzero, map_smul, hone, smul_add]
  have hdup : potential • eOld + potential • eOld = 0 := by
    rw [← two_smul R, CharTwo.two_eq_zero, zero_smul]
  calc
    potential • eOld + (potential • ePlus + potential • eOld) =
        potential • ePlus + (potential • eOld + potential • eOld) := by abel
    _ = potential • ePlus := by rw [hdup, add_zero]

/-- A normalized homotopy unit produces a fixed-potential object. The explicit higher
vanishing is the remaining weight/normalization input; no infinite sum is used. -/
def fixedPotentialObjectOfHomotopyUnit {R O : Type} [CommRing R] [CharP R 2]
    {Q : ParityLinearQuiver R O} (C : JainFirst.CurvedAInfinityCategory Q)
    (ePlus : ∀ X, Q.hom X X) (X : O) (eOld f : Q.hom X X) (potential : R)
    (hePlus : ePlus X ∈ (Q.grading X X).piece 0)
    (hf : f ∈ (Q.grading X X).piece 1)
    (hzero : C.m.curvature X = potential • eOld)
    (hone : C.m.differential X X f = ePlus X + eOld)
    (hhigher : ∀ n, 2 ≤ n → selfOperation C X (potential • f) n = 0) :
    FixedPotentialObject C ePlus potential :=
  ⟨⟨X, potential • f, 2⟩, hePlus, ((Q.grading X X).piece 1).smul_mem potential hf, hhigher,
    finiteDeformedCurvature_lambda_f C X eOld (ePlus X) f potential hzero hone⟩

/-- The scalar-square equation in a strict model of two fixed-potential objects. These
unit laws are appropriate for `e⁺`, not for generators of a Hamiltonian-chord model. -/
theorem differential_square_fixedPotential {R O : Type} [CommRing R] [CharP R 2]
    {Q : ParityLinearQuiver R O} (C : JainFirst.CurvedAInfinityCategory Q)
    (X Y : O) (eX : Q.hom X X) (eY : Q.hom Y Y) (potentialX potentialY : R)
    (hX : C.m.curvature X = potentialX • eX)
    (hY : C.m.curvature Y = potentialY • eY)
    (hLeft : ∀ a, C.m.comp X X Y eX a = a)
    (hRight : ∀ a, C.m.comp X Y Y a eY = a) (a : Q.hom X Y) :
    C.m.differential X Y (C.m.differential X Y a) = (potentialX + potentialY) • a := by
  have h := C.differential_square X Y a
  rw [hX, hY, LinearMap.map_smul₂, map_smul, hLeft, hRight, add_assoc, ← add_smul] at h
  have hdup (b : Q.hom X Y) : b + b = 0 := by
    rw [← two_smul R, CharTwo.two_eq_zero, zero_smul]
  exact add_right_cancel (h.trans (hdup _).symm)

/-- A positive-energy unary correction cannot have weight zero. The lower bound includes
Morse outputs, `e⁺` and `f`. This integer statement precedes character evaluation. -/
theorem no_positive_unary_unit_correction (generatorDegree maslov : ℤ)
    (hdegree : -1 ≤ generatorDegree) (hmaslov : 2 ≤ maslov) :
    generatorDegree + maslov ≠ (-1) + 2 - 1 := by omega

/-- With all inputs equal to `f`, arity at least two requires output weight at most `-2`.
This excludes Morse outputs, `e⁺` and `f`, even for a zero-energy class. -/
theorem no_higher_all_f_output (arity : ℕ) (hArity : 2 ≤ arity)
    (generatorDegree maslov : ℤ) (hdegree : -1 ≤ generatorDegree) (hmaslov : 0 ≤ maslov) :
    generatorDegree + maslov ≠ -(arity : ℤ) + 2 - arity := by omega

/-- Rebase the existing localized functor on `e⁺`. The two unit equations must come from
the strict homotopy-unit model, rather than from Hamiltonian-chord binary counts. -/
def localizedMirrorDataOfPlusUnit {R O P : Type} [CommRing R] [CharP R 2]
    {Q : ParityLinearQuiver R O} (C : JainFirst.CurvedAInfinityCategory Q)
    (j : P → O) (T : O) (potential : R) (ePlus : Q.hom T T)
    (hT : C.m.curvature T = potential • ePlus)
    (hP : ∀ p, C.m.curvature (j p) = 0)
    (hUnit : ∀ p a, C.m.comp T T (j p) ePlus a = a)
    (hHigher : ∀ k (X : Fin (k + 2) → P) (a : Q.hom T (j (X 0)))
      (x : ∀ i : Fin (k + 1), Q.hom (j (X i.castSucc)) (j (X i.succ))),
      C.m.extend (Fin.cons T (Fin.cons T (j ∘ X)))
        (Fin.cons (Q.ι T T ePlus) (Fin.cons (Q.ι T (j (X 0)) a)
          fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i))) = 0)
    [hFree : ∀ p q, Module.Free R (JainFirst.CurvedAInfinityCategory.mixedPiece Q T (j p) q)]
    [hFinite : ∀ p q,
      Module.Finite R (JainFirst.CurvedAInfinityCategory.mixedPiece Q T (j p) q)] :
    C.LocalizedMirrorData j :=
  { torus := T
    potential := potential
    unit := ePlus
    curvature_torus := hT
    curvature_obj := hP
    unit_comp := hUnit
    unit_higher := hHigher
    free := hFree
    finite := hFinite }

end JainFirst.Floer.V2
