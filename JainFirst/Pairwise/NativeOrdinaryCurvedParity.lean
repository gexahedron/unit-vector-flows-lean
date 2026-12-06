module

public import JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra
public import JainFirst.PSSClassCounts
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# From genuine one-manifold boundaries to the ordinary curved matrix

The geometric premise is an actual compact Hausdorff one-manifold with
the supplied unbroken topology as its open dense interior and exactly the
specified boundary ends in each integral class.  Its even boundary theorem
is evaluated in the chosen characteristic-two coefficient ring.  The finite
broken/disc carrier then yields the curved matrix identity.

The compactification premise does not contain a count identity, a matrix
equation, or an arbitrarily selected finite subcarrier.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace JainFirst.Pairwise.NativeOrdinaryCurvedParity

open NativeOrdinaryCurvedAlgebra

variable {A Λ R : Type*} [Fintype A] [CommRing R] [CharP R 2]

/-- Evaluate classwise geometric parity by an arbitrary coefficient
function.  No injectivity of the class character is required. -/
theorem sum_eq_zero_of_classwiseEven (label : A → Λ) (evaluate : Λ → R)
    (h : PSS.ClasswiseBoundaryEven label) :
    (∑ a : A, evaluate (label a)) = 0 := by
  have hz := PSS.classCount_zero_of_boundaryEven label h
  have hsum : Floer.modTwoClassCount label =
      ∑ a : A, AddMonoidAlgebra.single (label a) (1 : ZMod 2) := by
    unfold Floer.modTwoClassCount
    rw [Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A)]
  rw [hsum] at hz
  let ev : AddMonoidAlgebra (ZMod 2) Λ →+ R :=
    AddMonoidAlgebra.liftNC (ZMod.castHom (dvd_refl 2) R).toAddMonoidHom
      (fun C : Multiplicative Λ ↦ evaluate C.toAdd)
  have heval := congrArg ev hz
  simpa [ev] using heval

/-- A compactification of the actual class fibres supplies the weighted
boundary cancellation through the standard one-manifold parity theorem. -/
theorem sum_eq_zero_of_compactification
    (Interior : Λ → Type*) [∀ C, TopologicalSpace (Interior C)]
    (label : A → Λ) (evaluate : Λ → R)
    (h : PSS.BoundaryCompactification Interior label) :
    (∑ a : A, evaluate (label a)) = 0 :=
  sum_eq_zero_of_classwiseEven label evaluate
    (PSS.boundaryEven_of_compactification Interior label h)

variable {X : Type*} [Fintype X]
  (Strip : X → X → Type*) [∀ x y, Fintype (Strip x y)]
  (Lower Upper : X → Type*) [∀ x, Fintype (Lower x)] [∀ x, Fintype (Upper x)]
  (strip : ∀ {x y}, Strip x y → R)
  (lower : ∀ x, Lower x → R) (upper : ∀ x, Upper x → R)

/-- Exact class attachment on the full finite list converts an actual
compact one-manifold boundary into the curved matrix identity. -/
theorem matrix_square_of_compactification
    (Interior : X → X → Λ → Type*)
    [∀ x y C, TopologicalSpace (Interior x y C)]
    (label : ∀ x y, Boundary Strip Lower Upper x y → Λ)
    (evaluate : Λ → R)
    (hweight : ∀ x y b,
      boundaryWeight Strip Lower Upper strip lower upper b = evaluate (label x y b))
    (hcompact : ∀ x y, PSS.BoundaryCompactification (Interior x y) (label x y)) :
    matrix Strip strip * matrix Strip strip = Matrix.diagonal (fun input ↦
      (∑ d : Lower input, lower input d) + (∑ d : Upper input, upper input d)) := by
  apply matrix_square_of_boundary_zero Strip Lower Upper strip lower upper
  intro input output
  simp_rw [hweight input output]
  exact sum_eq_zero_of_compactification (Interior input output)
    (label input output) evaluate (hcompact input output)

end JainFirst.Pairwise.NativeOrdinaryCurvedParity
