module

public import JainFirst.Floer.DiscPotential

/-!
# The actual attached disc in the native marked evaluation fibre

A parametrized holomorphic disc with its given integral class and a proved
attaching point defines a point of the existing one-marked moduli space.
The construction below retains that disc, marks its original point `1`, and
uses the original Maslov function. It neither replaces the disc by a model
representative nor assumes that it belongs to a compactified boundary.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeOrdinaryDiscBoundary

open Floer

set_option autoImplicit false

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M}

/-- Mark the original disc at `1`, in its original full integral class. -/
def markedAtOne (d : HolomorphicDisc I L J) : MarkedDisc J 1 d.val.relClass where
  map := d
  class_eq := rfl
  mark := ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩

@[simp] theorem markedAtOne_map (d : HolomorphicDisc I L J) :
    (markedAtOne d).map = d := rfl

@[simp] theorem markedAtOne_mark (d : HolomorphicDisc I L J) :
    ((markedAtOne d).mark 0 : ℂ) = 1 := rfl

/-- Insert the same marked disc into the existing full Maslov-two fibre
at its proved attaching point. No count or boundary identification is an input. -/
def fibreAtNode (μ : DiscClass L → ℤ) (d : HolomorphicDisc I L J)
    (hμ : μ d.val.relClass = 2) (p : L) (hp : (p : M) = d.val 1) :
    MaslovTwoEvaluationFiber J μ p :=
  ⟨⟨d.val.relClass, hμ⟩, ⟨Quotient.mk _ (markedAtOne d), by
    apply Subtype.ext
    exact hp.symm⟩⟩

@[simp] theorem fibreAtNode_class (μ : DiscClass L → ℤ)
    (d : HolomorphicDisc I L J) (hμ : μ d.val.relClass = 2)
    (p : L) (hp : (p : M) = d.val 1) :
    (fibreAtNode μ d hμ p hp).1.val = d.val.relClass := rfl

/-- The native quotient representative is the given disc with the given
mark, so the construction carries no hidden change of parametrized solution. -/
theorem fibreAtNode_representative (μ : DiscClass L → ℤ)
    (d : HolomorphicDisc I L J) (hμ : μ d.val.relClass = 2)
    (p : L) (hp : (p : M) = d.val 1) :
    (fibreAtNode μ d hμ p hp).2.val = Quotient.mk _ (markedAtOne d) := rfl

end JainFirst.Pairwise.NativeOrdinaryDiscBoundary
