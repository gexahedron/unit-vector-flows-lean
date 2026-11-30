module

public import JainFirst.MirrorSplitGeneration
public import JainFirst.Floer.CliffordCompletion
public import JainFirst.ClosedOpenGeneration

/-!
# The algebraic reduction in Theorem 3.1

Closed–open injectivity detects split-generation. The generator comparison
then propagates through the exact extension of the mirror functor, and the
completed matrix factorizations detect mixed Floer cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

namespace JainFirst.Floer

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe v w

/-- The injectivity transfer used in §3.2. Smith, Theorem C (Theorem 4.5 and
Proposition 4.6). The two maps are the completed length-zero and categorical
closed–open maps at the respective torus objects. -/
def SmithClosedOpenInjectivity {Quantum Completed Hochschild : Type*}
    (completedClosedOpen : Quantum → Completed) (closedOpen : Quantum → Hochschild) : Prop :=
  Function.Injective completedClosedOpen → Function.Injective closedOpen

/-- The comparison square used in §3.2, Smith Theorem 4.5 and Proposition 4.6.
The map from completed length-zero cohomology is injective, and the two
routes from quantum cohomology to the comparison space agree. -/
def SmithCompletedDiagram {k Q B T V : Type*} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup B] [Module k B]
    [AddCommGroup T] [Module k T] [AddCommGroup V] [Module k V]
    (completed : Q →ₗ[k] B) (closedOpen : Q →ₗ[k] T)
    (intoComparison : B →ₗ[k] V) (comparison : T →ₗ[k] V) : Prop :=
  Function.Injective intoComparison ∧
    intoComparison ∘ₗ completed = comparison ∘ₗ closedOpen

/-- Smith's commuting comparison square implies the injectivity transfer. -/
theorem smithClosedOpenInjectivity_of_diagram {k Q B T V : Type*} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup B] [Module k B]
    [AddCommGroup T] [Module k T] [AddCommGroup V] [Module k V]
    (completed : Q →ₗ[k] B) (closedOpen : Q →ₗ[k] T)
    (intoComparison : B →ₗ[k] V) (comparison : T →ₗ[k] V)
    (h : SmithCompletedDiagram completed closedOpen intoComparison comparison) :
    SmithClosedOpenInjectivity completed closedOpen :=
  fun hinj ↦ closedOpen_injective_of_completed_comparison
    completed intoComparison closedOpen comparison hinj h.1 h.2

variable {S : Type v} [Category.{w} S] [HasZeroObject S] [HasShift S ℤ] [Preadditive S]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]

/-- The generation input in §3.2. Smith, Theorem 1.1, applied to the restriction of
the categorical closed–open map to the Clifford torus in the zero-potential summand. -/
def SmithGeneration {Quantum Hochschild : Type*}
    (closedOpen : Quantum → Hochschild) (cliffordTorus : S) : Prop :=
  Function.Injective closedOpen →
    (ObjectProperty.singleton cliffordTorus).IsClassicalTriangulatedGenerator

/-- Theorem 3.1's split-generation deduction from the completed length-zero
comparison, the closed–open transfer, and the generation criterion. -/
theorem smith_splitGenerator_of_lengthZero {Quantum Completed Hochschild : Type*}
    (completed : Quantum → Completed) (closedOpen : Quantum → Hochschild)
    (cliffordTorus : S) (hinj : Function.Injective completed)
    (hCO : SmithClosedOpenInjectivity completed closedOpen)
    (hGeneration : SmithGeneration closedOpen cliffordTorus) :
    (ObjectProperty.singleton cliffordTorus).IsClassicalTriangulatedGenerator :=
  hGeneration (hCO hinj)

/-- The generator calculation in §3.2. Smith, Proposition 7.1(ii) and Corollary 7.2.
The comparison is the first component of the completed localized mirror functor
on cohomology in each parity, evaluated at the critical Clifford torus. -/
def SmithGeneratorComparison {A B : ZMod 2 → Type*}
    (comparison : ∀ p, A p → B p) : Prop :=
  ∀ p, Function.Bijective (comparison p)

/-- The shifted Hom compatibility in §3.2 for the extension of Smith's functor
(Definition 2.10). It is the commuting square for a shifted Hom group. -/
def SmithShiftCompatibility {A B A' B' : Type*} (comparison : A → B) (induced : A' → B')
    (sourceShift : A ≃ A') (targetShift : B ≃ B') : Prop :=
  ∀ x, induced (sourceShift x) = targetShift (comparison x)

end JainFirst.Floer
