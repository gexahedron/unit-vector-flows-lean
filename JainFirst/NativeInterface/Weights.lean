module

public import JainFirst.NativeInterface.Data
import all JainFirst.RelativeEvaluation

/-!
# Frozen relative classes and characteristic-two twisting

The class group is the native labelled mapping-cone group, not the Maslov quotient.
One common choice of evaluation, including chord normalizations, is used for all pieces.
The lemmas here are coefficient identities; an analytic gluing theorem must still identify
the class of its actual smoothing with the sum of the component classes.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M O k : Type} [TopologicalSpace M] (L : O → Set M)
  [Field k]

/-- Integral labelled relative classes, retaining chord boundary data. -/
abbrev RelativeClass := ↥(JainFirst.PolygonClass (TopCat.of M) L)

variable {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
  (β : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L a))
    (ModuleCat.of ℤ (Additive kˣ)) χ)

/-- The multiplicative unit weight of a class, using native common evaluation. -/
def twistedWeight (B : RelativeClass L) : kˣ :=
  Additive.toMul (JainFirst.PolygonClass.evaluate (X := TopCat.of M) L β B)

/-- Class addition gives multiplication of the actual common twisted evaluation. -/
theorem twistedWeight_add (A B : RelativeClass L) :
    twistedWeight L β (A + B) = twistedWeight L β A * twistedWeight L β B := by
  unfold twistedWeight
  rw [map_add]
  rfl

/-- An actual class-sum identification is exactly the remaining input for smoothing
weights. No geometric class-sum assertion is assumed implicitly by this lemma. -/
theorem twistedWeight_of_class_sum (A B C : RelativeClass L) (h : C = A + B) :
    twistedWeight L β C = twistedWeight L β A * twistedWeight L β B := by
  rw [h, twistedWeight_add]

/-- The polygon evaluation restricts to the given brane character on an attached disc. -/
theorem twistedWeight_disc (a : O) (B : Floer.DiscClass (L a)) :
    twistedWeight L β (JainFirst.PolygonClass.disc (X := TopCat.of M) L a B) =
      Additive.toMul ((β a).evaluate B) := by
  unfold twistedWeight
  rw [JainFirst.PolygonClass.evaluate_disc]
  rfl

end JainFirst.NativeInterface
