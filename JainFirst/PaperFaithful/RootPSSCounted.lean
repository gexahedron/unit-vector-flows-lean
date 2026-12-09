module

public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import JainFirst.PaperFaithful.RootPSS
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.PSSComparison

/-!
# The source continuation endpoint supplies the exact six counted PSS equations

The Floer-side source composite ends at continuation. The native inverse-homotopy
count must be identified with the sum of that source family and the actual
continuation-to-identity family. This file retains the grading conditions, uses the
actual maps of `ComparisonData`, and proves its entire `BoundaryAcceptance`.

The hypotheses are open AD05/AD07 count identities and source/native identifications.
They are not source theorems for an arbitrary presentation. In particular the sum of
homotopy counts is a same-map assertion, not inferred from equality of dimensions or
from homology invariance. No periodic comparison is a premise.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

section Complexes

variable {R : Type} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  {P F : HomologicalComplex (ModuleCat.{0} R) c}

/-- AD07: compose the precise source composite-to-continuation and
continuation-to-identity equations in the complex representation used by the pearl
lane. Their specified homotopies add; no continuation identity is silently assumed. -/
theorem complexInverseIdentity_of_continuation
    (f : ∀ i, P.X i ⟶ F.X i) (g : ∀ i, F.X i ⟶ P.X i)
    (continuation : ∀ i, F.X i ⟶ F.X i)
    (hPSS hContinuation : ∀ i j, F.X i ⟶ F.X j)
    (h57 : ∀ i, g i ≫ f i - continuation i = dNext i hPSS + prevD i hPSS)
    (hcont : ∀ i, continuation i - 𝟙 (F.X i) =
      dNext i hContinuation + prevD i hContinuation) (i : ι) :
    g i ≫ f i = dNext i (hPSS + hContinuation) +
      prevD i (hPSS + hContinuation) + 𝟙 (F.X i) := by
  apply sub_eq_iff_eq_add.mp
  rw [map_add, map_add]
  calc
    g i ≫ f i - 𝟙 (F.X i) =
        (g i ≫ f i - continuation i) + (continuation i - 𝟙 (F.X i)) := by abel
    _ = (dNext i hPSS + prevD i hPSS) +
        (dNext i hContinuation + prevD i hContinuation) := by rw [h57, hcont]
    _ = _ := by abel

end Complexes

section Counted

variable {R Λ : Type} [CommRing R] [AddCommMonoid Λ]
  {P F : CochainComplex (ModuleCat.{0} R) (ZMod 2)} {GP GF : ZMod 2 → Type}
  [∀ i, Fintype (GP i)] [∀ i, Fintype (GF i)]
  (D : Pearl.ComparisonData (Λ := Λ) P F GP GF) (hf : D.FiniteFibres)
  (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)

/-- AD05/AD07: the source's two precise inverse equations and an actual continuation
homotopy give every one of the six old counted acceptance clauses. Forward, reverse
and pearl homotopy are the displayed actual counts. The chord homotopy must be the
displayed sum on every component, and both summands have the required degree.
Native capped PSS realization and source-map identification remain open inputs. -/
theorem comparisonBoundaryAcceptance_of_sourceContinuation
    (continuation : ∀ i, F.X i ⟶ F.X i)
    (hPSS hContinuation : ∀ i j, F.X i ⟶ F.X j)
    (hforward : ∀ i j, D.forwardMap hf φ i ≫ F.d i j =
      P.d i j ≫ D.forwardMap hf φ j)
    (hreverse : ∀ i j, D.reverseMap hf φ i ≫ P.d i j =
      F.d i j ≫ D.reverseMap hf φ j)
    (hdegreePearl : ∀ i j, ¬ (ComplexShape.up (ZMod 2)).Rel j i →
      D.pearlHomotopyMap hf φ i j = 0)
    (hdegreePSS : ∀ i j, ¬ (ComplexShape.up (ZMod 2)).Rel j i → hPSS i j = 0)
    (hdegreeContinuation : ∀ i j, ¬ (ComplexShape.up (ZMod 2)).Rel j i →
      hContinuation i j = 0)
    (h57 : ∀ i, D.reverseMap hf φ i ≫ D.forwardMap hf φ i - continuation i =
      dNext i hPSS + prevD i hPSS)
    (h58 : ∀ i, D.forwardMap hf φ i ≫ D.reverseMap hf φ i - 𝟙 (P.X i) =
      dNext i (D.pearlHomotopyMap hf φ) + prevD i (D.pearlHomotopyMap hf φ))
    (hcont : ∀ i, continuation i - 𝟙 (F.X i) =
      dNext i hContinuation + prevD i hContinuation)
    (hcount : ∀ i j, D.chordHomotopyMap hf φ i j = hPSS i j + hContinuation i j) :
    D.BoundaryAcceptance hf φ := by
  have heq : D.chordHomotopyMap hf φ = hPSS + hContinuation :=
    funext fun i ↦ funext (hcount i)
  refine ⟨hforward, hreverse, hdegreePearl, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hcount, hdegreePSS i j hij, hdegreeContinuation i j hij, zero_add]
  · intro i
    exact sub_eq_iff_eq_add.mp (h58 i)
  · intro i
    rw [heq]
    exact complexInverseIdentity_of_continuation (D.forwardMap hf φ) (D.reverseMap hf φ)
      continuation hPSS hContinuation h57 hcont i

end Counted

end JainFirst.PaperFaithful
