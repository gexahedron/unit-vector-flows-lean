module

public import JainFirst.Floer.V5.Counts
import all JainFirst.Floer.V5.Counts
import all JainFirst.CurvedAInfinity

/-!
# The missing universal curvature insertion

The positive operations have nullary coefficient zero by convention. That convention
does not remove geometric m0 bubble ends. Here the universal m0 is inserted explicitly
as W times the chosen universal minimum. Higher insertions must be cancelled before
the positive mixed equation can be used. Cohomological source units do not imply this
chain-level cancellation. Its discharge, possibly by a corrected universal module,
remains open and is budgeted separately.
-/

public noncomputable section

open JainFirst.AInfinityCategory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5_1

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (P : CountPresentation D) (fR : RigidFiniteness D P)
  [∀ X Y, Fintype (D.Generators X Y)]
  (hm : MorseAdmissible D.morse)
  {R : Type} [CommRing R] [CharP R 2]
  (wR : HybridClass (G := G) (g := g) →+ Additive Rˣ) (potential : R)

/-- The geometric universal m0 input, independent of the nullary-count convention. -/
def universalM0 : D.Generators none none →₀ R :=
  potential • Finsupp.single (minimumGenerator G g D.morse hm none) 1

/-- The omitted W times mu(e_univ,a,x,...) term, of arity at least three. -/
def universalCurvatureInsertion {n : ℕ} (X : Fin (n + 2) → V2.Label)
    (a : D.Generators none (some (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1),
      D.Generators (some (X i.castSucc)) (some (X i.succ)) →₀ R) :=
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  let m := (ringCounts D P fR wR).operations D.degree
  m.extend (Fin.cons none (Fin.cons none (some ∘ X)))
    (Fin.cons (Q.ι none none (universalM0 D hm potential))
      (Fin.cons (Q.ι none (some (X 0)) a)
        (fun i ↦ Q.ι (some (X i.castSucc)) (some (X i.succ)) (x i))))

/-- The genuine mixed boundary equation before removing the universal bubble insertion. -/
def MixedBoundaryWithCurvature : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → V2.Label)
    (a : D.Generators none (some (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1),
      D.Generators (some (X i.castSucc)) (some (X i.succ)) →₀ R),
    let Q := FloerCountData.cochainQuiver (R := R) D.degree
    let m := (ringCounts D P fR wR).operations D.degree
    m.positiveStasheff (Fin.cons none (some ∘ X))
      (Fin.cons (Q.ι none (some (X 0)) a)
        (fun i ↦ Q.ι (some (X i.castSucc)) (some (X i.succ)) (x i))) +
      universalCurvatureInsertion D P fR hm wR potential X a x = 0

/-- Explicit higher m0 insertion cancellation. No strict source-unit law is substituted. -/
def HigherUniversalM0Cancellation : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → V2.Label)
    (a : D.Generators none (some (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1),
      D.Generators (some (X i.castSucc)) (some (X i.succ)) →₀ R),
    universalCurvatureInsertion D P fR hm wR potential X a x = 0

/-- Both the curved boundary theorem and the missing cancellation are needed for V5's
positive mixed identity. Source cohomological units alone supply neither hypothesis. -/
theorem mixedPositiveStasheff_of_curvedBoundary
    (hb : MixedBoundaryWithCurvature D P fR hm wR potential)
    (hi : HigherUniversalM0Cancellation D P fR hm wR potential) :
    MixedPositiveStasheff D P fR wR := by
  intro n X a x
  have h := hb n X a x
  dsimp only at h ⊢
  rw [hi n X a x, add_zero] at h
  exact h

end JainFirst.Floer.V5_1
