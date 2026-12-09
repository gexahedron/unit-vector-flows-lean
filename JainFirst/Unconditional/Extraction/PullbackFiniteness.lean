module

public import JainFirst.NativeInterface.V2.Boundary
public import JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Gate 3, package G3-P1: cross-class finiteness transported to literal pullbacks

The source pullback `S = V2.pullbackGeometry D some` and the universal pullback
`T = V2.pullbackGeometry D (fun _ ↦ none)` have literally the configurations, quotient
moduli and isolated points of `D` at the composed labels
(`Floer.V4.AlgebraFunctor.pullbackRigidEquiv`). Hence the cross-class finiteness clause
`FiniteRealizedClassesAcceptance` of `D` at `j ∘ X` gives the same clause on the pullback at
`X`. No injectivity of `V3.pullbackClassMap` is needed: `D`'s clause makes its rigid set
finite, the pullback rigid set is equivalent to it, and a finite type has a finite class
range and finite class fibres.

This transports finiteness only. Extraction (`StableExtractionAcceptance`) on the pullbacks
still needs full-building and class transport, or the generic theorem applied to the
pullback geometry (see STATE.md).
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (j : P → O)

/-- On any geometry, a finite native rigid carrier satisfies the cross-class clause. -/
theorem finiteRealizedClasses_of_finite (G : NativeInterface.Geometry (form := form) L)
    {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G.Generators (X i.castSucc) (X i.succ))
    (z : G.Generators (X 0) (X (Fin.last n))) [Finite (G.Rigid X x z)] :
    FiniteRealizedClassesAcceptance G X x z :=
  ⟨Set.finite_range _, fun _ ↦ Set.toFinite _⟩

/-- G3-P1: cross-class finiteness of `D` at the composed labels gives cross-class
finiteness of the literal pullback geometry. -/
theorem finiteRealizedClasses_pullback {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
    (z : D.Generators (j (X 0)) (j (X (Fin.last n))))
    (h : FiniteRealizedClassesAcceptance D (j ∘ X) x z) :
    FiniteRealizedClassesAcceptance (V2.pullbackGeometry D j) X x z := by
  have : Finite (D.Rigid (j ∘ X) x z) := finite_rigid_of_finiteRealizedClasses D (j ∘ X) x z h
  have : Finite ((V2.pullbackGeometry D j).Rigid X x z) :=
    Finite.of_equiv _ (V4.AlgebraFunctor.pullbackRigidEquiv D j X x z).symm
  exact finiteRealizedClasses_of_finite (V2.pullbackGeometry D j) X x z

/-- G3-P1 for every positive arity at once. -/
theorem forall_finiteRealizedClasses_pullback
    (h : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))), FiniteRealizedClassesAcceptance D X x z) :
    ∀ n, 0 < n → ∀ (X : Fin (n + 1) → P)
      (x : ∀ i : Fin n, (V2.pullbackGeometry D j).Generators (X i.castSucc) (X i.succ))
      (z : (V2.pullbackGeometry D j).Generators (X 0) (X (Fin.last n))),
      FiniteRealizedClassesAcceptance (V2.pullbackGeometry D j) X x z :=
  fun n hn X x z ↦ finiteRealizedClasses_pullback D j X x z (h n hn (j ∘ X) x z)

end JainFirst.Unconditional.Extraction
