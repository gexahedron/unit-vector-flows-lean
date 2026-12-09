module

public import JainFirst.Floer.V4.Cards.AlgebraFunctorEquations
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# The right-module equation of the honest mixed counts

Clause 1 of the V4 interface gives the full positive right-module equation in
every arity, before any matrix coordinates or choice of unit. The two sides are
the source insertions and all compositions of an initial mixed operation with
the remaining mixed operation. No curved-insertion vanishing clause is used.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V4

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)

/-- The honest positive mixed equation gives every right-module relation of the counts. -/
theorem mixedModuleEquation (h : MixedPositiveStasheff D fR w T j)
    (n : ℕ) (X : Fin (n + 2) → P) (a : D.Generators T (j (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1), D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ R) :
    let Q := FloerCountData.cochainQuiver (R := R) D.degree
    let m := (V3.ringMonotoneCounts D fR w).operations D.degree
    let y := fun i : Fin (n + 1) ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i)
    (∑ s : Fin (n + 1), ∑ p : Fin (n + 1 - (s.succ : ℕ) + 1),
      let b : AInfinityBlock (n + 1) := ⟨s.succ, p⟩
      m.extend (Fin.cons T (b.outerPath (j ∘ X)))
        (Fin.cons (Q.ι T (j (X 0)) a)
          (b.replaceInputs y (m.extend (b.innerPath (j ∘ X)) (b.innerInputs y))))) =
      ∑ i : Fin (n + 2),
        m.extend (Fin.cons T (suffixPath (j ∘ X) i))
          (Fin.cons (m.extend (Fin.cons T (prefixPath (j ∘ X) i))
            (Fin.cons (Q.ι T (j (X 0)) a) (prefixInputs y i))) (suffixInputs y i)) := by
  exact (AlgebraFunctor.positiveStasheff_prepend_zero_iff _ T (j ∘ X) _ _).mp (h n X a x)

/-- The honest equation with one source input gives the mixed chain-map identity. -/
theorem mixedUnary_chain (h : MixedPositiveStasheff D fR w T j) (X Y : P)
    (a : D.Generators T (j X) →₀ R) (f : D.Generators (j X) (j Y) →₀ R) :
    let m := (V3.ringMonotoneCounts D fR w).operations D.degree
    m.comp T (j X) (j Y) a (m.differential (j X) (j Y) f) =
      m.differential T (j Y) (m.comp T (j X) (j Y) a f) +
        m.comp T (j X) (j Y) (m.differential T (j X) a) f := by
  apply AlgebraFunctor.mixedUnary_chain_of_positive
  let y : ∀ i : Fin 1,
      D.Generators (j (![X, Y] i.castSucc)) (j (![X, Y] i.succ)) →₀ R :=
    Fin.snoc (fun i ↦ i.elim0) f
  have he := h 0 ![X, Y] a y
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  have hp : Fin.cons T (j ∘ ![X, Y]) = ![T, j X, j Y] := by
    funext i
    fin_cases i <;> rfl
  have hi : (Fin.cons (Q.ι T (j X) a) (fun i : Fin 1 ↦
      Q.ι (j (![X, Y] i.castSucc)) (j (![X, Y] i.succ))
        (y i)) : Fin 2 → Q.ambient) =
      ![Q.ι T (j X) a, Q.ι (j X) (j Y) f] := by
    funext i
    fin_cases i <;> rfl
  have hh := congrArg₂ (fun (Y : Fin 3 → O) (v : Fin 2 → Q.ambient) ↦
    ((V3.ringMonotoneCounts D fR w).operations D.degree).positiveStasheff Y v) hp hi
  exact hh.symm.trans he

/-- The honest equation with two source inputs gives the mixed binary functor identity. -/
theorem mixedBinary_identity (h : MixedPositiveStasheff D fR w T j) (X Y Z : P)
    (a : D.Generators T (j X) →₀ R) (f : D.Generators (j X) (j Y) →₀ R)
    (g : D.Generators (j Y) (j Z) →₀ R) :
    let m := (V3.ringMonotoneCounts D fR w).operations D.degree
    m.comp T (j X) (j Z) a (m.comp (j X) (j Y) (j Z) f g) +
        m.ternary a (m.differential (j X) (j Y) f) g +
        m.ternary a f (m.differential (j Y) (j Z) g) =
      m.differential T (j Z) (m.ternary a f g) +
        m.ternary (m.differential T (j X) a) f g +
        m.comp T (j Y) (j Z) (m.comp T (j X) (j Y) a f) g := by
  apply AlgebraFunctor.mixedBinary_identity_of_positive
  let y : ∀ i : Fin 2,
      D.Generators (j (![X, Y, Z] i.castSucc)) (j (![X, Y, Z] i.succ)) →₀ R :=
    Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g)
  have he := h 1 ![X, Y, Z] a y
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  have hp : Fin.cons T (j ∘ ![X, Y, Z]) = ![T, j X, j Y, j Z] := by
    funext i
    fin_cases i <;> rfl
  have hi : (Fin.cons (Q.ι T (j X) a) (fun i : Fin 2 ↦
      Q.ι (j (![X, Y, Z] i.castSucc)) (j (![X, Y, Z] i.succ))
        (y i)) : Fin 3 → Q.ambient) =
      ![Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g] := by
    funext i
    fin_cases i <;> rfl
  have hh := congrArg₂ (fun (Y : Fin 4 → O) (v : Fin 3 → Q.ambient) ↦
    ((V3.ringMonotoneCounts D fR w).operations D.degree).positiveStasheff Y v) hp hi
  exact hh.symm.trans he

end JainFirst.Floer.V4
