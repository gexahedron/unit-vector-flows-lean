module

public import JainFirst.Floer.V6.Geometry
public import JainFirst.Floer.V5.Cards.AlgebraCountEquations
import all JainFirst.Floer.V5.Cards.AlgebraCountEquations
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData

/-!
# Count tables on the double-tilt basis

The table stores only rigid types and integral class readings. Its native realization,
finiteness, parity and boundary identities are explicit premises. The source operations,
mixed matrices and every positive functor component use this one table. The generator-
independent V5 algebra constructs the functor, without any universal curvature cochain.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V6

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : DoubleTilt E} (D : Geometry G g)

/-- Integral classes retain all four supports, including the separately placed tori. -/
abbrev CountClass := PolygonClass (TopCat.of (Dart E → UnitSphere)) (labels G g)

/-- Types and class readings for the proposed positive rigid moduli, with no theorem fields. -/
structure CountPresentation where
  /-- The proposed unparametrized rigid fibre. -/
  rigid : ∀ (n : ℕ) (X : Fin (n + 2) → Option V2.Label),
    (∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ)) →
      D.Generators (X 0) (X (Fin.last (n + 1))) → Type
  /-- Read the integral class before any coefficient specialization. -/
  relClass : ∀ n X x z, rigid n X x z → CountClass (G := G) (g := g)

/-- Finiteness is an explicitly bound hypothesis, not a field of the presentation. -/
def RigidFiniteness (P : CountPresentation D) : Prop :=
  ∀ n X x z, Finite (P.rigid n X x z)

variable (P : CountPresentation D) (fR : RigidFiniteness D P)

/-- Positive class counts with nullary coefficient zero, without nullary finiteness. -/
def classCounts : FloerCountData (AddMonoidAlgebra (ZMod 2)
    (CountClass (G := G) (g := g))) (Option V2.Label) D.Generators where
  coeff
    | 0, _, _, _ => 0
    | n + 1, X, x, z =>
      letI := fR n X x z
      modTwoClassCount (P.relClass n X x z)

/-- The source uses the literal `some` restriction of this same count family. -/
abbrev sourceQuiver := FloerCountData.cochainQuiver (R := K)
  (fun X Y ↦ D.degree (some X) (some Y))

/-- Weight specialization also works over the completed coefficient ring. -/
def ringCounts {R : Type} [CommRing R] [CharP R 2]
    (w : CountClass (G := G) (g := g) →+ Additive Rˣ) :=
  (classCounts D P fR).map (V3.ringWeightSpecialization w)

/-- The source coefficient is the actual restricted, weighted hybrid count. -/
def sourceCounts (w : CountClass (G := G) (g := g) →+ Additive Kˣ) :
    FloerCountData K V2.Label (fun X Y ↦ D.Generators (some X) (some Y)) where
  coeff n X x z := (ringCounts D P fR w).coeff n (some ∘ X) x z

/-- The positive coefficients have the geometric mod-two grading. -/
def CountParity : Prop := (classCounts D P fR).RespectsParity D.degree

/-- The source boundary identity, still an open consequence of the node ledger. -/
def SourceBoundary (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    [∀ X Y, Fintype (D.Generators X Y)] : Prop :=
  (sourceCounts D P fR w).BoundaryIdentity

/-- Restriction and specialization preserve parity. -/
theorem sourceParity (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    (h : CountParity D P fR) :
    (sourceCounts D P fR w).RespectsParity (fun X Y ↦ D.degree (some X) (some Y)) :=
  fun n X x z hz ↦ (classCounts D P fR).respectsParity_map
    (V3.ringWeightSpecialization w) h n (some ∘ X) x z hz

variable [∀ X Y, Fintype (D.Generators X Y)]

/-- The actual source category; no independent operations or realization category are chosen. -/
def sourceCategory (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    (hdegree : CountParity D P fR) (hboundary : SourceBoundary D P fR w) :
    AInfinityCategory (sourceQuiver D) where
  toCurvedAInfinityCategory := (sourceCounts D P fR w).toCurvedAInfinityCategory _
    (sourceParity D P fR w hdegree) hboundary
  curvature_zero X := by
    classical
    change (sourceCounts D P fR w).operations _ 0 ![X] (fun i ↦ i.elim0) = 0
    rw [FloerCountData.operations_apply]
    have hz (x : ∀ i : Fin 0,
        D.Generators (some ((![X]) i.castSucc)) (some ((![X]) i.succ))) :
        (sourceCounts D P fR w).generatorValue ![X] x = 0 := by
      ext z
      rw [FloerCountData.generatorValue_apply]
      exact map_zero _
    simp only [hz, smul_zero, Finset.sum_const_zero]

variable {R : Type} [CommRing R] [CharP R 2]
  (wR : CountClass (G := G) (g := g) →+ Additive Rˣ)

/-- The actual strip scalar square, reused from the generator-independent V5 algebra. -/
abbrev MixedScalarSquare (X : V2.Label) (potential : R) : Prop :=
  V5.AlgebraFunctor.MixedScalarSquare D.Generators D.degree
    (ringCounts D P fR wR) none (some X) potential

/-- Positive mixed Stasheff, with no nullary universal input or insertion clause. -/
abbrev MixedPositiveStasheff : Prop :=
  V5.AlgebraFunctor.MixedPositiveStasheff D.Generators D.degree
    (ringCounts D P fR wR) none (some : V2.Label → Option V2.Label)

/-- The finite free mixed object is the matrix of this table's own strip counts. -/
abbrev ownMixedObjects (potential : R)
    (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential) (X : V2.Label) :=
  V5.AlgebraFunctor.ownMixedObjects D.Generators D.degree (ringCounts D P fR wR)
    none some potential hsquare X

/-- All four blocks in every positive arity are fixed to the same polygon counts. -/
abbrev OwnCountComponents [Algebra K R] (potential : R)
    (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential)
    (C : AInfinityCategory (sourceQuiver D))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X) : Prop :=
  V5.AlgebraFunctor.OwnCountComponents D.Generators D.degree (ringCounts D P fR wR)
    none some potential hsquare C F hobj

/-- Nontrivial cohomology on this source requires a literal basis element. -/
theorem nonempty_generators_of_nontrivial
    (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    (hd : CountParity D P fR) (hb : SourceBoundary D P fR w) (X Y : V2.Label)
    (h : Nontrivial ((sourceCategory D P fR w hd hb).HomCohomology X Y)) :
    Nonempty (D.Generators (some X) (some Y)) := by
  by_contra hn
  let : IsEmpty (D.Generators (some X) (some Y)) := ⟨fun x ↦ hn ⟨x⟩⟩
  let C := sourceCategory D P fR w hd hb
  have hFree : Subsingleton (D.Generators (some X) (some Y) →₀ K) := inferInstance
  have hCycles : Subsingleton (C.Cycles X Y) :=
    ⟨fun a b ↦ Subtype.ext (@Subsingleton.elim _ hFree a.val b.val)⟩
  let := hCycles
  exact (not_subsingleton_iff_nontrivial.mpr h)
    ((C.cohomologyClass_surjective X Y).subsingleton)

end JainFirst.Floer.V6
