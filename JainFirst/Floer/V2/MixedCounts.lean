module

public import JainFirst.Floer.GeometricCounts
public import JainFirst.LocalizedMirrorObjects
import all JainFirst.Floer.GeometricCounts
import all JainFirst.FloerCountData

/-!
# Matrix factorizations from the actual mixed unary counts

The strip boundary formula with stationary-strip bubbles is a scalar-square identity.
Given that identity for the actual mixed counts, the finite free matrix factorization can
be built directly. A strict cochain unit is not an input. This replaces the strict-unit
construction in `Floer/LocalizedCounts.lean`; the scalar-square identity remains open.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  {R : Type} [CommRing R] [CharP R 2]
  (w : ↥(PolygonClass (TopCat.of M) L) →+ Additive Rˣ)

/-- Weight specialization over a characteristic-two coefficient ring, including the critical
completion. The evaluation must be supplied by the decorated branes in an application. -/
def ringWeightSpecialization :
    AddMonoidAlgebra (ZMod 2) ↥(PolygonClass (TopCat.of M) L) →+* R :=
  AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (dvd_refl 2) R)
    ((Units.coeHom R).comp w.toMultiplicativeLeft) fun _ _ ↦ mul_comm _ _

/-- A mixed generator of one specified parity. -/
abbrev MixedGenerator (T P : O) (p : ZMod 2) := {x : D.Generators T P // D.degree T P x = p}

/-- The actual weighted unary count between two mixed generators. -/
def mixedUnaryCoefficient (T P : O) (x z : D.Generators T P) : R :=
  ringWeightSpecialization w (D.counts.coeff 1 ![T, P]
    (Fin.snoc (α := fun i : Fin 1 ↦
      D.Generators ((![T, P]) i.castSucc) ((![T, P]) i.succ)) (fun i ↦ i.elim0) x) z)

/-- The matrix obtained by extending the actual unary counts on the chord basis. -/
def mixedDifferential (T P : O) (p q : ZMod 2) :
    (MixedGenerator D T P p →₀ R) →ₗ[R] (MixedGenerator D T P q →₀ R) := by
  classical
  exact Finsupp.linearCombination R fun x ↦
    ∑ z : MixedGenerator D T P q,
      mixedUnaryCoefficient D w T P x.val z.val • Finsupp.single z 1

/-- The scalar strip identity for the actual mixed unary counts. Its proof comes from the
strip boundary with disc bubbles; it is not a unit identity for the binary chord counts. -/
def MixedScalarSquare (T P : O) (potential : R) : Prop :=
  (mixedDifferential D w T P 1 0).comp (mixedDifferential D w T P 0 1) =
      potential • LinearMap.id ∧
    (mixedDifferential D w T P 0 1).comp (mixedDifferential D w T P 1 0) =
      potential • LinearMap.id

/-- The finite free representative with its differential defined by this geometry's own
mixed counts. The only additional premise is the displayed scalar-square equation. -/
def mixedFactorization (T P : O) (potential : R)
    (hsquare : MixedScalarSquare D w T P potential) :
    TauCeti.MatrixFactorization R potential :=
  ⟨{ X₀ := FGModuleCat.of R (MixedGenerator D T P 0 →₀ R)
     X₁ := FGModuleCat.of R (MixedGenerator D T P 1 →₀ R)
     d₀ := FGModuleCat.ofHom (mixedDifferential D w T P 0 1)
     d₁ := FGModuleCat.ofHom (mixedDifferential D w T P 1 0)
     d₀_comp_d₁ := by
       apply FGModuleCat.hom_ext
       exact hsquare.1
     d₁_comp_d₀ := by
       apply FGModuleCat.hom_ext
       exact hsquare.2 },
    inferInstance, inferInstance⟩

end JainFirst.Floer.V2
