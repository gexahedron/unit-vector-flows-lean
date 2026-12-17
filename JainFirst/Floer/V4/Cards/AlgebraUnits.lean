module

public import JainFirst.ParityCohomologicalUnitTransport
public import JainFirst.Floer.V4.Cards.AlgebraUnitHomotopy
public import JainFirst.MatrixFactorizationDG
import all JainFirst.Floer.V4.Envelope
import all JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.TwistedUnits
import all JainFirst.TwistedTransportCategory
import all JainFirst.ParityDGCategory
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityAInfinityFunctor

/-!
# The strict-model input to the V4 twisted-unit card

The unit-descent construction is reused from `ParityCohomologicalUnitTransport`.
This file connects its actual twisted units to the V4 homotopy predicate. Constructing
an A∞ strict model from cohomological units remains a separate input.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

universe u v u' v' w

variable {k : Type w} [CommRing k] [CharP k 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} k O}
  {Q' : ParityLinearQuiver.{u', v', w} k O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

/-- DG identities satisfy the strict-unit laws of the associated parity A∞ category. -/
def dgStrictUnits (G : ParityDGCategory Q) : G.toAInfinity.StrictUnits where
  unit := G.id
  even := G.id_grade
  differential_unit X := by rw [G.toAInfinity_differential]; exact G.d_id X
  unit_comp X Y a := by rw [G.toAInfinity_comp]; exact G.id_comp X Y a
  comp_unit X Y a := by rw [G.toAInfinity_comp]; exact G.comp_id X Y a
  higher {k} X x _ _ _ := G.extend_ge_three (by omega : 3 ≤ k + 3) X x

/-- Every parity DG category has cohomological units on its actual twisted category. -/
def twistedDgUnits (G : ParityDGCategory Q) :
    (twistedCategory G.toAInfinity).CohomologicalUnits :=
  twistedUnits G.toAInfinity (dgStrictUnits G)

/-- Units on the literal twisted MF target, including restriction to the ground field. -/
def twistedMatrixFactorizationUnits {k R : Type} [CommRing k] [CharP k 2]
    [CommRing R] [CharP R 2] [Algebra k R] (potential : R) :
    (twistedCategory (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity).CohomologicalUnits :=
  twistedDgUnits (MatrixFactorization.dgCategoryOver (K := k) (w := potential))

/-- The cochain image of a source unit, read in the four actual MF blocks. -/
def matrixFactorizationUnitImage {R : Type w}
    [CommRing R] [CharP R 2] [Algebra k R] (potential : R)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity) (U : C.CohomologicalUnits) (X : O) :
    CurvedDuplexDG.Cochains MatrixFactorization.toModuleDuplex (F.obj X) (F.obj X) :=
  F.component.first X X (U.cycle X).val

/-- In the MF target the V4 condition is exactly an odd matrix-factorization homotopy
between the even maps `F₁(e)` and the identity. -/
theorem unitPreservingHomotopy_matrixFactorization_iff {R : Type w}
    [CommRing R] [CharP R 2] [Algebra k R] (potential : R)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity) (U : C.CohomologicalUnits) :
    UnitPreservingHomotopy C _ F U
      (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).units ↔
      ∀ X, ∃ h : CurvedDuplex.OddCochain
        (MatrixFactorization.toModuleDuplex (F.obj X))
        (MatrixFactorization.toModuleDuplex (F.obj X)),
        (MatrixFactorization.toModuleDuplex (F.obj X)).oddDifferential
          (MatrixFactorization.toModuleDuplex (F.obj X)) h =
            (matrixFactorizationUnitImage potential F U X).1 -
              CurvedDuplex.idEven (MatrixFactorization.toModuleDuplex (F.obj X)) := by
  constructor
  · intro h X
    obtain ⟨b, hb⟩ := h X
    let b' : CurvedDuplexDG.Cochains MatrixFactorization.toModuleDuplex
      (F.obj X) (F.obj X) := b
    refine ⟨b'.2, ?_⟩
    rw [ParityDGCategory.toAInfinity_differential] at hb
    change ((MatrixFactorization.toModuleDuplex (F.obj X)).oddDifferential
        (MatrixFactorization.toModuleDuplex (F.obj X)) b'.2,
      (MatrixFactorization.toModuleDuplex (F.obj X)).evenDifferential
        (MatrixFactorization.toModuleDuplex (F.obj X)) b'.1) =
      matrixFactorizationUnitImage potential F U X -
        (CurvedDuplex.idEven (MatrixFactorization.toModuleDuplex (F.obj X)), 0) at hb
    exact congrArg Prod.fst hb
  · intro h X
    obtain ⟨b, hb⟩ := h X
    refine ⟨(show CurvedDuplexDG.Cochains MatrixFactorization.toModuleDuplex
      (F.obj X) (F.obj X) from (0, b)), ?_⟩
    rw [ParityDGCategory.toAInfinity_differential]
    have hg := F.degree (by decide : 0 < 1) ![X, X] (fun _ ↦ 0)
      (Fin.snoc (fun i ↦ i.elim0) (U.cycle X).val) (by
        intro i
        obtain rfl := Fin.fin_one_eq_zero i
        exact U.even X)
    simp only [Fin.sum_univ_one, Nat.cast_one, sub_self, add_zero] at hg
    have heven : (matrixFactorizationUnitImage potential F U X).2 = 0 := by
      change F.component.first X X (U.cycle X).val ∈ (pairGrading R _ _).piece 0 at hg
      exact (pairGrading_zero R _ _ _).mp hg
    apply Prod.ext
    · exact hb
    · change (MatrixFactorization.toModuleDuplex (F.obj X)).evenDifferential
        (MatrixFactorization.toModuleDuplex (F.obj X)) 0 =
          (matrixFactorizationUnitImage potential F U X).2 - 0
      rw [map_zero, heven, sub_self]

/-- A quasi-fully faithful strict-model comparison supplies units on the actual `Tw C`
and a V4 unit homotopy for its actual twisted comparison. The model is an explicit input. -/
theorem twistedUnits_and_homotopy_of_strictModel (F : C.ParityFunctor D)
    (V : D.StrictUnits)
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y)) :
    ∃ U : (twistedCategory C).CohomologicalUnits,
      UnitPreservingHomotopy (twistedCategory C) (twistedCategory D)
        (twistedFunctor C D F) U (twistedUnits D V) := by
  refine ⟨F.twistedCohomologicalUnitsOfStrictTarget hF V, ?_⟩
  exact (unitPreservingHomotopy_iff _ _ _ _ _).mpr
    (F.twistedCohomologicalUnitsOfStrictTarget_isUnital hF V)

end JainFirst.Floer.V4
