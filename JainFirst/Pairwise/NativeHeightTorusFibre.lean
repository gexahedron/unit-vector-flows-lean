module

public import JainFirst.Pairwise.NativeHeightTorusCoordinates
public import JainFirst.Floer.V4.Cards.PotentialCounts
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Pairwise.TrineHeightCriticalDiscClasses

/-!
# The complete native Maslov-two height-torus evaluation fibre

The actual determinant Maslov comparison and the whole classwise marked
quotient transport identify the complete original native fibre with the
six original Clifford hemispheres.  The correspondence retains each
integral relative class and computes every finite class-dependent weight.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeHeightTorus

open Floer Floer.V4 TrineAmbient Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxErrors 1

local notation "J₀" => triangleProductStructure
local notation "J₃" => potentialProductStructure (Fin 3)

/-- Full native Maslov-two fibres are transported over every original
integral class, using the proved determinant normalization. -/
def maslovTwoFiberEquiv (p : globalEquators) :
    MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p ≃
      MaslovTwoEvaluationFiber J₃ Torus.maslov (roundPoint p) :=
  Equiv.sigmaCongr
    (trineNativeEquatorClassEquiv.toEquiv.subtypeEquiv
      (fun B ↦ by
        change trineNativeBoundaryMaslov true B = 2 ↔
          Torus.maslov (trineNativeEquatorClassEquiv B) = 2
        rw [trineNativeBoundaryMaslov_equator]))
    (fun B ↦ classFiberEquiv B.val p)

/-- The full fibre transport retains its actual integral relative class. -/
theorem maslovTwoFiberEquiv_class (p : globalEquators)
    (u : MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p) :
    (maslovTwoFiberEquiv p u).1.val = trineNativeEquatorClassEquiv u.1.val := rfl

/-- Each of the six indices corresponds to an actual original marked disc
and every original native Maslov-two marked disc occurs. -/
def evaluationEquiv (p : globalEquators) :
    (Fin 3 × Bool) ≃ MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p :=
  (Torus.evaluationEquiv (roundPoint p)).trans (maslovTwoFiberEquiv p).symm

/-- The six-element correspondence has the original full hemisphere class. -/
theorem evaluationEquiv_class (p : globalEquators) (j : Fin 3 × Bool) :
    (evaluationEquiv p j).1.val = trineNativeEquatorHemisphereClass j := by
  change trineNativeEquatorClassEquiv.symm
    ((Torus.evaluationEquiv (roundPoint p) j).1.val) = _
  rw [Torus.evaluationEquiv_class]
  rfl

/-- Finiteness of the complete original native fibre is a conclusion. -/
instance finite_evaluationFiber (p : globalEquators) :
    Finite (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p) :=
  Finite.of_equiv _ (evaluationEquiv p)

/-- Every original boundary point has exactly six native Maslov-two discs
modulo the original marked conformal reparametrizations. -/
theorem card_evaluationFiber (p : globalEquators) :
    Nat.card (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p) = 6 := by
  rw [← Nat.card_congr (evaluationEquiv p)]
  simp

/-- Exactly one marked quotient point occurs in each original hemisphere
class through each physical boundary point. -/
theorem card_classFiber (j : Fin 3 × Bool) (p : globalEquators) :
    Nat.card (DiscEvaluationFiber J₀ (trineNativeEquatorHemisphereClass j) p) = 1 := by
  rw [Nat.card_congr (classFiberEquiv (trineNativeEquatorHemisphereClass j) p)]
  simp only [trineNativeEquatorHemisphereClass, LinearEquiv.apply_symm_apply]
  exact Torus.card_classFiber j (roundPoint p)

/-- Every additive weight on the original integral class is computed by
the complete original native fibre and its six class-refined entries. -/
theorem sum_evaluationFiber {R : Type*} [AddCommMonoid R]
    (p : globalEquators) (weight : DiscClass globalEquators → R) :
    (letI := Fintype.ofFinite
      (MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p)
      ∑ u : MaslovTwoEvaluationFiber J₀ (trineNativeBoundaryMaslov true) p,
        weight u.1.val) = ∑ j : Fin 3 × Bool, weight (trineNativeEquatorHemisphereClass j) :=
  sum_maslovTwoEvaluationFiber_eq_sum J₀ (trineNativeBoundaryMaslov true) p
    (evaluationEquiv p) trineNativeEquatorHemisphereClass (evaluationEquiv_class p) weight

/-- The existing actual `discPotential` is the complete six-class sum for
any prescribed background lift on the literal native equator support. -/
theorem potential_eq_sum {K : Type} [Field K]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (TopCat.of TrineProduct)}
    (β : BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators)
      (ModuleCat.of ℤ (Additive Kˣ)) χ) (p : globalEquators) :
    discPotential J₀ β (trineNativeBoundaryMaslov true) p =
      ∑ j : Fin 3 × Bool,
        (Additive.toMul (β.evaluate (trineNativeEquatorHemisphereClass j)) : Kˣ).val :=
  discPotential_eq_sum_of_classEquiv J₀ (trineNativeBoundaryMaslov true) p
    (evaluationEquiv p) trineNativeEquatorHemisphereClass (evaluationEquiv_class p) β

end JainFirst.Pairwise.NativeHeightTorus
