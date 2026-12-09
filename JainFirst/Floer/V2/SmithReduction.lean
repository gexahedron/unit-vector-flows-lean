module

public import JainFirst.Floer.CompletedMirrorComparison
public import JainFirst.Floer.Cards.TorusAlgebraBaseChange
public import JainFirst.MatrixFactorizationDG
public import JainFirst.TwistedSplitGeneration
public import JainFirst.TwistedHigherCohomology

/-!
# Reduction using the map induced by the localized functor

The original interface allowed an independently supplied comparison on every Hom group.
Here the only comparison is `F.matrixFactorizationCohomologyMap`, induced by the unary
component of the specified functor. A generator calculation and an exact extension propagate
that map to all objects. The geometric presentation of this functor by the same mixed counts
is a separate, explicit premise, `OwnCountFunctor`.

The local computation is at a critical torus local system. No nondegenerate-Hessian
assumption is made: in characteristic two the critical equations have zero Jacobian.
Smith's isolated-critical-point argument uses the Artinian local Jacobian and the regular
ambient completion, not the Morse critical-point criterion.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

set_option maxHeartbeats 900000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V2

/-- Exact-extension and generation input for the actual unary functor map. All category
instances are bound inside the proposition. This card is open: it is the geometric
split-generation and realization input, not a completed mirror comparison. -/
def ExactCountExtension {k R P : Type} [Field k] [CharP k 2]
    [CommRing R] [CharP R 2] [Algebra k R]
    {Q : ParityLinearQuiver.{0, 0, 0} k P} (C : AInfinityCategory Q) {potential : R}
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity) (generator : P) : Prop :=
  ∃ (S : Type) (cS : Category.{0} S), letI := cS
  ∃ (zS : HasZeroObject S) (sS : HasShift S ℤ) (pS : Preadditive S),
  letI := zS; letI := sS; letI := pS
  ∃ aS : ∀ n : ℤ, (shiftFunctor S n).Additive, letI := aS
  ∃ tS : Pretriangulated S, letI := tS
  ∃ iS : IsTriangulated S, letI := iS
  ∃ (T : Type) (cT : Category.{0} T), letI := cT
  ∃ (zT : HasZeroObject T) (sT : HasShift T ℤ) (pT : Preadditive T),
  letI := zT; letI := sT; letI := pT
  ∃ aT : ∀ n : ℤ, (shiftFunctor T n).Additive, letI := aT
  ∃ tT : Pretriangulated T, letI := tT
  ∃ (inc : P → S) (G : S ⥤ T) (sG : G.CommShift ℤ), letI := sG
  ∃ tG : G.IsTriangulated, letI := tG
  ∃ (sourceShift : ∀ X Y (n : ℤ), (C.cohomologyGrading X Y).piece (n : ZMod 2) ≃
      (inc X ⟶ (inc Y)⟦n⟧))
    (targetShift : ∀ X Y (n : ℤ), periodicHomologyOver k (F.obj X) (F.obj Y)
      (n : ZMod 2) ≃ (G.obj (inc X) ⟶ G.obj ((inc Y)⟦n⟧))),
    (∀ X Y (n : ℤ) x, G.map (sourceShift X Y n x) =
      targetShift X Y n (F.matrixFactorizationCohomologyMap X Y (n : ZMod 2) x)) ∧
    (ObjectProperty.singleton (inc generator)).IsClassicalTriangulatedGenerator

/-- A comparison on the generator extends to the specified functor's map on every Hom.
The remaining premises are precisely the generator calculation and the exact-extension
and split-generation card. No comparison on the other objects is assumed. -/
theorem completedComparison_of_exactCountExtension
    {k ι P : Type} [Field k] [CharP k 2] [Fintype ι]
    {Q : ParityLinearQuiver.{0, 0, 0} k P} (C : AInfinityCategory Q)
    (q : ι → k) (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := algebraMap (EquatorJacobian.Laurent ι k) (EquatorJacobian.Completion roots)
        (EquatorJacobian.laurentPotential q))).toAInfinity)
    (generator : P) (hext : ExactCountExtension C F generator)
    (hgen : ∀ p, Function.Bijective (F.matrixFactorizationCohomologyMap generator generator p)) :
    HasCompletedMirrorComparison C q := by
  obtain ⟨S, cS, zS, sS, pS, aS, tS, iS,
    T, cT, zT, sT, pT, aT, tT, inc, G, sG, tG, sourceShift, targetShift, hComm, hA⟩ := hext
  let := cS
  let := zS
  let := sS
  let := pS
  let := aS
  let := tS
  let := iS
  let := cT
  let := zT
  let := sT
  let := pT
  let := aT
  let := tT
  let := sG
  let := tG
  exact hasCompletedMirrorComparison_of_splitGenerator C q roots hroot generator inc G
    F.obj F.matrixFactorizationCohomologyMap sourceShift targetShift hComm hA hgen

end JainFirst.Floer.V2
