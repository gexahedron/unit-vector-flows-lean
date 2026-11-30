module

public import JainFirst.PaperFaithful.Pearl.TrineLowBinaryAcceptance
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBinaryFamily
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseParity
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryFirstStrings
import all JainFirst.PaperFaithful.Pearl.TrineLowBinaryFamily
import all JainFirst.PaperFaithful.Pearl.TrineLowBinaryLeibniz

/-!
# The actual ordinary trine data and the exact residual for a mixed trine factor

`ordinaryTrineData J D` assembles, for one target structure `J` and one triple `D` of
ordinary projective Morse models, the literal ordinary unary families of the three models,
the literal ordered binary Y families with cyclic left and right models `a + 1`, `a + 2`,
the actual minima as evaluation points, and the classwise second evaluation cycles of the
product structure as marked cycles.

`lowBinaryAccepted_of_residual` proves every clause of
`TrineMixedPearlData.LowBinaryAccepted` for this literal data except those collected in
`OrdinaryTrineResidual`: the classwise first incidence on the chosen structure and the two
retained mixed Leibniz identities. The finiteness witnesses are inputs of the statement.
For the frame models of `OrdinaryMorse.frameModels` and every tame `J` the index,
positivity, Morse parity, marked sweep and classical square/cube clauses are proved here
on the literal fibres.

This is an intermediate result: the remaining hypotheses are exactly
`∀ a, (unary a).FiniteFibres`, `LowBinaryFinite`, `firstIncidence` (already proved on an
open Hilbert ball by `exists_trineOrdinaryHilbert_firstIncidence`), and the two Leibniz
identities.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl JainFirst.PaperFaithful.Pearl2
open JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Jₜ" => SmoothAlmostComplexStructure triangleModel TrineProduct

/-- The literal ordinary three-model trine data. -/
@[expose] def ordinaryTrineData (J : Jₜ) (D : Fin 3 → ProjectiveDiffeomorph) :
    TrineMixedPearlData (Fin 3) where
  left a := a + 1
  right a := a + 2
  unary a := OrdinaryUnary.ordinaryUnaryFamily J (D a)
  binary a := OrdinaryBinary.ordinaryBinaryFamily J D a (a + 1) (a + 2)
  point a := cupInputPoint (D a) 0
  markedCycle a := triangleClasswiseSecondEvaluationCycle (cupInputPoint (D a) 0)

variable {J : Jₜ} {D : Fin 3 → ProjectiveDiffeomorph}

theorem ordinaryTrineData_unaryIndex (hJ : trineProductForm.Tames J) :
    (ordinaryTrineData J D).UnaryIndex := by
  intro a i z u
  exact OrdinaryUnary.ordinaryUnary_index (D a) hJ i z u

/-- The residual geometric inputs for the literal ordinary data: classwise first
incidence on the chosen structure, and the two retained mixed Leibniz identities. -/
structure OrdinaryTrineResidual (J : Jₜ) (D : Fin 3 → ProjectiveDiffeomorph)
    (hu : ∀ a, ((ordinaryTrineData J D).unary a).FiniteFibres)
    (hf : (ordinaryTrineData J D).LowBinaryFinite)
    {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q)) :
    Prop where
  firstIncidence : ∀ a B,
    (Nat.card (OrdinaryUnary.FirstClassFibre J (D a) B) : ZMod 2) =
      (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 triangleDegreeOne
        (triangleClasswiseSecondEvaluationCycle (cupInputPoint (D a) 0) B)
  leibnizSquare : ∀ a, (ordinaryTrineData J D).RetainedMixedBinaryLeibnizAt hu hf β a 1 1
    (by decide)
  leibnizCube : ∀ a, (ordinaryTrineData J D).RetainedMixedBinaryLeibnizAt hu hf β a 1 2
    (by decide)

private theorem retained_coeff_zero (hf : (ordinaryTrineData J D).LowBinaryFinite) (a : Fin 3)
    (i j z : Fin 4) (h : trinePearlDegree i + trinePearlDegree j ≤ 4) :
    ((ordinaryTrineData J D).retainedBinaryClassCount hf a i j z h).coeff 0 =
      (Nat.card {u : ((ordinaryTrineData J D).binary a).moduli (i, j) z //
        ((ordinaryTrineData J D).binary a).relClass (i, j) z u = 0} : ZMod 2) := by
  let := hf a i j z h
  exact modTwoClassCount_apply _ _

theorem ordinaryTrineData_classicalSquare (hJ : trineProductForm.Tames J) (t : ℝ)
    (h : OrdinaryMorse.IndependentFrames t)
    (hf : (ordinaryTrineData J (OrdinaryMorse.frameModels t h)).LowBinaryFinite) (a : Fin 3) :
    ((ordinaryTrineData J (OrdinaryMorse.frameModels t h)).retainedBinaryClassCount hf a 1 1 2
      (by decide)).coeff 0 = 1 := by
  have hlr : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  rw [retained_coeff_zero]
  change (Nat.card {u : (OrdinaryBinary.ordinaryBinaryFamily J (OrdinaryMorse.frameModels t h) a
      (a + 1) (a + 2)).moduli (1, 1) 2 // (OrdinaryBinary.ordinaryBinaryFamily J
      (OrdinaryMorse.frameModels t h) a (a + 1) (a + 2)).relClass (1, 1) 2 u = 0} : ZMod 2) = 1
  rw [Nat.card_congr (OrdinaryBinary.ordinaryBinary_zeroClass_equiv_pure hJ (by decide)),
    OrdinaryMorse.card_pureY_square t h hlr, Nat.cast_one]

theorem ordinaryTrineData_classicalCube (hJ : trineProductForm.Tames J) (t : ℝ)
    (h : OrdinaryMorse.IndependentFrames t)
    (hf : (ordinaryTrineData J (OrdinaryMorse.frameModels t h)).LowBinaryFinite) (a : Fin 3) :
    ((ordinaryTrineData J (OrdinaryMorse.frameModels t h)).retainedBinaryClassCount hf a 1 2 3
      (by decide)).coeff 0 = 1 := by
  have hlr : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  rw [retained_coeff_zero]
  change (Nat.card {u : (OrdinaryBinary.ordinaryBinaryFamily J (OrdinaryMorse.frameModels t h) a
      (a + 1) (a + 2)).moduli (1, 2) 3 // (OrdinaryBinary.ordinaryBinaryFamily J
      (OrdinaryMorse.frameModels t h) a (a + 1) (a + 2)).relClass (1, 2) 3 u = 0} : ZMod 2) = 1
  rw [Nat.card_congr (OrdinaryBinary.ordinaryBinary_zeroClass_equiv_pure hJ (by decide)),
    OrdinaryMorse.card_pureY_cube t h hlr, Nat.cast_one]

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

/-- **Intermediate result.** Every clause of the low-binary acceptance for the literal ordinary
data holds once the residual inputs are supplied. -/
theorem lowBinaryAccepted_of_residual (hJ : trineProductForm.Tames J) (t : ℝ)
    (h : OrdinaryMorse.IndependentFrames t)
    (hu : ∀ a, ((ordinaryTrineData J (OrdinaryMorse.frameModels t h)).unary a).FiniteFibres)
    (hf : (ordinaryTrineData J (OrdinaryMorse.frameModels t h)).LowBinaryFinite)
    (hres : OrdinaryTrineResidual J (OrdinaryMorse.frameModels t h) hu hf β) :
    (ordinaryTrineData J (OrdinaryMorse.frameModels t h)).LowBinaryAccepted hu hf β where
  unaryIndex := ordinaryTrineData_unaryIndex hJ
  binaryIndex _ _ _ _ _ u := OrdinaryBinary.ordinaryBinary_index hJ u
  unaryPositive a i z u :=
    OrdinaryUnary.ordinaryUnary_positive (OrdinaryMorse.frameModels t h a) hJ i z u
  binaryPositive _ _ _ _ _ u := OrdinaryBinary.ordinaryBinary_positive hJ u
  morseParity a i z := OrdinaryUnary.ordinaryUnary_morseParity hJ _ (hu a) i z
  markedSweep _ := triangleMarkedCycleComparison_secondEvaluationCycle _
  firstIncidence := hres.firstIncidence
  classicalSquare := ordinaryTrineData_classicalSquare hJ t h hf
  classicalCube := ordinaryTrineData_classicalCube hJ t h hf
  leibnizSquare := hres.leibnizSquare
  leibnizCube := hres.leibnizCube

/-- **Intermediate result.** The mixed trine factor of the literal ordinary data, with the
chosen output model `a`, from the residual inputs. Its complex is the literal ordinary unary
count of model `a`. -/
def ordinaryMixedTrineFactor {qK : Fin 3 → Kˣ} (hq : ∑ i, ((qK i : K)⁻¹) = 0)
    (hJ : trineProductForm.Tames J) (t : ℝ) (h : OrdinaryMorse.IndependentFrames t)
    (hu : ∀ a, ((ordinaryTrineData J (OrdinaryMorse.frameModels t h)).unary a).FiniteFibres)
    (hf : (ordinaryTrineData J (OrdinaryMorse.frameModels t h)).LowBinaryFinite)
    (hres : OrdinaryTrineResidual J (OrdinaryMorse.frameModels t h) hu hf (localTrineLift qK hq))
    (a : Fin 3) : MixedTrineFactor qK hq :=
  (ordinaryTrineData J (OrdinaryMorse.frameModels t h)).lowBinaryMixedTrineFactor hu hf hq
    (lowBinaryAccepted_of_residual (localTrineLift qK hq) hJ t h hu hf hres) a

end JainFirst.Unconditional.OrdinaryPearl
