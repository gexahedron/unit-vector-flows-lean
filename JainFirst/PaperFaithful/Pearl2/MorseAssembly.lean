module

public import JainFirst.PaperFaithful.Pearl2.Assembly
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveZeroClass
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveModel
public import JainFirst.PaperFaithful.Pearl2.Indices
public import JainFirst.PaperFaithful.Pearl2.TrineMorse
public import JainFirst.PaperFaithful.Pearl2.MorseCup
public import JainFirst.PaperFaithful.Pearl2.Unary
public import JainFirst.PaperFaithful.Pearl2.TrineShearMorse
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl2.ZeroClass

/-!
# Trine acceptance from actual projective Morse slices

The zero-class unary parity is proved by the actual projective reflection involution.
The native pure-flow configurations must still be exhaustively identified with the
actual trajectory slices of the specified adapted field. The other geometric inputs
are the actual disc components, nullary enumeration and marked evaluation incidence.
The zero-class product still requires the counted pure-flow Y-tree realization.

No native parity or weighted differential-vanishing conclusion is a hypothesis.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

open Pearl

set_option backward.isDefEq.respectTransparency false

/-- CE01/CE04/LI02/AD03/AD04, adaptation. Actual empty-disc/projective-flow
equivalences replace the native Morse parity premise. The reflection pairing proves
that parity, and actual disc area proves positive-class support. Native boundary,
nullary enumeration, marked incidence and the pure-flow product remain explicit. -/
theorem triangleAccepted_of_projectiveSlices
    (T : TriangleData) (hf : T.family.FiniteFibres) (p : triangle)
    (discs : ∀ n x z, T.family.moduli n x z →
      List (HolomorphicDisc triangleModel triangle triangleProductStructure))
    (hclass : OperationFamily.DiscClassAccounting T.family discs)
    (hindex : T.family.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom)
    (hboundary : T.boundary.Accepted)
    (e : T.family.moduli 0 ![] 0 ≃ Fin 3)
    (he : ∀ u, T.family.relClass 0 ![] 0 u = trineDiagonalBasis (e u))
    (hcycle : ∀ B, T.markedCycle B = triangleClasswiseSecondEvaluationCycle p B)
    (hincidence : TriangleFirstIncidence T.family triangleDegreeOne T.markedCycle)
    {X : (x : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x}
    (hX : IsAdaptedPseudoGradient Floer.V5.Morse3.rp3Function X)
    (hreflection : ∀ (b : Fin 4) x,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (projectiveReflection b) x (X x) = X (projectiveReflection b x))
    (eMorse : ∀ i z : Fin 4, i.val + 1 = z.val →
      {c : T.family.moduli 1 ![i] z //
        nonconstantTriangleDiscs (discs 1 ![i] z c) = []} ≃
          hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine z)
            (Floer.V5.Morse3.coordinateLine i))
    (hCup : ∀ (i j z : Fin 4), i.val + j.val = z.val →
      (Nat.card {c : T.family.moduli 2 ![i, j] z //
        nonconstantTriangleDiscs (discs 2 ![i, j] z c) = []} : ZMod 2) = 1) :
    TriangleAccepted T hf p := by
  let reduced := fun n x z c ↦ nonconstantTriangleDiscs (discs n x z c)
  have hclass' : OperationFamily.DiscClassAccounting T.family reduced :=
    OperationFamily.discClassAccounting_nonconstantDiscs T.family discs hclass
  have hnc : OperationFamily.NonconstantDiscs T.family reduced :=
    OperationFamily.nonconstantDiscs_filtered T.family discs
  refine ⟨hindex, hboundary,
    OperationFamily.positiveClasses_of_discComponents T.family
      triangleProductStructure_tames discs hclass,
    triangleNullaryComparison_of_enumeration T.family p
      (OperationFamily.nullary_other_isEmpty T.family hindex) e he, ?_, hincidence,
    trineMorseParity_of_projectiveSlices T.family hf triangleProductStructure_tames
      discs hclass hindex hX hreflection eMorse,
    OperationFamily.trineCupAtZeroClass_of_emptyDiscs T.family reduced hf
      triangleProductStructure_tames hclass' hnc hCup⟩
  intro B
  rw [hcycle B]
  exact triangleMarkedCycleComparison_secondEvaluationCycle p B

/-- CE01/CE04/LI02/AD03/AD04, adaptation. The constructed actual trine field
discharges field existence and symmetry, using its actual smooth projective transport.
The displayed exhaustive pure-flow identification is with that same actual trine field.
Actual components also prove both positivity clauses of the rigid index assertion;
its analytic dimension equality and nullary component stability remain explicit.
The actual three-model Y-node computation replaces the binary parity premise by
an exhaustive native fibre identification with the specified actual flow fibre.
The first-entry comparison also concerns whole actual fibres, rather than an
assumed Kronecker incidence equality. -/
theorem triangleAccepted_of_geometricLocalFibres
    (T : TriangleData) (hf : T.family.FiniteFibres)
    (discs : ∀ n x z, T.family.moduli n x z →
      List (HolomorphicDisc triangleModel triangle triangleProductStructure))
    (hclass : OperationFamily.DiscClassAccounting T.family discs)
    (hdim : ∀ n x z (c : T.family.moduli n x z),
      FloerCountData.trinePearlDegree z +
          (trineRelativeMaslov (T.family.relClass n x z c) : ℤ) =
        (∑ j, FloerCountData.trinePearlDegree (x j)) + 2 - n)
    (hnullary : ∀ n x z (c : T.family.moduli n x z), n = 0 →
      ∃ i : Fin (discs n x z c).length, ((discs n x z c).get i).val.Nonconstant)
    (hboundary : T.boundary.Accepted)
    (e : T.family.moduli 0 ![] 0 ≃ Fin 3)
    (he : ∀ u, T.family.relClass 0 ![] 0 u = trineDiagonalBasis (e u))
    (hcycle : ∀ B, T.markedCycle B =
      triangleClasswiseSecondEvaluationCycle Incidence.axialBasePoint B)
    (eFirst : T.family.moduli 1 ![1] 0 ≃ Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i)
    (heFirst : ∀ u, T.family.relClass 1 ![1] 0 u = trineDiagonalBasis (eFirst u).1)
    (eMorse : ∀ i z : Fin 4, i.val + 1 = z.val →
      {c : T.family.moduli 1 ![i] z //
        nonconstantTriangleDiscs (discs 1 ![i] z c) = []} ≃
          trineShearMorseField_adapted.morseTrajectorySlice
            (trineShearMorsePoint z) (trineShearMorsePoint i))
    (eCup : ∀ (i j z : Fin 4), i.val + j.val = z.val →
      {c : T.family.moduli 2 ![i, j] z //
        nonconstantTriangleDiscs (discs 2 ![i, j] z c) = []} ≃ Cup.FlowFibre i j z) :
    TriangleAccepted T hf Incidence.axialBasePoint := by
  have hindex := OperationFamily.rigidIndex_of_discComponents T.family
    FloerCountData.trinePearlDegree triangleProductStructure_tames discs hclass hdim hnullary
  let eEval := eFirst.trans Incidence.twoMarkedIncidenceEquivEvaluationFibre
  have heEval (u : T.family.moduli 1 ![1] 0) :
      T.family.relClass 1 ![1] 0 u = triangleEvaluationClass Incidence.axialBasePoint
        (eEval u) := by
    rw [heFirst u]
    exact (Incidence.twoMarkedIncidenceEquivEvaluationFibre_class (eFirst u)).symm
  have hincidence := triangleFirstIncidence_of_evaluationEquivalence T.family
    Incidence.axialBasePoint triangleDegreeOne triangleDegreeOne_ne_zero
    T.markedCycle hcycle eEval heEval
  refine triangleAccepted_of_projectiveSlices T hf Incidence.axialBasePoint
    discs hclass hindex hboundary
    e he hcycle hincidence rp3SymmetricField_adapted
      rp3SymmetricField_reflection
      (fun i z h ↦ (eMorse i z h).trans (trineShearMorseSliceEquiv i z)) ?_
  intro i j z h
  rw [Nat.card_congr (eCup i j z h), Cup.card_flowFibre i j z h]
  rfl

end JainFirst.PaperFaithful.Pearl2
