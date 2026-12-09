module

public import JainFirst.PaperFaithful.Pearl.TrineLowBinaryLeibniz
public import JainFirst.PaperFaithful.Pearl.GraphUnaryPearlPSS
public import JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl.TrineBinaryPearls
import all JainFirst.PaperFaithful.Pearl.TrineLowBinaryFamily
import all JainFirst.PaperFaithful.Pearl.TrineLowBinaryLeibniz

/-! Local binary data through input degree four suffice for the original
unary nonvanishing calculation and its mixed trine factor. -/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl.TrineMixedPearlData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {A : Type} (D : TrineMixedPearlData A)
  (hu : ∀ a, (D.unary a).FiniteFibres) (hf : D.LowBinaryFinite)
  {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

/-- The two mixed product laws on actual retained counts suffice. The unary
data, including the marked sweep and the first incidence, are unchanged. -/
structure LowBinaryAccepted : Prop where
  unaryIndex : D.UnaryIndex
  binaryIndex : ∀ a i j z, trinePearlDegree i + trinePearlDegree j ≤ 4 →
    ∀ u : (D.binary a).moduli (i,j) z,
      0 ≤ trineRelativeMaslov ((D.binary a).relClass (i,j) z u) ∧
      trinePearlDegree z + trineRelativeMaslov ((D.binary a).relClass (i,j) z u) =
        trinePearlDegree i + trinePearlDegree j
  unaryPositive : ∀ a i z (u : (D.unary a).moduli i z),
    (D.unary a).relClass i z u = 0 ∨ 0 < trineRelativeMaslov ((D.unary a).relClass i z u)
  binaryPositive : ∀ a i j z, trinePearlDegree i + trinePearlDegree j ≤ 4 →
    ∀ u : (D.binary a).moduli (i,j) z,
      (D.binary a).relClass (i,j) z u = 0 ∨ 0 < trineRelativeMaslov ((D.binary a).relClass (i,j) z u)
  morseParity : ∀ a i z, ((D.unary a).integralClassCount (hu a) i z).coeff 0 = 0
  markedSweep : ∀ a, TriangleMarkedCycleComparison (D.markedCycle a) (D.point a)
  firstIncidence : ∀ a B,
    (Nat.card {u : (D.unary a).moduli 1 0 // (D.unary a).relClass 1 0 u = B} : ZMod 2) =
      (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 triangleDegreeOne (D.markedCycle a B)
  classicalSquare : ∀ a, (D.retainedBinaryClassCount hf a 1 1 2 (by decide)).coeff 0 = 1
  classicalCube : ∀ a, (D.retainedBinaryClassCount hf a 1 2 3 (by decide)).coeff 0 = 1
  leibnizSquare : ∀ a, D.RetainedMixedBinaryLeibnizAt hu hf β a 1 1 (by decide)
  leibnizCube : ∀ a, D.RetainedMixedBinaryLeibnizAt hu hf β a 1 2 (by decide)

/-- The solution index bounds the Maslov index of every retained binary configuration. -/
theorem LowBinaryAccepted.binaryMaslov_le_four (h : D.LowBinaryAccepted hu hf β)
    (a : A) (i j z : Fin 4) (hij : trinePearlDegree i + trinePearlDegree j ≤ 4)
    (u : (D.binary a).moduli (i,j) z) : trineRelativeMaslov ((D.binary a).relClass (i,j) z u) ≤ 4 := by
  have hz : 0 ≤ trinePearlDegree z := by simp [trinePearlDegree]
  have hIndex := (h.binaryIndex a i j z hij u).2
  calc
    _ ≤ trinePearlDegree z + trineRelativeMaslov ((D.binary a).relClass (i,j) z u) :=
      le_add_of_nonneg_left hz
    _ = trinePearlDegree i + trinePearlDegree j := hIndex
    _ ≤ _ := hij

/-- The full original unary family also has Maslov index at most four. -/
theorem LowBinaryAccepted.unaryMaslov_le_four (h : D.LowBinaryAccepted hu hf β)
    (a : A) (i z : Fin 4) (u : (D.unary a).moduli i z) :
    trineRelativeMaslov ((D.unary a).relClass i z u) ≤ 4 := by
  have hz : 0 ≤ trinePearlDegree z := by simp [trinePearlDegree]
  have hi : trinePearlDegree i < 4 := by exact_mod_cast i.isLt
  have hIndex := (h.unaryIndex a i z u).2
  calc
    _ ≤ trinePearlDegree z + trineRelativeMaslov ((D.unary a).relClass i z u) :=
      le_add_of_nonneg_left hz
    _ = trinePearlDegree i + 1 := hIndex
    _ ≤ _ := by omega

include hu in
/-- The auxiliary data use the original unary finiteness witness. -/
theorem lowBinaryUnaryFinite : ∀ a, (D.lowBinary.unary a).FiniteFibres := by
  simpa only [D.lowBinary_unary] using hu

/-- The existing mixed calculation applies to the auxiliary product whose
retained coefficients are the actual binary counts. -/
theorem accepted_lowBinary (h : D.LowBinaryAccepted hu hf β) :
    D.lowBinary.Accepted (D.lowBinaryUnaryFinite hu) (D.lowBinaryFinite hf) β where
  unaryIndex := h.unaryIndex
  binaryIndex a i j z u := by
    by_cases hij : trinePearlDegree i + trinePearlDegree j ≤ 4
    · rw [D.lowBinary_relClass_eq a i j z hij u]
      exact h.binaryIndex a i j z hij (cast (D.lowBinary_moduli_eq a i j z hij) u)
    · exact PEmpty.elim (cast (D.lowBinary_moduli_eq_empty a i j z hij) u)
  unaryPositive := h.unaryPositive
  binaryPositive a i j z u := by
    by_cases hij : trinePearlDegree i + trinePearlDegree j ≤ 4
    · rw [D.lowBinary_relClass_eq a i j z hij u]
      exact h.binaryPositive a i j z hij (cast (D.lowBinary_moduli_eq a i j z hij) u)
    · exact PEmpty.elim (cast (D.lowBinary_moduli_eq_empty a i j z hij) u)
  morseParity := h.morseParity
  markedSweep := h.markedSweep
  firstIncidence := h.firstIncidence
  classicalSquare a := by
    rw [D.lowBinary_integralClassCount_eq hf a 1 1 2 (by decide)]
    exact h.classicalSquare a
  classicalCube a := by
    rw [D.lowBinary_integralClassCount_eq hf a 1 2 3 (by decide)]
    exact h.classicalCube a
  leibnizSquare a := D.lowBinary_mixedBinaryLeibnizAt hu hf β h.unaryIndex a 1 1 (by decide)
    (h.leibnizSquare a)
  leibnizCube a := D.lowBinary_mixedBinaryLeibnizAt hu hf β h.unaryIndex a 1 2 (by decide)
    (h.leibnizCube a)

/-- The original weighted unary count vanishes using the two retained laws. -/
theorem weightedUnaryCount_eq_zero_of_lowBinary (h : D.LowBinaryAccepted hu hf β)
    (hq : ∑ i, ((q i : k)⁻¹) = 0) (a : A) (i z : Fin 4) :
    weightedUnaryCount (D.unary a) (hu a) β.evaluate.toAddMonoidHom i z = 0 :=
  D.lowBinary.weightedUnaryCount_eq_zero (D.lowBinaryUnaryFinite hu) (D.lowBinaryFinite hf)
    β (D.accepted_lowBinary hu hf β h) hq a i z

section Factor

variable {qK : Fin 3 → Kˣ} (hq : ∑ i, ((qK i : K)⁻¹) = 0)
  (h : D.LowBinaryAccepted hu hf (localTrineLift qK hq)) (a : A)

/-- The existing mixed factor is realized with the original unary family and
the auxiliary extension of the retained binary product. -/
def lowBinaryMixedTrineFactor : MixedTrineFactor qK hq where
  models := A
  data := D.lowBinary
  unaryFinite := D.lowBinaryUnaryFinite hu
  binaryFinite := D.lowBinaryFinite hf
  chosen := a
  accepted := D.accepted_lowBinary hu hf (localTrineLift qK hq) h

/-- The resulting periodic complex uses the literal original unary count. -/
theorem lowBinaryMixedTrineFactor_complex_eq :
    (D.lowBinaryMixedTrineFactor hu hf hq h a).complex =
      unaryPearlComplex (D.unary a) (hu a) (localTrineLift qK hq).evaluate.toAddMonoidHom
        (fun i ↦ (trinePearlDegree i : ZMod 2))
        (D.weightedUnaryCount_eq_zero_of_lowBinary hu hf (localTrineLift qK hq) h hq a) := by
  unfold lowBinaryMixedTrineFactor
  rfl

end Factor

end JainFirst.PaperFaithful.Pearl.TrineMixedPearlData
