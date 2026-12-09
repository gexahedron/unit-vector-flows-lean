module

public import JainFirst.PaperFaithful.Pearl.TrineLowBinaryFamily
import all JainFirst.Floer.ModuliCount
import all JainFirst.PaperFaithful.Pearl.TrineBinaryPearls
import all JainFirst.PaperFaithful.Pearl.TrineLowBinaryFamily

/-! The two mixed Leibniz tests only involve original finite retained binary
counts. Unary support makes every omitted term vanish independently of the
values used to extend the partial coefficient table. -/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl.TrineMixedPearlData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {A : Type} (D : TrineMixedPearlData A)

/-- The actual unary index condition is used to locate the intermediate chords. -/
def UnaryIndex : Prop :=
  ∀ a i z (u : (D.unary a).moduli i z),
    0 ≤ trineRelativeMaslov ((D.unary a).relClass i z u) ∧
    trinePearlDegree z + trineRelativeMaslov ((D.unary a).relClass i z u) = trinePearlDegree i + 1

variable (hu : ∀ a, (D.unary a).FiniteFibres) (hf : D.LowBinaryFinite)
  {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

/-- An unsupported unary entry vanishes before any product is chosen. -/
theorem unaryLaurentCount_eq_zero_of_degree (hIndex : D.UnaryIndex) (a : A) (i z : Fin 4)
    (hz : trinePearlDegree i + 1 < trinePearlDegree z) : D.unaryLaurentCount hu β a i z = 0 := by
  let : IsEmpty ((D.unary a).moduli i z) := ⟨fun u ↦ by
    obtain ⟨hNonneg,hDegree⟩ := hIndex a i z u
    have hle : trinePearlDegree z ≤ trinePearlDegree i + 1 := calc
      _ ≤ trinePearlDegree z + trineRelativeMaslov ((D.unary a).relClass i z u) :=
        le_add_of_nonneg_right hNonneg
      _ = _ := hDegree
    exact (not_le_of_gt hz) hle⟩
  have hzero : (D.unary a).integralClassCount (hu a) i z = 0 := by
    simp [MapFamily.integralClassCount, modTwoClassCount]
  change weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
    ((D.unary a).integralClassCount (hu a) i z) = 0
  rw [hzero, map_zero]

/-- The original integral count of a retained slot, specialized by the same character. -/
abbrev retainedBinaryLaurentCount (a : A) (i j z : Fin 4)
    (h : trinePearlDegree i + trinePearlDegree j ≤ 4) : k[T;T⁻¹] :=
  weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
    (D.retainedBinaryClassCount hf a i j z h)

/-- The geometric mixed identity can be stated using only retained finite fibres. -/
def RetainedMixedBinaryLeibnizAt (a : A) (i j : Fin 4)
    (h : trinePearlDegree i + trinePearlDegree j ≤ 4) : Prop :=
  ∀ z, (∑ l, D.retainedBinaryLaurentCount hf β a i j l h * D.unaryLaurentCount hu β a l z) =
    (∑ l, if hl : trinePearlDegree l + trinePearlDegree j ≤ 4 then
      D.unaryLaurentCount hu β (D.left a) i l * D.retainedBinaryLaurentCount hf β a l j z hl
      else 0) +
    ∑ l, if hl : trinePearlDegree i + trinePearlDegree l ≤ 4 then
      D.unaryLaurentCount hu β (D.right a) j l * D.retainedBinaryLaurentCount hf β a i l z hl
      else 0

/-- At the required input pairs, any extension of the retained binary table
gives the same full Leibniz equality. Unary index support kills the omitted terms. -/
theorem retainedMixedBinaryLeibnizAt_iff_of_agrees (hIndex : D.UnaryIndex) (a : A)
    (i j : Fin 4) (hBound : trinePearlDegree i + trinePearlDegree j + 1 ≤ 4)
    (m : Fin 4 → Fin 4 → Fin 4 → k[T;T⁻¹])
    (hm : ∀ i' j' z (h : trinePearlDegree i' + trinePearlDegree j' ≤ 4),
      m i' j' z = D.retainedBinaryLaurentCount hf β a i' j' z h) :
    D.RetainedMixedBinaryLeibnizAt hu hf β a i j (by omega) ↔
      CountedMixedBinaryLeibnizAt (D.unaryLaurentCount hu β (D.left a))
        (D.unaryLaurentCount hu β (D.right a)) (D.unaryLaurentCount hu β a) m i j := by
  have hLeft (l z : Fin 4) :
      (if hl : trinePearlDegree l + trinePearlDegree j ≤ 4 then
        D.unaryLaurentCount hu β (D.left a) i l * D.retainedBinaryLaurentCount hf β a l j z hl
        else 0) = D.unaryLaurentCount hu β (D.left a) i l * m l j z := by
    by_cases hl : trinePearlDegree l + trinePearlDegree j ≤ 4
    · rw [dite_eq_left hl, hm l j z hl]
    · have hDegree : trinePearlDegree i + 1 < trinePearlDegree l := by omega
      rw [dite_eq_right hl, D.unaryLaurentCount_eq_zero_of_degree hu β hIndex _ _ _ hDegree, zero_mul]
  have hRight (l z : Fin 4) :
      (if hl : trinePearlDegree i + trinePearlDegree l ≤ 4 then
        D.unaryLaurentCount hu β (D.right a) j l * D.retainedBinaryLaurentCount hf β a i l z hl
        else 0) = D.unaryLaurentCount hu β (D.right a) j l * m i l z := by
    by_cases hl : trinePearlDegree i + trinePearlDegree l ≤ 4
    · rw [dite_eq_left hl, hm i l z hl]
    · have hDegree : trinePearlDegree j + 1 < trinePearlDegree l := by omega
      rw [dite_eq_right hl, D.unaryLaurentCount_eq_zero_of_degree hu β hIndex _ _ _ hDegree, zero_mul]
  unfold RetainedMixedBinaryLeibnizAt CountedMixedBinaryLeibnizAt
  simp_rw [hLeft, hRight, ← hm i j _ (by omega)]

/-- The auxiliary product agrees with the original specialization on each retained fibre. -/
theorem lowBinary_binaryLaurentCount_eq (a : A) (i j z : Fin 4)
    (h : trinePearlDegree i + trinePearlDegree j ≤ 4) :
    D.lowBinary.binaryLaurentCount (D.lowBinaryFinite hf) β a i j z =
      D.retainedBinaryLaurentCount hf β a i j z h :=
  congrArg (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent)
    (D.lowBinary_integralClassCount_eq hf a i j z h)

/-- Transfer a retained geometric identity to the auxiliary product. -/
theorem lowBinary_mixedBinaryLeibnizAt (hIndex : D.UnaryIndex) (a : A) (i j : Fin 4)
    (hBound : trinePearlDegree i + trinePearlDegree j + 1 ≤ 4)
    (h : D.RetainedMixedBinaryLeibnizAt hu hf β a i j (by omega)) :
    CountedMixedBinaryLeibnizAt (D.unaryLaurentCount hu β (D.left a))
      (D.unaryLaurentCount hu β (D.right a)) (D.unaryLaurentCount hu β a)
      (D.lowBinary.binaryLaurentCount (D.lowBinaryFinite hf) β a) i j :=
  (D.retainedMixedBinaryLeibnizAt_iff_of_agrees hu hf β hIndex a i j hBound _
    (D.lowBinary_binaryLaurentCount_eq hf β a)).1 h

end JainFirst.PaperFaithful.Pearl.TrineMixedPearlData
