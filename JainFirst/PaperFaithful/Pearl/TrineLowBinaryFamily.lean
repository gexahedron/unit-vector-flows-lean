module

public import JainFirst.PaperFaithful.Pearl.TrineBinaryPearls
import JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.ModuliCount

/-! An auxiliary trine product retains the original binary fibres whose input
degrees sum to at most four. The other fibres of this auxiliary product are empty. -/

public noncomputable section

open JainFirst.Floer JainFirst.FloerCountData

namespace JainFirst.PaperFaithful.Pearl.TrineMixedPearlData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} (D : TrineMixedPearlData A)

/-- Finiteness of the original binary fibres in the specified input degrees. -/
def LowBinaryFinite : Prop :=
  ∀ a i j z, trinePearlDegree i + trinePearlDegree j ≤ 4 →
    Finite ((D.binary a).moduli (i,j) z)

/-- The auxiliary product extended by zero above input degree four. -/
def lowBinary : TrineMixedPearlData A :=
  { D with
    binary := fun a ↦
      { moduli := fun i z ↦ if trinePearlDegree i.1 + trinePearlDegree i.2 ≤ 4 then
          (D.binary a).moduli i z else PEmpty
        relClass := fun i z u ↦
          if h : trinePearlDegree i.1 + trinePearlDegree i.2 ≤ 4 then
            (D.binary a).relClass i z (cast (ite_eq_left h) u)
          else PEmpty.elim (cast (ite_eq_right h) u) } }

@[simp] theorem lowBinary_unary : D.lowBinary.unary = D.unary := by
  unfold lowBinary
  rfl

/-- A retained fibre is the original geometric fibre. -/
theorem lowBinary_moduli_eq (a : A) (i j z : Fin 4)
    (h : trinePearlDegree i + trinePearlDegree j ≤ 4) :
    (D.lowBinary.binary a).moduli (i,j) z = (D.binary a).moduli (i,j) z := by
  exact ite_eq_left h

/-- The class of a retained configuration is its original integral class. -/
theorem lowBinary_relClass_eq (a : A) (i j z : Fin 4)
    (h : trinePearlDegree i + trinePearlDegree j ≤ 4)
    (u : (D.lowBinary.binary a).moduli (i,j) z) :
    (D.lowBinary.binary a).relClass (i,j) z u =
      (D.binary a).relClass (i,j) z (cast (D.lowBinary_moduli_eq a i j z h) u) := by
  simp only [lowBinary, dite_eq_left h]

/-- Outside the cutoff, only the auxiliary fibre is used. -/
theorem lowBinary_moduli_eq_empty (a : A) (i j z : Fin 4)
    (h : ¬trinePearlDegree i + trinePearlDegree j ≤ 4) :
    (D.lowBinary.binary a).moduli (i,j) z = PEmpty := by
  exact ite_eq_right h

/-- Finiteness of the retained original fibres suffices for the auxiliary product. -/
theorem lowBinaryFinite (hf : D.LowBinaryFinite) (a : A) :
    (D.lowBinary.binary a).FiniteFibres := by
  intro ij z
  obtain ⟨i,j⟩ := ij
  by_cases h : trinePearlDegree i + trinePearlDegree j ≤ 4
  · rw [D.lowBinary_moduli_eq a i j z h]
    exact hf a i j z h
  · rw [D.lowBinary_moduli_eq_empty a i j z h]
    infer_instance

/-- The original class count of one retained finite binary fibre. -/
def retainedBinaryClassCount (hf : D.LowBinaryFinite) (a : A) (i j z : Fin 4)
    (h : trinePearlDegree i + trinePearlDegree j ≤ 4) :
    AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology :=
  letI := hf a i j z h
  modTwoClassCount ((D.binary a).relClass (i,j) z)

/-- In scope, the auxiliary class count is the literal original class count. -/
theorem lowBinary_integralClassCount_eq (hf : D.LowBinaryFinite) (a : A) (i j z : Fin 4)
    (h : trinePearlDegree i + trinePearlDegree j ≤ 4) :
    (D.lowBinary.binary a).integralClassCount (D.lowBinaryFinite hf a) (i,j) z =
      D.retainedBinaryClassCount hf a i j z h := by
  let := hf a i j z h
  let := D.lowBinaryFinite hf a (i,j) z
  let e := Equiv.cast (D.lowBinary_moduli_eq a i j z h)
  have hc : (D.lowBinary.binary a).relClass (i,j) z = (D.binary a).relClass (i,j) z ∘ e :=
    funext (D.lowBinary_relClass_eq a i j z h)
  unfold MapFamily.integralClassCount retainedBinaryClassCount
  rw [hc]
  exact V4.modTwoClassCount_equiv e _

/-- Every out-of-scope auxiliary count is zero. -/
theorem lowBinary_integralClassCount_eq_zero (hf : D.LowBinaryFinite) (a : A) (i j z : Fin 4)
    (h : ¬trinePearlDegree i + trinePearlDegree j ≤ 4) :
    (D.lowBinary.binary a).integralClassCount (D.lowBinaryFinite hf a) (i,j) z = 0 := by
  let : IsEmpty ((D.lowBinary.binary a).moduli (i,j) z) :=
    ⟨fun u ↦ PEmpty.elim (cast (D.lowBinary_moduli_eq_empty a i j z h) u)⟩
  simp [MapFamily.integralClassCount, modTwoClassCount]

end JainFirst.PaperFaithful.Pearl.TrineMixedPearlData
