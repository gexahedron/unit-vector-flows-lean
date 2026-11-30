module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily
public import JainFirst.PaperFaithful.Pearl2.MorseTransport
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
public import JainFirst.PaperFaithful.Pearl.UnaryPearlComplex
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.MorseCup

/-! The zero class of the selected ordinary family is the whole
Morse trajectory slice of its chosen field. Smooth conjugacy preserves
each point of the known two-trajectory calculation. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- The actual chosen field in its transported smooth Morse data is Morse–Smale. -/
theorem ordinaryMorse_isMorseSmale (d : ProjectiveDiffeomorph) :
    (cupInputField_adapted d).IsMorseSmale :=
  morseSmale_mpullback (Cup.inputField_adapted d)
    (morseSmale_mpullback rp3SymmetricField_adapted rp3SymmetricField_isMorseSmale d)
    trineShearCoordinates

/-- The two actual coordinate conjugacies identify the complete slices,
including their middle-level normalization. -/
def ordinaryMorseSliceEquiv (d : ProjectiveDiffeomorph) (i z : Fin 4) :
    (cupInputField_adapted d).morseTrajectorySlice (cupInputPoint d z) (cupInputPoint d i) ≃
      rp3SymmetricField_adapted.morseTrajectorySlice (coordinateLine z) (coordinateLine i) := by
  let e₁ : (cupInputField_adapted d).morseTrajectorySlice (cupInputPoint d z) (cupInputPoint d i) ≃
      (Cup.inputField_adapted d).morseTrajectorySlice (d.symm (coordinateLine z)) (d.symm (coordinateLine i)) := by
    simpa only [cupInputPoint, trineShearCoordinates.apply_symm_apply] using
      morseSlicePullbackEquiv (Cup.inputField_adapted d) trineShearCoordinates
        (cupInputPoint d z) (cupInputPoint d i)
  let e₂ : (Cup.inputField_adapted d).morseTrajectorySlice (d.symm (coordinateLine z)) (d.symm (coordinateLine i)) ≃
      rp3SymmetricField_adapted.morseTrajectorySlice (coordinateLine z) (coordinateLine i) := by
    simpa only [d.apply_symm_apply] using morseSlicePullbackEquiv rp3SymmetricField_adapted d
      (d.symm (coordinateLine z)) (d.symm (coordinateLine i))
  exact e₁.trans e₂

theorem pureFibre_count_zero (d : ProjectiveDiffeomorph) (i z : Fin 4) :
    (Nat.card (PureFibre d i z) : ZMod 2) = 0 := by
  by_cases h : i.val + 1 = z.val
  · let k : Fin 3 := ⟨i.val, by omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hz : k.succ = z := Fin.ext h
    let e : PureFibre d i z ≃
      (cupInputField_adapted d).morseTrajectorySlice (cupInputPoint d z) (cupInputPoint d i) :=
      ⟨Subtype.val, fun u ↦ ⟨u, h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr (e.trans (ordinaryMorseSliceEquiv d i z)), ← hi, ← hz]
    exact rp3SymmetricField_adjacentSlice_count_zero k
  · let : IsEmpty (PureFibre d i z) := ⟨fun u ↦ h u.property⟩
    simp

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

/-- No positive string enters the zero class of the ordinary unary family. -/
def zeroClassEquiv (hJ : trineProductForm.Tames J) (d : ProjectiveDiffeomorph) (i z : Fin 4) :
    {a : (ordinaryUnaryFamily J d).moduli i z // (ordinaryUnaryFamily J d).relClass i z a = 0} ≃
      PureFibre d i z where
  toFun a := by
    obtain ⟨a, h⟩ := a
    cases a with
    | inl m => exact m
    | inr p =>
      change p.2.val.relClass = 0 at h
      have hμ := p.2.val.two_mul_length_le_maslov hJ
      rw [h, map_zero] at hμ
      omega
  invFun m := ⟨Sum.inl m, rfl⟩
  left_inv a := by
    obtain ⟨a, h⟩ := a
    cases a with
    | inl _ => rfl
    | inr p =>
      change p.2.val.relClass = 0 at h
      have hμ := p.2.val.two_mul_length_le_maslov hJ
      rw [h, map_zero] at hμ
      omega
  right_inv _ := rfl

/-- The zero-class count for the exact actual ordinary unary family on
its chosen field vanishes whenever its full finite counts are formed. -/
theorem ordinaryUnary_morseParity (hJ : trineProductForm.Tames J) (d : ProjectiveDiffeomorph)
    (hfinite : (ordinaryUnaryFamily J d).FiniteFibres) (i z : Fin 4) :
    ((ordinaryUnaryFamily J d).integralClassCount hfinite i z).coeff 0 = 0 := by
  rw [Pearl.MapFamily.integralClassCount_coeff, Nat.card_congr (zeroClassEquiv hJ d i z)]
  exact pureFibre_count_zero d i z

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
