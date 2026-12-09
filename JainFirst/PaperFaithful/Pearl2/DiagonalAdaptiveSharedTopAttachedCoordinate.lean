module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopUnaryFibre
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
public import Mathlib.Analysis.SpecialFunctions.Exp
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopUnaryFibre
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier

/-! The actual unbroken phase and finite-neck branches form the two
continuous real coordinates of the selected top fibre. -/

public noncomputable section

open Set TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "A" => sharedUnarySourceParameter sharedCommonCutoffRadius
local notation "R⁺" => Ioi (0 : ℝ)
local notation "R⁻" => Iio (0 : ℝ)
local notation "R⁰" => Ici (0 : ℝ)

private def phaseSide (i : Fin 3) : TopPhaseFibre i ≃ Bool × R⁺ where
  toFun s := (decide (axisA i < s.val), ⟨|s.val - axisA i|, abs_pos.2 (sub_ne_zero.2 s.property)⟩)
  invFun d := ⟨if d.1 then axisA i + d.2.val else axisA i - d.2.val, by
    have h : 0 < d.2.val := d.2.property
    cases d.1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith only [h]⟩
  left_inv s := by
    apply Subtype.ext
    by_cases h : axisA i < s.val
    · simp [h, abs_of_pos (sub_pos.2 h)]
    · have hs : s.val < axisA i := lt_of_le_of_ne (le_of_not_gt h) s.property
      simp [h, abs_of_neg (sub_neg.2 hs)]
  right_inv d := by
    obtain ⟨e, d⟩ := d
    have hd : 0 < d.val := d.property
    cases e
    · apply Prod.ext
      · change decide (axisA i < axisA i - d.val) = false
        exact decide_eq_false (not_lt_of_ge (by linarith only [hd]))
      · apply Subtype.ext
        change |axisA i - d.val - axisA i| = d.val
        rw [show axisA i - d.val - axisA i = -d.val by ring, abs_neg, abs_of_pos hd]
    · apply Prod.ext
      · change decide (axisA i < axisA i + d.val) = true
        exact decide_eq_true (by linarith only [hd])
      · apply Subtype.ext
        change |axisA i + d.val - axisA i| = d.val
        rw [show axisA i + d.val - axisA i = d.val by ring, abs_of_pos hd]

private def reciprocalHalf : R⁺ ≃ R⁻ where
  toFun x := ⟨-x.val⁻¹, by
    have hx : 0 < x.val := x.property
    change -(x.val⁻¹) < 0
    exact neg_lt_zero.2 (inv_pos.2 hx)⟩
  invFun x := ⟨-x.val⁻¹, by
    have hx : x.val < 0 := x.property
    change 0 < -(x.val⁻¹)
    exact neg_pos.2 (inv_neg''.2 hx)⟩
  left_inv x := Subtype.ext (by change -(-x.val⁻¹)⁻¹ = x.val; simp)
  right_inv x := Subtype.ext (by change -(-x.val⁻¹)⁻¹ = x.val; simp)

private def nonnegativeNotNegative : R⁰ ≃ {x : ℝ // ¬ x < 0} where
  toFun x := ⟨x.val, not_lt_of_ge x.property⟩
  invFun x := ⟨x.val, le_of_not_gt x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def joinedCoordinate : R⁺ ⊕ R⁰ ≃ ℝ :=
  (Equiv.sumCongr reciprocalHalf nonnegativeNotNegative).trans (Equiv.sumCompl (fun x : ℝ ↦ x < 0))

/-- The actual unbroken top configurations and both finite-neck carriers.
Length zero represents the common seam once on each physical side. -/
@[expose] def SharedTopAttachedInterior (i : Fin 3) :=
  SharedUnaryConfiguration A 3 3 i ⊕
    (Σ side : Bool, Σ L : R⁰, SharedTopNeckFibre (nodeSlot side) i L)

/-- The physical coordinate is negative reciprocal phase distance before
the seam and nonnegative neck length after it. -/
def sharedTopAttachedCoordinate (i : Fin 3) : SharedTopAttachedInterior i ≃ Bool × ℝ :=
  (Equiv.sumCongr ((sharedCommonTopUnaryEquiv i).trans (phaseSide i))
    (Equiv.sigmaEquivProdOfEquiv (fun side ↦ sharedTopNeckLengthEquiv (nodeSlot side) i))).trans
      ((Equiv.prodSumDistrib Bool R⁺ R⁰).symm.trans
        (Equiv.prodCongr (Equiv.refl Bool) joinedCoordinate))

theorem sharedTopAttachedCoordinate_phase (i : Fin 3) (u : SharedUnaryConfiguration A 3 3 i) :
    (sharedTopAttachedCoordinate i (.inl u)).2 = -(|u.phase - axisA i|)⁻¹ := by
  change -(|(sharedCommonTopUnaryEquiv i u).val - axisA i|)⁻¹ = -(|u.phase - axisA i|)⁻¹
  rfl

theorem sharedTopAttachedCoordinate_length (i : Fin 3) (side : Bool) (L : R⁰)
    (u : SharedTopNeckFibre (nodeSlot side) i L) :
    sharedTopAttachedCoordinate i (.inr ⟨side, L, u⟩) = (side, L.val) := by
  unfold sharedTopAttachedCoordinate
  rfl

def sharedTopAttachedPhase (i : Fin 3) : SharedTopAttachedInterior i ≃ TopPhaseFibre i :=
  (sharedTopAttachedCoordinate i).trans
    ((Equiv.prodCongr (Equiv.refl Bool) Real.expOrderIso.toEquiv).trans (phaseSide i).symm)

instance (i : Fin 3) : TopologicalSpace (SharedTopAttachedInterior i) :=
  TopologicalSpace.induced (sharedTopAttachedPhase i) inferInstance

def sharedTopAttachedPhaseHomeomorph (i : Fin 3) : SharedTopAttachedInterior i ≃ₜ TopPhaseFibre i :=
  (sharedTopAttachedPhase i).toHomeomorphOfIsInducing ⟨rfl⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
