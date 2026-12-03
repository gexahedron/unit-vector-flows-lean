module

public import JainFirst.Floer.SignedSquareReparametrization
public import JainFirst.Floer.ChordReversalChains
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.SignedSquareClassCore

/-!
# A simultaneous reversal of the two square coordinates

The half-turn preserves the orientation of the source square and exchanges
its two labelled sides. Its two full end paths also reverse. In integral
singular chains a reversed end simplex is not the negative of its forward
simplex, so an individual open square class has two explicit corrections.
Those corrections cancel in differences with the same full end paths.
-/

@[expose] public noncomputable section

open CategoryTheory Set

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Square" => ChordInterval × ChordInterval

/-- The orientation-preserving half-turn of the compact source square. -/
def squareHalfTurn : C(Square, Square) :=
  ⟨fun z ↦ (unitInterval.symm z.1, unitInterval.symm z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd)⟩

@[simp] theorem squareHalfTurn_apply (z : Square) :
    squareHalfTurn z = (unitInterval.symm z.1, unitInterval.symm z.2) := rfl

@[simp] theorem squareHalfTurn_involutive (z : Square) :
    squareHalfTurn (squareHalfTurn z) = z := by
  simp only [squareHalfTurn_apply, unitInterval.symm_symm]

/-- The boundary of a signed square is the right full chord charge minus
the left full chord charge, including their original labelled endpoints. -/
theorem signedSquareClass_boundary_charges {Y O : Type} [TopologicalSpace Y]
    (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b) :
    PolygonClass.boundary (X := TopCat.of Y) L
        (signedSquareClass L a b F hLower hUpper) =
      labelledChordEndChain L a b (signedSquareEnd F 1) (hLower 1) (hUpper 1) -
        labelledChordEndChain L a b (signedSquareEnd F 0) (hLower 0) (hUpper 0) := by
  rw [signedSquareClass_boundary]
  simp only [labelledChordEndChain, signedSquareEnd, signedSquareSide,
    ContinuousMap.coe_mk, map_sub]
  abel

private theorem squareHalfTurn_source_class :
    signedSquareClass squareHorizontalSide true false squareHalfTurn
        (fun s ↦ by simp [squareHorizontalSide])
        (fun s ↦ by simp [squareHorizontalSide]) =
      signedSquareClass squareHorizontalSide false true (ContinuousMap.id Square)
          (fun _ ↦ rfl) (fun _ ↦ rfl) +
        outputReversalClass squareHorizontalSide
          (signedSquareEnd (ContinuousMap.id Square) 0) -
        outputReversalClass squareHorizontalSide
          (signedSquareEnd (ContinuousMap.id Square) 1) := by
  have hCharge0 := labelledChordEndChain_reverse_add squareHorizontalSide false true
    (signedSquareEnd (ContinuousMap.id Square) 0) (by rfl) (by rfl)
  have hCharge1 := labelledChordEndChain_reverse_add squareHorizontalSide false true
    (signedSquareEnd (ContinuousMap.id Square) 1) (by rfl) (by rfl)
  apply polygonClass_boundary_injective_of_contractibleSpace
  rw [map_sub, map_add, ← hCharge0, ← hCharge1,
    signedSquareClass_boundary_charges, signedSquareClass_boundary_charges]
  simp only [labelledChordEndChain, signedSquareEnd, reverseChord,
    ContinuousMap.comp, Function.comp_def, ContinuousMap.coe_mk, ContinuousMap.id_apply,
    squareHalfTurn_apply, unitInterval.symm_zero, unitInterval.symm_one,
    map_sub]
  abel

/-- A source half-turn preserves orientation and exchanges the two labels,
with the exact integral-chain corrections at the two full chord ends. -/
theorem signedSquareClass_halfTurn {Y O : Type} [TopologicalSpace Y]
    (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b) :
    signedSquareClass L b a (F.comp squareHalfTurn)
        (fun s ↦ by simpa using hUpper (unitInterval.symm s))
        (fun s ↦ by simpa using hLower (unitInterval.symm s)) =
      signedSquareClass L a b F hLower hUpper +
        outputReversalClass L (signedSquareEnd F 0) -
        outputReversalClass L (signedSquareEnd F 1) := by
  let ρ : Bool → O := Bool.rec a b
  have hF (i : Bool) : MapsTo (TopCat.ofHom F) (squareHorizontalSide i) (L (ρ i)) := by
    rintro ⟨s, t⟩ ht
    cases i
    · change t = 0 at ht
      subst t
      exact hLower s
    · change t = 1 at ht
      subst t
      exact hUpper s
  have h := congrArg
    (fun c : PolygonClass (TopCat.of Square) squareHorizontalSide ↦
      PolygonClass.map squareHorizontalSide L (TopCat.ofHom F) ρ hF c)
    squareHalfTurn_source_class
  rw [map_sub, map_add, signedSquareClass_map, signedSquareClass_map,
    outputReversalClass_map, outputReversalClass_map] at h
  exact h

/-- Endpoint corrections cancel for differences of squares with the same
two literal full end paths. No constancy of either chord is required. -/
theorem signedSquareClass_halfTurn_difference {Y O : Type} [TopologicalSpace Y]
    (L : O → Set Y) (a b : O) (F K : C(Square, Y))
    (hF0 : ∀ s, F (s, 0) ∈ L a) (hF1 : ∀ s, F (s, 1) ∈ L b)
    (hK0 : ∀ s, K (s, 0) ∈ L a) (hK1 : ∀ s, K (s, 1) ∈ L b)
    (hEnd0 : signedSquareEnd F 0 = signedSquareEnd K 0)
    (hEnd1 : signedSquareEnd F 1 = signedSquareEnd K 1) :
    signedSquareClass L b a (F.comp squareHalfTurn)
        (fun s ↦ by simpa using hF1 (unitInterval.symm s))
        (fun s ↦ by simpa using hF0 (unitInterval.symm s)) -
      signedSquareClass L b a (K.comp squareHalfTurn)
        (fun s ↦ by simpa using hK1 (unitInterval.symm s))
        (fun s ↦ by simpa using hK0 (unitInterval.symm s)) =
      signedSquareClass L a b F hF0 hF1 - signedSquareClass L a b K hK0 hK1 := by
  rw [signedSquareClass_halfTurn L a b F hF0 hF1,
    signedSquareClass_halfTurn L a b K hK0 hK1, hEnd0, hEnd1]
  abel

end JainFirst.Floer
