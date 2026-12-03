module

public import JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.SignedSquareClassCore

/-!
# Longitudinal reversal of the signed labelled square

A continuous longitudinal map exchanging the endpoints negates the actual
signed class. In the contractible source square the boundary character is
injective; its two full chord chains and both labelled endpoint pairs reverse.
Naturality then gives the statement in any target, with the original labels.
-/

@[expose] public noncomputable section

open CategoryTheory Set

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => ChordInterval × ChordInterval

private theorem squareLengthReparam_class_neg (r : C(ChordInterval, ChordInterval))
    (h₀ : r 0 = 1) (h₁ : r 1 = 0) :
    signedSquareClass squareHorizontalSide false true (squareLengthReparam r)
        (fun _ ↦ rfl) (fun _ ↦ rfl) =
      -signedSquareClass squareHorizontalSide false true (ContinuousMap.id Square)
        (fun _ ↦ rfl) (fun _ ↦ rfl) := by
  apply polygonClass_boundary_injective_of_contractibleSpace
  simp only [map_neg, signedSquareClass_boundary, signedSquareEnd, signedSquareSide,
    squareLengthReparam, ContinuousMap.coe_mk, ContinuousMap.id_apply, h₀, h₁,
    map_sub, map_neg]
  abel

/-- Exchanging the two longitudinal ends negates the full integral labelled
class. The transverse chord paths and both labels are retained. -/
theorem signedSquareClass_length_reverse {Y O : Type} [TopologicalSpace Y]
    (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b)
    (r : C(ChordInterval, ChordInterval)) (h₀ : r 0 = 1) (h₁ : r 1 = 0) :
    signedSquareClass L a b (F.comp (squareLengthReparam r))
        (fun s ↦ hLower (r s)) (fun s ↦ hUpper (r s)) =
      -signedSquareClass L a b F hLower hUpper := by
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
    (squareLengthReparam_class_neg r h₀ h₁)
  rw [map_neg, signedSquareClass_map, signedSquareClass_map] at h
  exact h

end JainFirst.Floer
