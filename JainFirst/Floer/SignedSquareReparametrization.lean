module

public import JainFirst.Floer.SignedSquareClassCore
public import JainFirst.Floer.Cards.ClassInvariant2ConeCore
public import TauCeti.Topology.UnitInterval.Contractible
import all JainFirst.Floer.SignedSquareClassCore

/-! Longitudinal reparametrization preserves the full integral labelled square class.
The comparison takes place in the contractible source square, before pushforward. -/

@[expose] public noncomputable section

open CategoryTheory Set

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Square" => ChordInterval × ChordInterval

/-- A continuous change of the longitudinal coordinate. -/
def squareLengthReparam (r : C(ChordInterval, ChordInterval)) : C(Square, Square) :=
  ⟨fun z ↦ (r z.1, z.2), (r.continuous.comp continuous_fst).prodMk continuous_snd⟩

private def squareHorizontalSide (b : Bool) : Set Square :=
  {z | z.2 = if b then 1 else 0}

private def squareHorizontalSideEquiv (b : Bool) : squareHorizontalSide b ≃ₜ ChordInterval where
  toFun := fun z ↦ z.val.1
  invFun := fun s ↦ ⟨(s, if b then 1 else 0), rfl⟩
  left_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm)
  right_inv := fun _ ↦ rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

private instance (b : Bool) : ContractibleSpace (squareHorizontalSide b) :=
  (squareHorizontalSideEquiv b).contractibleSpace

private theorem squareLengthReparam_class (r : C(ChordInterval, ChordInterval))
    (h₀ : r 0 = 0) (h₁ : r 1 = 1) :
    signedSquareClass squareHorizontalSide false true (squareLengthReparam r)
        (fun _ ↦ rfl) (fun _ ↦ rfl) =
      signedSquareClass squareHorizontalSide false true (ContinuousMap.id Square)
        (fun _ ↦ rfl) (fun _ ↦ rfl) := by
  apply polygonClass_boundary_injective_of_contractibleSpace
  simp only [signedSquareClass_boundary, signedSquareEnd, signedSquareSide,
    squareLengthReparam, ContinuousMap.coe_mk,
    ContinuousMap.id_apply, h₀, h₁]

/-- A continuous longitudinal reparametrization fixing both ends preserves the full
labelled class. No monotonicity of the reparametrization is required. -/
theorem signedSquareClass_length_reparam {Y O : Type} [TopologicalSpace Y]
    (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b)
    (r : C(ChordInterval, ChordInterval)) (h₀ : r 0 = 0) (h₁ : r 1 = 1) :
    signedSquareClass L a b (F.comp (squareLengthReparam r))
        (fun s ↦ hLower (r s)) (fun s ↦ hUpper (r s)) =
      signedSquareClass L a b F hLower hUpper := by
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
    (squareLengthReparam_class r h₀ h₁)
  rw [signedSquareClass_map, signedSquareClass_map] at h
  exact h

end JainFirst.Floer
