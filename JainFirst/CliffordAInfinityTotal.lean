module

public import JainFirst.CliffordTotalCompletion
public import JainFirst.FloerTensor
import all JainFirst.FloerTensor

/-!
# The canonical total module of an actual parity A-infinity Hom complex

The two homogeneous summands of the existing Hom complex recover the category's own
total Hom module by addition. The resulting equivalence intertwines the off-diagonal
periodic differential with the category's actual unary operation. Thus an application
to such a Hom complex need not assume a separate chain equivalence to its total module.
-/

public noncomputable section

open CategoryTheory LinearMap

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

section Grading

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- A parity decomposition is the product of its even and odd pieces. -/
def parityPiecesEquiv (G : TauCeti.InternalGrading A M (ZMod 2)) :
    M ≃ₗ[A] G.piece 0 × G.piece 1 :=
  DirectSum.decomposeLinearEquiv G.piece ≪≫ₗ
    DFinsupp.linearEquivFunOnFintype (R := A) (M := fun p ↦ G.piece p) ≪≫ₗ
      LinearEquiv.piFinTwo A (fun p ↦ G.piece p)

private theorem parityPiecesEquiv_even (G : TauCeti.InternalGrading A M (ZMod 2))
    (x : G.piece 0) : parityPiecesEquiv G x = (x, 0) := by
  change (DirectSum.decompose G.piece (x : M) 0,
    DirectSum.decompose G.piece (x : M) 1) = (x, 0)
  apply Prod.ext
  · exact Subtype.ext (DirectSum.decompose_of_mem_same G.piece x.property)
  · exact Subtype.ext (DirectSum.decompose_of_mem_ne G.piece x.property (by decide))

private theorem parityPiecesEquiv_odd (G : TauCeti.InternalGrading A M (ZMod 2))
    (y : G.piece 1) : parityPiecesEquiv G y = (0, y) := by
  change (DirectSum.decompose G.piece (y : M) 0,
    DirectSum.decompose G.piece (y : M) 1) = (0, y)
  apply Prod.ext
  · exact Subtype.ext (DirectSum.decompose_of_mem_ne G.piece y.property (by decide))
  · exact Subtype.ext (DirectSum.decompose_of_mem_same G.piece y.property)

/-- The inverse parity decomposition adds the two actual homogeneous cochains. -/
theorem parityPiecesEquiv_symm_apply (G : TauCeti.InternalGrading A M (ZMod 2))
    (x : G.piece 0) (y : G.piece 1) :
    (parityPiecesEquiv G).symm (x, y) = (x : M) + y := by
  apply (parityPiecesEquiv G).injective
  rw [LinearEquiv.apply_symm_apply, map_add, parityPiecesEquiv_even, parityPiecesEquiv_odd]
  simp

end Grading

section Hom

variable {A O : Type} [CommRing A] [CharP A 2]
  {Q : ParityLinearQuiver A O} (C : AInfinityCategory Q)

/-- The total module of the category's actual Hom complex is its original Hom module. -/
def aInfinityTotalEquiv (X Y : O) :
    PeriodicTotal (C.homComplex X Y) ≃ₗ[A] Q.hom X Y :=
  (parityPiecesEquiv (Q.grading X Y)).symm

/-- On cochains the canonical equivalence is addition in the original Hom module. -/
theorem aInfinityTotalEquiv_apply (X Y : O) (x : (Q.grading X Y).piece 0)
    (y : (Q.grading X Y).piece 1) :
    aInfinityTotalEquiv C X Y (x, y) = (x : Q.hom X Y) + y := by
  exact parityPiecesEquiv_symm_apply (Q.grading X Y) x y

/-- The canonical total equivalence intertwines the actual periodic and unary
differentials. This discharges the total chain-equivalence law for an actual Hom complex. -/
theorem aInfinityTotalEquiv_comm (X Y : O) :
    (aInfinityTotalEquiv C X Y).toLinearMap ∘ₗ
        periodicTotalDifferential (C.homComplex X Y) =
      C.m.differential X Y ∘ₗ (aInfinityTotalEquiv C X Y).toLinearMap := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change aInfinityTotalEquiv C X Y ((C.homComplex X Y).d 1 0 y,
    (C.homComplex X Y).d 0 1 x) = C.m.differential X Y (aInfinityTotalEquiv C X Y (x, y))
  rw [aInfinityTotalEquiv_apply, aInfinityTotalEquiv_apply, map_add,
    C.homComplex_d_apply_of_eq X Y (by decide : (1 : ZMod 2) + 1 = 0),
    C.homComplex_d_apply_of_eq X Y (by decide : (0 : ZMod 2) + 1 = 1), add_comm]

/-- The comparison with the category's actual total Hom cohomology is induced by the
canonical chain equivalence, using the already proved unary square-zero equation. -/
def aInfinityTotalHomologyEquiv (X Y : O) :
    (periodicTotalDifferential (C.homComplex X Y)).homology
        (periodicTotalDifferential_sq (C.homComplex X Y)) ≃ₗ[A] C.HomCohomology X Y :=
  (aInfinityTotalEquiv C X Y).homologyEquiv
    (periodicTotalDifferential_sq (C.homComplex X Y))
    (C.differential_sq X Y) (aInfinityTotalEquiv_comm C X Y)

end Hom

end JainFirst.CliffordClosedOpen
