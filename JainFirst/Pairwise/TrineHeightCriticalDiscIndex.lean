module

public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessDisc
public import JainFirst.Pairwise.TrineNativeDeterminantMaslov
import all JainFirst.Pairwise.TrineNativeAreaRestrictions
import all JainFirst.J0TriangleDiscCompactness

/-!
# The geometric Maslov index of the actual critical disc

The original integral relative class of a disc on either physical boundary
label determines a closed labelled class. Its determinant Maslov pairing
has the same normalization as the full spatial strip index. The area of
the actual disc is pi times that integer. Thus a physical first disc at
the critical energy has Maslov index two, on its original integral class.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "A" => TopCat.of TrineProduct
local notation "L" => stripLabels globalTrine globalEquators

/-- The literal disc class, included in the original labelled class group.
It has zero complete end chain. -/
def trineNativeBoundaryClosedClass (upper : Bool)
    (B : DiscClass (if upper then globalEquators else globalTrine)) :
    (PolygonClass.boundary (X := A) L).ker := by
  cases upper with
  | false =>
      refine ⟨PolygonClass.disc (X := A) L false B, ?_⟩
      change PolygonClass.boundary (X := A) L (PolygonClass.disc (X := A) L false B) = 0
      exact PolygonClass.boundary_disc (X := A) L false B
  | true =>
      refine ⟨PolygonClass.disc (X := A) L true B, ?_⟩
      change PolygonClass.boundary (X := A) L (PolygonClass.disc (X := A) L true B) = 0
      exact PolygonClass.boundary_disc (X := A) L true B

@[simp] theorem trineNativeBoundaryClosedClass_false_val (B : DiscClass globalTrine) :
    (trineNativeBoundaryClosedClass false B).val =
      PolygonClass.disc (X := A) L false B := rfl

@[simp] theorem trineNativeBoundaryClosedClass_true_val (B : DiscClass globalEquators) :
    (trineNativeBoundaryClosedClass true B).val =
      PolygonClass.disc (X := A) L true B := rfl

/-- The geometric determinant pairing on the original boundary-disc class. -/
def trineNativeBoundaryMaslov (upper : Bool)
    (B : DiscClass (if upper then globalEquators else globalTrine)) : ℤ :=
  trineNativeClosedDeterminantMaslov (trineNativeBoundaryClosedClass upper B)

/-- On the trine boundary this is the original relative Maslov homomorphism. -/
theorem trineNativeBoundaryMaslov_trine (B : DiscClass globalTrine) :
    trineNativeBoundaryMaslov false B = trineRelativeMaslov B := by
  have h := trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov
    (trineNativeBoundaryClosedClass false B)
  change trineNativeClassArea (PolygonClass.disc (X := A) L false B) =
    Real.pi * (trineNativeBoundaryMaslov false B : ℝ) at h
  rw [trineNativeClassArea_disc_trine, trineRelativeArea_eq_pi_mul_maslov] at h
  exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero h).symm

/-- Actual source integration agrees with labelled area on either boundary. -/
theorem trineNativeBoundaryDisc_area_eq_labelledArea (upper : Bool)
    (d : Disc triangleModel (if upper then globalEquators else globalTrine)) :
    d.area trineProductForm =
      trineNativeClassArea (trineNativeBoundaryClosedClass upper d.relClass).val := by
  cases upper with
  | false =>
      exact (j0R4_triangleDisc_area_eq_relativeArea d).trans
        (trineNativeClassArea_disc_trine d.relClass).symm
  | true =>
      exact (globalEquatorDisc_area_eq_nativeRelativeArea d).trans
        (trineNativeClassArea_disc_equator d.relClass).symm

/-- Area and the actual closed determinant pairing have the same normalization
on the original disc, without any holomorphicity or product-structure premise. -/
theorem trineNativeBoundaryDisc_area_eq_pi_mul_maslov (upper : Bool)
    (d : Disc triangleModel (if upper then globalEquators else globalTrine)) :
    d.area trineProductForm = Real.pi * (trineNativeBoundaryMaslov upper d.relClass : ℝ) :=
  (trineNativeBoundaryDisc_area_eq_labelledArea upper d).trans
    (trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov
      (trineNativeBoundaryClosedClass upper d.relClass))

/-- The original determinant index of a boundary class is even. -/
theorem trineNativeBoundaryMaslov_even (upper : Bool)
    (B : DiscClass (if upper then globalEquators else globalTrine)) :
    (2 : ℤ) ∣ trineNativeBoundaryMaslov upper B :=
  trineNativeClosedDeterminantMaslov_even (trineNativeBoundaryClosedClass upper B)

/-- Every actual nonconstant tame boundary disc contributes at least two
to the geometric index in the native strip normalization. -/
theorem trineNativeBoundaryDisc_two_le_maslov (upper : Bool)
    {Q : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hQ : trineProductForm.Tames Q)
    (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine) Q)
    (hd : d.val.Nonconstant) :
    2 ≤ trineNativeBoundaryMaslov upper d.val.relClass := by
  have h := nativeTrineLabelTame_two_pi_le_disc_area upper hQ d hd
  rw [trineNativeBoundaryDisc_area_eq_pi_mul_maslov] at h
  have hr : (2 : ℝ) ≤ (trineNativeBoundaryMaslov upper d.val.relClass : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hr

/-- An actual disc has area `2π` exactly when its original geometric
Maslov index is two. -/
theorem trineNativeBoundaryDisc_area_eq_two_pi_iff (upper : Bool)
    (d : Disc triangleModel (if upper then globalEquators else globalTrine)) :
    d.area trineProductForm = 2 * Real.pi ↔
      trineNativeBoundaryMaslov upper d.relClass = 2 := by
  rw [trineNativeBoundaryDisc_area_eq_pi_mul_maslov]
  constructor
  · intro h
    have hr : (trineNativeBoundaryMaslov upper d.relClass : ℝ) = 2 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hr
  · intro h
    rw [h]
    norm_num
    ring

/-- The selected critical branch produces the same physical disc witness
and its actual original Maslov-two class. No class-conservation or gluing
premise is used. -/
theorem TrineHeightCriticalBoundaryProfile.exists_physicalFirstDisc_maslovTwo
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u) :
    ∃ (upper : Bool)
      (w : PhysicalFirstBubbleWitness
        (fun n ↦ (u (P.subsequence n)).longitudinalShift (P.shift n))
        trineSpatialInclusion upper P.point (2 * Real.pi)),
      P.point.im = (if upper then 1 else 0) ∧
      ∃ d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
          (D.complexStructure.freezeSmooth (if upper then 1 else 0)),
        w.component = Sum.inr d ∧ d.val.Nonconstant ∧
        d.val.area trineProductForm = 2 * Real.pi ∧
        trineNativeBoundaryMaslov upper d.val.relClass = 2 := by
  obtain ⟨upper, w, hPoint, d, hDisc, hNonconstant, hArea⟩ := P.exists_physicalFirstDisc
  exact ⟨upper, w, hPoint, d, hDisc, hNonconstant, hArea,
    (trineNativeBoundaryDisc_area_eq_two_pi_iff upper d.val).mp hArea⟩

end JainFirst.Pairwise.TrineAmbient
