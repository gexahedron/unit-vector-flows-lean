module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationClass
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationClass
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.EquatorDisc
import all JainFirst.EquatorTorusDisc

/-! Read the active factor's transported disc in the actual opposite pole
chart, with its original oriented source. This gives the integral outer
hemisphere class and the corresponding real marked quotient. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 95000

local notation "Iπ" => sphereProductModel (Fin 3)
local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "φ" => roundTorusMovingHemisphereDiscActiveInversion
local notation "mem" => roundTorusMovingHemisphereDiscActiveInversion_mem
local notation:max "βN(" j ")" => Torus.hemisphere ((j : Fin 3), false)
local notation:max "βS(" j ")" => Torus.hemisphere ((j : Fin 3), true)

/-- Exact opposite-hemisphere class via equality of the actual standard
discs; no class transport or orientation assumption is supplied. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_class (i : Fin 3) :
    roundDiscHamiltonianTransportClass (φ i) (mem i) βN(i) = βS(i) := by
  let a : Fin 3 → Circle := fun _ ↦ 1
  let u := (Torus.standardDisc (i, false) a).val
  let w := (Torus.standardDisc (i, true) a).val
  have hu : u.relClass = βN(i) := Torus.standardDisc_class (i, false) a
  have hw : w.relClass = βS(i) := Torus.standardDisc_class (i, true) a
  have h : u.mapDiffeomorph (φ i) (fun x ↦ (mem i x).1) = w := by
    apply disc_ext
    funext z j
    change (φ i) (u z) j = w z j
    by_cases hj : j = i
    · subst j
      rw [roundTorusMovingHemisphereDiscActiveInversion_active]
      change TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation
          ((potentialSphereCoordinates (Fin 3)).symm ((EquatorTorusDisc.standardThrough (i, false) a).map z) i) =
        (potentialSphereCoordinates (Fin 3)).symm ((EquatorTorusDisc.standardThrough (i, true) a).map z) i
      rw [potentialSphereCoordinates_symm_apply, potentialSphereCoordinates_symm_apply]
      have hc (b : Bool) : (EquatorTorusDisc.standardThrough (i, b) a).map z i = (hemisphereChart b).symm z := by
        simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_true, a, inv_one,
          ite_self, EquatorDisc.standard_apply, Circle.coe_one, one_mul]
      rw [hc, hc]
      exact roundTorusMovingHemisphereDiscReciprocal_poleChart z
    · rw [roundTorusMovingHemisphereDiscActiveInversion_inactive i j _ hj]
      change (potentialSphereCoordinates (Fin 3)).symm ((EquatorTorusDisc.standardThrough (i, false) a).map z) j =
        (potentialSphereCoordinates (Fin 3)).symm ((EquatorTorusDisc.standardThrough (i, true) a).map z) j
      rw [potentialSphereCoordinates_symm_apply, potentialSphereCoordinates_symm_apply]
      simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_eq_right hj]
  rw [← hu, ← target_class (φ i) (mem i), h]
  exact hw

/-- The actual outer marked quotient of this same lower brane. -/
def roundTorusMovingHemisphereDiscActiveInversionQuotient (i : Fin 3) :
    DiscModuli (L := T) J₀ 1 βN(i) ≃ₜ DiscModuli (L := T) J₀ 1 βS(i) :=
  roundDiscHamiltonianTransportMarkedHomeomorph (φ i) (mem i)
    (roundTorusMovingHemisphereDiscActiveInversion_pullback i)
    (roundTorusMovingHemisphereDiscActiveInversion_class i)

/-- Actual ordered mark evaluation under active-factor round inversion. -/
theorem roundTorusMovingHemisphereDiscActiveInversionQuotient_eval (i : Fin 3)
    (x : DiscModuli (L := T) J₀ 1 βN(i)) :
    DiscModuli.eval 0 (roundTorusMovingHemisphereDiscActiveInversionQuotient i x) =
      roundTorusMovingHemisphereDiscActiveInversionPoint i (DiscModuli.eval 0 x) := by
  apply Subtype.ext
  exact roundDiscHamiltonianTransportMarkedHomeomorph_eval (φ i) (mem i)
    (roundTorusMovingHemisphereDiscActiveInversion_pullback i)
    (roundTorusMovingHemisphereDiscActiveInversion_class i) 0 x

end JainFirst.NativeInterface.V2
