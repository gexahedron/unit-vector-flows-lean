module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
public import JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
import all JainFirst.EquatorDisc
import all JainFirst.EquatorTorusDisc

/-! Read the pushed-forward integral class as the actual designated
hemisphere of the new moving factor, and transport the original compact-open
marked quotient and its evaluation. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000

local notation "Iπ" => sphereProductModel (Fin 3)
local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "β" => roundTorusMovingHemisphereDiscClass
local notation "φ" => roundTorusMovingHemisphereDiscPermutation
local notation "mem" => roundTorusMovingHemisphereDiscPermutation_mem
local notation:max "βN(" j ")" => Torus.hemisphere ((j : Fin 3), false)

/-- The actual standard inner hemisphere is independent of the numbering
of its constant factors. -/
private theorem standard_apply (k : Fin 3) (a : Fin 3 → Circle) (z : ℂ) (j : Fin 3) :
    (Torus.standardDisc (k, false) a).val z j =
      OnePoint.homeomorphSphere ((if j = k then (a j : ℂ) * z else (a j : ℂ)) : OnePoint ℂ) := by
  change (potentialSphereCoordinates (Fin 3)).symm
    ((EquatorTorusDisc.standardThrough (k, false) a).map z) j = _
  rw [potentialSphereCoordinates_symm_apply]
  apply congrArg OnePoint.homeomorphSphere
  by_cases hj : j = k
  · simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_true, hj,
      EquatorDisc.standard_apply, hemisphereChart, OnePoint.affineChart_symm_apply]
    rw [ite_eq_right (by decide : ¬ false = true)]
  · simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_eq_right hj, EquatorDisc.const]

private theorem disc_ext {u w : Disc Iπ T} (h : u.toFun = w.toFun) : u = w := by
  cases u
  cases w
  cases h
  rfl

/-- In particular, the relative homology map takes the original class to
`Torus.hemisphere (σ 0, false)`, with no class identification assumed. -/
theorem roundTorusMovingHemisphereDiscPermutation_class (σ : Equiv.Perm (Fin 3)) :
    roundDiscHamiltonianTransportClass (φ σ) (mem σ) β = βN(σ 0) := by
  let a : Fin 3 → Circle := fun _ ↦ 1
  let u := (Torus.standardDisc (0, false) a).val
  let w := (Torus.standardDisc (σ 0, false) a).val
  have hu : u.relClass = β := Torus.standardDisc_class (0, false) a
  have hw : w.relClass = βN(σ 0) := Torus.standardDisc_class (σ 0, false) a
  have h : u.mapDiffeomorph (φ σ) (fun x ↦ (mem σ x).1) = w := by
    apply disc_ext
    funext z j
    change (φ σ) (u z) j = w z j
    rw [roundTorusMovingHemisphereDiscPermutation_apply]
    change (Torus.standardDisc (0, false) a).val z (σ.symm j) =
      (Torus.standardDisc (σ 0, false) a).val z j
    simp only [standard_apply, Equiv.symm_apply_eq, a]
  rw [← hu, ← target_class (φ σ) (mem σ), h]
  exact hw

/-- The exact marked quotient of the genuinely new indexed hemisphere. -/
def roundTorusMovingHemisphereDiscPermutationQuotient (σ : Equiv.Perm (Fin 3)) :
    DiscModuli (L := T) J₀ 1 β ≃ₜ DiscModuli (L := T) J₀ 1 βN(σ 0) :=
  roundDiscHamiltonianTransportMarkedHomeomorph (φ σ) (mem σ)
    (roundTorusMovingHemisphereDiscPermutation_pullback σ)
    (roundTorusMovingHemisphereDiscPermutation_class σ)

/-- The descended map respects the literal marked evaluation point. -/
theorem roundTorusMovingHemisphereDiscPermutationQuotient_eval (σ : Equiv.Perm (Fin 3))
    (x : DiscModuli (L := T) J₀ 1 β) :
    DiscModuli.eval 0 (roundTorusMovingHemisphereDiscPermutationQuotient σ x) =
      roundTorusMovingHemisphereDiscPermutationPoint σ (DiscModuli.eval 0 x) := by
  apply Subtype.ext
  exact roundDiscHamiltonianTransportMarkedHomeomorph_eval (φ σ) (mem σ)
    (roundTorusMovingHemisphereDiscPermutation_pullback σ)
    (roundTorusMovingHemisphereDiscPermutation_class σ) 0 x

end JainFirst.NativeInterface.V2
