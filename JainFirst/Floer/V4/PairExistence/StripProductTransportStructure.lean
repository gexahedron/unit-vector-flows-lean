module

public import JainFirst.Floer.V4.PairExistence.StripProductTransport
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual round principal structure in the spatial rotations

In the rotation frame the round complex structure is constant, with its
exact value at the fixed frame origin. The frame also preserves the native
product norm.
-/

public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4.StripProductTransport

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] {u : C(ChordInterval × ChordInterval, D → UnitSphere)}
  (T : StripProductTransport u)

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "J₀" => potentialProductStructure D
local notation "origin" => (u (stripTransportMidpoint, stripTransportMidpoint))

/-- The fixed product structure on the original model in this frame. -/
def modelStructure : Fibre →L[ℝ] Fibre :=
  (tangentSpaceCastModel Iₛ origin).toContinuousLinearMap.comp
    (((J₀).toEndomorphism origin).comp (tangentSpaceCastModel Iₛ origin).symm.toContinuousLinearMap)

/-- The derivative of the actual compactified round rotation intertwines
the fixed model structure with the round structure at every actual point. -/
theorem tangentFromModel_intertwines (q : Sq) (v : Fibre) :
    T.tangentFromModel q (modelStructure (u := u) v) =
      (J₀).toEndomorphism (u q) (T.tangentFromModel q v) := by
  let R := TiltedTorus.productRotation (T.rotations q)
  let a := (tangentSpaceCastModel Iₛ origin).symm v
  let h := mfderiv Iₛ Iₛ R origin
  have hp := T.rotation_base_eq q
  have hc := ((SmoothAlmostComplexStructure.eq_pullback_iff R J₀).1
    (TiltedTorus.pullback_productRotation_J₀ (T.rotations q)).symm) origin a
  rw [T.tangentFromModel_apply, T.tangentFromModel_apply]
  change (h ((J₀).toEndomorphism origin a) : Fibre) =
    (J₀).toEndomorphism (u q) (show Fibre from h a)
  have hh := congrArg (fun x : P ↦ ((J₀).toEndomorphism x (show Fibre from h a) : Fibre)) hp
  exact hc.trans hh

/-- The actual spatial rotation frame is isometric for the native round
product model norm. -/
theorem norm_tangentFromModel (q : Sq) (v : Fibre) :
    ‖tangentSpaceCastModel Iₛ (u q) (T.tangentFromModel q v)‖ = ‖v‖ := by
  rw [T.tangentFromModel_apply]
  let a := (tangentSpaceCastModel Iₛ origin).symm v
  let R := TiltedTorus.productRotation (T.rotations q)
  let y : Fibre := mfderiv Iₛ Iₛ R origin a
  change ‖y‖ = ‖v‖
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro d _
  apply Subtype.ext
  change ‖y d‖ = ‖v d‖
  have hd : y d = (mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation (T.rotations q d))
      (origin d) (a d) : EuclideanSpace ℝ (Fin 2)) :=
    TiltedTorus.mfderiv_productRotation (T.rotations q) origin a d
  rw [hd]
  exact norm_cast_mfderiv_sphereRotation (T.rotations q d) (origin d) (a d)

end JainFirst.Floer.V4.StripProductTransport
