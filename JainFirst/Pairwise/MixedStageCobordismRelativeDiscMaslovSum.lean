module

public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Topology.Homotopy.Product

/-!
# The full zero-H closed Maslov change is a sum on both actual labels

The rest of the target is itself a product of simply connected round
spheres. The true two-label signed class decomposes there without an
extra representability or bubble assumption, and the full native
determinant homomorphism evaluates those same two summands.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

/-- Coordinatewise path homotopy classes identify the actual round
sphere product as simply connected, including the empty product. -/
theorem mixedStageCobordismRelativeSphereProduct_simplyConnected (D : Type) :
    SimplyConnectedSpace (D → UnitSphere) := by
  let : SimplyConnectedSpace UnitSphere := TauCeti.simplyConnectedSpace_sphere_euclideanSpace
    (n := 2) (by decide)
  apply (simply_connected_iff_unique_homotopic (D → UnitSphere)).2
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  let : Subsingleton (Path.Homotopic.Quotient x y) :=
    ⟨fun p q ↦ by
      rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
      congr 1
      funext d
      exact Subsingleton.elim _ _⟩
  exact ⟨uniqueOfSubsingleton ⟦Path.pi (fun d ↦ PathConnectedSpace.somePath (x d) (y d))⟧⟩

variable (D : Type) [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "AmbientTop" => TopCat.of Target
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ (sphereProductModel D))

variable {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))

local notation "Lower" => cobordismFixedBoundaryLower profile P'
local notation "Upper" => cobordismFixedBoundaryUpper hR rest
local notation "Labels" => stripLabels Lower Upper

variable {form : SmoothTwoForm
    (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {data : JainFirst.Floer.StripData form}
    {input output : HamiltonianChord data (cobordismFixedBoundaryLower profile P')
      (cobordismFixedBoundaryUpper hR rest)}

/-- For two actual fixed-boundary cobordism strips, the full closed
relative determinant contribution is the sum of the two literal
ordinary relative classes, without dropping the remaining factors. -/
theorem exists_mixedStageCobordismRelativeDiscMaslovSum
    (C : MixedStageCobordismRelativeSections D Labels) (u v : Strip data input output) :
    ∃ (a : DiscClass (M := Target) Lower) (b : DiscClass (M := Target) Upper),
      u.polygonClass - v.polygonClass =
        PolygonClass.disc (X := AmbientTop) Labels false a + PolygonClass.disc (X := AmbientTop) Labels true b ∧
      C.maslov (mixedStageCobordismClosedStripDifference hR profile P' rest u v) =
        C.discMaslov false a + C.discMaslov true b := by
  let : SimplyConnectedSpace (D → UnitSphere) :=
    mixedStageCobordismRelativeSphereProduct_simplyConnected D
  obtain ⟨a,b,hab⟩ := exists_mixedStageCobordism_discClass_difference hR profile P' rest u v
  refine ⟨a,b, (mixedStageCobordismClosedStripDifference_val hR profile P' rest u v).symm.trans hab, ?_⟩
  let a' : (PolygonClass.boundary (X := AmbientTop) Labels).ker :=
    ⟨PolygonClass.disc (X := AmbientTop) Labels false a, PolygonClass.boundary_disc (X := AmbientTop) Labels false a⟩
  let b' : (PolygonClass.boundary (X := AmbientTop) Labels).ker :=
    ⟨PolygonClass.disc (X := AmbientTop) Labels true b, PolygonClass.boundary_disc (X := AmbientTop) Labels true b⟩
  have hd : mixedStageCobordismClosedStripDifference hR profile P' rest u v = a' + b' := Subtype.ext hab
  rw [hd, map_add]
  exact congrArg₂ (· + ·) (C.maslov_disc false a) (C.maslov_disc true b)

end JainFirst.Pairwise
