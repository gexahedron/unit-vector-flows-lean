module

public import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# Both relative labels contribute to the full-product geometric Maslov index

The ambient product is simply connected, including when there are no remaining
sphere factors.  Every closed labelled class therefore has two ordinary
relative summands.  The same native tangent determinant character evaluates
those summands with their original signs; no holomorphic representatives or
projected trace-only index are assumed.
-/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCollaredMaslov

open Floer _root_.JainFirst.Pairwise GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "AmbientTop" => TopCat.of Target

/-- Full-product decomposition of a closed labelled class together with
its actual native determinant winding.  Both boundary labels remain distinct. -/
theorem exists_fullProduct_closed_discMaslovSum
    (L : Bool → Set Target) (C : MixedStageCobordismRelativeSections D L)
    (B : (PolygonClass.boundary (X := AmbientTop) L).ker) (y : Target) :
    ∃ (a : DiscClass (M := Target) (L false))
      (b : DiscClass (M := Target) (L true)),
      B.val = PolygonClass.disc (X := AmbientTop) L false a +
        PolygonClass.disc (X := AmbientTop) L true b ∧
      C.maslov B = C.discMaslov false a + C.discMaslov true b := by
  let : SimplyConnectedSpace UnitSphere :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let : SimplyConnectedSpace (D → UnitSphere) :=
    mixedStageCobordismRelativeSphereProduct_simplyConnected D
  let : SimplyConnectedSpace Target := by
    change SimplyConnectedSpace ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere))
    infer_instance
  obtain ⟨q, hq⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := AmbientTop) L y false B.val B.property
  have hab : B.val = PolygonClass.disc (X := AmbientTop) L false (q false) +
      PolygonClass.disc (X := AmbientTop) L true (q true) :=
    hq.trans ((Fintype.sum_bool _).trans (add_comm _ _))
  let a' : (PolygonClass.boundary (X := AmbientTop) L).ker :=
    ⟨PolygonClass.disc (X := AmbientTop) L false (q false),
      PolygonClass.boundary_disc (X := AmbientTop) L false (q false)⟩
  let b' : (PolygonClass.boundary (X := AmbientTop) L).ker :=
    ⟨PolygonClass.disc (X := AmbientTop) L true (q true),
      PolygonClass.boundary_disc (X := AmbientTop) L true (q true)⟩
  have hB : B = a' + b' := Subtype.ext hab
  refine ⟨q false, q true, hab, ?_⟩
  rw [hB, map_add]
  exact congrArg₂ (· + ·) (C.maslov_disc false (q false))
    (C.maslov_disc true (q true))

end JainFirst.Unconditional.ContinuationCollaredMaslov
