module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube

/-! Read the actual indexed native state line as the three exact scalar
state lines, using bounded linearity of the checked completion map. -/

public noncomputable section

open Complex Manifold TauCeti
open JainFirst.Floer
open scoped ENNReal NNReal Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 70000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "W₁" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "W₂" => RoundDiscEquatorNativeGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "c" => roundDiscEquatorNativeMap
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap

theorem roundTorusMovingHemisphereDiscIndexedMap_line (hq : 2 < q) (a : Fin 3 → Circle)
    (x v : U) (z : ℂ) (s : ℝ) :
    u hq a (x + s • v) z = ![
      m hq (a 0) ((G x).1 + s • (G v).1) z,
      c hq (a 1) ((G x).2.1 + s • (G v).2.1) z,
      c hq (a 2) ((G x).2.2 + s • (G v).2.2) z] := by
  let j : (W₁ × W₂ × W₂) → Fin 3 → UnitSphere :=
    fun v ↦ ![m hq (a 0) v.1 z, c hq (a 1) v.2.1 z, c hq (a 2) v.2.2 z]
  have he : G (x + s • v) = G x + s • G v :=
    ((G).map_add x (s • v)).trans (congrArg (fun w : W₁ × W₂ × W₂ ↦ G x + w) ((G).map_smul s v))
  change u hq a (x + s • v) z = j (G x + s • G v)
  exact (roundTorusMovingHemisphereDiscIndexedMap_apply hq a (x + s • v) z).trans (congrArg j he)

end JainFirst.NativeInterface.V2
