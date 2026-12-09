module

public import JainFirst.TrineTopologicalCore
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-! The unchanged ambient three-sphere two-form, independent of the regular-level atlas. -/

@[expose] public noncomputable section

open TauCeti
open scoped Manifold

namespace JainFirst

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The area form on the three sphere factors. -/
def trineProductForm : SmoothTwoForm I₃ TrineProduct :=
  sphereAreaForm.prod (sphereAreaForm.prod sphereAreaForm)

end JainFirst
