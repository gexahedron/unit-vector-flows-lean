module

public import JainFirst.SphereIntersection

/-! The existing graph stage carrier, shared with the native coefficient construction. -/

@[expose] public noncomputable section

open Classical

namespace JainFirst.Pairwise

variable {E : Type}

/-- Replace precisely the edges of `s` by antidiagonal spheres. -/
def edgeStage (s : Finset E) : Set (Dart E → UnitSphere) :=
  {u | ∀ e, if e ∈ s then (u (e, true) : Vec3) = -(u (e, false) : Vec3)
    else ∀ b : Bool, (u (e, b) : Vec3) 2 = 0}


end JainFirst.Pairwise
