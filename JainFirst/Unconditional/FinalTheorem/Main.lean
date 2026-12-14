module

public import JainFirst.GraphRelabel
public import JainFirst.CubicReduction
public import JainFirst.SphereIntersection
public import JainFirst.Unconditional.SelectedGraphIntersection.Paper

/-! Jain's first conjecture for all finite bridgeless multigraphs. -/

@[expose] public noncomputable section

namespace JainFirst

set_option autoImplicit false

universe u v

/-- Every finite bridgeless multigraph has a flow by unit vectors in real three-space. -/
theorem jainFirstConjecture : JainFirstConjecture.{u,v} := by
  apply jainFirst_of_small
  intro V E _ _ G hb
  apply G.exists_unitFlow_of_cubic hb
  intro W F _ _ H hl hc hb'
  exact H.sphereIntersection_iff.mp
    (Unconditional.SelectedGraphIntersection.graph_intersection H hl hc hb')

end JainFirst
