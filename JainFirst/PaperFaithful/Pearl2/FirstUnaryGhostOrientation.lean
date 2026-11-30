module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryGhostCharts
public import JainFirst.NativeInterface.V2.TriangleRecovery
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionRootDomain

/-!
# The two ghost orders under physical source changes

A holomorphic reparametrization preserves the three ordered flags.
Swapping the two possible nullary positions would reflect the normalized
triangle, which the native interpolation obstruction excludes.
-/

public noncomputable section

open Filter Function Metric Set
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false

private theorem no_reflection_between_collision_roots (f : DiscAutomorphism)
    (ho : f.toFun (collisionRootMark false 0) = (collisionRootMark true 0 : ℂ))
    (hi : f.toFun (collisionRootMark false 2) = (collisionRootMark true 1 : ℂ))
    (hn : f.toFun (collisionRootMark false 1) = (collisionRootMark true 2 : ℂ)) : False := by
  let r := orderedCollisionRootGauge false
  let s := orderedCollisionRootGauge true
  let g := (r.symm.trans f).trans s
  have hr (j : Fin 3) : r.invFun (normalizedTriangle.puncture j) = (collisionRootMark false j : ℂ) := by
    rw [← orderedCollisionRootGauge_marks false j]
    exact r.inverse.1 (sphere_subset_closedBall (collisionRootMark false j).property)
  have hg (j k : Fin 3) (hjk : f.toFun (collisionRootMark false j) = (collisionRootMark true k : ℂ)) :
      Tendsto (fun _ : ℕ ↦ g.toFun (normalizedTriangle.puncture j))
        atTop (𝓝 (normalizedTriangle.puncture k)) := by
    refine tendsto_const_nhds.congr (fun _ ↦ ?_)
    change normalizedTriangle.puncture k = s.toFun (f.toFun (r.invFun (normalizedTriangle.puncture j)))
    rw [hr, hjk, orderedCollisionRootGauge_marks true k]
  exact not_tendsto_reflected_normalizedTriangle (fun _ ↦ g)
    (hg 0 0 ho) (hg 1 2 hn) (hg 2 1 hi)

/-- A holomorphic change of coordinates between the actual collision roots
preserves the cyclic position of the attaching node. -/
theorem collision_root_gauge_preserves_slot (a b : Bool) (f : DiscAutomorphism)
    (ho : f.toFun (collisionRootMark a 0) = (collisionRootMark b 0 : ℂ))
    (hi : f.toFun (collisionRootMark a (nodeSlot a).rev.succ) =
      (collisionRootMark b (nodeSlot b).rev.succ : ℂ))
    (hn : f.toFun (collisionRootMark a (nodeSlot a).succ) =
      (collisionRootMark b (nodeSlot b).succ : ℂ)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (no_reflection_between_collision_roots f ho hi hn).elim
  · have hinv {z w : discBoundary} (h : f.toFun z = (w : ℂ)) : f.invFun w = (z : ℂ) := by
      rw [← h]
      exact f.inverse.1 (sphere_subset_closedBall z.property)
    exact (no_reflection_between_collision_roots f.symm (hinv ho) (hinv hi) (hinv hn)).elim
  · rfl

/-- The cyclic slot obtained by normalizing arbitrary actual flags is
independent of the holomorphic gauge used. -/
theorem ghostFlags_collision_side_unique
    (out inp node : discBoundary) (a b : Bool) (f g : DiscAutomorphism)
    (hfo : f.toFun out = (collisionRootMark a 0 : ℂ))
    (hfi : f.toFun inp = (collisionRootMark a (nodeSlot a).rev.succ : ℂ))
    (hfn : f.toFun node = (collisionRootMark a (nodeSlot a).succ : ℂ))
    (hgo : g.toFun out = (collisionRootMark b 0 : ℂ))
    (hgi : g.toFun inp = (collisionRootMark b (nodeSlot b).rev.succ : ℂ))
    (hgn : g.toFun node = (collisionRootMark b (nodeSlot b).succ : ℂ)) : a = b := by
  have h (z w v : discBoundary) (hf : f.toFun z = (w : ℂ)) (hg : g.toFun z = (v : ℂ)) :
      (f.symm.trans g).toFun w = (v : ℂ) := by
    change g.toFun (f.invFun w) = _
    rw [← hf, f.inverse.1 (sphere_subset_closedBall z.property)]
    exact hg
  exact collision_root_gauge_preserves_slot a b (f.symm.trans g)
    (h _ _ _ hfo hgo) (h _ _ _ hfi hgi) (h _ _ _ hfn hgn)

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
