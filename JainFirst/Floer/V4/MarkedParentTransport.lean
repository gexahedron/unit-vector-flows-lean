module

public import JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon

/-! Change the parent representatives of a component limit by actual marked gauges. -/

open Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

/-- Ordered parent coordinate changes preserve the full component limit,
including the same side-label condition. -/
theorem ComponentLimit.change_marked_parents {O : Type} {n m : ℕ}
    {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
    {ds es : ℕ → PolygonDomain (n + 1)} {d : PolygonDomain (m + 1)}
    {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}
    (h : ComponentLimit X Y ds d φ π) (A : ℕ → DiscAutomorphism)
    (hp : ∀ k i, (A k).toFun ((ds k).puncture i) = (es k).puncture i)
    (hs : ∀ k i, MapsTo (A k).toFun ((ds k).side i) ((es k).side i)) :
    ComponentLimit X Y es d (fun k ↦ (φ k).trans (A k)) π := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro i
    apply (h.2.2.1 i).congr
    intro k
    change (φ k).invFun ((ds k).puncture i) =
      (φ k).invFun ((A k).invFun ((es k).puncture i))
    rw [(A k).inv_puncture (hp k) i]
  · intro i z hz
    filter_upwards [h.2.2.2 i z hz] with k hk
    obtain ⟨j, hj, hlabel⟩ := hk
    exact ⟨j, hs k j hj, hlabel⟩

end JainFirst.Floer.V4
