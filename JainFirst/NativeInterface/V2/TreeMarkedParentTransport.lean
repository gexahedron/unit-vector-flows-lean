module

public import JainFirst.Floer.V4.MarkedParentTransport
public import JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.Floer.V4.MarkedParentTransport
import all JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
Postcompose the actual component reparametrizations with a marked parent
normalization. This leaves all clusters, side labels, and relative node
maps in the same coordinates, on the same corner tree.
-/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n : ℕ} {X : Fin (n + 1) → O} {ds es : ℕ → Domain n}
  {T : DomainTree O} {φ : Fin (T.edges + 1) → ℕ → DiscAutomorphism}

private theorem markedParents_puncture_cast {n m : ℕ} (h : n = m) {d e : Domain n} (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (m + 1)) :
    f.toFun ((h ▸ d : Domain m).puncture i) = (h ▸ e : Domain m).puncture i := by
  cases h
  exact hf i

private theorem markedParents_side_cast {n m : ℕ} (h : n = m) {d e : Domain n} (f : DiscAutomorphism)
    (hf : ∀ i, MapsTo f.toFun (d.side i) (e.side i)) (i : Fin (m + 1)) :
    MapsTo f.toFun ((h ▸ d : Domain m).side i) ((h ▸ e : Domain m).side i) := by
  cases h
  exact hf i

private theorem relativeMap_postcompose (f g α : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    ((f.trans α).invFun ((g.trans α).toFun z)) = f.invFun (g.toFun z) := by
  change f.invFun (α.invFun (α.toFun (g.toFun z))) = _
  rw [α.inverse.1 (g.mapsTo_closed hz)]

/-- Changing the actual marked parents preserves the full tree limit
with all the same components, labels and relative node limits. -/
theorem TreeConformalLimit.change_marked_parents (h : TreeConformalLimit X ds T φ)
    (A : ℕ → DiscAutomorphism)
    (hp : ∀ k i, (A k).toFun ((ds k).puncture i) = (es k).puncture i)
    (hs : ∀ k i, MapsTo (A k).toFun ((ds k).side i) ((es k).side i)) :
    TreeConformalLimit X es T (fun v k ↦ (φ v k).trans (A k)) := by
  obtain ⟨hT, hAr, hC, hEdges⟩ := h
  refine ⟨hT, hAr, ?_, ?_⟩
  · intro v
    obtain ⟨r, s, hn, hm, π, hv⟩ := hC v
    exact ⟨r, s, hn, hm, π, hv.change_marked_parents A
      (fun k i ↦ markedParents_puncture_cast hn (A k) (hp k) i)
      (fun k i ↦ markedParents_side_cast hn (A k) (hs k) i)⟩
  · intro e
    refine ⟨?_, ?_⟩
    · intro K hK hS
      apply ((hEdges e).1 K hK hS).congr
      exact Eventually.of_forall fun k _ hz ↦ (relativeMap_postcompose _ _ (A k) (hS hz).1).symm
    · intro K hK hS
      apply ((hEdges e).2 K hK hS).congr
      exact Eventually.of_forall fun k _ hz ↦ (relativeMap_postcompose _ _ (A k) (hS hz).1).symm

/-- The normalized parents use the original limit witnesses postcomposed
with the actual stable normalizers. -/
theorem TreeConformalLimit.normalize_parents (h : TreeConformalLimit X ds T φ) (hn : 2 ≤ n) :
    TreeConformalLimit X (fun k ↦ (stableNormalizedDomain hn (ds k)).val) T
      (fun v k ↦ (φ v k).trans (stableNormalizer hn (ds k))) :=
  h.change_marked_parents (fun k ↦ stableNormalizer hn (ds k)) (fun k ↦ stableNormalizer_puncture hn (ds k))
    (fun k i _ hz ↦ stableNormalizer_image_side hn (ds k) i ▸ mem_image_of_mem _ hz)

end JainFirst.NativeInterface.V2
