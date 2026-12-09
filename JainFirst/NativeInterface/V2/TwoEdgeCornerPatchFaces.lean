module

public import JainFirst.NativeInterface.V2.TwoEdgeCornerPatches
import all JainFirst.NativeInterface.V2.TwoEdgeCornerPatches
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
At either partial face the original root and sewn child cut charts reconstruct
the existing merged quadrilateral. The unsmoothed child keeps its entire
punctured triangle as the retained component region.
-/

open Complex Function Set
open scoped ComplexConjugate

public noncomputable section

namespace JainFirst.NativeInterface.V2.TwoEdgeCorner

open Floer

set_option backward.isDefEq.respectTransparency false

private theorem rootPatchImage_partial_left {O : Type} (X Y Z : Fin 3 → O)
    (u : ℝ) :
    patchImage X Y Z 0 (partialParameter 0 u) = oneNodeSewingPatchImage X Y 0 (oneNodeParameter u) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw.1, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hs := oneNodeSewingPatch_region_surface X Y 0 (p := oneNodeParameter u) hw
    have hn := (oneNodeSecondSewingPatch_geometry X Z 0).2.2.1 (oneNodeParameter 0)
      oneNodeParameter_nodal w hs
    exact ⟨w, ⟨hw, hn⟩, rfl⟩

private theorem rootPatchImage_partial_right {O : Type} (X Y Z : Fin 3 → O)
    (u : ℝ) :
    patchImage X Y Z 0 (partialParameter 1 u) = oneNodeSecondSewingPatchImage X Z 0 (oneNodeParameter u) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw.2, conj_conj w⟩
  · rintro ⟨w, hw, hwz⟩
    have hs := secondPatch_region_surface X Z 0 (p := oneNodeParameter u) hw
    have hn := oneNodeSewingPatch_nodal_region X Y 0 oneNodeParameter_nodal w hs
    change conj (conj w) = z at hwz
    rw [conj_conj] at hwz
    exact ⟨w, ⟨hn, hw⟩, hwz⟩

/-- On each open face the two sewn original patches cover the actual merged
root of the tracked contraction. -/
theorem patchImage_covers_partial_root {O : Type} (X Y Z : Fin 3 → O)
    (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) (hu : 0 < u) :
    patchImage X Y Z 0 (partialParameter sewn u) ∪ patchImage X Y Z sewn.succ (partialParameter sewn u) =
      ((partialTree hT sewn u).domain (0 : Fin 2)).surface := by
  rw [surface_eq_of_heq_domains (partialTree_arity_root hT sewn u) (partialTree_root_domain hT sewn u)]
  fin_cases sewn
  · change patchImage X Y Z 0 (partialParameter 0 u) ∪
        oneNodeSewingPatchImage X Y 1 (oneNodeParameter u) = (leftMergedDomain u).surface
    rw [rootPatchImage_partial_left X Y Z u]
    exact oneNodeSewingPatch_covers X Y (firstParameter_pos hu)
  · change patchImage X Y Z 0 (partialParameter 1 u) ∪
        oneNodeSecondSewingPatchImage X Z 1 (oneNodeParameter u) = (rightMergedDomain u).surface
    rw [rootPatchImage_partial_right X Y Z u]
    exact oneNodeSecondSewingPatch_covers X Z (firstParameter_pos hu)

/-- The complement edge's child retains its entire actual punctured region
on each partial face. -/
theorem patch_region_partial_retained_child {O : Type} (X Y Z : Fin 3 → O)
    (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) :
    {z | (partialParameter sewn u, z) ∈ (patch X Y Z sewn.rev.succ).region} =
      ((partialTree hT sewn u).domain (1 : Fin 2)).surface := by
  rw [surface_eq_of_heq_domains (partialTree_arity_child hT sewn u) (partialTree_child_domain hT sewn u)]
  apply Set.Subset.antisymm (patch_region_surface X Y Z sewn.rev.succ (partialParameter sewn u))
  intro z hz
  fin_cases sewn
  · exact (oneNodeSecondSewingPatch_geometry X Z 1).2.2.1 (oneNodeParameter 0) oneNodeParameter_nodal z hz
  · exact oneNodeSewingPatch_nodal_region X Y 1 oneNodeParameter_nodal z hz

end JainFirst.NativeInterface.V2.TwoEdgeCorner
