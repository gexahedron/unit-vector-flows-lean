module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Basic

/-!
# A local slice embeds openly in a continuous open quotient

A continuous local gauge preserving quotient values sends nearby points
to the slice. Its preimages prove target openness and continuity of the
inverse on every smaller open region where the slice is injective.
-/

public section

open Function Set Topology

namespace JainFirst

/-- Restrict a continuous open quotient to the injective part of a local
slice, using an actual continuous orbit-preserving gauge. -/
theorem isOpenEmbedding_local_slice {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y) (hq : Continuous q) (hqOpen : IsOpenMap q)
    {V W S : Set X} (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V)
    (gauge : X → X) (hg : ContinuousOn gauge V) (hgS : MapsTo gauge V S)
    (hOrbit : EqOn (q ∘ gauge) q V) (hId : EqOn gauge id (V ∩ S))
    (hInj : InjOn q (W ∩ S)) :
    IsOpenEmbedding (fun x : ↥(W ∩ S) ↦ q x.1) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.comp continuous_subtype_val)
  · intro a b he
    exact Subtype.ext (hInj a.2 b.2 he)
  · intro U hU
    obtain ⟨O, hO, he⟩ : ∃ O : Set X, IsOpen O ∧ (Subtype.val : ↥(W ∩ S) → X) ⁻¹' O = U :=
      isOpen_induced_iff.1 hU
    have hPre : IsOpen (V ∩ gauge ⁻¹' (W ∩ O)) := hg.isOpen_inter_preimage hV (hW.inter hO)
    have hImage : (fun x : ↥(W ∩ S) ↦ q x.1) '' U = q '' (V ∩ gauge ⁻¹' (W ∩ O)) := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hxV : x.val ∈ V := hWV x.2.1
        have hxO : x ∈ (Subtype.val : ↥(W ∩ S) → X) ⁻¹' O := by rwa [he]
        have hFixed : gauge x.val = x.val := hId ⟨hxV, x.2.2⟩
        refine ⟨x.val, ⟨hxV, ?_⟩, hxy⟩
        change gauge x.val ∈ W ∩ O
        rw [hFixed]
        exact ⟨x.2.1, hxO⟩
      · rintro ⟨x, hx, hxy⟩
        have hxg : gauge x ∈ W ∩ O := hx.2
        let z : ↥(W ∩ S) := ⟨gauge x, hxg.1, hgS hx.1⟩
        have hz : z ∈ U := by
          rw [← he]
          exact hxg.2
        exact ⟨z, hz, (hOrbit hx.1).trans hxy⟩
    change IsOpen ((fun x : ↥(W ∩ S) ↦ q x.1) '' U)
    rw [hImage]
    exact hqOpen _ hPre

end JainFirst

