module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Sequences

/-! A sequential criterion for embedding a subset of a compact metric space. -/

public section

open Filter Function Set Topology
open scoped Topology

namespace JainFirst

/-- A continuous injection on a subset of a compact metric space is an
embedding if no sequence approaching a removed point has images converging
to a point of its actual image. -/
theorem isEmbedding_of_isCompact_of_no_boundary_seq
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S C : Set X} {f : S → Y}
    (hC : IsCompact C) (hSC : S ⊆ C) (hf : Continuous f) (hi : Injective f)
    (hboundary : ∀ x ∈ C \ S, ∀ (a : S) (u : ℕ → S),
      Tendsto (fun k ↦ (u k : X)) atTop (𝓝 x) →
        ¬ Tendsto (f ∘ u) atTop (𝓝 (f a))) :
    IsEmbedding f := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let e := Equiv.ofInjective f hi
  let g (y : range f) : C := ⟨(e.symm y : X), hSC (e.symm y).property⟩
  have hgraph : IsClosed g.graph := by
    apply isSeqClosed_iff_isClosed.mp
    intro p w hp hw
    change ∀ k, g (p k).1 = (p k).2 at hp
    let u (k : ℕ) : S := e.symm (p k).1
    let a : S := e.symm w.1
    have hy : Tendsto (f ∘ u) atTop (𝓝 (f a)) := by
      have h := (continuous_subtype_val.tendsto w.1).comp ((continuous_fst.tendsto w).comp hw)
      simpa only [u, a, e, comp_def, Equiv.apply_ofInjective_symm] using h
    have hx : Tendsto (fun k ↦ (u k : X)) atTop (𝓝 (w.2 : X)) := by
      refine ((continuous_subtype_val.tendsto w.2).comp
        ((continuous_snd.tendsto w).comp hw)).congr fun k ↦ ?_
      exact congrArg (fun z : C ↦ (z : X)) (hp k).symm
    have hmem : (w.2 : X) ∈ S := by
      by_contra h
      exact hboundary _ ⟨w.2.property, h⟩ a u hx hy
    let b : S := ⟨(w.2 : X), hmem⟩
    have hb : Tendsto u atTop (𝓝 b) := tendsto_subtype_rng.mpr hx
    have hab : a = b := hi (tendsto_nhds_unique hy ((hf.tendsto b).comp hb))
    exact Subtype.ext (congrArg (fun z : S ↦ (z : X)) hab)
  have hg : Continuous g := continuous_of_isClosed_graph hgraph
  have hinv : Continuous e.symm := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuous_subtype_val : Continuous (Subtype.val : C → X)).comp hg
  let E : S ≃ₜ range f :=
    { toEquiv := e
      continuous_toFun := hf.subtype_mk fun a ↦ ⟨a, rfl⟩
      continuous_invFun := hinv }
  change IsEmbedding ((Subtype.val : range f → Y) ∘ E)
  exact IsEmbedding.subtypeVal.comp E.isEmbedding

end JainFirst
