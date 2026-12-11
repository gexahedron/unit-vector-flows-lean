module

public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compact target sets from convergence on compact source windows

A uniformly convergent sequence of continuous maps on a compact source
window has one compact target set containing every map value and every
limit value on that window. The target need not be proper or complete.

The restrictions form a convergent sequence in the space of continuous
maps. Its range together with its limit is compact, and evaluation on
the product with the compact source window gives the required target.
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace JainFirst.Unconditional.ContinuationJets

set_option autoImplicit false

/-- Uniform convergence of continuous maps on a compact source window
confines the entire sequence and its limit to one compact target set.
No properness or completeness of the target is assumed. -/
theorem exists_compact_target_of_uniform_convergence_on_compact
    {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {A : Set X} (hA : IsCompact A)
    {w : ℕ → X → Y} {v : X → Y}
    (hw : ∀ n, ContinuousOn (w n) A) (hv : ContinuousOn v A)
    (hlim : TendstoUniformlyOn w v atTop A) :
    ∃ K : Set Y, IsCompact K ∧ (∀ n, MapsTo (w n) A K) ∧ MapsTo v A K := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let f : ℕ → C(A, Y) := fun n => ⟨fun z => w n z, (hw n).domRestrict⟩
  let g : C(A, Y) := ⟨fun z => v z, hv.domRestrict⟩
  have hf : Tendsto f atTop (𝓝 g) :=
    (hv.tendsto_domRestrict_iff_tendstoUniformlyOn hw).2 hlim
  let ev : C(A, Y) × A → Y := fun p => p.1 p.2
  have hev : Continuous ev := continuous_eval
  let K : Set Y := ev '' ((insert g (range f)) ×ˢ (univ : Set A))
  refine ⟨K, (hf.isCompact_insert_range.prod isCompact_univ).image hev, ?_, ?_⟩
  · intro n z hz
    exact ⟨(f n, ⟨z, hz⟩), ⟨Or.inr ⟨n, rfl⟩, mem_univ _⟩, rfl⟩
  · intro z hz
    exact ⟨(g, ⟨z, hz⟩), ⟨Or.inl rfl, mem_univ _⟩, rfl⟩

/-- Local uniform convergence on a source set gives one compact target
containing all sequence and limit values on each compact subwindow.
This applies equally to windows meeting the boundary of a closed strip. -/
theorem exists_compact_target_of_locallyUniformlyOn
    {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {S A : Set X} (hA : IsCompact A) (hAS : A ⊆ S)
    {w : ℕ → X → Y} {v : X → Y}
    (hw : ∀ n, ContinuousOn (w n) S) (hv : ContinuousOn v S)
    (hlim : TendstoLocallyUniformlyOn w v atTop S) :
    ∃ K : Set Y, IsCompact K ∧ (∀ n, MapsTo (w n) A K) ∧ MapsTo v A K := by
  exact exists_compact_target_of_uniform_convergence_on_compact hA
    (fun n => (hw n).mono hAS) (hv.mono hAS)
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1 (hlim.mono hAS))

end JainFirst.Unconditional.ContinuationJets
