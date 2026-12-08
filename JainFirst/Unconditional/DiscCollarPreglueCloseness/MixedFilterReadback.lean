module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CompareCore

/-! Native convergence already gives joint sequence/point convergence.
On the unchanged source domain this is the local uniform comparison
needed by the physical core. -/

@[expose] public noncomputable section

open Filter Set Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

set_option autoImplicit false
set_option Elab.async false

theorem locallyUniformOn_of_native_mixedFilter
    {X Y ι : Type} [TopologicalSpace X] [PseudoMetricSpace Y]
    {l : Filter ι} {S : Set X} {F : ι → X → Y} {v : X → Y}
    (hv : ContinuousOn v S)
    (h : ∀ x ∈ S, Tendsto (fun p : ι × X ↦ F p.1 p.2)
      (l ×ˢ 𝓝[S] x) (𝓝 (v x))) :
    TendstoLocallyUniformlyOn F v l S := by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.2
  intro x hx
  apply tendsto_uniformity_iff_dist_tendsto_zero.2
  have h₁ : Tendsto (fun p : ι × X ↦ v p.2) (l ×ˢ 𝓝[S] x) (𝓝 (v x)) :=
    (hv x hx).tendsto.comp tendsto_snd
  simpa only [dist_self] using h₁.dist (h x hx)

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.locallyUniformOn_of_native_mixedFilter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.locallyUniformOn_of_native_mixedFilter
