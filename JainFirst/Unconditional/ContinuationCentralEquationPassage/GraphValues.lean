module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Compact-local value convergence of the literal continuation graph.
The source point itself is retained, and a fixed gauge can be applied by
uniform continuity on the *same* compact source/target confinement. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

variable {X M G : Type*} [UniformSpace X] [UniformSpace M] [UniformSpace G]

/-- On a source window contained in a compact set, any continuous readout
of the literal physical graph has common compact confinement and preserves
locally uniform convergence. In particular this applies to the inverse of
the original moving graph gauge on a fixed continuation problem. -/
theorem graph_values_on_compact
    {A W : Set X} {K : Set M}
    (hA : IsCompact A) (hK : IsCompact K) (hWA : W ⊆ A)
    {T : X × M → G} (hT : Continuous T)
    {u : ℕ → X → M} {v : X → M}
    (hu : ∀ n : ℕ, MapsTo (u n) W K) (hv : MapsTo v W K)
    (hval : TendstoLocallyUniformlyOn u v atTop W) :
    IsCompact (T '' (A ×ˢ K)) ∧
    (∀ n : ℕ, MapsTo (fun z ↦ T (z,u n z)) W (T '' (A ×ˢ K))) ∧
    MapsTo (fun z ↦ T (z,v z)) W (T '' (A ×ˢ K)) ∧
    TendstoLocallyUniformlyOn (fun n z ↦ T (z,u n z)) (fun z ↦ T (z,v z)) atTop W := by
  have hG (f : X → M) (hf : MapsTo f W K) :
      MapsTo (fun z ↦ (z, f z)) W (A ×ˢ K) :=
    fun z hz ↦ ⟨hWA hz, hf hz⟩
  have hId : TendstoLocallyUniformlyOn (fun (_ : ℕ) (z : X) ↦ z) id atTop W := by
    intro U hU _ _
    exact ⟨W, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hU⟩
  have hAU := (hA.prod hK).uniformContinuousOn_of_continuous hT.continuousOn
  exact ⟨(hA.prod hK).image hT,
    fun n z hz ↦ mem_image_of_mem T (hG (u n) (hu n) hz),
    fun z hz ↦ mem_image_of_mem T (hG v hv hz),
    hAU.comp_tendstoLocallyUniformlyOn (hId.prodMk hval) (hG v hv)
      (Eventually.of_forall fun n ↦ hG (u n) (hu n))⟩

omit [UniformSpace G] in
/-- The undisplaced physical graph needs no coordinate change. -/
theorem literal_graph_values_on_compact
    {A W : Set X} {K : Set M}
    (hA : IsCompact A) (hK : IsCompact K) (hWA : W ⊆ A)
    {u : ℕ → X → M} {v : X → M}
    (hu : ∀ n : ℕ, MapsTo (u n) W K) (hv : MapsTo v W K)
    (hval : TendstoLocallyUniformlyOn u v atTop W) :
    IsCompact (A ×ˢ K) ∧
    (∀ n : ℕ, MapsTo (fun z ↦ (z,u n z)) W (A ×ˢ K)) ∧
    MapsTo (fun z ↦ (z,v z)) W (A ×ˢ K) ∧
    TendstoLocallyUniformlyOn (fun n z ↦ (z,u n z)) (fun z ↦ (z,v z)) atTop W := by
  have h := graph_values_on_compact (T := id) hA hK hWA continuous_id hu hv hval
  rw [image_id] at h
  exact h

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.graph_values_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.graph_values_on_compact

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.literal_graph_values_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.literal_graph_values_on_compact
