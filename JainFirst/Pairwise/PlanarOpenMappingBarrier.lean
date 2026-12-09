module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Topology.Connected.Clopen

/-!
# The planar image barrier from Mathlib's open mapping theorem

The compact set may contain endpoint values absent from the actual strip
image, provided those additional values avoid the target region. This is
the precise form needed for compactified native strips.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise.PlanarBarrier

/-- A nonempty proper fibre of a continuous map from a preconnected space
contains a point at which the map is not locally constant. -/
theorem exists_nonconstant_germ_on_fiber
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) {c : ℂ}
    (hc : c ∈ range f) (hn : ∃ z, f z ≠ c) :
    ∃ z, f z = c ∧ ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
  by_contra h
  push Not at h
  have ho : IsOpen (f ⁻¹' {c}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hzc : f z = c := hz
    filter_upwards [h z hzc] with w hw
    change f w = c
    exact hw.trans hzc
  have hclosed : IsClosed (f ⁻¹' {c}) := isClosed_singleton.preimage hf
  have hne : (f ⁻¹' {c}).Nonempty := by
    obtain ⟨z, hz⟩ := hc
    exact ⟨z, hz⟩
  have he : f ⁻¹' {c} = univ := (show IsClopen (f ⁻¹' {c}) from ⟨hclosed, ho⟩).eq_univ hne
  obtain ⟨z, hz⟩ := hn
  have : z ∈ f ⁻¹' {c} := by rw [he]; trivial
  exact hz this

/-- Holomorphicity along a proper fibre makes its value interior to the
range. This is a direct use of the existing local open mapping theorem. -/
theorem range_mem_nhds_of_analytic_fiber
    {f : ℂ → ℂ} (hf : Continuous f) {c : ℂ}
    (hc : c ∈ range f) (hn : ∃ z, f z ≠ c)
    (ha : ∀ z, f z = c → AnalyticAt ℂ f z) :
    range f ∈ 𝓝 c := by
  obtain ⟨z, hzc, hnz⟩ := exists_nonconstant_germ_on_fiber hf hc hn
  have hm := (ha z hzc).eventually_constant_or_nhds_le_map_nhds.resolve_left hnz
  have hr : range f ∈ map f (𝓝 z) := by
    simpa only [image_univ] using image_mem_map (m := f) (univ_mem : univ ∈ 𝓝 z)
  simpa only [hzc] using hm hr

/-- The same local open mapping argument on an actual connected open source.
This also handles target values lying on the projected boundary rays. -/
theorem image_mem_nhds_of_analytic_fiber_on
    {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hconn : IsPreconnected O)
    (hf : ContinuousOn f O) {c : ℂ}
    (hc : c ∈ f '' O) (hn : ∃ z ∈ O, f z ≠ c)
    (ha : ∀ z ∈ O, f z = c → AnalyticAt ℂ f z) :
    f '' O ∈ 𝓝 c := by
  let : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hconn
  have hfc : Continuous (fun z : O ↦ f z) := continuousOn_iff_continuous_domRestrict.mp hf
  have hc' : c ∈ range (fun z : O ↦ f z) := by
    obtain ⟨z, hz, he⟩ := hc
    exact ⟨⟨z, hz⟩, he⟩
  have hn' : ∃ z : O, f z ≠ c := by
    obtain ⟨z, hz, he⟩ := hn
    exact ⟨⟨z, hz⟩, he⟩
  obtain ⟨z, hzc, hnz⟩ := exists_nonconstant_germ_on_fiber hfc hc' hn'
  have hnc : ¬ ∀ᶠ w in 𝓝 (z : ℂ), f w = f z := by
    intro h
    exact hnz (continuous_subtype_val.continuousAt.eventually h)
  have hm := (ha z z.property hzc).eventually_constant_or_nhds_le_map_nhds.resolve_left hnc
  have hi : f '' O ∈ map f (𝓝 (z : ℂ)) := image_mem_map (hO.mem_nhds z.property)
  simpa only [hzc] using hm hi

/-- A connected target region met by a compactified holomorphic image is
entirely contained in that compact image. Endpoint values may be added to
the image but must lie outside the region. -/
theorem connected_region_subset_compact_image
    {f : ℂ → ℂ} {K U : Set ℂ}
    (hf : Continuous f) (hK : IsCompact K) (hrange : range f ⊆ K)
    (hU : IsPreconnected U)
    (hrealize : ∀ c ∈ K, c ∈ U → c ∈ range f)
    (hout : ∃ z, f z ∉ U)
    (ha : ∀ z, f z ∈ U → AnalyticAt ℂ f z)
    (hmeet : (K ∩ U).Nonempty) : U ⊆ K := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hclosed : IsClosed (Subtype.val ⁻¹' K : Set U) :=
    hK.isClosed.preimage continuous_subtype_val
  have hopen : IsOpen (Subtype.val ⁻¹' K : Set U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro c hc
    have hr := hrealize c hc c.property
    have hn : ∃ z, f z ≠ (c : ℂ) := by
      obtain ⟨z, hz⟩ := hout
      exact ⟨z, fun he => hz (he ▸ c.property)⟩
    have ha' : ∀ z, f z = (c : ℂ) → AnalyticAt ℂ f z := by
      intro z hz
      exact ha z (hz ▸ c.property)
    have hnK : K ∈ 𝓝 (c : ℂ) :=
      mem_of_superset (range_mem_nhds_of_analytic_fiber hf hr hn ha') hrange
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds hnK
  have hne : (Subtype.val ⁻¹' K : Set U).Nonempty := by
    obtain ⟨c, hcK, hcU⟩ := hmeet
    exact ⟨⟨c, hcU⟩, hcK⟩
  have he : (Subtype.val ⁻¹' K : Set U) = univ :=
    (show IsClopen (Subtype.val ⁻¹' K : Set U) from ⟨hclosed, hopen⟩).eq_univ hne
  intro c hc
  have : (⟨c, hc⟩ : U) ∈ (Subtype.val ⁻¹' K : Set U) := by rw [he]; trivial
  exact this

/-- An unbounded connected target component avoided by the boundary and
the asymptotic values cannot be entered by the strip. -/
theorem unbounded_region_avoided
    {f : ℂ → ℂ} {K U : Set ℂ}
    (hf : Continuous f) (hK : IsCompact K) (hrange : range f ⊆ K)
    (hU : IsPreconnected U) (hunbounded : ¬ Bornology.IsBounded U)
    (hrealize : ∀ c ∈ K, c ∈ U → c ∈ range f)
    (hout : ∃ z, f z ∉ U)
    (ha : ∀ z, f z ∈ U → AnalyticAt ℂ f z) :
    ∀ z, f z ∉ U := by
  intro z hz
  have hsub := connected_region_subset_compact_image hf hK hrange hU
    hrealize hout ha ⟨f z, hrange ⟨z, rfl⟩, hz⟩
  exact hunbounded (hK.isBounded.subset hsub)

end JainFirst.Pairwise.PlanarBarrier
