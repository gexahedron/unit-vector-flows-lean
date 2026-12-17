module

public import JainFirst.Pairwise.PlanarOpenMappingBarrier
public import JainFirst.Floer.StripParameterTopology
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripParameterInverse

/-!
# The planar image barrier for native compactified strips

The compact image and the realization of its interior values are constructed
from the project's actual `stripMap`, `stripParameter`, and inverse. No
compactness or image-realization field is assumed.
-/

@[expose] public noncomputable section

open Set
open scoped Topology

namespace JainFirst.Pairwise.NativePlanarBarrier

open Floer

/-- The native strip projection, extended across its horizontal sides by
its actual clamping convention. -/
def complexStripMap (u : C(ChordInterval × ChordInterval, ℂ)) (z : ℂ) : ℂ :=
  stripMap u (z.re, z.im)

theorem continuous_complexStripMap (u : C(ChordInterval × ChordInterval, ℂ)) :
    Continuous (complexStripMap u) :=
  u.continuous.comp ((continuous_stripParameter.comp Complex.continuous_re).prodMk
    ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp Complex.continuous_im))

/-- Every compactified image value away from the two end faces occurs at
a finite native strip coordinate. -/
theorem realize_value_away_from_ends
    (u : C(ChordInterval × ChordInterval, ℂ)) {U : Set ℂ}
    (hstart : ∀ b, u (chordStart, b) ∉ U)
    (hfinish : ∀ b, u (chordFinish, b) ∉ U)
    {c : ℂ} (hc : c ∈ range u) (hcU : c ∈ U) :
    c ∈ range (complexStripMap u) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hc
  have ha0 : (0 : ℝ) < a := by
    by_contra hn
    have he : a = chordStart := Subtype.ext (le_antisymm (not_lt.mp hn) a.property.1)
    exact hstart b (he ▸ hcU)
  have ha1 : (a : ℝ) < 1 := by
    by_contra hn
    have he : a = chordFinish := Subtype.ext (le_antisymm a.property.2 (not_lt.mp hn))
    exact hfinish b (he ▸ hcU)
  refine ⟨⟨V4.finiteStripParameter a, b⟩, ?_⟩
  change u (stripParameter (V4.finiteStripParameter a), chordParameter b) = u (a, b)
  rw [V4.stripParameter_finiteStripParameter a ⟨ha0, ha1⟩]
  change u (a, projIcc 0 1 zero_le_one b) = u (a, b)
  rw [projIcc_val]

/-- Avoiding the two horizontal faces puts every point above the target
region inside the actual open strip. -/
theorem interior_of_mem_region
    (u : C(ChordInterval × ChordInterval, ℂ)) {U : Set ℂ}
    (hbottom : ∀ a, u (a, chordStart) ∉ U)
    (htop : ∀ a, u (a, chordFinish) ∉ U)
    {z : ℂ} (hz : complexStripMap u z ∈ U) :
    0 < z.im ∧ z.im < 1 := by
  constructor
  · by_contra hn
    have he : chordParameter z.im = chordStart := projIcc_of_le_left zero_le_one (not_lt.mp hn)
    exact hbottom (stripParameter z.re) (by simpa [complexStripMap, stripMap, he] using hz)
  · by_contra hn
    have he : chordParameter z.im = chordFinish := projIcc_of_right_le zero_le_one (not_lt.mp hn)
    exact htop (stripParameter z.re) (by simpa [complexStripMap, stripMap, he] using hz)

/-- The precise compact-image barrier for the native strip compactification.
Holomorphicity is needed only above the target region. -/
theorem connected_region_subset_image
    (u : C(ChordInterval × ChordInterval, ℂ)) {U : Set ℂ}
    (hU : IsPreconnected U)
    (hstart : ∀ b, u (chordStart, b) ∉ U)
    (hfinish : ∀ b, u (chordFinish, b) ∉ U)
    (hbottom : ∀ a, u (a, chordStart) ∉ U)
    (htop : ∀ a, u (a, chordFinish) ∉ U)
    (hhol : ∀ z, 0 < z.im → z.im < 1 → complexStripMap u z ∈ U →
      AnalyticAt ℂ (complexStripMap u) z)
    (hmeet : (range u ∩ U).Nonempty) : U ⊆ range u := by
  apply PlanarBarrier.connected_region_subset_compact_image
    (continuous_complexStripMap u) (isCompact_range u.continuous)
    (show range (complexStripMap u) ⊆ range u from fun _ ⟨z, hz⟩ ↦
      ⟨(stripParameter z.re, chordParameter z.im), hz⟩)
    hU (fun _ hc hcU ↦ realize_value_away_from_ends u hstart hfinish hc hcU)
    ?_ ?_ hmeet
  · refine ⟨0, ?_⟩
    simpa [complexStripMap, stripMap, chordParameter] using hbottom (stripParameter 0)
  · intro z hz
    obtain ⟨h0, h1⟩ := interior_of_mem_region u hbottom htop hz
    exact hhol z h0 h1 hz

/-- An unbounded connected planar region avoided by all four compactified
boundary faces is avoided by the entire native strip image. -/
theorem unbounded_region_avoided
    (u : C(ChordInterval × ChordInterval, ℂ)) {U : Set ℂ}
    (hU : IsPreconnected U) (hunbounded : ¬ Bornology.IsBounded U)
    (hstart : ∀ b, u (chordStart, b) ∉ U)
    (hfinish : ∀ b, u (chordFinish, b) ∉ U)
    (hbottom : ∀ a, u (a, chordStart) ∉ U)
    (htop : ∀ a, u (a, chordFinish) ∉ U)
    (hhol : ∀ z, 0 < z.im → z.im < 1 → complexStripMap u z ∈ U →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, u p ∉ U := by
  intro p hp
  have hsub := connected_region_subset_image u hU hstart hfinish hbottom htop hhol
    ⟨u p, ⟨p, rfl⟩, hp⟩
  exact hunbounded ((isCompact_range u.continuous).isBounded.subset hsub)

/-- The same barrier stated directly for the project's actual `stripMap`. -/
theorem stripMap_avoids_unbounded_region
    (u : C(ChordInterval × ChordInterval, ℂ)) {U : Set ℂ}
    (hU : IsPreconnected U) (hunbounded : ¬ Bornology.IsBounded U)
    (hstart : ∀ b, u (chordStart, b) ∉ U)
    (hfinish : ∀ b, u (chordFinish, b) ∉ U)
    (hbottom : ∀ a, u (a, chordStart) ∉ U)
    (htop : ∀ a, u (a, chordFinish) ∉ U)
    (hhol : ∀ z, 0 < z.im → z.im < 1 → complexStripMap u z ∈ U →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ z, stripMap u z ∉ U := by
  intro z
  exact unbounded_region_avoided u hU hunbounded hstart hfinish hbottom htop hhol
    (stripParameter z.1, chordParameter z.2)

/-- The native barrier in the ordinary complex-differentiability formulation;
Mathlib supplies analyticity on the open part above the target region. -/
theorem stripMap_avoids_unbounded_region_of_differentiableOn
    (u : C(ChordInterval × ChordInterval, ℂ)) {U : Set ℂ}
    (hopen : IsOpen U) (hU : IsPreconnected U)
    (hunbounded : ¬ Bornology.IsBounded U)
    (hstart : ∀ b, u (chordStart, b) ∉ U)
    (hfinish : ∀ b, u (chordFinish, b) ∉ U)
    (hbottom : ∀ a, u (a, chordStart) ∉ U)
    (htop : ∀ a, u (a, chordFinish) ∉ U)
    (hhol : DifferentiableOn ℂ (complexStripMap u)
      (Complex.im ⁻¹' Ioo 0 1 ∩ complexStripMap u ⁻¹' U)) :
    ∀ z, stripMap u z ∉ U := by
  apply stripMap_avoids_unbounded_region u hU hunbounded hstart hfinish hbottom htop
  intro z h0 h1 hz
  exact hhol.analyticAt
    (((isOpen_Ioo.preimage Complex.continuous_im).inter
      (hopen.preimage (continuous_complexStripMap u))).mem_nhds ⟨⟨h0, h1⟩, hz⟩)

/-- A value different from one actual asymptotic value cannot occupy the
whole open strip. This uses the native end limit, with no convergence field. -/
theorem exists_ne_on_openStrip_of_end_ne
    (u : C(ChordInterval × ChordInterval, ℂ)) {c : ℂ}
    (b : ChordInterval) (hb : (b : ℝ) ∈ Ioo 0 1)
    (hend : u (chordFinish, b) ≠ c) :
    ∃ z : ℂ, z.im ∈ Ioo 0 1 ∧ complexStripMap u z ≠ c := by
  by_contra hn
  push Not at hn
  have he : (fun s : ℝ ↦ u (stripParameter s, b)) = fun _ ↦ c := by
    funext s
    have h := hn (⟨s, b⟩ : ℂ) hb
    simpa [complexStripMap, stripMap, chordParameter] using h
  have ht := u.continuous.tendsto (chordFinish, b)
  have hl := ht.comp (stripParameter_tendsto_atTop.prodMk_nhds
    (tendsto_const_nhds (x := b)))
  change Filter.Tendsto (fun s : ℝ ↦ u (stripParameter s, b)) Filter.atTop
    (𝓝 (u (chordFinish, b))) at hl
  rw [he] at hl
  exact hend (tendsto_nhds_unique hl tendsto_const_nhds)

/-- Values of an interior holomorphic fibre are interior to the actual
compactified image, even if they lie on projected boundary rays. -/
theorem image_mem_nhds_of_interior_fiber
    (u : C(ChordInterval × ChordInterval, ℂ)) {c : ℂ}
    (b : ChordInterval) (hb : (b : ℝ) ∈ Ioo 0 1)
    (hend : u (chordFinish, b) ≠ c)
    (hc : c ∈ complexStripMap u '' (Complex.im ⁻¹' Ioo 0 1))
    (ha : ∀ z, z.im ∈ Ioo 0 1 → complexStripMap u z = c →
      AnalyticAt ℂ (complexStripMap u) z) :
    range u ∈ 𝓝 c := by
  have hconn : IsPreconnected (Complex.im ⁻¹' Ioo (0 : ℝ) 1) :=
    ((convex_Ioo (𝕜 := ℝ) 0 1).linear_preimage Complex.imLm).isPreconnected
  have hn := exists_ne_on_openStrip_of_end_ne u b hb hend
  have hi := PlanarBarrier.image_mem_nhds_of_analytic_fiber_on
    (isOpen_Ioo.preimage Complex.continuous_im) hconn
    (continuous_complexStripMap u).continuousOn hc hn ha
  apply Filter.mem_of_superset hi
  rintro _ ⟨z, _, rfl⟩
  exact ⟨(stripParameter z.re, chordParameter z.im), rfl⟩

end JainFirst.Pairwise.NativePlanarBarrier
