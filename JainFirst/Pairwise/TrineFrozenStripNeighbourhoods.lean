module

public import JainFirst.Pairwise.TrineFrozenEndNeighbourhoods
public import JainFirst.Pairwise.TrineStationaryIsolation
public import JainFirst.Pairwise.TrinePrescribedClassArea

/-! Native strip stationarity in the four separated frozen end neighbourhoods. -/

@[expose] public noncomputable section

open Function Set Metric TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A nonstationary prescribed strip cannot remain in the constructed frozen
region. Only the complex structure on that region is prescribed. -/
theorem not_nonstationary_of_image_frozenEndRegion
    (r : ℝ) (hr : ∀ b, frozenEndNeighbourhood r b ⊆ frozenEndAmbientOpen b)
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0 < ε) (hsmall : ε ^ 2 ≤ 1)
    (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frozenEndRegion r,
      ∀ w : TangentSpace I₃ p,
        D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (hu : ∀ z, u.map z ∈ frozenEndRegion r) : ¬u.Nonstationary := by
  intro hns
  have hmodelUnion : range u.map ⊆
      (localModelTube : Set TrineProduct) ∪ swapLast '' (localModelTube : Set TrineProduct) := by
    rintro p ⟨z, rfl⟩
    obtain ⟨⟨other, input⟩, hb⟩ := mem_iUnion.mp (hu z)
    have hm := (hr (other, input) hb).1.2
    cases other
    · obtain ⟨q, hq, he⟩ := hm
      change q = u.map z at he
      exact Or.inl (he ▸ hq)
    · exact Or.inr hm
  let : PreconnectedSpace ChordInterval :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  have hmodel := (isPreconnected_range u.map.continuous).subset_or_subset
    localModelTube.isOpen (swapLast.toHomeomorph.isOpenMap _ localModelTube.isOpen)
    localModelTube_disjoint_swap hmodelUnion
  have hmodel' : (∀ z, u.map z ∈ localModelTube) ∨
      (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct)) := by
    rcases hmodel with h | h
    · exact Or.inl (fun z ↦ h (mem_range_self z))
    · exact Or.inr (fun z ↦ h (mem_range_self z))
  obtain ⟨other, negative, a, ha⟩ := nativeStrip_exists_arc_translate_of_model
    ε hε hsmall hH u hns hmodel' (fun z hz w ↦
      hJ z.2 ⟨hz.1.le, hz.2.le⟩ _ (hu (stripParameter z.1, chordParameter z.2)) w)
  have he := ha (-a) chordStart
  have hb := hu (stripParameter (-a), chordStart)
  obtain ⟨b, hb⟩ := mem_iUnion.mp hb
  have habs := (hr b hb).2
  rw [he] at habs
  change 1 / 2 < |(((circleMap other
    (axisPoint (flatArc negative ε hε (stripParameter (-a + a), chordStart)).1)).1 : Vec3) 0)| at habs
  rw [flatArc_finite, circleMap_axisPoint_firstCoordinate] at habs
  cases negative <;>
    norm_num [arcAngle, negativeGradientAngle, cos_positiveGradientAngle] at habs


/-- For the actual four prescribed generators, containment gives the same
constant chord at both ends, zero actual energy, and zero native class area. -/
theorem frozenStrip_endpoints_energy_classArea
    (r : ℝ) (hr : ∀ b, frozenEndNeighbourhood r b ⊆ frozenEndAmbientOpen b)
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0 < ε) (hsmall : ε ^ 2 ≤ 1)
    (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frozenEndRegion r,
      ∀ w : TangentSpace I₃ p,
        D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w)
    (b c : Bool × Bool)
    (u : Strip D (prescribedArcChord D ε hH b.1 b.2)
      (prescribedArcChord D ε hH c.1 c.2))
    (hu : ∀ z, u.map z ∈ frozenEndRegion r) :
    b = c ∧ u.energy = 0 ∧ trineNativeClassArea u.polygonClass = 0 := by
  have hn := not_nonstationary_of_image_frozenEndRegion r hr D ε hε hsmall hH hJ u hu
  have hs := NativeInterface.V2.stationaryStrip_of_not_nonstationary D u hn
  have hc : c = b := prescribedArcChord_injective D ε hH
    (SplitProduct.stationaryStrip_endpoints D u hs)
  subst c
  have he : u = chordStationaryStrip D (prescribedArcChord D ε hH b.1 b.2) :=
    chordStationaryStrip_unique D _ u hs
  have henergy : u.energy = 0 := by
    rw [he]
    exact chordStationaryStrip_energy D _
  refine ⟨rfl, henergy, ?_⟩
  have ha := prescribedStrip_nativeClassArea_any_ends D ε hH b.1 b.2 b.1 b.2 u
  simpa only [sub_self, sub_zero, henergy] using ha

end JainFirst.Pairwise.TrineAmbient
