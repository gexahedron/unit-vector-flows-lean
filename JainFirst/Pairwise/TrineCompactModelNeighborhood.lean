module

public import JainFirst.Pairwise.TrineLocalModelNeighborhood
public import JainFirst.Floer.StripParameterTopology

/-! A nested model tube controls the full compactification, including both
asymptotic chords. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer

/-- An antipodally invariant tube whose closure lies inside the complete
local normal form. -/
theorem exists_nestedModelTube :
    ∃ V : Opens TrineProduct, cleanCircle ⊆ V ∧
      closure (V : Set TrineProduct) ⊆ localModelTube ∧
      (∀ p, ambientAntipode p ∈ V ↔ p ∈ V) := by
  obtain ⟨O,hO,hCO,hOU⟩ := isCompact_cleanCircle.exists_isOpen_closure_subset
    (localModelTube.isOpen.mem_nhdsSet.mpr cleanCircle_subset_localModelTube)
  let V : Opens TrineProduct := ⟨O ∩ ambientAntipode ⁻¹' O,
    hO.inter (hO.preimage contMDiff_ambientAntipode.continuous)⟩
  refine ⟨V,?_,?_,?_⟩
  · intro p hp
    refine ⟨hCO hp,hCO ?_⟩
    rw [cleanCircle_eq_axis_range] at hp ⊢
    obtain ⟨q,rfl⟩ := hp
    refine ⟨q+Real.pi,?_⟩
    change ambientMap (axisPoint (q+Real.pi))=ambientAntipode (ambientMap (axisPoint q))
    rw [← ambientMap_antipodalLift,antipodalLift_axisPoint]
  · exact (closure_mono inter_subset_left).trans hOU
  · intro p
    change (ambientAntipode p ∈ O ∧ ambientAntipode (ambientAntipode p) ∈ O) ↔
      (p ∈ O ∧ ambientAntipode p ∈ O)
    rw [ambientAntipode_twice,and_comm]

/-- One fixed nested tube; every property below follows from its construction. -/
def nestedModelTube : Opens TrineProduct := Classical.choose exists_nestedModelTube

theorem cleanCircle_subset_nestedModelTube : cleanCircle ⊆ nestedModelTube :=
  (Classical.choose_spec exists_nestedModelTube).1

theorem closure_nestedModelTube_subset :
    closure (nestedModelTube : Set TrineProduct) ⊆ localModelTube :=
  (Classical.choose_spec exists_nestedModelTube).2.1

theorem nestedModelTube_invariant (p : TrineProduct) :
    ambientAntipode p ∈ nestedModelTube ↔ p ∈ nestedModelTube :=
  (Classical.choose_spec exists_nestedModelTube).2.2 p

theorem nestedModelTube_subset : (nestedModelTube : Set TrineProduct) ⊆ localModelTube :=
  subset_closure.trans closure_nestedModelTube_subset

/-- The two nested components used in the small-energy confinement theorem. -/
def nestedModelNeighborhood : Opens TrineProduct :=
  nestedModelTube ⊔ ⟨swapLast '' (nestedModelTube : Set TrineProduct),
    swapLast.toHomeomorph.isOpenMap _ nestedModelTube.isOpen⟩

theorem globalIntersection_subset_nestedModelNeighborhood :
    globalTrine ∩ globalEquators ⊆ nestedModelNeighborhood := by
  rw [globalIntersection_eq_cleanCircles]
  rintro p (hp|⟨q,hq,rfl⟩)
  · exact Or.inl (cleanCircle_subset_nestedModelTube hp)
  · exact Or.inr ⟨q,cleanCircle_subset_nestedModelTube hq,rfl⟩

theorem nestedModelTube_disjoint_swap :
    Disjoint (nestedModelTube : Set TrineProduct)
      (swapLast '' (nestedModelTube : Set TrineProduct)) :=
  localModelTube_disjoint_swap.mono nestedModelTube_subset (image_mono nestedModelTube_subset)

private theorem denseRange_stripParameter' : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1,r.property.2⟩

/-- Finite-strip confinement in an inner set puts the whole compactification
in every set containing its closure. -/
theorem compactifiedMap_mem_of_closure {M : Type} [TopologicalSpace M]
    (u : C(ChordInterval × ChordInterval,M)) {U V : Set M}
    (hUV : closure U ⊆ V) (hu : MapsTo (stripMap u) closedStrip U) :
    ∀ z, u z ∈ V := by
  let e : ℝ × ChordInterval → ChordInterval × ChordInterval := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter'.prodMap denseRange_id
  have hclosed : IsClosed (u ⁻¹' closure U) := isClosed_closure.preimage u.continuous
  have hrange : range e ⊆ u ⁻¹' closure U := by
    rintro z ⟨⟨s,t⟩,rfl⟩
    apply subset_closure
    have h := hu (show (s,t.val) ∈ closedStrip from t.property)
    have ht : chordParameter t.val=t := projIcc_of_mem zero_le_one t.property
    simpa only [e,Prod.map_apply,id_eq,stripMap,ht] using h
  intro z
  exact hUV ((closure_minimal hrange hclosed) (he z))

/-- Confinement plus connectedness controls both chord edges as well as
all finite strip points, with the full local formula valid everywhere. -/
theorem nativeStrip_compactified_model
    {D : StripData trineProductForm} {x y : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D x y)
    (h : MapsTo (stripMap u.map) closedStrip nestedModelNeighborhood) :
    (∀ z, u.map z ∈ localModelTube) ∨
      (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct)) := by
  have hc := JainFirst.Unconditional.Extraction.SmallEnergy.convex_closedStrip.isPreconnected.image
    (stripMap u.map) u.smooth.continuousOn
  have hs : MapsTo (stripMap u.map) closedStrip nestedModelTube ∨
      MapsTo (stripMap u.map) closedStrip (swapLast '' (nestedModelTube : Set TrineProduct)) := by
    simpa only [mapsTo_iff_image_subset,Diffeomorph.coe_toHomeomorph] using
      hc.subset_or_subset nestedModelTube.isOpen
        (swapLast.toHomeomorph.isOpenMap _ nestedModelTube.isOpen)
        nestedModelTube_disjoint_swap h.image_subset
  rcases hs with hpos|hneg
  · exact Or.inl (compactifiedMap_mem_of_closure u.map closure_nestedModelTube_subset hpos)
  · apply Or.inr
    apply compactifiedMap_mem_of_closure u.map _ hneg
    change closure (swapLast.toHomeomorph '' (nestedModelTube : Set TrineProduct)) ⊆
      swapLast.toHomeomorph '' (localModelTube : Set TrineProduct)
    rw [← swapLast.toHomeomorph.image_closure]
    exact image_mono closure_nestedModelTube_subset

/-- Every strip of the reciprocal family with energy bounded by the chosen
vanishing scale has its entire compactified image in one exact model. -/
theorem reciprocal_globalData_compactified_model_confinement (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (globalData (reciprocalParameter n)) globalTrine globalEquators)
        (u : Strip (globalData (reciprocalParameter n)) x y),
        u.energy ≤ C * reciprocalParameter n →
          ((∀ z, u.map z ∈ localModelTube) ∨
            (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct))) := by
  filter_upwards [reciprocal_globalData_scaledEnergy_confinement C
    nestedModelNeighborhood.isOpen globalIntersection_subset_nestedModelNeighborhood] with n hn
  intro x y u hE
  exact nativeStrip_compactified_model u (hn x y u hE)

end JainFirst.Pairwise.TrineAmbient
