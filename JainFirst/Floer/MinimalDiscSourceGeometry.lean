module

public import JainFirst.Floer.Disc

/-!
# Source geometry of simple native discs

The closed-disc singleton fibre condition yields target-local control of the
source near a regular injective point. A closed frozen region cannot trap the
interior of a disc that leaves it at the boundary. Simple discs also have
trivial source stabilizers when automorphisms are read on the closed source.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {L : Set M} {u : Disc I L}

/-- Immersed interior points with singleton fibre in the whole closed source. -/
@[expose] def Disc.interiorInjectivePoints (u : Disc I L) : Set ℂ :=
  {z ∈ openDisc | Injective (mfderiv 𝓘(ℝ, ℂ) I u z) ∧
    ∀ w ∈ closedDisc, u w = u z → w = z}

/-- Simplicity gives density in the topology of the open source disc. -/
theorem Disc.Simple.dense_interiorInjectivePoints (hu : u.Simple) :
    Dense {z : openDisc | (z : ℂ) ∈ u.interiorInjectivePoints} := by
  intro z
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype openDisc z V).1 hV
  have hz : (z : ℂ) ∈ closure u.interiorInjectivePoints := hu z.property
  obtain ⟨w, hwW, hw⟩ := mem_closure_iff_nhds.1 hz W hW
  exact ⟨⟨w, hw.1⟩, hWV hwW, hw⟩

/-- A simple disc is nonconstant on the closed source. -/
theorem Disc.Simple.nonconstant (hu : u.Simple) : u.Nonconstant := by
  let z₀ : openDisc := ⟨0, by simp⟩
  have hz₀ : (z₀ : ℂ) ∈ closure u.interiorInjectivePoints := hu z₀.property
  obtain ⟨z, hz⟩ := closure_nonempty_iff.mp (⟨_, hz₀⟩ : (closure u.interiorInjectivePoints).Nonempty)
  have hzD : z ∈ closedDisc := ball_subset_closedBall hz.1
  by_cases h : z = 0
  · have h1 : (1 : ℂ) ∈ closedDisc := by simp
    refine ⟨⟨1, h1⟩, ⟨z, hzD⟩, fun he ↦ ?_⟩
    exact one_ne_zero ((hz.2.2 1 h1 he).trans h)
  · have h0 : (0 : ℂ) ∈ closedDisc := by simp
    exact ⟨⟨0, h0⟩, ⟨z, hzD⟩, fun he ↦ h (hz.2.2 0 h0 he).symm⟩

/-- The diagonal reparametrization action on any simple disc has no stabilizer
on the genuine closed source. No claim is made about encodings outside it. -/
theorem Disc.Simple.eqOn_id_of_preserves (hu : u.Simple) (f : DiscAutomorphism)
    (hf : EqOn (u ∘ f.toFun) u closedDisc) :
    EqOn f.toFun id closedDisc := by
  have hgood : EqOn f.toFun id u.interiorInjectivePoints := by
    intro z hz
    have hzD : z ∈ closedDisc := ball_subset_closedBall hz.1
    exact hz.2.2 _ (f.mapsTo_closed hzD) (hf hzD)
  apply hgood.of_subset_closure f.continuous continuous_id.continuousOn
    (fun _ hz ↦ ball_subset_closedBall hz.1)
  change closedBall (0 : ℂ) 1 ⊆ closure u.interiorInjectivePoints
  rw [← closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact closure_minimal hu isClosed_closure

/-- Leaving a closed frozen set can be witnessed in the interior, even if the
given witness was on the boundary. -/
theorem Disc.exists_interior_outside_of_closed {K : Set M} (hK : IsClosed K)
    (h : ∃ z ∈ closedDisc, u z ∉ K) : ∃ z : openDisc, u z ∉ K := by
  by_contra! hInt
  obtain ⟨z, hz, hzK⟩ := h
  have hcl : z ∈ closure openDisc := by
    rw [openDisc, closure_ball _ one_ne_zero]
    exact hz
  have hm : MapsTo u openDisc K := fun w hw ↦ hInt ⟨w, hw⟩
  have hz' := ((u.smooth.continuousOn z hz).mono ball_subset_closedBall).mem_closure hcl hm
  exact hzK (hK.closure_eq ▸ hz')

/-- Continuity of the actual disc map on the open source. -/
theorem Disc.continuous_interior (u : Disc I L) : Continuous (fun z : openDisc ↦ u z) :=
  (u.smooth.continuousOn.mono ball_subset_closedBall).domRestrict

/-- The allowed source region for variations of a simple disc contains an
immersed point with no other preimage anywhere in the closed source. -/
theorem Disc.Simple.exists_interiorInjectivePoint_outside (hu : u.Simple)
    {K : Set M} (hK : IsClosed K) (h : ∃ z ∈ closedDisc, u z ∉ K) :
    ∃ z : openDisc, (z : ℂ) ∈ u.interiorInjectivePoints ∧ u z ∉ K := by
  obtain ⟨z, hz⟩ := u.exists_interior_outside_of_closed hK h
  obtain ⟨w, hw, hwi⟩ := mem_closure_iff_nhds.1 (hu.dense_interiorInjectivePoints z) _
    (u.continuous_interior.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hz))
  exact ⟨w, hwi, hw⟩

variable [T2Space M]

/-- At a singleton fibre of the closed source, target neighbourhoods pull back
to arbitrarily small source neighbourhoods, also after restricting to the open
disc. Compactness, rather than a global embedding assumption, gives this fact. -/
theorem Disc.comap_nhds_le_of_interiorInjectivePoint {z : openDisc}
    (hz : (z : ℂ) ∈ u.interiorInjectivePoints) :
    (𝓝 (u z)).comap (fun w : openDisc ↦ u w) ≤ 𝓝 z := by
  let inc : openDisc → closedDisc := fun w ↦ ⟨w, ball_subset_closedBall w.property⟩
  let : CompactSpace (↥closedDisc) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf : u.closedMap ⁻¹' ({u z} : Set M) = {inc z} := by
    ext w
    change u w = u z ↔ w = inc z
    constructor
    · intro he
      exact Subtype.ext (hz.2.2 w w.property he)
    · rintro rfl
      rfl
  have hc : (𝓝 (u z)).comap u.closedMap = 𝓝 (inc z) := by
    rw [u.closedMap.continuous.isClosedMap.comap_nhds_eq u.closedMap.continuous, hf, nhdsSet_singleton]
  have hi : 𝓝 z = (𝓝 (inc z)).comap inc := by
    rw [nhds_subtype openDisc z, nhds_subtype closedDisc (inc z), comap_comap]
    rfl
  rw [hi, ← hc, comap_comap]
  exact le_rfl

end JainFirst.Floer
