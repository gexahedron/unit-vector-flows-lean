module

public import JainFirst.Unconditional.CylindricalEndData.Escape.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Floer.V4.PairExistence.ConfinedHamiltonianStrip
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.V4.PairExistence.FiniteFrozenCollars
public import JainFirst.Floer.V4.PairExistence.PairEndpointAdapter
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints
public import JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.Strip

/-!
# The escape neighbourhood of the end chords (item 1 of the brief `esc`)

Manuscript tex 2615–2632 (local exactness at the chords), used at tex 2678–2680 ("since `u` leaves `𝒦`"):
disjoint small closed neighbourhoods of the chord points, each inside an exact chart; a strip contained in their
union lies in one of them, and finite energy with the exactness of the chart gives zero area, so the strip is
stationary. No regularity and no condition on the complex structure is used.

* `exists_endEscapeNeighbourhood_of_hamiltonian`: at a height with the compact end hypotheses `hEnd`, `hFinite`
  there is one closed neighbourhood `N` of the chord starts of **all** end indices (a finite disjoint union of
  closed balls, each inside the end Darboux chart `exists_chordFlow_endDarbouxChart` of every chord starting at its
  centre, for the nondegenerate pair obtained from `hEnd` by `nondegeneratePair_chordFlow`) such that every
  nonstationary strip of **every** datum with the seed Hamiltonian, at every end index, leaves `N` at a point of the
  open strip in chord-flow-straightened coordinates. The zero-energy step is
  `chordFlowStrip_energy_eq_zero_of_compactDarboux_image` (finite energy and compact confinement in one exact chart,
  with the original time-dependent data; the manuscript's sequences of end slices), not an end-decay estimate.
* `endEscape_endVisits_of_straightened`: escape from a closed `U` in straightened coordinates gives `EndEscape` and
  the visits `EndVisits` (`exists_chordFlowStraightened_freeRegularRegion`, `chordFlow_physical_freeRegion`; the free
  target of a datum with the seed Hamiltonian is `endFreeRegion`).
* `escapeNeighbourhood : EscapeNeighbourhood …` (item 1).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Escape

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "P" => originalHeightData hRef upper hUpper
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Wb" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "nb" => Module.finrank ℝ (V → Fin 3 → ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

private theorem closedStrip_eq_sq' : Floer.closedStrip = Sq := by
  ext z
  exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩

private theorem openStrip_eq_sq' : Floer.openStrip = Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1) := by
  ext z
  exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩

/-- The end chords of a datum with the seed Hamiltonian are end chords of the seed (the same paths). -/
private def toSeedChord {a : Dart E → Vec3} {i : Finset E × Bool}
    {A : StripData σ} (hH : A.hamiltonian = (P a i).hamiltonian) (g : EndChord G edge hR A i) :
    EndChord G edge hR (P a i) i :=
  ⟨g.val, by
    obtain ⟨h₀, h₁, hs', hv'⟩ := g.property
    refine ⟨h₀, h₁, hs', fun t ht ↦ ?_⟩
    simpa only [hH] using hv' t ht⟩

/-- **Native nondegeneracy of every end pair** from the endpoint hypothesis `hEnd`: the vertex brane and the end
brane of index `i` (for `i.2 = true` the outgoing-image brane) are Lagrangian embeddings of complementary
dimensions. -/
theorem endPair_nondegenerate (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (i : Finset E × Bool) :
    JainFirst.NativeInterface.V2.NondegeneratePair (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i) hω
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)
      (chordFlow (P a i) 0) :=
  nondegeneratePair_chordFlow (P a i) hω (vertexBraneParam G φ)
    (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)
    (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
    (nativeTraceEndStageParam_isLagrangianEmbedding hR (Fact.out (p := R < 1 / 8)) edge i)
    (JainFirst.Unconditional.OrdinaryStage.vertexStage_complementary_dimensions G φ i.1).symm (hEnd i)

/-- End Darboux chart of the seed at a chord of index `i`: centred at the chord start, straightening the vertex
brane to the boundary plane and the backward-moved end brane to an isotropic subspace transverse to it, with the
standard symplectic form. -/
private theorem exists_seed_endDarbouxChart (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (i : Finset E × Bool) (g : EndChord G edge hR (P a i) i) :
    ∃ (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Mₛ Wb ∞) (Q : Submodule ℝ Wb),
      g.val chordStart ∈ χ.source ∧ Disjoint (boundaryPlane nb) Q ∧
      (stripEndSymplecticForm nb).IsIsotropic (boundaryPlane nb) ∧
      (stripEndSymplecticForm nb).IsIsotropic Q ∧
      χ.toOpenPartialHomeomorph.IsImage G.vertexConstraint (boundaryPlane nb) ∧
      χ.toOpenPartialHomeomorph.IsImage
        (chordFlow (P a i) 0 1 ⁻¹' range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
        Q ∧
      ∀ y ∈ χ.source, ∀ x w : TangentSpace Iₛ y,
        (σ).eval₂ y x w = stripEndSymplecticForm nb
          (mfderiv Iₛ 𝓘(ℝ, Wb) χ y x) (mfderiv Iₛ 𝓘(ℝ, Wb) χ y w) := by
  have hc := exists_chordFlow_endDarbouxChart (P a i) hσ
    (endPair_nondegenerate G φ edge hRef upper hUpper hR a hEnd i)
  rw [range_vertexBraneParam G φ] at hc
  obtain ⟨χ, Q, hx, _, hdisj, hI₀, hI₁, hL₀, hL₁, hform⟩ := hc g
  exact ⟨χ, Q, hx, hdisj, hI₀, hI₁, hL₀, hL₁, hform⟩

/-- **The escape neighbourhood (general form).** At a height with the compact end hypotheses there is one closed
neighbourhood `N` of the chord starts of all end indices such that, for every end index `i` and every datum `A`
with the seed Hamiltonian of `i` (no condition on its complex structure), every nonstationary strip of `A` at `i`
leaves `N` at a point of the open strip, in chord-flow-straightened coordinates. -/
theorem exists_endEscapeNeighbourhood_of_hamiltonian (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) :
    ∃ N : Set Mₛ, IsClosed N ∧ N ∈ 𝓝ˢ (endChordStarts G edge hRef upper hUpper hR a) ∧
      ∀ (i : Finset E × Bool) (A : StripData σ), A.hamiltonian = (P a i).hamiltonian →
        ∀ (input output : EndChord G edge hR A i) (u : Strip A input output), u.Nonstationary →
          ∃ z ∈ Floer.openStrip, (v u) z ∉ N := by
  classical
  let Ix := Σ i : Finset E × Bool, EndChord G edge hR (P a i) i
  have : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i) := hFinite
  have : Finite Ix := inferInstance
  choose χ Qs hχ hdisjQ hIso₀ hIso₁ hL₀ hL₁ hform using
    fun q : Ix ↦ exists_seed_endDarbouxChart G φ edge hRef upper hUpper hR a hEnd q.1 q.2
  let c : Ix → Mₛ := fun q ↦ q.2.val chordStart
  let Z := range c
  have : Finite Z := (finite_range c).to_subtype
  let Nb (z : Z) : Set Mₛ := ⋂ q : {q : Ix // c q = z.val}, (χ q.val).source
  have hNb (z : Z) : Nb z ∈ 𝓝 z.val := by
    refine Filter.iInter_mem.2 fun q ↦ ?_
    have hq : z.val ∈ (χ q.val).source := by
      have h := hχ q.val
      rwa [show (q.val).2.val chordStart = z.val from q.property] at h
    exact (χ q.val).open_source.mem_nhds hq
  obtain ⟨r, hr, hsrc, hdisj⟩ :=
    exists_finite_disjoint_closedBall_collars (Subtype.val : Z → Mₛ) Subtype.val_injective Nb hNb
  let K (z : Z) := closedBall z.val (r z)
  let N := ⋃ z, K z
  have hN : IsClosed N := isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall
  have hmemZ (q : Ix) : c q ∈ Z := mem_range_self q
  have hcentre (q : Ix) : c q ∈ K ⟨c q, hmemZ q⟩ := mem_closedBall_self (hr _).le
  refine ⟨N, hN, ?_, ?_⟩
  · rw [mem_nhdsSet_iff_forall]
    intro x hx
    obtain ⟨i, g, rfl⟩ := hx
    let q : Ix := ⟨i, g⟩
    exact mem_of_superset (closedBall_mem_nhds _ (hr ⟨c q, hmemZ q⟩))
      (subset_iUnion K ⟨c q, hmemZ q⟩)
  · intro i A hH input output u hu
    by_contra hEscape
    push Not at hEscape
    have hm : MapsTo (v u) Floer.openStrip N := fun z hz ↦ hEscape z hz
    have hcl : closure Floer.openStrip = Sq := by
      rw [openStrip_eq_sq']
      change closure ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1
      rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) Sq := by
      rw [← closedStrip_eq_sq']
      exact (chordFlowStraightenedStrip hσ u).smooth
    have hmS : MapsTo (v u) Sq N := by
      have h := hm.closure_of_continuousOn (hcl.symm ▸ hs.continuousOn)
      rwa [hcl, hN.closure_eq] at h
    have hpre := (isPreconnected_univ (α := ℝ)).prod (convex_Icc (0 : ℝ) 1).isPreconnected
    have hne : ((v u) '' Sq).Nonempty :=
      ⟨(v u) (0, 0), ⟨(0, 0), ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
    obtain ⟨z, hz⟩ := exists_subset_of_preconnected_subset_finite_closed_union
      (hpre.image _ hs.continuousOn) hne K (fun _ ↦ isClosed_closedBall) hdisj hmS.image_subset
    have hvK : MapsTo (v u) Sq (K z) := fun w hw ↦ hz ⟨w, hw, rfl⟩
    -- the input end lies in the same ball, so the ball is centred at the input chord start
    let qi : Ix := ⟨i, toSeedChord G edge hRef upper hUpper hR hH input⟩
    have hin : input.val chordStart ∈ K z := by
      have hlim := chordFlowStraightened_tendsto_end hσ u false
      simp only [Bool.false_eq_true, ite_false] at hlim
      have : (𝓟 Width).NeBot := principal_neBot_iff.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩
      apply isClosed_closedBall.mem_of_tendsto hlim
      exact eventually_prod_principal_iff.mpr
        (Eventually.of_forall fun x t ht ↦ hvK (show (x, t) ∈ Sq from ⟨mem_univ _, ht⟩))
    have hci : c qi = z.val := by
      by_contra hne'
      have hzq : (⟨c qi, hmemZ qi⟩ : Z) ≠ z := fun h ↦ hne' (congrArg Subtype.val h)
      exact Set.disjoint_left.1 (hdisj hzq) (hcentre qi) hin
    let ψ := χ qi
    have hsub : K z ⊆ ψ.source :=
      (hsrc z).trans (iInter_subset (fun q : {q : Ix // c q = z.val} ↦ (χ q.val).source) ⟨qi, hci⟩)
    have hL₁' : ψ.toOpenPartialHomeomorph.IsImage
        (chordFlow A 0 1 ⁻¹' range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
        (Qs qi) := by
      rw [chordFlow_eq_of_hamiltonian hH]
      exact hL₁ qi
    have hKc : IsCompact (K z) := isClosed_closedBall.isCompact
    have hKψ : IsCompact (ψ '' K z) :=
      hKc.image_of_continuousOn (ψ.contMDiffOn.continuousOn.mono hsub)
    have hKt : ψ '' K z ⊆ ψ.target := by
      rintro _ ⟨y, hy, rfl⟩
      exact ψ.map_source (hsub hy)
    have hImage : MapsTo (stripMap (chordFlowStraightenedStrip hσ u).map) Floer.closedStrip ψ.source := by
      intro w hw
      exact hsub (hvK (closedStrip_eq_sq' ▸ hw))
    have hValues : MapsTo (ψ ∘ stripMap (chordFlowStraightenedStrip hσ u).map) Floer.closedStrip
        (ψ '' K z) := by
      intro w hw
      exact ⟨_, hvK (closedStrip_eq_sq' ▸ hw), rfl⟩
    have hzE := chordFlowStrip_energy_eq_zero_of_compactDarboux_image A hσ u ψ (hdisjQ qi)
      (hIso₀ qi) (hIso₁ qi) (hL₀ qi) hL₁' (hform qi) hKψ hKt hImage hValues
    exact u.not_nonstationary_of_energy_eq_zero hzE hu

/-- **Escape and visits from straightened escape.** If every nonstationary strip of a datum `A` with the seed
Hamiltonian of `i` leaves the closed set `U` in straightened coordinates, then `A` has the escape `EndEscape` and
the visits `EndVisits` at `i` (open nonempty regular time-slice-injective regions in the permitted region). -/
theorem endEscape_endVisits_of_straightened {a : Dart E → Vec3} {U : Set Mₛ} (hU : IsClosed U)
    {A : StripData σ} {i : Finset E × Bool} (hH : A.hamiltonian = (P a i).hamiltonian)
    (hEsc : ∀ (input output : EndChord G edge hR A i) (u : Strip A input output), u.Nonstationary →
      ∃ z ∈ Floer.openStrip, (v u) z ∉ U) :
    EndEscape G edge hRef upper hUpper hR a U A i ∧ EndVisits G edge hRef upper hUpper hR a U A i := by
  have hHam : (P a i).hamiltonian = (P a (∅, false)).hamiltonian := by
    ext z
    exact Eq.refl (sphereProductHeight a z.2)
  have hFree : chordFlowFreeTarget A U = endFreeRegion hRef upper hUpper a U := by
    change chordFlowFreeTarget A U = chordFlowFreeTarget (P a (∅, false)) U
    unfold chordFlowFreeTarget
    rw [chordFlow_eq_of_hamiltonian (hH.trans hHam)]
  have hV : EndVisits G edge hRef upper hUpper hR a U A i := by
    intro input output u hu
    obtain ⟨W, hW, hWne, hPts⟩ :=
      exists_chordFlowStraightened_freeRegularRegion (Dart E) u hu hU (hEsc input output u hu)
    refine ⟨W, hW, hWne, ?_⟩
    have hh := chordFlow_physical_freeRegion A hω u hPts
    rwa [hFree] at hh
  refine ⟨fun input output u hu ↦ ?_, hV⟩
  obtain ⟨W, -, ⟨z, hz⟩, hPts⟩ := hV input output u hu
  exact ⟨z, (hPts z hz).1, (hPts z hz).2.1⟩

/-- **The escape neighbourhood with escape and visits for every datum with the seed Hamiltonian** (stronger than
item 1: no family structure is used). -/
theorem exists_endEscapeNeighbourhood_visits (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) :
    ∃ N : Set Mₛ, IsClosed N ∧ N ∈ 𝓝ˢ (endChordStarts G edge hRef upper hUpper hR a) ∧
      ∀ U ⊆ N, IsClosed U → ∀ (i : Finset E × Bool) (A : StripData σ),
        A.hamiltonian = (P a i).hamiltonian →
          EndEscape G edge hRef upper hUpper hR a U A i ∧
            EndVisits G edge hRef upper hUpper hR a U A i := by
  obtain ⟨N, hNc, hN, hEsc⟩ :=
    exists_endEscapeNeighbourhood_of_hamiltonian G φ edge hRef upper hUpper hR a hEnd hFinite
  refine ⟨N, hNc, hN, fun U hUN hU i A hH ↦ ?_⟩
  refine endEscape_endVisits_of_straightened G edge hRef upper hUpper hR hU hH
    fun input output u hu ↦ ?_
  obtain ⟨z, hz, hzN⟩ := hEsc i A hH input output u hu
  exact ⟨z, hz, fun h ↦ hzN (hUN h)⟩

/-- **Item 1 (`EscapeNeighbourhood`).** -/
theorem escapeNeighbourhood : EscapeNeighbourhood G φ edge hRef upper hUpper hR := by
  intro a hEnd hFinite
  obtain ⟨N, -, hN, h⟩ :=
    exists_endEscapeNeighbourhood_visits G φ edge hRef upper hUpper hR a hEnd hFinite
  exact ⟨N, hN, fun U hUN hU Q p i ↦ h U hUN hU.1 i (Q.data p i) (Q.sameHamiltonian p i)⟩

end JainFirst.Unconditional.CylindricalEndData.Escape
