module

public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Floer.V4.PairExistence.ConfinedHamiltonianStrip
import all JainFirst.Pairwise.TrineHeightStationaryPlanes
import all JainFirst.Pairwise.TrineFrozenDiscNeighbourhoods
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# Frozen neighbourhoods for the first-sphere height

A compact simultaneous Darboux chart forces the energy of a confined strip
to vanish. Shrinking reference charts for the four constant height chords
gives one frozen radius for every compatible structure with the prescribed
Hamiltonian. The radius is at most the previously chosen disc-free radius.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm
local notation "T" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "W₀" => BoundaryCoordinates (Module.finrank ℝ (trineArcBrane false).modelSpace)

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true

/-- Each actual height chord has a neighbourhood containing no nonstationary
strip for any compatible datum with the same Hamiltonian. -/
theorem exists_trineHeight_stripFree_open (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (b : Bool × Bool) :
    ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
      ∀ (D : StripData trineProductForm),
        (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output), MapsTo (stripMap u.map) Floer.closedStrip U → u.energy = 0 := by
  let R := heightData ε
  let hR := heightData_hamiltonian ε
  let c := prescribedHeightChord R ε hR b.1 b.2
  have hA : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hB : range (B true).embedding = globalEquators := trineArcBrane_support true
  let g : HamiltonianChord R (range (B false).embedding) (range (B true).embedding) :=
    ⟨c.val, hA.symm ▸ c.property.1, hB.symm ▸ c.property.2.1, c.property.2.2⟩
  obtain ⟨ψ, Q, hp, hp₀, hTrans, hQ₀, hQ₁, hL₀, hL₁, hψ⟩ :=
    exists_chordFlow_endDarbouxChart R hω
      (prescribedHeight_nativeNondegenerate R ε hR hε hπ) g
  rw [hA] at hL₀
  rw [hB] at hL₁
  let p := globalArcEndPoint b.1 b.2
  have h0 : (0 : W₀) ∈ ψ.target := hp₀ ▸ ψ.map_source hp
  obtain ⟨r, hr, hrψ⟩ := Metric.isOpen_iff.1 ψ.open_target (0 : W₀) h0
  let K := closedBall (0 : W₀) (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKψ : K ⊆ ψ.target := (closedBall_subset_ball (half_lt_self hr)).trans hrψ
  let W := ψ.source ∩ ψ ⁻¹' ball (0 : W₀) (r / 2)
  have hW : IsOpen W :=
    ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hp₀' : ψ p = 0 := hp₀
  have hpW : p ∈ W := ⟨hp, by rw [mem_preimage, hp₀']; exact mem_ball_self (half_pos hr)⟩
  let U : Set TrineProduct := {x | ∀ t ∈ T, chordFlow R t 0 x ∈ W}
  have hU : IsOpen U := by
    have hF : Continuous (fun q : TrineProduct × ℝ ↦ chordFlow R q.2 0 q.1) :=
      (chordFlow_contMDiff R ambientForm_nondegenerate).continuous.comp
        ((continuous_snd.prodMk continuous_const).prodMk continuous_fst)
    have hO := hW.preimage hF
    exact isOpen_iff_mem_nhds.2 fun x hx ↦
      isCompact_Icc.eventually_forall_of_forall_eventually
        fun t ht ↦ hO.mem_nhds (hx t ht)
  have hpU : p ∈ U := by
    intro t _
    have hfix : chordFlow R 0 t p = p := by
      rw [prescribedHeight_chordFlow R ε hR]
      exact trineInterpolatedFlow_endpoint b.1 b.2 ε 1 t
    rw [← hfix, chordFlow_trans R ambientForm_nondegenerate, chordFlow_self]
    exact hpW
  refine ⟨U, hU, hpU, fun D hH input output u hu ↦ ?_⟩
  have hHam : D.hamiltonian = R.hamiltonian := by
    ext q
    exact (hH q.1 q.2).trans (hR q.1 q.2).symm
  have hflow : chordFlow D = chordFlow R := by
    funext s t x
    unfold chordFlow chordVectorField
    rw [hHam]
  have hL₁' : ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow D 0 1 ⁻¹' globalEquators) Q := by
    rw [hflow]
    exact hL₁
  have hImage : MapsTo (stripMap (chordFlowStraightenedStrip hω u).map) Floer.closedStrip W := by
    intro z hz
    have h := hu hz z.2 hz
    change stripMap (chordFlowStraightenedMap ambientForm_nondegenerate u) z ∈ W
    rw [stripMap_chordFlowStraightenedMap ambientForm_nondegenerate u hz, hflow]
    exact h
  exact chordFlowStrip_energy_eq_zero_of_compactDarboux_image D hω u ψ
    hTrans hQ₀ hQ₁ hL₀ hL₁' hψ hK hKψ
    (hImage.mono_right inter_subset_left)
    (fun z hz ↦ ball_subset_closedBall (hImage hz).2)

/-- One symmetric four-end radius works before the compatible datum is
chosen. It is contained in the disc-free region, and a strip confined to it
has zero energy for every datum with the prescribed first-sphere height. -/
theorem exists_trineHeight_stripFree_frozenEndRadius
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ r > (0 : ℝ), r ≤ exactFrozenEndRadius ∧
      ∀ (D : StripData trineProductForm),
        (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output),
          MapsTo (stripMap u.map) Floer.closedStrip (frozenEndRegion r) → u.energy = 0 := by
  classical
  choose U hU hp hrigid using exists_trineHeight_stripFree_open ε hε hπ
  obtain ⟨s, hs, hsU⟩ := exists_uniform_closedBall_subset
    (fun b : Bool × Bool ↦ globalArcEndPoint b.1 b.2) U hU hp
  let r := min s exactFrozenEndRadius
  have hr : 0 < r := lt_min hs exactFrozenEndRadius_pos
  have hrs (b : Bool × Bool) : frozenEndNeighbourhood r b ⊆ frozenEndNeighbourhood s b :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hr0 (b : Bool × Bool) :
      frozenEndNeighbourhood r b ⊆ frozenEndNeighbourhood exactFrozenEndRadius b :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hdisj : Pairwise (fun b c : Bool × Bool ↦
      Disjoint (frozenEndNeighbourhood r b) (frozenEndNeighbourhood r c)) := by
    intro b c hbc
    exact (exactFrozenEndRadius_disjoint hbc).mono (hr0 b) (hr0 c)
  refine ⟨r, hr, min_le_right _ _, fun D hH input output u hu ↦ ?_⟩
  have hprod : Floer.closedStrip = (univ : Set ℝ) ×ˢ T := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hpre : IsPreconnected Floer.closedStrip := by
    rw [hprod]
    exact isPreconnected_univ.prod (convex_Icc (0 : ℝ) 1).isPreconnected
  let : PreconnectedSpace Floer.closedStrip := Subtype.preconnectedSpace hpre
  let : Nonempty Floer.closedStrip := ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩⟩⟩
  let f : Floer.closedStrip → TrineProduct := fun z ↦ stripMap u.map z
  have hf : Continuous f := u.smooth.continuousOn.domRestrict
  obtain ⟨b, hb⟩ := continuous_map_one_frozenEndNeighbourhood r hdisj
    f hf (fun z ↦ hu z.property)
  exact hrigid b D hH input output u (fun z hz ↦ hsU b (hrs b (hb ⟨z, hz⟩)))

/-- Every actual nonstationary height strip leaves one common symmetric
disc-free neighbourhood of the four chords. No condition on the compatible
structure is needed for this exclusion. -/
theorem exists_trineHeight_frozenEndRadius_nonstationary_leaves
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ r > (0 : ℝ), r ≤ exactFrozenEndRadius ∧
      ∀ (D : StripData trineProductForm),
        (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output), u.Nonstationary →
            ∃ z ∈ Floer.openStrip, stripMap u.map z ∉ frozenEndRegion r := by
  obtain ⟨r, hr, hsmall, hzero⟩ := exists_trineHeight_stripFree_frozenEndRadius ε hε hπ
  refine ⟨r, hr, hsmall, fun D hH input output u hnon ↦ ?_⟩
  by_contra h
  push Not at h
  have ho : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hcl : closure Floer.openStrip = Floer.closedStrip := by
    rw [ho, closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨mem_univ _, hz⟩⟩
  have hm : MapsTo (stripMap u.map) Floer.openStrip (frozenEndRegion r) := h
  have hmS : MapsTo (stripMap u.map) Floer.closedStrip (frozenEndRegion r) := by
    have he := hm.closure_of_continuousOn (hcl.symm ▸ u.smooth.continuousOn)
    rwa [hcl, (isClosed_frozenEndRegion r).closure_eq] at he
  exact u.not_nonstationary_of_energy_eq_zero (hzero D hH input output u hmS) hnon

end JainFirst.Pairwise.TrineAmbient
