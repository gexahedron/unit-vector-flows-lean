module

public import JainFirst.Pairwise.TrineFrozenEndNeighbourhoods
public import JainFirst.Pairwise.TrineFrozenStripNeighbourhoods
public import JainFirst.Pairwise.TrineLabelManifolds
public import JainFirst.LagrangianBoundaryRigidity
public import JainFirst.HolomorphicDiscEnergyGap
import all JainFirst.Pairwise.TrineFrozenEndNeighbourhoods
import all JainFirst.HolomorphicDiscEnergyGap

/-!
# Actual disc exclusion for the symmetric four-end frozen region

Shrink one uniform metric radius into the relative Darboux charts of both
literal boundary labels. Uniform radius preserves the already proved
permutations by the two involutions. The exact-Stokes rigidity theorem in
those charts applies to actual native discs, for every tame smooth target
structure. Neither a disc regularity assumption nor a coordinate lift or
area-vanishing certificate is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "L" => nativeTwoLabels globalTrine globalEquators

/-- The two literal boundary inclusions, with their actual native atlases,
are Lagrangian embeddings. -/
theorem frozenDiscLabel_lagrangian (j : Fin 2) :
    let := trineLabelCharts j
    ambientForm_nondegenerate.IsLagrangianEmbedding Iₜ
      (Subtype.val : L j → TrineProduct) := by
  let := trineLabelCharts j
  let := trineLabel_isManifold j
  have he := trineLabel_isSmoothEmbedding j
  have hi : ambientForm_nondegenerate.IsIsotropicMap Iₜ
      (Subtype.val : L j → TrineProduct) := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
      he.isImmersion.contMDiff]
    apply Subtype.ext
    simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using trineLabel_mpullback_eq_zero j
  exact hi.isLagrangianEmbedding_of_finrank he (by simp [Module.finrank_prod])

/-- At each actual chord and each actual label there is an open neighbourhood
in which every native tame holomorphic disc is constant. -/
theorem exists_frozenDiscLabel_open (j : Fin 2) (b : Bool × Bool) :
    ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
      ∀ (Q : SmoothAlmostComplexStructure I₃ TrineProduct), trineProductForm.Tames Q →
        ∀ u : HolomorphicDisc I₃ (L j) Q,
          MapsTo u.val closedDisc U → ¬u.val.Nonconstant := by
  let := trineLabelCharts j
  let := trineLabel_isManifold j
  have hp : globalArcEndPoint b.1 b.2 ∈ L j := by
    fin_cases j
    · exact (globalArcEndPoint_boundaries b.1 b.2).1
    · exact (globalArcEndPoint_boundaries b.1 b.2).2
  let p : L j := ⟨globalArcEndPoint b.1 b.2, hp⟩
  obtain ⟨ψ, σ, hpψ, _, hψL, hσL, hψσ, _⟩ :=
    JainFirst.exists_lagrangianBoundaryDarbouxChart isSymplectic_trineProductForm
      globalStructure_compatible (frozenDiscLabel_lagrangian j) p
  rw [Subtype.range_val] at hψL
  refine ⟨ψ.source, ψ.open_source, hpψ, ?_⟩
  intro Q hQ u huψ
  have hCR := JainFirst.cr_on_closedDisc_of_interior Q
    (u.val.smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)) u.property
  have hc := JainFirst.eqOn_const_of_disc_in_lagrangianDarbouxChart hQ ψ hψL hσL hψσ
    (u.val.smooth.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)) huψ u.val.boundary hCR
  rintro ⟨z, w, hne⟩
  exact hne ((hc z.property).trans (hc w.property).symm)

/-- A single positive radius has all required geometric end properties and
excludes every nonconstant actual disc on either boundary label. -/
theorem exists_discFree_frozenEndRadius :
    ∃ r > 0,
      (∀ b, frozenEndNeighbourhood r b ⊆ frozenEndAmbientOpen b) ∧
      Pairwise (fun b c : Bool × Bool ↦
        Disjoint (frozenEndNeighbourhood r b) (frozenEndNeighbourhood r c)) ∧
      ∀ (j : Fin 2) (Q : SmoothAlmostComplexStructure I₃ TrineProduct),
        trineProductForm.Tames Q → ∀ u : HolomorphicDisc I₃ (L j) Q,
          MapsTo u.val closedDisc (frozenEndRegion r) → ¬u.val.Nonconstant := by
  choose U hU hpoint hrigid using exists_frozenDiscLabel_open
  let V (b : Bool × Bool) : Set TrineProduct := ⋂ j, U j b
  have hV (b : Bool × Bool) : IsOpen (V b) :=
    isOpen_iInter_of_finite (fun j ↦ hU j b)
  have hpV (b : Bool × Bool) : globalArcEndPoint b.1 b.2 ∈ V b :=
    mem_iInter.mpr (fun j ↦ hpoint j b)
  obtain ⟨s, hs, hsV⟩ := exists_uniform_closedBall_subset
    (fun b : Bool × Bool ↦ globalArcEndPoint b.1 b.2) V hV hpV
  obtain ⟨r, hr, hsubset, hdisj⟩ := exists_frozenEndRadius
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  have hdr (b : Bool × Bool) : frozenEndNeighbourhood d b ⊆ frozenEndNeighbourhood r b :=
    closedBall_subset_closedBall (min_le_left r s)
  have hds (b : Bool × Bool) : frozenEndNeighbourhood d b ⊆ frozenEndNeighbourhood s b :=
    closedBall_subset_closedBall (min_le_right r s)
  have hdsub (b : Bool × Bool) : frozenEndNeighbourhood d b ⊆ frozenEndAmbientOpen b :=
    (hdr b).trans (hsubset b)
  have hddisj : Pairwise (fun b c : Bool × Bool ↦
      Disjoint (frozenEndNeighbourhood d b) (frozenEndNeighbourhood d c)) := by
    intro b c hbc
    exact (hdisj hbc).mono (hdr b) (hdr c)
  refine ⟨d, hd, hdsub, hddisj, ?_⟩
  intro j Q hQ u hu
  have himage : ∀ z : closedDisc, u.val.closedMap z ∈ frozenEndRegion d :=
    fun z ↦ hu z.property
  let : PreconnectedSpace closedDisc :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) (1 : ℝ)).isPreconnected
  let : Nonempty closedDisc := ⟨⟨0, by simp [closedDisc]⟩⟩
  obtain ⟨b, hb⟩ := continuous_map_one_frozenEndNeighbourhood d hddisj
    u.val.closedMap u.val.closedMap.continuous himage
  apply hrigid j b Q hQ u
  intro z hz
  have hball := hds b (hb ⟨z, hz⟩)
  exact mem_iInter.mp (hsV b hball) j

/-- The selected common radius for the actual four-end frozen region. -/
def exactFrozenEndRadius : ℝ := exists_discFree_frozenEndRadius.choose

theorem exactFrozenEndRadius_pos : 0 < exactFrozenEndRadius :=
  exists_discFree_frozenEndRadius.choose_spec.1

theorem exactFrozenEndRadius_contained (b : Bool × Bool) :
    frozenEndNeighbourhood exactFrozenEndRadius b ⊆ frozenEndAmbientOpen b :=
  exists_discFree_frozenEndRadius.choose_spec.2.1 b

theorem exactFrozenEndRadius_disjoint :
    Pairwise (fun b c : Bool × Bool ↦
      Disjoint (frozenEndNeighbourhood exactFrozenEndRadius b)
        (frozenEndNeighbourhood exactFrozenEndRadius c)) :=
  exists_discFree_frozenEndRadius.choose_spec.2.2.1

/-- Every nonconstant native disc on either literal label leaves the selected
four-end region, for every tame frozen almost complex structure. -/
theorem exactFrozenEndRegion_disc_leaves (j : Fin 2)
    (Q : SmoothAlmostComplexStructure I₃ TrineProduct) (hQ : trineProductForm.Tames Q)
    (u : HolomorphicDisc I₃ (L j) Q) (hu : u.val.Nonconstant) :
    ∃ z ∈ closedDisc, u.val z ∉ frozenEndRegion exactFrozenEndRadius := by
  by_contra h
  push Not at h
  exact exists_discFree_frozenEndRadius.choose_spec.2.2.2 j Q hQ u h hu

/-- The selected region has the actual stationary-strip conclusion for any
prescribed datum, with no regularity or vanishing-area hypothesis. -/
theorem exactFrozenEndRegion_strip_stationary
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0 < ε) (hsmall : ε ^ 2 ≤ 1)
    (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frozenEndRegion exactFrozenEndRadius,
      ∀ w : TangentSpace I₃ p,
        D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w)
    (b c : Bool × Bool)
    (u : Strip D (prescribedArcChord D ε hH b.1 b.2)
      (prescribedArcChord D ε hH c.1 c.2))
    (hu : ∀ z, u.map z ∈ frozenEndRegion exactFrozenEndRadius) :
    b = c ∧ u.energy = 0 ∧ trineNativeClassArea u.polygonClass = 0 :=
  frozenStrip_endpoints_energy_classArea exactFrozenEndRadius
    exactFrozenEndRadius_contained D ε hε hsmall hH hJ b c u hu

end JainFirst.Pairwise.TrineAmbient
