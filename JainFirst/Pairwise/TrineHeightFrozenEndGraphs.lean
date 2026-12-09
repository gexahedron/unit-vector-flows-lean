module

public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.TrineFrozenEndNeighbourhoods

/-!
# Open frozen neighbourhoods of the actual height-chord graphs

The four closed frozen balls determine an invariant open perturbation
region. Their open interiors contain both end graphs of every strip for
the prescribed height Hamiltonian. This constructs the frozen end data
used by the spatial section directly from the four-chord classification.
-/

public noncomputable section

open Function Metric Set TauCeti Topology
open scoped Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false

/-- The time-target region on which the height family may vary. -/
def trineHeightFreeRegion (r : ℝ) : Set (ℝ × TrineProduct) :=
  Ioo (0 : ℝ) 1 ×ˢ (frozenEndRegion r)ᶜ

/-- An open time-target neighbourhood of all four frozen chord graphs. -/
def trineHeightFrozenOpenRegion (r : ℝ) : Set (ℝ × TrineProduct) :=
  univ ×ˢ ⋃ b : Bool × Bool, ball (globalArcEndPoint b.1 b.2) r

theorem isOpen_trineHeightFreeRegion (r : ℝ) : IsOpen (trineHeightFreeRegion r) :=
  isOpen_Ioo.prod (isClosed_frozenEndRegion r).isOpen_compl

theorem trineHeightFreeRegion_subset_time (r : ℝ) :
    trineHeightFreeRegion r ⊆ Ioo (0 : ℝ) 1 ×ˢ univ :=
  prod_mono Subset.rfl (subset_univ _)

theorem ambientAntipode_mem_trineHeightFreeRegion (r : ℝ) (q : ℝ × TrineProduct) :
    (q.1, ambientAntipode q.2) ∈ trineHeightFreeRegion r ↔ q ∈ trineHeightFreeRegion r := by
  simp only [trineHeightFreeRegion, mem_prod, mem_compl_iff,
    ambientAntipode_mem_frozenEndRegion]

theorem swapLast_mem_trineHeightFreeRegion (r : ℝ) (q : ℝ × TrineProduct) :
    (q.1, swapLast q.2) ∈ trineHeightFreeRegion r ↔ q ∈ trineHeightFreeRegion r := by
  simp only [trineHeightFreeRegion, mem_prod, mem_compl_iff, swapLast_mem_frozenEndRegion]

theorem isOpen_trineHeightFrozenOpenRegion (r : ℝ) :
    IsOpen (trineHeightFrozenOpenRegion r) :=
  isOpen_univ.prod (isOpen_iUnion fun _ ↦ isOpen_ball)

theorem trineHeightFrozenOpenRegion_subset (r : ℝ) :
    trineHeightFrozenOpenRegion r ⊆ univ ×ˢ frozenEndRegion r := by
  rintro q ⟨ht, hp⟩
  obtain ⟨b, hb⟩ := mem_iUnion.mp hp
  exact ⟨ht, mem_iUnion.mpr ⟨b, ball_subset_closedBall hb⟩⟩

theorem disjoint_trineHeightFrozenOpenRegion_freeRegion (r : ℝ) :
    Disjoint (trineHeightFrozenOpenRegion r) (trineHeightFreeRegion r) := by
  apply Set.disjoint_left.mpr
  intro q hq hf
  exact hf.2 (trineHeightFrozenOpenRegion_subset r hq).2

/-- Positive-radius frozen balls contain both compactified end graphs
of every actual strip for the prescribed height Hamiltonian. -/
theorem trineHeight_endGraphs_mem_frozenOpenRegion
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) (r : ℝ) (hr : 0 < r)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (t : ChordInterval) :
    ((t : ℝ), u.map (chordStart, t)) ∈ trineHeightFrozenOpenRegion r ∧
      ((t : ℝ), u.map (chordFinish, t)) ∈ trineHeightFrozenOpenRegion r := by
  obtain ⟨oi, ii, hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
  obtain ⟨oo, io, ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
  constructor
  · refine ⟨mem_univ _, ?_⟩
    rw [u.atOutput, ho]
    exact mem_iUnion.mpr ⟨(oo, io), mem_ball_self hr⟩
  · refine ⟨mem_univ _, ?_⟩
    rw [u.atInput, hi]
    exact mem_iUnion.mpr ⟨(oi, ii), mem_ball_self hr⟩

end JainFirst.Pairwise.TrineAmbient
