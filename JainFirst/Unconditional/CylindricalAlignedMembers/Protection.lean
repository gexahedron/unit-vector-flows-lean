module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Frozen
public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCylindrical
public import JainFirst.Pairwise.NativeCylindricalAdmissibleFreeRegion
public import JainFirst.Pairwise.NativeCylindricalDiagonalGeometry

/-!
# The common frozen set misses every whole cylindrical chord

The two parts of the SAME defined set are excluded separately: the original
planar crossing excludes the closure of the buffered free region, and the
retained collar excludes the exact compact end-variation closure. The proof
works for every zero-Hamiltonian datum on the original labels, hence jointly
for all end and cylindrical parameters, including the seed baseline.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise.GraphTrace JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.CylindricalEndData JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)

local notation "RD" => RemainingDart edge
local notation "Target" => NativeCylindricalAdmissible.Target RD

/-- The locus used in the frozen-set construction is exactly the literal
compact final-frame locus used by the collar proof. -/
theorem compactVariation_eq (s : Finset E) :
    compactVariation hQ s = compactEndVariation Q edge s := by
  ext q
  simp only [compactVariation, compactEndVariation, mem_ofPred_eq, memberCompactEnds_eq]
  rfl

theorem compactVariation_closure_eq (s : Finset E) :
    closure (compactVariation hQ s) = compactEndSupport Q edge s := by
  rw [compactVariation_eq]
  rfl

variable (W : NativeCylindricalTestWindow hR) (s : Finset E)
  (hU : EndCollar G edge hRef upper hUpper hR a U)
  (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
  (hA : ∀ t x, A.hamiltonian (t, x) = 0)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "L" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Rest" => remainingStage edge s

include hU hA

/-- Every point of every complete outgoing chord avoids the exact common
closed set, at every real transverse time. -/
theorem outgoingChord_not_mem_frozenSet
    (g : HamiltonianChord A (cobordismFixedBoundaryLower (WB).outgoingProfile L)
      (cobordismFixedBoundaryUpper hR Rest)) (t : ℝ) (τ : ChordInterval) :
    (t, g.val τ) ∉ frozenSet hQ W s := by
  have hCentral : (t, g.val τ) ∉
      closure (NativeCylindricalAdmissible.freeRegion RD WB) := by
    rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hA g τ]
    apply NativeCylindricalAdmissible.not_mem_closure_freeRegion_of_exterior RD WB
    apply NativeCylindricalDiagonal.outgoingGraph_exterior WB
    obtain ⟨y, hy⟩ := g.property.1.1
    rw [← hy]
    rfl
  have hEnd := outgoingChord_not_mem_compactEndSupport G edge Q WB s hU A hA g t τ
  rw [← compactVariation_closure_eq hQ s] at hEnd
  intro h
  rcases h with h | h
  · exact hCentral h
  · exact hEnd h

/-- At every proper stage both complete incoming fibres avoid the very
same closed set used for all parameter-uniform analytic estimates. -/
theorem incomingChord_not_mem_frozenSet (he : edge ∉ s)
    (g : HamiltonianChord A (cobordismFixedBoundaryLower (WB).incomingProfile L)
      (cobordismFixedBoundaryUpper hR Rest)) (t : ℝ) (τ : ChordInterval) :
    (t, g.val τ) ∉ frozenSet hQ W s := by
  have hCentral : (t, g.val τ) ∉
      closure (NativeCylindricalAdmissible.freeRegion RD WB) := by
    rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hA g τ]
    apply NativeCylindricalAdmissible.not_mem_closure_freeRegion_of_exterior RD WB
    apply NativeCylindricalDiagonal.incomingGraph_exterior WB
    obtain ⟨y, hy⟩ := g.property.1.1
    rw [← hy]
    rfl
  have hEnd := incomingChord_not_mem_compactEndSupport G edge Q WB s hU A hA he g t τ
  rw [← compactVariation_closure_eq hQ s] at hEnd
  intro h
  rcases h with h | h
  · exact hCentral h
  · exact hEnd h

end JainFirst.Unconditional.CylindricalAlignedMembers
