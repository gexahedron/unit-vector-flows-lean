module

public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportFrozen

/-!
# One compact variation support for the entire actual end family

The support is the closure of the parameter-uniform variation locus of the
literal final-frame structures, compared with parameter zero. It can be
restricted to the exact three indices of a stage. The given collar, its
interior and the original height flow prove that this closure avoids every
actual final-frame chord. The proof does not replace the variation locus
by an existentially chosen support.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "Full" => (Dart E → UnitSphere)
local notation "Ifull" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

variable
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  (Q : EndFamily hRef upper hUpper a U)

local notation "P" => originalHeightData hRef upper hUpper a
local notation "N" => endFrozenNeighborhood (hRef := hRef) (upper := upper)
  (hUpper := hUpper) (a := a) (U := U)

/-- The exact locus where some permitted end member differs from the same
family's zero member, for the supplied set of end indices. -/
def endVariation (indices : Set (Finset E × Bool)) : Set (ℝ × Full) :=
  {q | ∃ (p : HilbertParameters) (i : Finset E × Bool), i ∈ indices ∧
    (supportFinalData Q p i).complexStructure.tangentEndomorphism q ≠
      (supportFinalData Q 0 i).complexStructure.tangentEndomorphism q}

/-- One closed support is fixed before the end and cylindrical parameters. -/
def endSupport (indices : Set (Finset E × Bool)) : Set (ℝ × Full) :=
  closure (endVariation Q indices)

/-- The precise three end indices of the stage, without enlarging the
variation locus to a different stage. -/
def stageEndSupport (edge : E) (s : Finset E) : Set (ℝ × Full) :=
  endSupport Q (range (endIndex edge s))

theorem isClosed_endSupport (indices : Set (Finset E × Bool)) :
    IsClosed (endSupport Q indices) := isClosed_closure

theorem endVariation_subset_time (indices : Set (Finset E × Bool)) :
    endVariation Q indices ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set Full) := by
  rintro ⟨t, x⟩ ⟨p, i, _, hne⟩
  refine ⟨?_, mem_univ x⟩
  by_contra ht
  exact hne ((supportFinalData_eq_seed_of_time Q p i ht x).trans
    (supportFinalData_eq_seed_of_time Q 0 i ht x).symm)

theorem endSupport_subset_time (indices : Set (Finset E × Bool)) :
    endSupport Q indices ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set Full) := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_univ)
  intro q hq
  obtain ⟨ht, hx⟩ := endVariation_subset_time Q indices hq
  exact ⟨⟨ht.1.le, ht.2.le⟩, hx⟩

/-- Compactness uses the actual compact full-dart target and the fixed
closed time interval; it is uniform in the Hilbert parameter. -/
theorem isCompact_endSupport (indices : Set (Finset E × Bool)) :
    IsCompact (endSupport Q indices) :=
  (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set Full))).of_isClosed_subset
    (isClosed_endSupport Q indices) (endSupport_subset_time Q indices)

theorem endVariation_disjoint_frozen (indices : Set (Finset E × Bool)) :
    Disjoint (endVariation Q indices) N := by
  apply Set.disjoint_left.2
  rintro q ⟨p, i, _, hne⟩ hq
  exact hne (supportFinalData_eq_zero_of_frozen Q p i hq)

/-- The closure, not just the pointwise variation locus, avoids the same
open transported collar for all parameters and end indices. -/
theorem endSupport_disjoint_frozen (indices : Set (Finset E × Bool)) :
    Disjoint (endSupport Q indices) N :=
  (endVariation_disjoint_frozen Q indices).closure_left
    (isOpen_endFrozenNeighborhood (hRef := hRef) (upper := upper) (hUpper := hUpper)
      (a := a) (U := U))

theorem not_mem_endSupport_of_frozen (indices : Set (Finset E × Bool))
    {q : ℝ × Full} (hq : q ∈ N) : q ∉ endSupport Q indices := by
  intro hs
  exact Set.disjoint_left.1 (endSupport_disjoint_frozen Q indices) hs hq

theorem finalFrame_eq_zero_off_endSupport (indices : Set (Finset E × Bool))
    (p : HilbertParameters) (i : Finset E × Bool) (hi : i ∈ indices)
    {q : ℝ × Full} (hq : q ∉ endSupport Q indices) :
    (supportFinalData Q p i).complexStructure.tangentEndomorphism q =
      (supportFinalData Q 0 i).complexStructure.tangentEndomorphism q := by
  by_contra hne
  exact hq (subset_closure ⟨p, i, hi, hne⟩)

section ChordProtection

variable {V : Type} [Fintype V] (G : Graph V E) (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (hU : EndCollar G edge hRef upper hUpper hR a U)

include hU

/-- Every original seed chord has its final point in the same transported
collar interior, before any member is selected. -/
theorem seedChord_finish_frozen (i : Finset E × Bool)
    (g : EndChord G edge hR (P i) i) (t : ℝ) :
    (t, g.val chordFinish) ∈ N := by
  have he : chordFlow (P i) 0 1 (g.val chordStart) = g.val chordFinish :=
    chord_eq_flow (P i) (hσ).isNondegenerate g chordFinish
  change chordFlow (P (∅, false)) 1 0 (g.val chordFinish) ∈ interior U
  rw [support_seedFlow_eq (hRef := hRef) (upper := upper) (hUpper := hUpper)
    (a := a) (∅, false) i, ← he, chordFlow_trans (P i) (hσ).isNondegenerate, chordFlow_self]
  exact hU.2 i g

theorem seedFinalChord_frozen (i : Finset E × Bool)
    (g : HamiltonianChord (originalFinalData hRef upper hUpper a i)
      (chordFinalLower (P i) G.vertexConstraint)
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))
    (t : ℝ) (τ : ChordInterval) : (t, g.val τ) ∈ N := by
  obtain ⟨z, rfl⟩ := (chordFinalFrameChordEquiv (P i) hσ).surjective g
  rw [chordFinalFrameChordEquiv_apply, chordFinalFrameChord_apply]
  exact seedChord_finish_frozen G edge hR hU i z t

theorem seedFinalChord_not_mem_endSupport (indices : Set (Finset E × Bool))
    (i : Finset E × Bool)
    (g : HamiltonianChord (originalFinalData hRef upper hUpper a i)
      (chordFinalLower (P i) G.vertexConstraint)
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))
    (t : ℝ) (τ : ChordInterval) : (t, g.val τ) ∉ endSupport Q indices :=
  not_mem_endSupport_of_frozen Q indices
    (seedFinalChord_frozen G edge hR hU i g t τ)

/-- The actual final endpoint of every physical member chord lies in the
same transported collar interior. No end regularity is needed. -/
theorem memberChord_finish_frozen (p : HilbertParameters) (i : Finset E × Bool)
    (g : EndChord G edge hR (Q.data p i) i) (t : ℝ) :
    (t, g.val chordFinish) ∈ N := by
  let g' : EndChord G edge hR (P i) i :=
    chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g
  have hg : g'.val = g.val := rfl
  have he : chordFlow (P i) 0 1 (g.val chordStart) = g.val chordFinish := by
    simpa only [hg] using chord_eq_flow (P i) (hσ).isNondegenerate g' chordFinish
  change chordFlow (P (∅, false)) 1 0 (g.val chordFinish) ∈ interior U
  rw [support_seedFlow_eq (hRef := hRef) (upper := upper) (hUpper := hUpper)
    (a := a) (∅, false) i, ← he, chordFlow_trans (P i) (hσ).isNondegenerate, chordFlow_self]
  exact hU.2 i g'

/-- Every point of every complete final-frame member chord stays in the
same open frozen neighborhood. The entire native carrier is covered by
the actual Hamiltonian final-frame equivalence. -/
theorem memberFinalChord_frozen (p : HilbertParameters) (i : Finset E × Bool)
    (g : HamiltonianChord (supportFinalData Q p i)
      (chordFinalLower (Q.data p i) G.vertexConstraint)
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))
    (t : ℝ) (τ : ChordInterval) : (t, g.val τ) ∈ N := by
  obtain ⟨z, rfl⟩ := (chordFinalFrameChordEquiv (Q.data p i) hσ).surjective g
  rw [chordFinalFrameChordEquiv_apply, chordFinalFrameChord_apply]
  exact memberChord_finish_frozen Q G edge hR hU p i z t

/-- The exact common closed variation support misses every complete
final-frame end chord at every time, uniformly in the member parameter. -/
theorem memberFinalChord_not_mem_endSupport (indices : Set (Finset E × Bool))
    (p : HilbertParameters) (i : Finset E × Bool)
    (g : HamiltonianChord (supportFinalData Q p i)
      (chordFinalLower (Q.data p i) G.vertexConstraint)
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))
    (t : ℝ) (τ : ChordInterval) : (t, g.val τ) ∉ endSupport Q indices :=
  not_mem_endSupport_of_frozen Q indices
    (memberFinalChord_frozen Q G edge hR hU p i g t τ)

end ChordProtection

end JainFirst.Unconditional.CylindricalAlignedMembers
