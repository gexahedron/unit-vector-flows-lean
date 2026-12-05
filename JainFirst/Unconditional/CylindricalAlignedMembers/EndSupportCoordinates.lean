module

public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupport
public import JainFirst.Pairwise.NativeCylindricalAlignedCongruence
public import JainFirst.Pairwise.NativeCylindricalGraphChords

/-!
# The exact closed end-variation locus in selected-edge coordinates

The compact variation locus uses the actual transported end structures,
compared with the same family's zero member. Pullback by the fixed coordinate
diffeomorphism carries its closure into the previously constructed full-dart
closed support. This proves protection for its own exact closure, not for a
freshly selected support. Complete compact end chords are read back by the
original full-chord equivalence.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph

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
  (Q : EndFamily hRef upper hUpper a U) (edge : E) (s : Finset E)

/-- The literal compact-coordinate variation locus of the three exact
stage ends, uniform in the end-family parameter. -/
def compactEndVariation : Set (ℝ × Compact edge) :=
  {q | ∃ (p : HilbertParameters) (k : Fin 3),
    (compactData edge (supportFinalData Q p (endIndex edge s k))).complexStructure.tangentEndomorphism q ≠
      (compactData edge (supportFinalData Q 0 (endIndex edge s k))).complexStructure.tangentEndomorphism q}

def compactEndSupport : Set (ℝ × Compact edge) := closure (compactEndVariation Q edge s)

theorem isClosed_compactEndSupport : IsClosed (compactEndSupport Q edge s) := isClosed_closure

theorem compactEndVariation_subset_full :
    compactEndVariation Q edge s ⊆
      (fun q : ℝ × Compact edge ↦ (q.1, assemble edge q.2)) ⁻¹'
        endVariation Q (range (endIndex edge s)) := by
  rintro q ⟨p, k, hne⟩
  refine ⟨p, endIndex edge s k, mem_range_self k, ?_⟩
  intro hJ
  exact hne (NativeCylindricalAlignedCongruence.compactData_tangentEndomorphism_congr
    edge (supportFinalData Q p (endIndex edge s k))
    (supportFinalData Q 0 (endIndex edge s k)) q.1 q.2 hJ)

/-- The closure is transported through the same actual coordinate map. -/
theorem compactEndSupport_subset_full :
    compactEndSupport Q edge s ⊆
      (fun q : ℝ × Compact edge ↦ (q.1, assemble edge q.2)) ⁻¹'
        endSupport Q (range (endIndex edge s)) := by
  apply closure_minimal
  · intro q hq
    exact subset_closure (compactEndVariation_subset_full Q edge s hq)
  · exact (isClosed_endSupport Q (range (endIndex edge s))).preimage
      (continuous_fst.prodMk ((contMDiff_assemble edge).continuous.comp continuous_snd))

theorem compactEndSupport_subset_time :
    compactEndSupport Q edge s ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set (Compact edge)) := by
  intro q hq
  exact ⟨(endSupport_subset_time Q (range (endIndex edge s))
    (compactEndSupport_subset_full Q edge s hq)).1, mem_univ q.2⟩

theorem isCompact_compactEndSupport : IsCompact (compactEndSupport Q edge s) :=
  (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set (Compact edge)))).of_isClosed_subset
    (isClosed_compactEndSupport Q edge s) (compactEndSupport_subset_time Q edge s)

/-- Outside its own exact closed variation set every member has the seed
endomorphism at the same compact-coordinate point. -/
theorem compactFinal_eq_zero_off_support (p : HilbertParameters) (k : Fin 3)
    {q : ℝ × Compact edge} (hq : q ∉ compactEndSupport Q edge s) :
    (compactData edge (supportFinalData Q p (endIndex edge s k))).complexStructure.tangentEndomorphism q =
      (compactData edge (supportFinalData Q 0 (endIndex edge s k))).complexStructure.tangentEndomorphism q := by
  by_contra hne
  exact hq (subset_closure ⟨p, k, hne⟩)

section ChordProtection

variable {V : Type} [Fintype V] (G : Graph V E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (hU : EndCollar G edge hRef upper hUpper hR a U)

include hU

/-- Every seed compact end chord also avoids this same parameter-uniform
support, with the original height and collar retained. -/
theorem compactSeedChord_not_mem_support (i : Finset E × Bool)
    (g : HamiltonianChord (compactData edge (originalFinalData hRef upper hUpper a i))
      (compactSupport edge
        (chordFinalLower (originalHeightData hRef upper hUpper a i) G.vertexConstraint))
      (compactSupport edge (range (nativeTraceEndStageParam hR
        (Fact.out (p := R < 1 / 8)) edge i))))
    (t : ℝ) (τ : ChordInterval) : (t, g.val τ) ∉ compactEndSupport Q edge s := by
  let g' := NativeCylindricalGraph.fullChord edge (originalFinalData hRef upper hUpper a i)
    (fun _ _ ↦ rfl) _ _ g
  have hfull := seedFinalChord_not_mem_endSupport Q G edge hR hU
    (range (endIndex edge s)) i g' t τ
  have hval : g'.val τ = assemble edge (g.val τ) :=
    NativeCylindricalGraph.fullChord_val edge (originalFinalData hRef upper hUpper a i)
      (fun _ _ ↦ rfl) _ _ g τ
  rw [hval] at hfull
  intro hcompact
  exact hfull (compactEndSupport_subset_full Q edge s hcompact)

/-- Every actual compact end chord avoids the exact common closed support.
The complete original carrier is retained by literal assembly to full darts. -/
theorem compactFinalChord_not_mem_support (p : HilbertParameters) (i : Finset E × Bool)
    (g : HamiltonianChord (compactData edge (supportFinalData Q p i))
      (compactSupport edge (chordFinalLower (Q.data p i) G.vertexConstraint))
      (compactSupport edge (range (nativeTraceEndStageParam hR
        (Fact.out (p := R < 1 / 8)) edge i))))
    (t : ℝ) (τ : ChordInterval) : (t, g.val τ) ∉ compactEndSupport Q edge s := by
  let g' := NativeCylindricalGraph.fullChord edge (supportFinalData Q p i)
    (fun _ _ ↦ rfl) _ _ g
  have hfull := memberFinalChord_not_mem_endSupport Q G edge hR hU
    (range (endIndex edge s)) p i g' t τ
  have hval : g'.val τ = assemble edge (g.val τ) :=
    NativeCylindricalGraph.fullChord_val edge (supportFinalData Q p i) (fun _ _ ↦ rfl) _ _ g τ
  rw [hval] at hfull
  intro hcompact
  exact hfull (compactEndSupport_subset_full Q edge s hcompact)

end ChordProtection

end JainFirst.Unconditional.CylindricalAlignedMembers
