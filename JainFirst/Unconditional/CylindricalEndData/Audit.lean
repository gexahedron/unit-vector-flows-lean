module

public import JainFirst.Unconditional.CylindricalEndData.Main

/-!
# Audit of `JainFirst/Unconditional/CylindricalEndData` (survey `eps`)

Enforced axiom checks for every public theorem of `FirstLemmas.lean`, `Assembly.lean`, `Construction.lean`,
`Members.lean`, `Collars.lean` and `Main.lean`; examples showing that the first-lemma statements, the packages and
the action of `Interfaces.lean` hold with no further hypothesis, and that at the selected common height every
neighbourhood of the chord starts contains a collar carrying an end family whose member `0` is the seed and whose
final-frame data share the lower slice at every parameter.
-/

namespace JainFirst.Unconditional.CylindricalEndData.Audit

open JainFirst.Unconditional.CylindricalEndData

example {E : Type} [Fintype E] : HeightFinalFrameCommonLower (E := E) := heightFinalFrameCommonLower

example {E : Type} [Fintype E] : ChordDataReferenceIndependent (E := E) := chordDataReferenceIndependent

/-- info: 'JainFirst.Unconditional.CylindricalEndData.chordFlow_eq_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.chordFlow_eq_of_hamiltonian

/-- info: 'JainFirst.Unconditional.CylindricalEndData.chordEquivOfHamiltonian_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.chordEquivOfHamiltonian_val

/-- info: 'JainFirst.Unconditional.CylindricalEndData.nondegenerateChordEndpoints_iff_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.nondegenerateChordEndpoints_iff_of_hamiltonian

/-- info: 'JainFirst.Unconditional.CylindricalEndData.chordDataReferenceIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.chordDataReferenceIndependent

/-- info: 'JainFirst.Unconditional.CylindricalEndData.tangentEndomorphism_eq_of_freezeSmooth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.tangentEndomorphism_eq_of_freezeSmooth_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.freezeSmooth_eq_of_tangentEndomorphism_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.freezeSmooth_eq_of_tangentEndomorphism_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.finalFrame_freezeSmooth_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.finalFrame_freezeSmooth_zero_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.heightFinalFrameCommonLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.heightFinalFrameCommonLower

/-- info: 'JainFirst.Unconditional.CylindricalEndData.endPerturbations_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.endPerturbations_of_packages

/-- info: 'JainFirst.Unconditional.CylindricalEndData.exists_height_endFamilies_of_endPerturbations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.exists_height_endFamilies_of_endPerturbations

/-- info: 'JainFirst.Unconditional.CylindricalEndData.EndMembers.finalFrame_freeze_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.EndMembers.finalFrame_freeze_zero

/-- info: 'JainFirst.Unconditional.CylindricalEndData.EndMembers.finalFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.EndMembers.finalFrame_zero

/-- info: 'JainFirst.Unconditional.CylindricalEndData.seed_freeze_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.seed_freeze_zero

/-- info: 'JainFirst.Unconditional.CylindricalEndData.seed_freeze_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.seed_freeze_one

/-- info: 'JainFirst.Unconditional.CylindricalEndData.endFreeRegion_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.endFreeRegion_subset

/-- info: 'JainFirst.Unconditional.CylindricalEndData.endFreeRegion_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.endFreeRegion_isOpen

/-- info: 'JainFirst.Unconditional.CylindricalEndData.endFreeRegion_closure_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.endFreeRegion_closure_isCompact

/-- info: 'JainFirst.Unconditional.CylindricalEndData.sphereProductInclusion_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.sphereProductInclusion_isClosedEmbedding

/-- info: 'JainFirst.Unconditional.CylindricalEndData.exists_indexFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.exists_indexFamily

/-- info: 'JainFirst.Unconditional.CylindricalEndData.familyExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.familyExists

/-- info: 'JainFirst.Unconditional.CylindricalEndData.membersOfFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.membersOfFamily

/-- info: 'JainFirst.Unconditional.CylindricalEndData.endCollar_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.endCollar_univ

/-- info: 'JainFirst.Unconditional.CylindricalEndData.smallCollars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.smallCollars

/-- info: 'JainFirst.Unconditional.CylindricalEndData.endPerturbations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.endPerturbations

/-- info: 'JainFirst.Unconditional.CylindricalEndData.exists_height_endFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.exists_height_endFamilies

/-- info: 'JainFirst.Unconditional.CylindricalEndData.exists_height_smallCollar_endFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.exists_height_smallCollar_endFamilies

section Examples

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalOriginalEnds
open scoped Topology Manifold

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

example : FamilyExists G edge hRef upper hUpper hR := familyExists G edge hRef upper hUpper hR

example : MembersOfFamily G φ edge hRef upper hUpper hR := membersOfFamily G φ edge hRef upper hUpper hR

example : SmallCollars G edge hRef upper hUpper hR := smallCollars G edge hRef upper hUpper hR

example : EndPerturbations G φ edge hRef upper hUpper hR := endPerturbations G φ edge hRef upper hUpper hR

/-- At the selected common height: for every neighbourhood `N` of the chord starts, a collar `U ⊆ N` and an end
family `Q` over it with `EndMembers`, `Q.data 0 i` the seed of every index, and the final-frame data of any two
indices sharing the lower slice at every parameter. -/
example : ∃ a : Dart E → Vec3, ∀ N : Set (Dart E → UnitSphere),
    N ∈ 𝓝ˢ {x | ∃ (i : Finset E × Bool)
      (g : EndChord G edge hR (originalHeightData hRef upper hUpper a i) i), g.val chordStart = x} →
    ∃ U ⊆ N, EndCollar G edge hRef upper hUpper hR a U ∧
      ∃ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q ∧
        (∀ i, Q.data 0 i = originalHeightData hRef upper hUpper a i) ∧
        ∀ (p : JainFirst.Analysis.HilbertParameters) (i j : Finset E × Bool),
          (chordFinalFrameData (Q.data p i)
              (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0 =
            (chordFinalFrameData (Q.data p j)
              (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0 := by
  obtain ⟨a, -, -, h⟩ := exists_height_smallCollar_endFamilies G φ edge hRef upper hUpper hR
  refine ⟨a, fun N hN ↦ ?_⟩
  obtain ⟨U, hUN, hU, Q, hQ⟩ := h N hN
  exact ⟨U, hUN, hU, Q, hQ, fun i ↦ (hQ 0 i).2.2.2.2.1, fun p i j ↦ (hQ p i).2.2.2.2.2.2.2 j⟩

end Examples

end JainFirst.Unconditional.CylindricalEndData.Audit
