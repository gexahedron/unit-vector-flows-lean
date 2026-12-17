module

public import JainFirst.Unconditional.CylindricalEndData.Assembly
public import JainFirst.Unconditional.CylindricalEndData.Construction
public import JainFirst.Unconditional.CylindricalEndData.Members
public import JainFirst.Unconditional.CylindricalEndData.Collars

/-!
# The action `cylindrical-test-curves--end-perturbations`, closed

* `endPerturbations : EndPerturbations G φ edge hRef upper hUpper hR`, with no hypothesis: the packages
  `familyExists` (`Construction.lean`) and `membersOfFamily` (`Members.lean`) through the checked assembly
  `endPerturbations_of_packages` (`Assembly.lean`).
* `exists_height_endFamilies`: at the height of the proved simultaneous selector
  `exists_nativeCylindricalEnds_aligned_references` (node `transverse-test-image--common-height-family`), with its
  endpoint nondegeneracy and finite chord carriers, every collar carries an end family with `EndMembers`.
* `exists_height_smallCollar_endFamilies`: the same with a collar inside any prescribed neighbourhood of the chord
  starts (package K, `Collars.lean`), so the collar hypothesis of the action is not vacuous and can be shrunk.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- **The action `cylindrical-test-curves--end-perturbations`.** -/
theorem endPerturbations : EndPerturbations G φ edge hRef upper hUpper hR :=
  endPerturbations_of_packages G φ edge hRef upper hUpper hR
    (familyExists G edge hRef upper hUpper hR) (membersOfFamily G φ edge hRef upper hUpper hR)

/-- **Consumer fit.** The selected common height of the proved selector, with its end hypotheses, and an end family
over every collar. -/
theorem exists_height_endFamilies :
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1) (originalHeightData hRef upper hUpper a i)
          (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
      (∀ i : Finset E × Bool, Finite (EndChord G edge hR (originalHeightData hRef upper hUpper a i) i)) ∧
      ∀ U : Set (Dart E → UnitSphere), EndCollar G edge hRef upper hUpper hR a U →
        ∃ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q :=
  exists_height_endFamilies_of_endPerturbations G φ edge hRef upper hUpper hR
    (endPerturbations G φ edge hRef upper hUpper hR)

/-- **Consumer fit with small collars.** At the selected common height, every neighbourhood of the chord starts
contains a collar carrying an end family with `EndMembers`. -/
theorem exists_height_smallCollar_endFamilies :
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1) (originalHeightData hRef upper hUpper a i)
          (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
      (∀ i : Finset E × Bool, Finite (EndChord G edge hR (originalHeightData hRef upper hUpper a i) i)) ∧
      ∀ N : Set (Dart E → UnitSphere),
        N ∈ 𝓝ˢ {x | ∃ (i : Finset E × Bool)
          (g : EndChord G edge hR (originalHeightData hRef upper hUpper a i) i), g.val chordStart = x} →
        ∃ U ⊆ N, EndCollar G edge hRef upper hUpper hR a U ∧
          ∃ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q := by
  obtain ⟨a, hEnd, hFinite, h⟩ := exists_height_endFamilies G φ edge hRef upper hUpper hR
  refine ⟨a, hEnd, hFinite, fun N hN ↦ ?_⟩
  obtain ⟨U, hUN, hU⟩ := smallCollars G edge hRef upper hUpper hR a hFinite N hN
  exact ⟨U, hUN, hU, h U hU⟩

end JainFirst.Unconditional.CylindricalEndData
