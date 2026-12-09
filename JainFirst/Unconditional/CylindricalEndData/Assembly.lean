module

public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas

/-!
# Assembly of `cylindrical-test-curves--end-perturbations` from its packages

* `endPerturbations_of_packages`: `FamilyExists` and `MembersOfFamily` give the action `EndPerturbations`.
* `exists_height_endFamilies_of_endPerturbations`: the hypotheses `hEnd`, `hFinite` of the action are supplied, at
  one height, by the proved selector `exists_nativeCylindricalEnds_aligned_references`
  (`Pairwise/NativeCylindricalEndsAlignedReferences.lean:50`, node `transverse-test-image--common-height-family`;
  its conjuncts are the nodes `cylindrical-test-curves--end-nondegeneracy` (endpoint form) and
  `cylindrical-test-curves--compact-end-chords-finite`).
* Consumer fits for `cylindrical-test-curves--aligned-reference-cylinder`: every member's final-frame data have the
  common lower slice of the index `(∅, false)` (the exact premise `hLower` of `NativeCylindricalEdgeFirst.data_at_lower`
  after the selected-edge transport), and at `p = 0` the final-frame data are literally `originalFinalData`, so the
  cylinder over `Q(0)` is the existing `actualSharedData`.

Implications between statements only; the packages `FamilyExists`, `MembersOfFamily` are not proved here.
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

/-- **Assembly.** The two packages give the action. -/
theorem endPerturbations_of_packages
    (hF : FamilyExists G edge hRef upper hUpper hR)
    (hM : MembersOfFamily G φ edge hRef upper hUpper hR) :
    EndPerturbations G φ edge hRef upper hUpper hR := by
  intro a hEnd hFinite U hU
  obtain ⟨Q⟩ := hF a U hU
  exact ⟨Q, hM a hEnd hFinite U Q⟩

/-- **Hypotheses from proved nodes.** At the height of the proved simultaneous selector (one invocation, the same
`a` for all indices), the action supplies an end family for every collar. -/
theorem exists_height_endFamilies_of_endPerturbations
    (h : EndPerturbations G φ edge hRef upper hUpper hR) :
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1) (originalHeightData hRef upper hUpper a i)
          (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
      (∀ i : Finset E × Bool, Finite (EndChord G edge hR (originalHeightData hRef upper hUpper a i) i)) ∧
      ∀ U : Set (Dart E → UnitSphere), EndCollar G edge hRef upper hUpper hR a U →
        ∃ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q := by
  obtain ⟨a, hEnd, hFinite, -⟩ :=
    exists_nativeCylindricalEnds_aligned_references G φ hRef upper hUpper hR
      (Fact.out (p := R < 1 / 8)) edge
  exact ⟨a, hEnd, hFinite, h a hEnd hFinite⟩

/-- **Consumer fit (cylinder, lower slice).** Every member has, at every index, the final-frame lower slice of the
index `(∅, false)`: the analogue of `originalFinalData_freeze_zero` for the perturbed end paths. -/
theorem EndMembers.finalFrame_freeze_zero {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily hRef upper hUpper a U} (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
    (p : HilbertParameters) (i : Finset E × Bool) :
    (chordFinalFrameData (Q.data p i) (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0 =
      (chordFinalFrameData (Q.data p (∅, false))
        (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0 :=
  (hQ p i).2.2.2.2.2.2.2 (∅, false)

/-- **Consumer fit (cylinder, seed).** At `p = 0` the final-frame data of every index are literally the original
final-frame data, so the cylinder built over `Q(0)` is the existing `actualSharedData`. -/
theorem EndMembers.finalFrame_zero {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily hRef upper hUpper a U} (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
    (i : Finset E × Bool) :
    chordFinalFrameData (Q.data 0 i) (sphereProductForm_isSymplectic (Dart E)) =
      originalFinalData hRef upper hUpper a i := by
  rw [(hQ 0 i).2.2.2.2.1]
  rfl

end JainFirst.Unconditional.CylindricalEndData
