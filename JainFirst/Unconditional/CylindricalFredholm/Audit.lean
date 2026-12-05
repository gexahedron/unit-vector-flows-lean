module

public import JainFirst.Unconditional.CylindricalFredholm.Main

/-!
# Axiom audit of the provable part of `cylindrical-test-curves--all-strip-fredholm`

Every public theorem of `FamilyStripFamilies.lean`, `FamilySections.lean` and `Main.lean` depends only
on the three standard axioms (enforced by `#guard_msgs`). The `example`s confirm that each frozen
statement of `Statements.lean` (`FamilyOrdinarySections`, `FamilyCountCap`,
`FamilyJointCountSpectralWeight`, and `FamilySelection` from a family window) is proved with no further
hypothesis, and give the non-vacuity checks: on the retained height of the proved selector and actual
admissible families the windows exist, and at the parameter `0` they are the proved baseline windows
`CylindricalGraphFredholm.ordinaryCountWindow` at a positive weight.
The moving-boundary comparison and homotopy strips (Part B) are not asserted and have no check here.
-/

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.exists_mixedStageCobordismRelativeFamilyUniformStripFamilies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  JainFirst.Unconditional.CylindricalFredholm.exists_mixedStageCobordismRelativeFamilyUniformStripFamilies

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.family_outgoing_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.family_outgoing_window

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.family_incoming_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.family_incoming_window

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.familyOrdinarySections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.familyOrdinarySections

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.familyCountCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.familyCountCap

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.familyJointCountSpectralWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.familyJointCountSpectralWeight

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.familySelection_of_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.familySelection_of_window

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.familySelection_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.familySelection_exists

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.familyJointCountSpectralSelection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.familyJointCountSpectralSelection

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.familyCountWindow_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.familyCountWindow_zero

/--
info: 'JainFirst.Unconditional.CylindricalFredholm.exists_retained_family_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalFredholm.exists_retained_family_windows

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalFredholm.AuditCheck

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Unconditional.CylindricalFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

/-- Part A, exactly the frozen statement. -/
example : FamilyOrdinarySections G φ edge hRef upper hUpper hR W :=
  familyOrdinarySections G φ edge hRef upper hUpper hR W

/-- Part A', cap form, exactly the frozen statement. -/
example : FamilyCountCap G φ edge hRef upper hUpper hR W :=
  familyCountCap G φ edge hRef upper hUpper hR W

/-- Part A', selection form, exactly the frozen statement. -/
example : FamilyJointCountSpectralWeight G φ edge hRef upper hUpper hR W :=
  familyJointCountSpectralWeight G φ edge hRef upper hUpper hR W

/-- The frozen consumer shape `FamilySelection` from any family window. -/
example (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) (s : Finset E)
    (F : ActualFamily W edge hRef upper hUpper s a) {r η : ℝ}
    (h : FamilyCountWindow G φ edge hRef upper hUpper hR W a hprofile s F r η) :
    FamilySelection G φ edge hRef upper hUpper hR W a hprofile s F r η :=
  familySelection_of_window G φ edge hRef upper hUpper hR W a hprofile s F h

/-- Non-vacuity with content: on the retained height of the proved selector and actual admissible
families, every stage has an outgoing family window, every proper stage an incoming one, and each of
these windows contains a positive weight at which the member `F.data 0` (the baseline) has the proved
baseline window `ordinaryCountWindow`. -/
example : ∃ a : Dart E → Vec3, ∃ Fam : ∀ s : Finset E, ActualFamily W edge hRef upper hUpper s a,
    (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      FamilyCountWindow G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile W.H (W.C + 1)) s (Fam s) r η ∧
      ordinaryCountWindow G φ edge hRef upper hUpper hR a
        (contDiff_cylindricalTestProfile W.H (W.C + 1)) s (η / 2)) ∧
    (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      FamilyCountWindow G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s (Fam s) r η ∧
      ordinaryCountWindow G φ edge hRef upper hUpper hR a
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s (η / 2)) := by
  obtain ⟨a, Fam, hOut, hIn⟩ := exists_retained_family_windows G φ edge hRef upper hUpper hR W
  refine ⟨a, Fam, fun s ↦ ?_, fun s he ↦ ?_⟩
  · obtain ⟨r, hr, η, hη, hηr, hW⟩ := hOut s
    exact ⟨r, hr, η, hη, hηr, hW, familyCountWindow_zero G φ edge hRef upper hUpper hR W a _ s
      (Fam s) hr hη hηr hW (half_lt_self hη)⟩
  · obtain ⟨r, hr, η, hη, hηr, hW⟩ := hIn s he
    exact ⟨r, hr, η, hη, hηr, hW, familyCountWindow_zero G φ edge hRef upper hUpper hR W a _ s
      (Fam s) hr hη hηr hW (half_lt_self hη)⟩

end JainFirst.Unconditional.CylindricalFredholm.AuditCheck
