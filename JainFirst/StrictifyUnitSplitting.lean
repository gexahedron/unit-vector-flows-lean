module

public import JainFirst.StrictifyUnitContraction
public import JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.ParityCohomologicalUnitTransport

/-!
# Splitting a cohomological unit in a parity Hom complex

For a unit with nonzero cohomology class, the Hom contraction can choose that exact unit
cochain as representative and annihilate it with its homotopy. The resulting scalar
functional is even and kills boundaries. No finite-dimensionality assumption is needed.

For a zero unit class, both adjacent Hom cohomologies vanish. Under the binary chain unit
laws, composition with the explicit primitive of the unit contracts those Hom complexes.
These two cases exhaust the objects; a nonboundary unit is never silently assumed.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.Strictify

open TauCeti

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits)

private theorem exists_unitClassRetraction (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    ∃ π : Module.Dual K (C.HomCohomology X X),
      π (C.cohomologyClass X X (U.cycle X)) = 1 ∧
        ∀ x ∈ (C.cohomologyGrading X X).piece 1, π x = 0 :=
  JainFirst.Strictify.exists_even_retraction (C.cohomologyGrading X X)
    (C.mem_cohomologyGrading_iff.mpr ⟨U.cycle X, U.even X, rfl⟩) hne

/-- An even scalar retraction of a nonzero unit class. -/
def unitClassRetraction (X : O) (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    Module.Dual K (C.HomCohomology X X) :=
  Classical.choose (exists_unitClassRetraction C U X hne)

/-- The chosen scalar retraction takes the unit class to one. -/
theorem unitClassRetraction_unit (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    unitClassRetraction C U X hne (C.cohomologyClass X X (U.cycle X)) = 1 :=
  (Classical.choose_spec (exists_unitClassRetraction C U X hne)).1

/-- The chosen scalar retraction vanishes on odd cohomology. -/
theorem unitClassRetraction_odd (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0)
    (x : C.HomCohomology X X) (hx : x ∈ (C.cohomologyGrading X X).piece 1) :
    unitClassRetraction C U X hne x = 0 :=
  (Classical.choose_spec (exists_unitClassRetraction C U X hne)).2 x hx

/-- The corresponding scalar chain retraction on the original endomorphism complex. -/
@[expose]
def unitChainRetraction (X : O) (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    Module.Dual K (Q.hom X X) :=
  unitClassRetraction C U X hne ∘ₗ (C.homCohomologyContraction X X).proj

/-- The scalar chain retraction takes the given unit cochain to one. -/
theorem unitChainRetraction_unit (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    unitChainRetraction C U X hne (U.cycle X) = 1 := by
  rw [unitChainRetraction, LinearMap.comp_apply, C.homCohomologyContraction_proj_cycle]
  exact unitClassRetraction_unit C U X hne

/-- The scalar retraction is a chain map to the field with zero differential. -/
theorem unitChainRetraction_differential (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    unitChainRetraction C U X hne ∘ₗ C.m.differential X X = 0 := by
  ext x
  simp [unitChainRetraction]

/-- The scalar chain retraction vanishes on odd cochains. -/
theorem unitChainRetraction_odd (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0)
    (x : Q.hom X X) (hx : x ∈ (Q.grading X X).piece 1) :
    unitChainRetraction C U X hne x = 0 := by
  apply unitClassRetraction_odd
  simpa only [add_zero] using
    (C.homCohomologyContraction_proj_isHomogeneous X X).map_mem hx

/-- A special Hom contraction which represents a nonzero unit class by its given cochain. -/
@[expose]
def unitAdaptedContraction (X : O) (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    LinearSpecialContraction (C.m.differential X X)
      (0 : Module.End K (C.HomCohomology X X)) :=
  JainFirst.Strictify.adaptCycle (C.homCohomologyContraction X X) (C.differential_sq X X)
    (U.cycle X) (LinearMap.mem_ker.mp (U.cycle X).property)
    (unitClassRetraction C U X hne)

/-- The unit-adapted contraction keeps the original cohomology projection. -/
@[simp]
theorem unitAdaptedContraction_proj (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    (unitAdaptedContraction C U X hne).proj = (C.homCohomologyContraction X X).proj := rfl

/-- The adapted representative of the unit class is exactly the specified unit cochain. -/
theorem unitAdaptedContraction_incl_unit (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    (unitAdaptedContraction C U X hne).incl
      (C.cohomologyClass X X (U.cycle X)) = (U.cycle X : Q.hom X X) := by
  have hπ : unitClassRetraction C U X hne
      ((C.homCohomologyContraction X X).proj (U.cycle X)) = 1 := by
    rw [C.homCohomologyContraction_proj_cycle]
    exact unitClassRetraction_unit C U X hne
  simpa only [unitAdaptedContraction, JainFirst.Strictify.adaptCycle_proj,
    C.homCohomologyContraction_proj_cycle] using
    JainFirst.Strictify.adaptCycle_incl_proj (C.homCohomologyContraction X X)
      (C.differential_sq X X) (U.cycle X) (LinearMap.mem_ker.mp (U.cycle X).property)
      (unitClassRetraction C U X hne) hπ

/-- The adapted homotopy annihilates the specified unit cochain. -/
theorem unitAdaptedContraction_homotopy_unit (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    (unitAdaptedContraction C U X hne).homotopy (U.cycle X) = 0 := by
  apply JainFirst.Strictify.adaptCycle_homotopy_cycle
  rw [C.homCohomologyContraction_proj_cycle]
  exact unitClassRetraction_unit C U X hne

/-- The unit-adapted inclusion is even. -/
theorem unitAdaptedContraction_incl_isHomogeneous (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    TauCeti.LinearMap.IsHomogeneous (unitAdaptedContraction C U X hne).incl
      (C.cohomologyGrading X X).piece (Q.grading X X).piece (0 : ZMod 2) := by
  apply JainFirst.Strictify.adaptCycle_incl_isHomogeneous
    (c := C.homCohomologyContraction X X)
    (G := Q.grading X X) (H := C.cohomologyGrading X X)
    (C.homCohomologyContraction_incl_isHomogeneous X X)
    (C.homCohomologyContraction_homotopy_isHomogeneous X X)
    (C.differential_isHomogeneous X X) _ _ _ (U.even X)
  exact unitClassRetraction_odd C U X hne

/-- The unit-adapted homotopy is odd. -/
theorem unitAdaptedContraction_homotopy_isHomogeneous (X : O)
    (hne : C.cohomologyClass X X (U.cycle X) ≠ 0) :
    TauCeti.LinearMap.IsHomogeneous (unitAdaptedContraction C U X hne).homotopy
      (Q.grading X X).piece (Q.grading X X).piece (1 : ZMod 2) := by
  apply JainFirst.Strictify.adaptCycle_homotopy_isHomogeneous
    (c := C.homCohomologyContraction X X)
    (G := Q.grading X X) (H := C.cohomologyGrading X X)
    (C.homCohomologyContraction_proj_isHomogeneous X X)
    (C.homCohomologyContraction_homotopy_isHomogeneous X X) _ _ _ (U.even X)
  exact unitClassRetraction_odd C U X hne

/-- A zero source-unit class forces every outgoing Hom cohomology class to vanish. -/
theorem cohomology_eq_zero_of_source_unitClass_eq_zero (X Y : O)
    (hzero : C.cohomologyClass X X (U.cycle X) = 0) (a : C.HomCohomology X Y) : a = 0 := by
  have h := U.cohomologyComp_unit_left X Y a
  change C.cohomologyComp X X Y (C.cohomologyClass X X (U.cycle X)) a = a at h
  simpa only [hzero, map_zero, LinearMap.zero_apply] using h.symm

/-- A zero target-unit class forces every incoming Hom cohomology class to vanish. -/
theorem cohomology_eq_zero_of_target_unitClass_eq_zero (X Y : O)
    (hzero : C.cohomologyClass Y Y (U.cycle Y) = 0) (a : C.HomCohomology X Y) : a = 0 := by
  have h := U.cohomologyComp_unit_right X Y a
  change C.cohomologyComp X Y Y a (C.cohomologyClass Y Y (U.cycle Y)) = a at h
  simpa only [hzero, map_zero] using h.symm

/-- The original Hom homotopy gives a primitive when the unit class vanishes. -/
theorem differential_unit_primitive (X : O)
    (hzero : C.cohomologyClass X X (U.cycle X) = 0) :
    C.m.differential X X ((C.homCohomologyContraction X X).homotopy (U.cycle X)) =
      (U.cycle X : Q.hom X X) := by
  have h := LinearMap.congr_fun
    (C.homCohomologyContraction X X).dM_comp_homotopy_add_homotopy_comp_dM (U.cycle X)
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.mem_ker.mp (U.cycle X).property, map_zero, add_zero,
    C.homCohomologyContraction_proj_cycle, hzero, sub_zero] using h

/-- Multiplication by the primitive of a boundary source unit contracts an outgoing Hom.
The binary left-unit law is an explicit chain-level input. -/
theorem source_unit_primitive_contracts (X Y : O)
    (hleft : ∀ a : Q.hom X Y, C.m.comp X X Y (U.cycle X) a = a)
    (hzero : C.cohomologyClass X X (U.cycle X) = 0) (a : Q.hom X Y) :
    let h := (C.homCohomologyContraction X X).homotopy (U.cycle X)
    C.m.differential X Y (C.m.comp X X Y h a) +
      C.m.comp X X Y h (C.m.differential X Y a) = a := by
  dsimp only
  rw [C.differential_comp, differential_unit_primitive C U X hzero, hleft]
  have hh (b : Q.hom X Y) : b + b = 0 := by
    rw [← two_smul K b, CharTwo.two_eq_zero, zero_smul]
  rw [add_assoc, hh, add_zero]

/-- Multiplication by the primitive of a boundary target unit contracts an incoming Hom.
The binary right-unit law is an explicit chain-level input. -/
theorem target_unit_primitive_contracts (X Y : O)
    (hright : ∀ a : Q.hom X Y, C.m.comp X Y Y a (U.cycle Y) = a)
    (hzero : C.cohomologyClass Y Y (U.cycle Y) = 0) (a : Q.hom X Y) :
    let h := (C.homCohomologyContraction Y Y).homotopy (U.cycle Y)
    C.m.differential X Y (C.m.comp X Y Y a h) +
      C.m.comp X Y Y (C.m.differential X Y a) h = a := by
  dsimp only
  rw [C.differential_comp, differential_unit_primitive C U Y hzero, hright]
  have hh (b : Q.hom X Y) : b + b = 0 := by
    rw [← two_smul K b, CharTwo.two_eq_zero, zero_smul]
  rw [add_right_comm, hh, zero_add]

/-- A unit admits an even scalar chain retraction exactly when its class is nonzero. -/
theorem unitClass_ne_zero_iff_exists_even_chain_retraction (X : O) :
    C.cohomologyClass X X (U.cycle X) ≠ 0 ↔
      ∃ π : Module.Dual K (Q.hom X X), π (U.cycle X) = 1 ∧
        π ∘ₗ C.m.differential X X = 0 ∧
        ∀ x ∈ (Q.grading X X).piece 1, π x = 0 := by
  constructor
  · intro hne
    exact ⟨unitChainRetraction C U X hne, unitChainRetraction_unit C U X hne,
      unitChainRetraction_differential C U X hne, unitChainRetraction_odd C U X hne⟩
  · rintro ⟨π, hπe, hπd, _⟩ hzero
    have h := LinearMap.congr_fun hπd
      ((C.homCohomologyContraction X X).homotopy (U.cycle X))
    simp only [LinearMap.comp_apply, differential_unit_primitive C U X hzero,
      hπe, LinearMap.zero_apply] at h
    exact one_ne_zero h

end JainFirst.AInfinityCategory.Strictify
