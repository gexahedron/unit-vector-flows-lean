module

public import JainFirst.CurvedAInfinity
public import Mathlib.CategoryTheory.Linear.Basic
public import TauCeti.Algebra.Module.GradedModule.Homology
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Cohomology of a parity-graded A∞ category

On the curvature-zero full subcategory, the unary operation defines the Hom cohomology
`ker m₁ / im m₁`. Composition is induced by the binary operation. The arity-two relation
gives the Leibniz rule, and the arity-three relation makes the associator a boundary on cycles.

An ordinary category requires identities. The geometric unit input is a closed even endomorphism
at each object, with both compositions acting as the identity modulo boundaries on cycles.
With this input the even cohomology forms a linear category. The cohomology and its graded
composition are defined for every curvature-zero category.
-/

public noncomputable section

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory

universe u v w

variable {R : Type w} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} R O} (C : AInfinityCategory Q)

/-- The cycles in the total Hom module. -/
abbrev Cycles (X Y : O) := LinearMap.ker (C.m.differential X Y)

/-- The total Hom cohomology. -/
abbrev HomCohomology (X Y : O) := (C.m.differential X Y).homology (C.differential_sq X Y)

/-- Send a cycle to its cohomology class. -/
abbrev cohomologyClass (X Y : O) : C.Cycles X Y →ₗ[R] C.HomCohomology X Y :=
  (C.m.differential X Y).homologyπ (C.differential_sq X Y)

/-- Every cohomology class has a cycle representative. -/
theorem cohomologyClass_surjective (X Y : O) : Function.Surjective (C.cohomologyClass X Y) :=
  (C.m.differential X Y).homologyπ_surjective _

/-- Two cycles represent the same class exactly when their difference is a boundary. -/
theorem cohomologyClass_eq_iff (X Y : O) (f g : C.Cycles X Y) :
    C.cohomologyClass X Y f = C.cohomologyClass X Y g ↔
      (f : Q.hom X Y) - (g : Q.hom X Y) ∈ LinearMap.range (C.m.differential X Y) := by
  rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply, Submodule.Quotient.eq]
  rfl

/-- The Hom differential is homogeneous of degree one. -/
theorem differential_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (C.m.differential X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ C.differential_mem_grade X Y hf

/-- The parity grading on Hom cohomology, induced by that on cochains. -/
def cohomologyGrading (X Y : O) : TauCeti.InternalGrading R (C.HomCohomology X Y) (ZMod 2) :=
  (Q.grading X Y).homology (C.differential_isHomogeneous X Y) (C.differential_sq X Y)

/-- A class of parity `p` is represented by a cycle of parity `p`. -/
theorem mem_cohomologyGrading_iff {X Y : O} {p : ZMod 2} {a : C.HomCohomology X Y} :
    a ∈ (C.cohomologyGrading X Y).piece p ↔
      ∃ f : C.Cycles X Y, (f : Q.hom X Y) ∈ (Q.grading X Y).piece p ∧
        C.cohomologyClass X Y f = a :=
  (Q.grading X Y).mem_homology_piece_iff _ _

private theorem comp_mem_cycles {X Y Z : O} (f : C.Cycles X Y) (g : C.Cycles Y Z) :
    C.m.comp X Y Z f g ∈ C.Cycles X Z := by
  rw [LinearMap.mem_ker, C.differential_comp X Y Z,
    LinearMap.mem_ker.mp f.property, LinearMap.mem_ker.mp g.property]
  simp

/-- The binary operation restricted to cycles. -/
def cyclesComp (X Y Z : O) : C.Cycles X Y →ₗ[R] C.Cycles Y Z →ₗ[R] C.Cycles X Z :=
  ((C.m.comp X Y Z).domRestrict₁₂ (C.Cycles X Y) (C.Cycles Y Z)).codRestrict₂
    (C.Cycles X Z).subtype Subtype.val_injective fun f g ↦ by
      rw [Submodule.range_subtype, LinearMap.domRestrict₁₂_apply]
      exact C.comp_mem_cycles f g

/-- Cycle composition is the binary operation on the underlying cochains. -/
@[simp]
theorem coe_cyclesComp {X Y Z : O} (f : C.Cycles X Y) (g : C.Cycles Y Z) :
    (C.cyclesComp X Y Z f g : Q.hom X Z) = C.m.comp X Y Z f g := by
  change (C.Cycles X Z).subtype (C.cyclesComp X Y Z f g) = _
  rw [cyclesComp, LinearMap.codRestrict₂_apply, LinearMap.domRestrict₁₂_apply]

private theorem cohomologyClass_cyclesComp_eq_zero_left {X Y Z : O}
    (f : C.Cycles X Y) (g : C.Cycles Y Z)
    (hf : (f : Q.hom X Y) ∈ LinearMap.range (C.m.differential X Y)) :
    C.cohomologyClass X Z (C.cyclesComp X Y Z f g) = 0 := by
  rw [LinearMap.homologyπ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_boundariesInKer,
    coe_cyclesComp]
  obtain ⟨x, hx⟩ := hf
  refine ⟨C.m.comp X Y Z x g, ?_⟩
  rw [C.differential_comp X Y Z, hx, LinearMap.mem_ker.mp g.property, map_zero, add_zero]

private theorem cohomologyClass_cyclesComp_eq_zero_right {X Y Z : O}
    (f : C.Cycles X Y) (g : C.Cycles Y Z)
    (hg : (g : Q.hom Y Z) ∈ LinearMap.range (C.m.differential Y Z)) :
    C.cohomologyClass X Z (C.cyclesComp X Y Z f g) = 0 := by
  rw [LinearMap.homologyπ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_boundariesInKer,
    coe_cyclesComp]
  obtain ⟨y, hy⟩ := hg
  refine ⟨C.m.comp X Y Z f y, ?_⟩
  rw [C.differential_comp X Y Z, hy, LinearMap.mem_ker.mp f.property, map_zero]
  simp

/-- The binary operation descends to a bilinear composition on Hom cohomology. -/
def cohomologyComp (X Y Z : O) :
    C.HomCohomology X Y →ₗ[R] C.HomCohomology Y Z →ₗ[R] C.HomCohomology X Z :=
  ((C.cyclesComp X Y Z).compr₂ (C.cohomologyClass X Z)).liftQ₂
    (C.m.differential X Y).boundariesInKer (C.m.differential Y Z).boundariesInKer
    (by
      intro f hf
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro g
      exact C.cohomologyClass_cyclesComp_eq_zero_left f g hf)
    (by
      intro g hg
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro f
      exact C.cohomologyClass_cyclesComp_eq_zero_right f g hg)

/-- The composite of two classes is the class of their cochain composite. -/
@[simp]
theorem cohomologyComp_class {X Y Z : O} (f : C.Cycles X Y) (g : C.Cycles Y Z) :
    C.cohomologyComp X Y Z (C.cohomologyClass X Y f) (C.cohomologyClass Y Z g) =
      C.cohomologyClass X Z (C.cyclesComp X Y Z f g) := by
  simp only [cohomologyComp, LinearMap.homologyπ_apply, LinearMap.liftQ₂_mk,
    LinearMap.compr₂_apply]

/-- Composition on cohomology adds parities. -/
theorem cohomologyComp_mem_grade {X Y Z : O} {p q : ZMod 2}
    {f : C.HomCohomology X Y} {g : C.HomCohomology Y Z}
    (hf : f ∈ (C.cohomologyGrading X Y).piece p) (hg : g ∈ (C.cohomologyGrading Y Z).piece q) :
    C.cohomologyComp X Y Z f g ∈ (C.cohomologyGrading X Z).piece (p + q) := by
  obtain ⟨f₀, hf₀, rfl⟩ := (C.mem_cohomologyGrading_iff).mp hf
  obtain ⟨g₀, hg₀, rfl⟩ := (C.mem_cohomologyGrading_iff).mp hg
  refine (C.mem_cohomologyGrading_iff).mpr ⟨C.cyclesComp X Y Z f₀ g₀, ?_,
    (C.cohomologyComp_class f₀ g₀).symm⟩
  simpa using C.comp_mem_grade X Y Z hf₀ hg₀

/-- The induced composition is associative on total cohomology. -/
theorem cohomologyComp_assoc {W X Y Z : O}
    (f : C.HomCohomology W X) (g : C.HomCohomology X Y) (h : C.HomCohomology Y Z) :
    C.cohomologyComp W Y Z (C.cohomologyComp W X Y f g) h =
      C.cohomologyComp W X Z f (C.cohomologyComp X Y Z g h) := by
  obtain ⟨f, rfl⟩ := C.cohomologyClass_surjective W X f
  obtain ⟨g, rfl⟩ := C.cohomologyClass_surjective X Y g
  obtain ⟨h, rfl⟩ := C.cohomologyClass_surjective Y Z h
  simp only [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
  refine ⟨C.m.ternary (W := W) (X := X) (Y := Y) (Z := Z) f g h, ?_⟩
  have he (x : Q.hom W Z) : -x = x := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R x, CharTwo.two_eq_zero (R := R), zero_smul]
  rw [sub_eq_add_neg, he]
  exact (C.comp_assoc_on_cycles (LinearMap.mem_ker.mp f.property)
    (LinearMap.mem_ker.mp g.property) (LinearMap.mem_ker.mp h.property)).symm

/-- Closed even cochains acting as identities on cohomology. The two unit laws ask that the
differences from the identity on cycles be boundaries. -/
structure CohomologicalUnits where
  /-- A representative at each object. -/
  cycle (X : O) : C.Cycles X X
  /-- Each representative has even parity. -/
  even (X : O) : (cycle X : Q.hom X X) ∈ (Q.grading X X).piece 0
  /-- Composing after the source unit acts as the identity modulo boundaries. -/
  left (X Y : O) (f : C.Cycles X Y) :
    C.m.comp X X Y (cycle X) f - (f : Q.hom X Y) ∈ LinearMap.range (C.m.differential X Y)
  /-- Composing before the target unit acts as the identity modulo boundaries. -/
  right (X Y : O) (f : C.Cycles X Y) :
    C.m.comp X Y Y f (cycle Y) - (f : Q.hom X Y) ∈ LinearMap.range (C.m.differential X Y)

/-- The degree-zero cohomology module used for the ordinary cohomology category. -/
abbrev HomCohomologyZero (X Y : O) := (C.cohomologyGrading X Y).piece 0

/-- Composition restricted to the degree-zero cohomology modules. -/
def evenComp (X Y Z : O) :
    C.HomCohomologyZero X Y →ₗ[R] C.HomCohomologyZero Y Z →ₗ[R] C.HomCohomologyZero X Z :=
  ((C.cohomologyComp X Y Z).domRestrict₁₂ (C.HomCohomologyZero X Y)
    (C.HomCohomologyZero Y Z)).codRestrict₂
      (C.HomCohomologyZero X Z).subtype Subtype.val_injective fun f g ↦ by
        rw [Submodule.range_subtype, LinearMap.domRestrict₁₂_apply]
        simpa only [add_zero] using C.cohomologyComp_mem_grade f.property g.property

/-- Degree-zero composition agrees with composition on the total cohomology. -/
theorem coe_evenComp {X Y Z : O}
    (f : C.HomCohomologyZero X Y) (g : C.HomCohomologyZero Y Z) :
    (C.evenComp X Y Z f g : C.HomCohomology X Z) = C.cohomologyComp X Y Z f g := by
  change (C.HomCohomologyZero X Z).subtype (C.evenComp X Y Z f g) = _
  rw [evenComp, LinearMap.codRestrict₂_apply, LinearMap.domRestrict₁₂_apply]

/-- The objects of the linear category with degree-zero Hom cohomology, for a choice of units. -/
structure CohomologyCategory (_U : C.CohomologicalUnits) where
  /-- The underlying A∞ object. -/
  obj : O

variable {C} (U : C.CohomologicalUnits)

/-- Identities are the chosen unit classes and composition is induced by the binary operation. -/
instance : Category (C.CohomologyCategory U) where
  Hom X Y := C.HomCohomologyZero X.obj Y.obj
  id X := ⟨C.cohomologyClass _ _ (U.cycle X.obj),
    (C.mem_cohomologyGrading_iff).mpr ⟨U.cycle X.obj, U.even X.obj, rfl⟩⟩
  comp {X Y Z} f g := C.evenComp X.obj Y.obj Z.obj f g
  id_comp {X Y} f := by
    apply Subtype.ext
    rw [coe_evenComp]
    obtain ⟨f₀, hf⟩ := C.cohomologyClass_surjective X.obj Y.obj f
    rw [← hf, cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact U.left X.obj Y.obj f₀
  comp_id {X Y} f := by
    apply Subtype.ext
    rw [coe_evenComp]
    obtain ⟨f₀, hf⟩ := C.cohomologyClass_surjective X.obj Y.obj f
    rw [← hf, cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact U.right X.obj Y.obj f₀
  assoc {W X Y Z} f g h := by
    apply Subtype.ext
    simp only [coe_evenComp]
    exact C.cohomologyComp_assoc (W := W.obj) (X := X.obj) (Y := Y.obj) (Z := Z.obj)
      f.val g.val h.val

/-- The descended composition is additive in both arguments. -/
instance : Preadditive (C.CohomologyCategory U) where
  homGroup X Y := inferInstanceAs (AddCommGroup (C.HomCohomologyZero X.obj Y.obj))
  add_comp X Y Z f f' g := (C.evenComp X.obj Y.obj Z.obj).map_add₂ f f' g
  comp_add X Y Z f g g' := (C.evenComp X.obj Y.obj Z.obj f).map_add g g'

/-- The degree-zero cohomology category is linear over the ground ring. -/
instance : Linear R (C.CohomologyCategory U) where
  homModule X Y := inferInstanceAs (Module R (C.HomCohomologyZero X.obj Y.obj))
  smul_comp X Y Z r f g := (C.evenComp X.obj Y.obj Z.obj).map_smul₂ r f g
  comp_smul X Y Z f r g := (C.evenComp X.obj Y.obj Z.obj f).map_smul r g

/-- Categorical composition agrees with the composition on total cohomology. -/
theorem cohomologyCategory_comp {X Y Z : C.CohomologyCategory U} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (show C.HomCohomologyZero X.obj Z.obj from f ≫ g).val =
      C.cohomologyComp X.obj Y.obj Z.obj
        (show C.HomCohomologyZero X.obj Y.obj from f).val
        (show C.HomCohomologyZero Y.obj Z.obj from g).val :=
  C.coe_evenComp (X := X.obj) (Y := Y.obj) (Z := Z.obj) f g

end JainFirst.AInfinityCategory
