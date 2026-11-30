module

public import JainFirst.BarTwistedComposition
public import JainFirst.BarSuffixEquationsClosed
import all JainFirst.ParityBarFactorization
import all JainFirst.TwistedTransportCategory
import all JainFirst.AInfinityCohomology
import all JainFirst.TwistedComplexComparison
import all JainFirst.TwistedComplexShifts
import all JainFirst.TwistedComplexHom
import all JainFirst.TwistedUnits
import all JainFirst.OneSidedTwistedComplex

/-!
# Cohomology realization of the finite bar factorization

Closed even matrices represent morphisms in the canonical cohomology category of twisted
complexes. The singleton cohomology comparison identifies the bar evaluation with the
composition of the two closed matrices supplied by the finite suffix construction.
-/

public noncomputable section

open CategoryTheory

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

set_option allowUnsafeReducibility true in
attribute [local reducible] homQuiver ParityLinearQuiver.ofHom
  instCategoryCohomologyCategory instPreadditiveCohomologyCategory
  instLinearCohomologyCategory
attribute [local irreducible] twistedCategory

private def singletonTotalEquiv (X Y : O) :
    (twistedCategory C).HomCohomology (single C X 0) (single C Y 0) ≃ₗ[K]
      C.HomCohomology X Y :=
  (singleCochainEquiv X Y 0 0).homologyEquiv
    ((twistedCategory C).differential_sq (single C X 0) (single C Y 0))
    (C.differential_sq X Y)
    (by rw [twistedCategory_differential]; exact singleCochainEquiv_chain X Y 0 0)

private def singletonCycle (X Y : O)
    (z : (twistedCategory C).Cycles (single C X 0) (single C Y 0)) : C.Cycles X Y :=
  ⟨singleCochainEquiv X Y 0 0 z.val, LinearMap.mem_ker.mpr (by
    have h := LinearMap.congr_fun (singleCochainEquiv_chain (C := C) X Y 0 0) z.val
    rw [← twistedCategory_differential] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [← h, LinearMap.mem_ker.mp z.property, map_zero])⟩

private theorem singletonTotalEquiv_class (X Y : O)
    (z : (twistedCategory C).Cycles (single C X 0) (single C Y 0)) :
    singletonTotalEquiv C X Y
      ((twistedCategory C).cohomologyClass (single C X 0) (single C Y 0) z) =
      C.cohomologyClass X Y (singletonCycle C X Y z) := by
  simp only [singletonTotalEquiv, LinearMap.homologyπ_apply]
  exact LinearEquiv.homologyEquiv_mk (singleCochainEquiv X Y 0 0)
    ((twistedCategory C).differential_sq (single C X 0) (single C Y 0))
    (C.differential_sq X Y)
    (by rw [twistedCategory_differential]; exact singleCochainEquiv_chain X Y 0 0) z

private theorem singletonTotalEquiv_mem (X Y : O)
    (z : (twistedCategory C).HomCohomology (single C X 0) (single C Y 0)) :
    singletonTotalEquiv C X Y z ∈ (C.cohomologyGrading X Y).piece 0 ↔
      z ∈ ((twistedCategory C).cohomologyGrading _ _).piece 0 := by
  let TC := twistedCategory C
  let e := singleCochainEquiv (C := C) X Y 0 0
  let down (a : C.Cycles X Y) : TC.Cycles (single C X 0) (single C Y 0) :=
    ⟨e.symm a.val, LinearMap.mem_ker.mpr (by
      change (twistedCategory C).m.differential _ _ (e.symm a.val) = 0
      rw [twistedCategory_differential]
      apply e.injective
      have h := LinearMap.congr_fun (singleCochainEquiv_chain (C := C) X Y 0 0)
        (e.symm a.val)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      change e (homDifferential _ _ (e.symm a.val)) = C.m.differential X Y (e (e.symm a.val))
        at h
      rw [h, e.apply_symm_apply, LinearMap.mem_ker.mp a.property, map_zero])⟩
  rw [C.mem_cohomologyGrading_iff, TC.mem_cohomologyGrading_iff]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨down a, ?_, (singletonTotalEquiv C X Y).injective ?_⟩
    · apply (singleCochainEquiv_mem_piece X Y 0 0 0 _).mp
      simpa only [zero_add, sub_zero, e, down, LinearEquiv.apply_symm_apply] using ha
    · rw [singletonTotalEquiv_class]
      have he' : singletonCycle C X Y (down a) = a :=
        Subtype.ext (e.apply_symm_apply a.val)
      rw [he']
      exact he
  · rintro ⟨a, ha, rfl⟩
    refine ⟨singletonCycle C X Y a, ?_, (singletonTotalEquiv_class C X Y a).symm⟩
    simpa only [singletonCycle, zero_add, sub_zero] using
      (singleCochainEquiv_mem_piece X Y 0 0 0 a.val).mpr ha

/-- The singleton comparison from the twisted category to the original even Hom cohomology. -/
def singletonHomEquiv (X Y : O) :
    (twistedCategory C).HomCohomologyZero (single C X 0) (single C Y 0) ≃ₗ[K]
      C.HomCohomologyZero X Y where
  toFun z := ⟨singletonTotalEquiv C X Y z.val,
    (singletonTotalEquiv_mem C X Y z.val).mpr z.property⟩
  invFun z := ⟨(singletonTotalEquiv C X Y).symm z.val,
    (singletonTotalEquiv_mem C X Y _).mp (by
      rw [LinearEquiv.apply_symm_apply]; exact z.property)⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

variable (U : C.StrictUnits)

/-- The canonical ordinary category of twisted complexes and even Hom cohomology. -/
abbrev CohomologyRealization := (twistedCategory C).CohomologyCategory (twistedUnits C U)

/-- Regard a twisted complex as an object of its cohomology category. -/
abbrev cohomologyRealize (T : C.OneSidedTwistedComplex) : CohomologyRealization C U := ⟨T⟩

private def closedCycle (T S : C.OneSidedTwistedComplex) :
    TwoSidedBar.closedEven C T S →ₗ[K] (twistedCategory C).Cycles T S :=
  (TwoSidedBar.closedEven C T S).subtype.codRestrict _ (by
    intro z
    change (twistedCategory C).m.differential T S z.val = 0
    rw [twistedCategory_differential]
    exact z.property.2)

private def realizationHomEquiv
    (TC : AInfinityCategory (homQuiver C)) (V : TC.CohomologicalUnits)
    (T S : C.OneSidedTwistedComplex) :
    TC.HomCohomologyZero T S ≃ₗ[K]
      ((⟨T⟩ : TC.CohomologyCategory V) ⟶ ⟨S⟩) :=
  LinearEquiv.refl K _

/-- The canonical class of a closed even twisted cochain. -/
def closedClass (T S : C.OneSidedTwistedComplex) :
    TwoSidedBar.closedEven C T S →ₗ[K] (cohomologyRealize C U T ⟶ cohomologyRealize C U S) :=
  (realizationHomEquiv C (twistedCategory C) (twistedUnits C U) T S).toLinearMap ∘ₗ
    ((((twistedCategory C).cohomologyClass T S) ∘ₗ closedCycle C T S).codRestrict _
      (fun z ↦ ((twistedCategory C).mem_cohomologyGrading_iff).mpr
        ⟨closedCycle C T S z, z.property.1, rfl⟩))

private theorem closedClass_val (T S : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C T S) :
    (show (twistedCategory C).HomCohomologyZero T S from closedClass C U T S f).val =
      (twistedCategory C).cohomologyClass T S (closedCycle C T S f) := rfl

private theorem closedClass_comp_val (T S V : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C T S) (g : TwoSidedBar.closedEven C S V) :
    (show (twistedCategory C).HomCohomologyZero T V from
      closedClass C U T S f ≫ closedClass C U S V g).val =
      (twistedCategory C).cohomologyClass T V ((twistedCategory C).cyclesComp T S V
        (closedCycle C T S f) (closedCycle C S V g)) := by
  calc
    _ = (twistedCategory C).cohomologyComp T S V
        (show (twistedCategory C).HomCohomologyZero T S from closedClass C U T S f).val
        (show (twistedCategory C).HomCohomologyZero S V from closedClass C U S V g).val :=
      (twistedCategory C).cohomologyCategory_comp
        (U := twistedUnits C U) (X := cohomologyRealize C U T)
        (Y := cohomologyRealize C U S) (Z := cohomologyRealize C U V)
        (closedClass C U T S f) (closedClass C U S V g)
    _ = _ := by
      rw [closedClass_val C U T S f, closedClass_val C U S V g]
      exact (twistedCategory C).cohomologyComp_class (X := T) (Y := S) (Z := V)
        (closedCycle C T S f) (closedCycle C S V g)

/-- The canonical realization of an original even endomorphism class on a singleton. -/
def originalClass (X : O) : C.HomCohomologyZero X X →ₗ[K]
    (cohomologyRealize C U (single C X 0) ⟶ cohomologyRealize C U (single C X 0)) :=
  (realizationHomEquiv C (twistedCategory C) (twistedUnits C U)
    (single C X 0) (single C X 0)).toLinearMap ∘ₗ
    (singletonHomEquiv C X X).symm.toLinearMap

/-- The degree-zero cohomology class of the original strict unit. -/
def originalUnitClass (X : O) : C.HomCohomologyZero X X :=
  ⟨C.cohomologyClass X X (U.toCohomologicalUnits.cycle X),
    C.mem_cohomologyGrading_iff.mpr
      ⟨U.toCohomologicalUnits.cycle X, U.even X, rfl⟩⟩

/-- The original strict unit class realizes to the identity of the singleton object. -/
theorem originalClass_unit (X : O) :
    originalClass C U X (originalUnitClass C U X) =
      𝟙 (cohomologyRealize C U (single C X 0)) := by
  apply (singletonHomEquiv C X X).injective
  change singletonHomEquiv C X X ((singletonHomEquiv C X X).symm
    (originalUnitClass C U X)) =
      singletonHomEquiv C X X (𝟙 (cohomologyRealize C U (single C X 0)))
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change C.cohomologyClass X X (U.toCohomologicalUnits.cycle X) =
    singletonTotalEquiv C X X ((twistedCategory C).cohomologyClass (single C X 0) (single C X 0)
      ((twistedUnits C U).cycle (single C X 0)))
  rw [singletonTotalEquiv_class]
  congr 1

/-- The bar composition hypothesis holds in the canonical twisted cohomology realization. -/
theorem closedClass_comp (X : O) (T : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C (single C X 0) T)
    (g : TwoSidedBar.closedEven C T (single C X 0))
    (e : ((Q.grading X X).piece 0 ⊓ C.Cycles X X : Submodule K (Q.hom X X)))
    (he : TwoSidedBar.composeThrough C X X T f.val g.val = e.val) :
    closedClass C U (single C X 0) T f ≫ closedClass C U T (single C X 0) g =
      originalClass C U X (TwoSidedBar.evenCycleClass C X e) := by
  apply (singletonHomEquiv C X X).injective
  change singletonHomEquiv C X X _ = singletonHomEquiv C X X
    ((singletonHomEquiv C X X).symm (TwoSidedBar.evenCycleClass C X e))
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [singletonHomEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [closedClass_comp_val, singletonTotalEquiv_class]
  congr 1
  apply Subtype.ext
  simp only [singletonCycle]
  rw [(twistedCategory C).coe_cyclesComp (X := single C X 0) (Y := T)
    (Z := single C X 0) (closedCycle C (single C X 0) T f)
    (closedCycle C T (single C X 0) g)]
  change singleCochainEquiv X X 0 0
    ((twistedCategory C).m.comp (single C X 0) T (single C X 0) f.val g.val) = e.val
  exact (twisted_comp_single_ends X X T f.val g.val).trans he

/-- Strict units and finite original Hom modules give the canonical finite bar factorization.
The intermediate twisted complex has only copies of the candidate generator as summands. -/
theorem evaluateHomology_factorsThrough (A X : O)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)]
    (z : TwoSidedBar.HomologyZero C X A X) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      ∃ (i : cohomologyRealize C U (single C X 0) ⟶ cohomologyRealize C U T)
        (p : cohomologyRealize C U T ⟶ cohomologyRealize C U (single C X 0)),
        i ≫ p = originalClass C U X (TwoSidedBar.evaluateHomology C X A X z) := by
  exact TwoSidedBar.evaluateHomology_factorsThrough_of_suffixEquations C A
    (cohomologyRealize C U) (fun T S z ↦ closedClass C U T S z) (originalClass C U)
    (closedClass_comp C U) X (U.unit A)
    (fun N ↦ TwoSidedBar.suffixEquations_of_strictUnits C A X U N) z

/-- A unit in the image of bar evaluation exhibits the original object as a retract of a
finite twisted complex built from the candidate generator, in the canonical cohomology category.
No composition or suffix equation is an additional hypothesis. -/
theorem retract_of_evaluateHomology_eq_id (A X : O)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)]
    (z : TwoSidedBar.HomologyZero C X A X)
    (hz : originalClass C U X (TwoSidedBar.evaluateHomology C X A X z) =
      𝟙 (cohomologyRealize C U (single C X 0))) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      Nonempty (Retract (cohomologyRealize C U (single C X 0)) (cohomologyRealize C U T)) := by
  obtain ⟨T, hT, i, p, hip⟩ := evaluateHomology_factorsThrough C U A X z
  exact ⟨T, hT, ⟨⟨i, p, hip.trans hz⟩⟩⟩

/-- The original unit-in-image hypothesis gives an actual finite retract witness in the
canonical cohomology category, from strict units and finiteness alone. -/
theorem retract_of_unit_mem_image (A X : O)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)]
    (hUnit : originalUnitClass C U X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X)) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      Nonempty (Retract (cohomologyRealize C U (single C X 0)) (cohomologyRealize C U T)) := by
  obtain ⟨z, hz⟩ := hUnit
  apply retract_of_evaluateHomology_eq_id C U A X z
  rw [hz, originalClass_unit]

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
