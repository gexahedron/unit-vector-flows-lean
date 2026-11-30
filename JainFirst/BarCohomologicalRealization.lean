module

public import JainFirst.BarCohomologyRealization
public import JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.BarCohomologyRealization
import all JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.ParityBarFactorization
import all JainFirst.TwistedTransportCategory
import all JainFirst.AInfinityCohomology
import all JainFirst.TwistedComplexComparison
import all JainFirst.TwistedComplexShifts
import all JainFirst.TwistedComplexHom
import all JainFirst.OneSidedTwistedComplex

/-!
# Bar realization with cohomological units

The realization of closed twisted cochains uses arbitrary cohomological units on the
category of twisted complexes. Singleton comparison preserves composition and sends any
original cohomological unit to the singleton identity. These facts require no strict unit
identities on the original cochains.
-/

public noncomputable section

open CategoryTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

set_option allowUnsafeReducibility true in
attribute [local reducible] homQuiver ParityLinearQuiver.ofHom single
  instCategoryCohomologyCategory instPreadditiveCohomologyCategory
  instLinearCohomologyCategory
attribute [local irreducible] twistedCategory

/-- With three singleton objects, the bar path composition is the original binary operation. -/
theorem composeThrough_single (X Y Z : O)
    (f : HomCochains (single C X 0) (single C Y 0))
    (g : HomCochains (single C Y 0) (single C Z 0)) :
    TwoSidedBar.composeThrough C X Z (single C Y 0) f g =
      C.m.comp X Y Z (singleCochainEquiv X Y 0 0 f)
        (singleCochainEquiv Y Z 0 0 g) := by
  change (Q.π X Z) (∑ k : Fin 2, ∑ p : Fin (k.val + 1) → Fin 1,
    C.m.extend (Fin.cons X (Fin.snoc (fun _ : Fin (k.val + 1) ↦ Y) Z))
      (Fin.cons (Q.ι X Y (f (0 : Fin 1) (p 0)))
        (Fin.snoc (fun _ : Fin k.val ↦ Q.ι Y Y 0)
          (Q.ι Y Z (g (p (Fin.last k.val)) (0 : Fin 1)))))) =
    C.m.comp X Y Z (f (0 : Fin 1) (0 : Fin 1)) (g (0 : Fin 1) (0 : Fin 1))
  rw [Fin.sum_univ_two]
  have hs (n : ℕ) (F : (Fin n → Fin 1) → Q.ambient) :
      (∑ p, F p) = F (fun _ ↦ 0) := by
    rw [Fintype.sum_eq_single (fun _ ↦ 0)]
    intro p hp
    exact (hp (Subsingleton.elim _ _)).elim
  simp only [Fin.val_zero, Fin.val_one, hs]
  have hz : C.m.extend (Fin.cons X (Fin.snoc (fun _ : Fin 2 ↦ Y) Z))
      (Fin.cons (Q.ι X Y (f (0 : Fin 1) (0 : Fin 1)))
        (Fin.snoc (fun _ : Fin 1 ↦ Q.ι Y Y 0)
          (Q.ι Y Z (g (0 : Fin 1) (0 : Fin 1))))) = 0 := by
    apply (C.m.extend _).map_coord_zero (1 : Fin 3)
    simp
  rw [hz, add_zero]
  have hv : Fin.cons X (Fin.snoc (fun _ : Fin 1 ↦ Y) Z) = ![X, Y, Z] := by
    funext i
    fin_cases i <;> rfl
  have hi : Fin.cons (Q.ι X Y (f (0 : Fin 1) (0 : Fin 1)))
      (Fin.snoc (fun _ : Fin 0 ↦ Q.ι Y Y 0)
        (Q.ι Y Z (g (0 : Fin 1) (0 : Fin 1)))) =
      ![Q.ι X Y (f (0 : Fin 1) (0 : Fin 1)), Q.ι Y Z (g (0 : Fin 1) (0 : Fin 1))] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, hi, C.m.extend_two, Q.π_ι]

private theorem singletonTotalEquiv_comp (X Y Z : O)
    (a : (twistedCategory C).HomCohomology (single C X 0) (single C Y 0))
    (b : (twistedCategory C).HomCohomology (single C Y 0) (single C Z 0)) :
    singletonTotalEquiv C X Z ((twistedCategory C).cohomologyComp _ _ _ a b) =
      C.cohomologyComp X Y Z (singletonTotalEquiv C X Y a)
        (singletonTotalEquiv C Y Z b) := by
  obtain ⟨a, rfl⟩ := (twistedCategory C).cohomologyClass_surjective _ _ a
  obtain ⟨b, rfl⟩ := (twistedCategory C).cohomologyClass_surjective _ _ b
  rw [cohomologyComp_class, singletonTotalEquiv_class, singletonTotalEquiv_class,
    singletonTotalEquiv_class, cohomologyComp_class]
  congr 1
  apply Subtype.ext
  simp only [singletonCycle]
  rw [(twistedCategory C).coe_cyclesComp a b, twisted_comp_single_ends,
    composeThrough_single, C.coe_cyclesComp]

/-- Cohomological units on the twisted category restrict to the original category.
The representative is the sole entry of the corresponding singleton unit cycle. -/
def singleCohomologicalUnits (V : (twistedCategory C).CohomologicalUnits) :
    C.CohomologicalUnits where
  cycle X := singletonCycle C X X (V.cycle (single C X 0))
  even X := by
    simpa only [singletonCycle, zero_add, sub_zero] using
      (singleCochainEquiv_mem_piece X X 0 0 0 _).mpr (V.even (single C X 0))
  left X Y f := by
    rw [← coe_cyclesComp, ← cohomologyClass_eq_iff, ← cohomologyComp_class]
    let b := (singletonTotalEquiv C X Y).symm (C.cohomologyClass X Y f)
    have h := V.cohomologyComp_unit_left (single C X 0) (single C Y 0) b
    have he := congrArg (singletonTotalEquiv C X Y) h
    rw [singletonTotalEquiv_comp] at he
    simp only [CohomologicalUnits.unitClass] at he
    rw [singletonTotalEquiv_class] at he
    simpa only [b, LinearEquiv.apply_symm_apply] using he
  right X Y f := by
    rw [← coe_cyclesComp, ← cohomologyClass_eq_iff, ← cohomologyComp_class]
    let a := (singletonTotalEquiv C X Y).symm (C.cohomologyClass X Y f)
    have h := V.cohomologyComp_unit_right (single C X 0) (single C Y 0) a
    have he := congrArg (singletonTotalEquiv C X Y) h
    rw [singletonTotalEquiv_comp] at he
    simp only [CohomologicalUnits.unitClass] at he
    rw [singletonTotalEquiv_class] at he
    simpa only [a, LinearEquiv.apply_symm_apply] using he

namespace CohomologicalBar

variable (V : (twistedCategory C).CohomologicalUnits)

/-- The actual even cohomology category of twisted complexes, with the supplied units. -/
abbrev Realization := (twistedCategory C).CohomologyCategory V

/-- Regard a finite twisted complex as an object of its even cohomology category. -/
abbrev realize (T : C.OneSidedTwistedComplex) : Realization C V := ⟨T⟩

/-- A closed even twisted cochain represents an actual morphism in the realization. -/
def closedClass (T S : C.OneSidedTwistedComplex) :
    TwoSidedBar.closedEven C T S →ₗ[K] (realize C V T ⟶ realize C V S) :=
  (realizationHomEquiv C (twistedCategory C) V T S).toLinearMap ∘ₗ
    ((((twistedCategory C).cohomologyClass T S) ∘ₗ closedCycle C T S).codRestrict _
      (fun z ↦ ((twistedCategory C).mem_cohomologyGrading_iff).mpr
        ⟨closedCycle C T S z, z.property.1, rfl⟩))

/-- Identify original even Hom cohomology with morphisms between the two singletons. -/
def originalHom (X Y : O) : C.HomCohomologyZero X Y ≃ₗ[K]
    (realize C V (single C X 0) ⟶ realize C V (single C Y 0)) :=
  (singletonHomEquiv C X Y).symm.trans
    (realizationHomEquiv C (twistedCategory C) V (single C X 0) (single C Y 0))

/-- Realize an original even endomorphism class on its singleton. -/
abbrev originalClass (X : O) : C.HomCohomologyZero X X →ₗ[K]
    (realize C V (single C X 0) ⟶ realize C V (single C X 0)) :=
  (originalHom C V X X).toLinearMap

/-- Singleton comparison preserves composition, independently of unit representatives. -/
theorem originalHom_comp (X Y Z : O)
    (a : C.HomCohomologyZero X Y) (b : C.HomCohomologyZero Y Z) :
    originalHom C V X Z (C.evenComp X Y Z a b) =
      originalHom C V X Y a ≫ originalHom C V Y Z b := by
  apply (singletonHomEquiv C X Z).injective
  change singletonHomEquiv C X Z ((singletonHomEquiv C X Z).symm _) =
    singletonHomEquiv C X Z _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_evenComp]
  change C.cohomologyComp X Y Z a.val b.val =
    singletonTotalEquiv C X Z
      (show (twistedCategory C).HomCohomologyZero _ _ from
        originalHom C V X Y a ≫ originalHom C V Y Z b).val
  rw [(twistedCategory C).cohomologyCategory_comp]
  change C.cohomologyComp X Y Z a.val b.val =
    singletonTotalEquiv C X Z ((twistedCategory C).cohomologyComp _ _ _
      ((singletonHomEquiv C X Y).symm a).val
      ((singletonHomEquiv C Y Z).symm b).val)
  rw [singletonTotalEquiv_comp]
  exact (congrArg₂ (fun a b ↦ C.cohomologyComp X Y Z a b)
    (congrArg Subtype.val ((singletonHomEquiv C X Y).apply_symm_apply a))
    (congrArg Subtype.val ((singletonHomEquiv C Y Z).apply_symm_apply b))).symm

/-- Any original cohomological unit realizes to the singleton identity.
Only its cohomology class is relevant; the twisted unit need not be diagonal. -/
theorem originalClass_unit (U : C.CohomologicalUnits) (X : O) :
    originalClass C V X (U.unitClass X) = 𝟙 (realize C V (single C X 0)) := by
  let e := (originalHom C V X X).symm (𝟙 (realize C V (single C X 0)))
  have he : C.evenComp X X X e (U.unitClass X) = e := by
    apply Subtype.ext
    rw [coe_evenComp]
    exact U.cohomologyComp_unit_right X X e.val
  have h := originalHom_comp C V X X X e (U.unitClass X)
  rw [he, LinearEquiv.apply_symm_apply, Category.id_comp] at h
  exact h.symm

private theorem closedClass_val (T S : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C T S) :
    (show (twistedCategory C).HomCohomologyZero T S from closedClass C V T S f).val =
      (twistedCategory C).cohomologyClass T S (closedCycle C T S f) := rfl

private theorem closedClass_comp_val (T S W : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C T S) (g : TwoSidedBar.closedEven C S W) :
    (show (twistedCategory C).HomCohomologyZero T W from
      closedClass C V T S f ≫ closedClass C V S W g).val =
      (twistedCategory C).cohomologyClass T W ((twistedCategory C).cyclesComp T S W
        (closedCycle C T S f) (closedCycle C S W g)) := by
  calc
    _ = (twistedCategory C).cohomologyComp T S W
        (show (twistedCategory C).HomCohomologyZero T S from closedClass C V T S f).val
        (show (twistedCategory C).HomCohomologyZero S W from closedClass C V S W g).val :=
      (twistedCategory C).cohomologyCategory_comp
        (U := V) (X := realize C V T) (Y := realize C V S) (Z := realize C V W)
        (closedClass C V T S f) (closedClass C V S W g)
    _ = _ := by rw [closedClass_val, closedClass_val, cohomologyComp_class]

/-- The actual bar path composition agrees with composition in twisted cohomology. -/
theorem closedClass_comp (X : O) (T : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C (single C X 0) T)
    (g : TwoSidedBar.closedEven C T (single C X 0))
    (e : ((Q.grading X X).piece 0 ⊓ C.Cycles X X : Submodule K (Q.hom X X)))
    (he : TwoSidedBar.composeThrough C X X T f.val g.val = e.val) :
    closedClass C V (single C X 0) T f ≫ closedClass C V T (single C X 0) g =
      originalClass C V X (TwoSidedBar.evenCycleClass C X e) := by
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
  rw [(twistedCategory C).coe_cyclesComp
    (closedCycle C (single C X 0) T f) (closedCycle C T (single C X 0) g)]
  exact (twisted_comp_single_ends X X T f.val g.val).trans he

/-- A boundary difference suffices for the bar composition comparison.
This permits homotopy corrections without a chain-level evaluation identity. -/
theorem closedClass_comp_of_boundary (X : O) (T : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C (single C X 0) T)
    (g : TwoSidedBar.closedEven C T (single C X 0))
    (e : ((Q.grading X X).piece 0 ⊓ C.Cycles X X : Submodule K (Q.hom X X)))
    (he : TwoSidedBar.composeThrough C X X T f.val g.val - e.val ∈
      LinearMap.range (C.m.differential X X)) :
    closedClass C V (single C X 0) T f ≫ closedClass C V T (single C X 0) g =
      originalClass C V X (TwoSidedBar.evenCycleClass C X e) := by
  apply (singletonHomEquiv C X X).injective
  change singletonHomEquiv C X X _ = singletonHomEquiv C X X
    ((singletonHomEquiv C X X).symm (TwoSidedBar.evenCycleClass C X e))
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [singletonHomEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [closedClass_comp_val, singletonTotalEquiv_class]
  change C.cohomologyClass X X _ = C.cohomologyClass X X ⟨e.val, e.property.2⟩
  rw [C.cohomologyClass_eq_iff]
  change singleCochainEquiv X X 0 0
    ((twistedCategory C).cyclesComp _ _ _
      (closedCycle C (single C X 0) T f) (closedCycle C T (single C X 0) g)).val - e.val ∈ _
  rw [(twistedCategory C).coe_cyclesComp, twisted_comp_single_ends]
  exact he

/-- Finite corrected bar data give the canonical factorization in twisted cohomology.
Existence of the corrected data is an explicit premise of this reduction. -/
theorem evaluateHomology_factorsThrough_of_finiteCorrections (A X : O)
    (hCorrections : ∀ (N : ℕ) (z : TwoSidedBar.cyclesZero C X A X),
      z.val ∈ TwoSidedBar.lengthFiltration X A X N →
        ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
          ∃ (f : TwoSidedBar.closedEven C (single C X 0) T)
            (g : TwoSidedBar.closedEven C T (single C X 0)),
            TwoSidedBar.composeThrough C X X T f.val g.val -
              TwoSidedBar.evaluate C X A X z.val ∈ LinearMap.range (C.m.differential X X))
    (z : TwoSidedBar.HomologyZero C X A X) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      ∃ (i : realize C V (single C X 0) ⟶ realize C V T)
        (p : realize C V T ⟶ realize C V (single C X 0)),
        i ≫ p = originalClass C V X (TwoSidedBar.evaluateHomology C X A X z) := by
  obtain ⟨N, cycle, hN, rfl⟩ := TwoSidedBar.exists_finite_cycle C X A X z
  obtain ⟨T, hT, f, g, hfg⟩ := hCorrections N cycle hN
  have h := closedClass_comp_of_boundary C V X T f g
    (TwoSidedBar.evaluatedEvenCycle C A X cycle) hfg
  rw [TwoSidedBar.evenCycleClass_evaluatedEvenCycle] at h
  exact ⟨T, hT, closedClass C V _ _ f, closedClass C V _ _ g, h⟩

/-- Strict original units discharge the finite factorization for any supplied twisted units.
The units used by the realization need not be the diagonal strict-unit construction. -/
theorem evaluateHomology_factorsThrough_of_strictUnits (U : C.StrictUnits) (A X : O)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)]
    (z : TwoSidedBar.HomologyZero C X A X) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      ∃ (i : realize C V (single C X 0) ⟶ realize C V T)
        (p : realize C V T ⟶ realize C V (single C X 0)),
        i ≫ p = originalClass C V X (TwoSidedBar.evaluateHomology C X A X z) := by
  exact TwoSidedBar.evaluateHomology_factorsThrough_of_suffixEquations C A
    (realize C V) (fun T S z ↦ closedClass C V T S z) (originalClass C V)
    (closedClass_comp C V) X (U.unit A)
    (fun N ↦ TwoSidedBar.suffixEquations_of_strictUnits C A X U N) z

end CohomologicalBar

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
