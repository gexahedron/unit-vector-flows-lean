module

public import JainFirst.ParityAInfinityFunctor
public import Mathlib.CategoryTheory.Retract
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.AInfinityCohomology
import all Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Both Hom parities in the formal idempotent completion

The Hom from `(X,e)` to `(Y,f)` is the part of the original Hom cohomology fixed by
composition with `e` and `f`. In degree zero this is the ordinary Karoubi Hom. Bijections
of Hom cohomology restrict to bijections on these summands.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {D : AInfinityCategory Q'}
  {U : C.CohomologicalUnits} {V : D.CohomologicalUnits}

section FormalSummands

variable (P Q₀ : Karoubi (C.CohomologyCategory U))

/-- Compose a cohomology class with the two idempotents, in path order. -/
def splitProject :
    Module.End K (C.HomCohomology P.X.obj Q₀.X.obj) :=
  ((C.cohomologyComp P.X.obj Q₀.X.obj Q₀.X.obj).flip Q₀.p.val) ∘ₗ
    C.cohomologyComp P.X.obj P.X.obj Q₀.X.obj P.p.val

private theorem splitProject_apply (x : C.HomCohomology P.X.obj Q₀.X.obj) :
    splitProject P Q₀ x =
      C.cohomologyComp P.X.obj Q₀.X.obj Q₀.X.obj
        (C.cohomologyComp P.X.obj P.X.obj Q₀.X.obj P.p.val x) Q₀.p.val :=
  rfl

private theorem cohomologyComp_idem (P : Karoubi (C.CohomologyCategory U)) :
    C.cohomologyComp P.X.obj P.X.obj P.X.obj P.p.val P.p.val = P.p.val := by
  rw [← cohomologyCategory_comp]
  exact congrArg Subtype.val P.idem

/-- Projection by the two Karoubi idempotents is itself idempotent. -/
theorem splitProject_idempotent (x : C.HomCohomology P.X.obj Q₀.X.obj) :
    splitProject P Q₀ (splitProject P Q₀ x) = splitProject P Q₀ x := by
  simp only [splitProject_apply]
  rw [← C.cohomologyComp_assoc (W := P.X.obj) (X := P.X.obj) (Y := Q₀.X.obj) (Z := Q₀.X.obj),
    ← C.cohomologyComp_assoc (W := P.X.obj) (X := P.X.obj) (Y := P.X.obj) (Z := Q₀.X.obj),
    cohomologyComp_idem, C.cohomologyComp_assoc, cohomologyComp_idem]

/-- Composition with even idempotents preserves each parity. -/
def splitProjectAt (p : ZMod 2) :
    Module.End K ((C.cohomologyGrading P.X.obj Q₀.X.obj).piece p) :=
  ((splitProject P Q₀).domRestrict _).codRestrict _ fun x ↦ by
    have hx := C.cohomologyComp_mem_grade P.p.property x.property
    have h := C.cohomologyComp_mem_grade hx Q₀.p.property
    change splitProject P Q₀ x.val ∈ (C.cohomologyGrading P.X.obj Q₀.X.obj).piece p
    simpa only [splitProject_apply, zero_add, add_zero] using h

/-- Hom cohomology in one parity between two formal summands. -/
abbrev splitHomCohomologyAt (p : ZMod 2) :=
  LinearMap.ker (splitProjectAt P Q₀ p - LinearMap.id)

private theorem mem_splitHomCohomologyAt_iff (p : ZMod 2)
    (x : (C.cohomologyGrading P.X.obj Q₀.X.obj).piece p) :
    x ∈ splitHomCohomologyAt P Q₀ p ↔ splitProjectAt P Q₀ p x = x :=
  LinearMap.mem_ker.trans sub_eq_zero

private theorem fixedPoint_zero_iff (x : P.X ⟶ Q₀.X) :
    splitProjectAt P Q₀ 0 x = x ↔ P.p ≫ x ≫ Q₀.p = x := by
  have he : splitProjectAt P Q₀ 0 x = (P.p ≫ x) ≫ Q₀.p := by
    apply Subtype.ext
    rw [cohomologyCategory_comp, cohomologyCategory_comp]
    rfl
  rw [he, Category.assoc]

/-- In degree zero, the fixed-point module gives the ordinary Karoubi morphisms. -/
def splitHomCohomologyZeroEquiv : splitHomCohomologyAt P Q₀ 0 ≃ (P ⟶ Q₀) where
  toFun x := ⟨x.val, (fixedPoint_zero_iff P Q₀ x.val).mp
    ((mem_splitHomCohomologyAt_iff P Q₀ 0 x.val).mp x.property)⟩
  invFun x := ⟨x.f, (mem_splitHomCohomologyAt_iff P Q₀ 0 x.f).mpr
    ((fixedPoint_zero_iff P Q₀ x.f).mpr x.comm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem originalProject_fixed (X Y : C.CohomologyCategory U)
    (a : C.HomCohomology X.obj Y.obj) :
    splitProject ((toKaroubi _).obj X) ((toKaroubi _).obj Y) a = a := by
  have hleft : C.cohomologyComp X.obj X.obj Y.obj
      (C.cohomologyClass X.obj X.obj (U.cycle X.obj)) a = a := by
    obtain ⟨z, rfl⟩ := C.cohomologyClass_surjective X.obj Y.obj a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact U.left X.obj Y.obj z
  have hright : C.cohomologyComp X.obj Y.obj Y.obj a
      (C.cohomologyClass Y.obj Y.obj (U.cycle Y.obj)) = a := by
    obtain ⟨z, rfl⟩ := C.cohomologyClass_surjective X.obj Y.obj a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact U.right X.obj Y.obj z
  change C.cohomologyComp X.obj Y.obj Y.obj
    (C.cohomologyComp X.obj X.obj Y.obj
      (C.cohomologyClass X.obj X.obj (U.cycle X.obj)) a)
    (C.cohomologyClass Y.obj Y.obj (U.cycle Y.obj)) = a
  rw [hleft, hright]

/-- The formal completion preserves both parities of Hom cohomology of the original objects. -/
def splitHomCohomologyAt_toKaroubiEquiv (X Y : C.CohomologyCategory U) (p : ZMod 2) :
    splitHomCohomologyAt ((toKaroubi _).obj X) ((toKaroubi _).obj Y) p ≃ₗ[K]
      (C.cohomologyGrading X.obj Y.obj).piece p where
  toFun x := x.val
  invFun x := ⟨x, by
    apply (mem_splitHomCohomologyAt_iff ((toKaroubi _).obj X) ((toKaroubi _).obj Y) p x).mpr
    apply Subtype.ext
    change splitProject ((toKaroubi _).obj X) ((toKaroubi _).obj Y) x.val = x.val
    exact originalProject_fixed X Y x.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FormalSummands

namespace ParityFunctor

variable (F : C.ParityFunctor D) (hF : F.IsCohomologicallyUnital U V)
  (P Q₀ : Karoubi (C.CohomologyCategory U))

private theorem splitProjectAt_commute (p : ZMod 2)
    (x : (C.cohomologyGrading P.X.obj Q₀.X.obj).piece p) :
    F.cohomologyMapAt P.X.obj Q₀.X.obj p (splitProjectAt P Q₀ p x) =
      splitProjectAt ((F.splitCohomologyFunctor hF).obj P)
        ((F.splitCohomologyFunctor hF).obj Q₀) p (F.cohomologyMapAt P.X.obj Q₀.X.obj p x) := by
  apply Subtype.ext
  change F.cohomologyMap P.X.obj Q₀.X.obj (splitProject P Q₀ x.val) =
    splitProject ((F.splitCohomologyFunctor hF).obj P)
      ((F.splitCohomologyFunctor hF).obj Q₀) (F.cohomologyMap P.X.obj Q₀.X.obj x.val)
  simp only [splitProject_apply, F.cohomologyMap_comp]
  rfl

/-- A cohomologically unital functor acts on each parity of the Hom between formal summands. -/
def splitCohomologyMapAt (p : ZMod 2) :
    splitHomCohomologyAt P Q₀ p →ₗ[K]
      splitHomCohomologyAt ((F.splitCohomologyFunctor hF).obj P)
        ((F.splitCohomologyFunctor hF).obj Q₀) p :=
  ((F.cohomologyMapAt P.X.obj Q₀.X.obj p).domRestrict _).codRestrict _ fun x ↦ by
    apply (mem_splitHomCohomologyAt_iff _ _ _ _).mpr
    change splitProjectAt ((F.splitCohomologyFunctor hF).obj P)
      ((F.splitCohomologyFunctor hF).obj Q₀) p (F.cohomologyMapAt P.X.obj Q₀.X.obj p x.val) =
        F.cohomologyMapAt P.X.obj Q₀.X.obj p x.val
    rw [← splitProjectAt_commute F hF P Q₀ p]
    exact congrArg (F.cohomologyMapAt P.X.obj Q₀.X.obj p)
      ((mem_splitHomCohomologyAt_iff P Q₀ p x.val).mp x.property)

/-- A bijection of the ambient Hom cohomology in one parity restricts to a bijection
between any pair of formal summands. -/
theorem splitCohomologyMapAt_bijective (p : ZMod 2)
    (h : Function.Bijective (F.cohomologyMapAt P.X.obj Q₀.X.obj p)) :
    Function.Bijective (F.splitCohomologyMapAt hF P Q₀ p) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (h.injective (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨x, hx⟩ := h.surjective y.val
    have hfix : splitProjectAt P Q₀ p x = x := h.injective (by
      rw [splitProjectAt_commute F hF P Q₀ p, hx]
      exact (mem_splitHomCohomologyAt_iff _ _ p y.val).mp y.property)
    exact ⟨⟨x, (mem_splitHomCohomologyAt_iff P Q₀ p x).mpr hfix⟩, Subtype.ext hx⟩

end ParityFunctor

section Retracts

private def splitAct {P₁ P₂ Q₁ Q₂ : Karoubi (C.CohomologyCategory U)}
    (a : P₂ ⟶ P₁) (b : Q₁ ⟶ Q₂) {p : ZMod 2}
    (x : splitHomCohomologyAt P₁ Q₁ p) : splitHomCohomologyAt P₂ Q₂ p := by
  let y := C.cohomologyComp P₂.X.obj P₁.X.obj Q₁.X.obj a.f.val x.val.val
  let z := C.cohomologyComp P₂.X.obj Q₁.X.obj Q₂.X.obj y b.f.val
  have hy := C.cohomologyComp_mem_grade a.f.property x.val.property
  have hz : z ∈ (C.cohomologyGrading P₂.X.obj Q₂.X.obj).piece p := by
    simpa only [zero_add, add_zero] using C.cohomologyComp_mem_grade hy b.f.property
  refine ⟨⟨z, hz⟩, (mem_splitHomCohomologyAt_iff P₂ Q₂ p _).mpr (Subtype.ext ?_)⟩
  have ha : C.cohomologyComp P₂.X.obj P₂.X.obj P₁.X.obj P₂.p.val a.f.val = a.f.val := by
    rw [← cohomologyCategory_comp]
    exact congrArg Subtype.val (Karoubi.p_comp a)
  have hb : C.cohomologyComp Q₁.X.obj Q₂.X.obj Q₂.X.obj b.f.val Q₂.p.val = b.f.val := by
    rw [← cohomologyCategory_comp]
    exact congrArg Subtype.val (Karoubi.comp_p b)
  change splitProject P₂ Q₂ z = z
  simp only [splitProject_apply, z, y, C.cohomologyComp_assoc, hb]
  rw [← C.cohomologyComp_assoc P₂.p.val a.f.val _, ha]

private theorem splitAct_val {P₁ P₂ Q₁ Q₂ : Karoubi (C.CohomologyCategory U)}
    (a : P₂ ⟶ P₁) (b : Q₁ ⟶ Q₂) {p : ZMod 2} (x : splitHomCohomologyAt P₁ Q₁ p) :
    (splitAct a b x).val.val =
      C.cohomologyComp P₂.X.obj Q₁.X.obj Q₂.X.obj
        (C.cohomologyComp P₂.X.obj P₁.X.obj Q₁.X.obj a.f.val x.val.val) b.f.val :=
  rfl

private theorem splitAct_retract {P₁ P₂ Q₁ Q₂ : Karoubi (C.CohomologyCategory U)}
    (rP : Retract P₁ P₂) (rQ : Retract Q₁ Q₂) {p : ZMod 2}
    (x : splitHomCohomologyAt P₁ Q₁ p) :
    splitAct rP.i rQ.r (splitAct rP.r rQ.i x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  have hP :
      C.cohomologyComp P₁.X.obj P₂.X.obj P₁.X.obj rP.i.f.val rP.r.f.val = P₁.p.val := by
    rw [← cohomologyCategory_comp]
    exact congrArg (fun h : P₁ ⟶ P₁ ↦ h.f.val) rP.retract
  have hQ :
      C.cohomologyComp Q₁.X.obj Q₂.X.obj Q₁.X.obj rQ.i.f.val rQ.r.f.val = Q₁.p.val := by
    rw [← cohomologyCategory_comp]
    exact congrArg (fun h : Q₁ ⟶ Q₁ ↦ h.f.val) rQ.retract
  have hx := congrArg Subtype.val ((mem_splitHomCohomologyAt_iff P₁ Q₁ p x.val).mp x.property)
  change splitProject P₁ Q₁ x.val.val = x.val.val at hx
  simp only [splitAct_val, C.cohomologyComp_assoc, hQ]
  rw [← C.cohomologyComp_assoc rP.i.f.val rP.r.f.val _, hP]
  simpa only [splitProject_apply, C.cohomologyComp_assoc] using hx

namespace ParityFunctor

variable (F : C.ParityFunctor D) (hF : F.IsCohomologicallyUnital U V)

/-- The degree-zero comparison is the map of the ordinary Karoubi extension. -/
theorem splitHomCohomologyZeroEquiv_map (P Q₀ : Karoubi (C.CohomologyCategory U))
    (x : splitHomCohomologyAt P Q₀ 0) :
    splitHomCohomologyZeroEquiv _ _ (F.splitCohomologyMapAt hF P Q₀ 0 x) =
      (F.splitCohomologyFunctor hF).map (splitHomCohomologyZeroEquiv P Q₀ x) := by
  apply Karoubi.hom_ext
  rfl

private theorem map_splitAct {P₁ P₂ Q₁ Q₂ : Karoubi (C.CohomologyCategory U)}
    (a : P₂ ⟶ P₁) (b : Q₁ ⟶ Q₂) {p : ZMod 2} (x : splitHomCohomologyAt P₁ Q₁ p) :
    F.splitCohomologyMapAt hF P₂ Q₂ p (splitAct a b x) =
      splitAct ((F.splitCohomologyFunctor hF).map a) ((F.splitCohomologyFunctor hF).map b)
        (F.splitCohomologyMapAt hF P₁ Q₁ p x) := by
  apply Subtype.ext
  apply Subtype.ext
  change F.cohomologyMap P₂.X.obj Q₂.X.obj (splitAct a b x).val.val = _
  simp only [splitAct_val, F.cohomologyMap_comp]
  rfl

/-- On either parity, a comparison which is bijective for a pair of objects in the
formal completion remains bijective for any pair of their retracts. -/
theorem splitCohomologyMapAt_bijective_of_retracts
    {P₁ P₂ Q₁ Q₂ : Karoubi (C.CohomologyCategory U)}
    (rP : Retract P₁ P₂) (rQ : Retract Q₁ Q₂) (p : ZMod 2)
    (h : Function.Bijective (F.splitCohomologyMapAt hF P₂ Q₂ p)) :
    Function.Bijective (F.splitCohomologyMapAt hF P₁ Q₁ p) := by
  constructor
  · intro x y hxy
    have h' : splitAct rP.r rQ.i x = splitAct rP.r rQ.i y := h.injective (by
      rw [map_splitAct, map_splitAct, hxy])
    have he := congrArg (fun z ↦ splitAct rP.i rQ.r z) h'
    simpa only [splitAct_retract] using he
  · intro y
    let G := F.splitCohomologyFunctor hF
    obtain ⟨z, hz⟩ := h.surjective (splitAct (G.map rP.r) (G.map rQ.i) y)
    refine ⟨splitAct rP.i rQ.r z, ?_⟩
    rw [map_splitAct, hz]
    exact splitAct_retract (rP.map G) (rQ.map G) y

end ParityFunctor

end Retracts

end JainFirst.AInfinityCategory
