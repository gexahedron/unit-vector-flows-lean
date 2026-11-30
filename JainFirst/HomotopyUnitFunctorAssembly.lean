module

public import JainFirst.ParityStrictFunctor
public import JainFirst.ParityBarStrictMap
public import JainFirst.HomotopyUnitQuiver
import all JainFirst.HomotopyUnitPair
import all JainFirst.HomotopyUnitQuiver
import all JainFirst.ParityStrictFunctor
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.ParityBarStrictMap
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Comparison and generation assembly for the e⁺/f quiver

Once higher operations and strict units have been constructed on the unit-pair
quiver, operation compatibility constructs the inclusion functor. The unary
contraction proves that this inclusion is a quasi-isomorphism and that any
reverse parity functor with the prescribed projection as unary component is a
quasi-isomorphism. Unit preservation follows from the existing surjectivity
criterion, and the model Hom finiteness follows from the original Hom finiteness.

The final theorem is conditional: the strict category, its operation-compatible
inclusion, and the reverse functor are still construction inputs. No all-arity
strictification theorem is asserted here.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] JainFirst.ParityLinearQuiver.ofHom

set_option allowUnsafeReducibility true in
attribute [local reducible] JainFirst.AInfinityCategory.HomotopyUnitExtension.quiver

namespace JainFirst.HomotopyUnitPair

universe uR uM uS

variable {R : Type uR} [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {S : Type uS} [AddCommGroup S] [Module R S]
  (d : Module.End R M) (e : S →ₗ[R] M) (he : d ∘ₗ e = 0) (hd : d ∘ₗ d = 0)

/-- The old complex includes into the unit-pair complex on cohomology. -/
def cohomologyInclusion : d.homology hd →ₗ[R]
    (differential d e).homology (differential_sq d e he hd) :=
  LinearMap.homologyMap inclusion hd (differential_sq d e he hd)
    (contraction d e he).dM_comp_incl.symm

/-- The old-complex inclusion induces a bijection on total cohomology. -/
theorem cohomologyInclusion_bijective :
    Function.Bijective (cohomologyInclusion d e he hd) := by
  let c := contraction d e he
  constructor
  · apply (LinearMap.homologyMap_injective_iff _ _ _ _).mpr
    intro z hz hi
    obtain ⟨b, hb⟩ := hi
    refine ⟨c.proj b, ?_⟩
    have h := congrArg c.proj hb
    change c.proj (differential d e b) = c.proj (c.incl z) at h
    rwa [c.proj_dM_apply, c.proj_incl_apply] at h
  · apply (LinearMap.homologyMap_surjective_iff _ _ _ _).mpr
    intro z hz
    refine ⟨c.proj z, ?_, ?_⟩
    · rw [LinearMap.mem_ker, ← c.proj_dM_apply, LinearMap.mem_ker.mp hz, map_zero]
    · refine ⟨c.homotopy z, ?_⟩
      have h := c.incl_proj_apply z
      rw [LinearMap.mem_ker.mp hz, map_zero, sub_zero] at h
      change differential d e (c.homotopy z) = z - c.incl (c.proj z)
      rw [h]
      abel

end JainFirst.HomotopyUnitPair

namespace JainFirst.AInfinityCategory.HomotopyUnitExtension

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits) (Cp : AInfinityCategory (quiver C))
  (hd : ∀ X Y, Cp.m.differential X Y = unary C U X Y)
  (hop : ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
    includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
      Cp.m n X (fun j ↦ includeHom C _ _ (x j)))

/-- The old Hom inclusion preserves each parity piece. -/
theorem includeHom_mem_grade (X Y : O) (p : ZMod 2) (a : Q.hom X Y)
    (ha : a ∈ (Q.grading X Y).piece p) :
    includeHom C X Y a ∈ ((quiver C).grading X Y).piece p :=
  HomotopyUnitPair.inclusion_mem_grade (Q.grading X Y) ha

/-- Operation compatibility constructs the actual strict inclusion parity functor. -/
@[expose]
def inclusionFunctor : C.ParityFunctor Cp :=
  StrictComparison.functor C Cp (includeHom C) hop (includeHom_mem_grade C)

/-- The inclusion functor has identity object map. -/
@[simp]
theorem inclusionFunctor_obj (X : O) : (inclusionFunctor C Cp hop).obj X = X := rfl

/-- The inclusion functor has the prescribed unary component. -/
@[simp]
theorem inclusionFunctor_first (X Y : O) :
    (inclusionFunctor C Cp hop).component.first X Y = includeHom C X Y :=
  StrictComparison.functor_first C Cp (includeHom C) hop (includeHom_mem_grade C) X Y

include hd in
/-- Once its unary operation is identified, the inclusion is a quasi-isomorphism on each Hom. -/
theorem inclusionFunctor_cohomologyMap_bijective (X Y : O) :
    Function.Bijective ((inclusionFunctor C Cp hop).cohomologyMap X Y) := by
  have h := HomotopyUnitPair.cohomologyInclusion_bijective (C.m.differential X Y)
    (oldUnitMap C U X Y) (oldUnitMap_closed C U X Y) (C.differential_sq X Y)
  simp only [HomotopyUnitPair.cohomologyInclusion, Function.Bijective,
    LinearMap.homologyMap_injective_iff, LinearMap.homologyMap_surjective_iff] at h
  simpa only [ParityFunctor.cohomologyMap, inclusionFunctor_first, inclusionFunctor_obj,
    Function.Bijective, LinearMap.homologyMap_injective_iff,
    LinearMap.homologyMap_surjective_iff, hd X Y, includeHom, unary] using h

include hd in
/-- A reverse parity functor with identity object map and the prescribed unary projection
is automatically a quasi-isomorphism on every Hom. The heterogeneous equality only accounts
for the object-map transport; after `hobj` it is ordinary equality of linear maps. -/
theorem projectionFunctor_cohomologyMap_bijective (F : Cp.ParityFunctor C)
    (hobj : F.obj = id)
    (hfirst : ∀ X Y, HEq (F.component.first X Y) (projectHom C U X Y)) (X Y : O) :
    Function.Bijective (F.cohomologyMap X Y) := by
  rcases F with ⟨f, component, degree, chain, binary, higher⟩
  change f = id at hobj
  subst f
  have hf := eq_of_heq (hfirst X Y)
  have h := HomotopyUnitPair.cohomologyProjection_bijective (C.m.differential X Y)
    (oldUnitMap C U X Y) (oldUnitMap_closed C U X Y) (C.differential_sq X Y)
  simp only [HomotopyUnitPair.cohomologyProjection, Function.Bijective,
    LinearMap.homologyMap_injective_iff, LinearMap.homologyMap_surjective_iff] at h
  simpa only [ParityFunctor.cohomologyMap, hf, id_eq, Function.Bijective,
    LinearMap.homologyMap_injective_iff, LinearMap.homologyMap_surjective_iff,
    hd X Y, projectHom, unary] using h

include hd in
/-- The strict inclusion preserves the unit classes of any cohomological units on the model. -/
theorem inclusionFunctor_isCohomologicallyUnital (V : Cp.CohomologicalUnits) :
    (inclusionFunctor C Cp hop).IsCohomologicallyUnital U V :=
  (inclusionFunctor C Cp hop).isCohomologicallyUnital_of_surjective U V
    (fun X ↦ (inclusionFunctor_cohomologyMap_bijective C U Cp hd hop X X).surjective)

include hd in
/-- The unit-preservation premise of the strict bar transfer follows from the unary contraction. -/
theorem homCohomologyMap_unit (V : Cp.CohomologicalUnits) (X : O) :
    TwoSidedBar.homCohomologyMap C Cp (includeHom C) hop X X (U.unitClass X) =
      (V.unitClass X).val := by
  have h := inclusionFunctor_isCohomologicallyUnital C U Cp hd hop V X
  simpa only [ParityFunctor.IsCohomologicallyUnital, ParityFunctor.cohomologyMap,
    inclusionFunctor_first, inclusionFunctor_obj, TwoSidedBar.homCohomologyMap,
    CohomologicalUnits.unitClass] using h

end JainFirst.AInfinityCategory.HomotopyUnitExtension

namespace JainFirst.Floer.V3

open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.HomotopyUnitExtension

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits) (Cp : AInfinityCategory (quiver C))
  (hd : ∀ X Y, Cp.m.differential X Y = unary C U X Y)
  (hop : ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
    includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
      Cp.m n X (fun j ↦ includeHom C _ _ (x j)))

/-- The BF6 generation criterion with cohomology, grading, unit-class,
object-surjectivity and model-Hom finiteness supplied by the unit-pair construction.
The strict model, unary identification, operation compatibility and reverse higher
functor remain explicit construction inputs. -/
theorem torusSplitGenerates_of_unit_mem_image_of_unitPairModel
    (Up : Cp.StrictUnits) (F : Cp.ParityFunctor C) (hobj : F.obj = id)
    (hfirst : ∀ X Y, HEq (F.component.first X Y) (projectHom C U X Y))
    (A : O) [∀ X, Module.Finite K (Q.hom A X)]
    (hsource : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X)) :
    TorusSplitGenerates C
      ((inclusionFunctor C Cp hop).twistedCohomologicalUnitsOfStrictTarget
        (inclusionFunctor_cohomologyMap_bijective C U Cp hd hop) Up) A := by
  have hF := projectionFunctor_cohomologyMap_bijective C U Cp hd F hobj hfirst
  have hObj : Function.Surjective F.obj := by
    intro X
    exact ⟨X, congrFun hobj X⟩
  have h := torusSplitGenerates_of_unit_mem_image_of_strictComparisons C Cp U Up F hF hObj
    (inclusionFunctor C Cp hop) (inclusionFunctor_cohomologyMap_bijective C U Cp hd hop)
    (includeHom C) hop (includeHom_mem_grade C)
    (homCohomologyMap_unit C U Cp hd hop Up.toCohomologicalUnits) A hsource
  simpa only [congrFun hobj A, id_eq] using h

end JainFirst.Floer.V3
