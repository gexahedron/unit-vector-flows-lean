module

public import JainFirst.HomotopyUnitFunctorAssembly
public import JainFirst.StrictifySeidelFunctor
public import JainFirst.Floer.V4.Cards.AlgebraUnits
public import JainFirst.ClosedOpenGeneration
import all JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.ParityTwoSidedBar
import all JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.Floer.V4.Cards.AlgebraUnits
import all JainFirst.Floer.V4.Envelope
import all JainFirst.TwistedTransportCategory
import all JainFirst.AInfinityCohomology
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Algebra needed by the counted CO/OC contracts

AD10 (adaptation): adjointness, separation, the quantum-unit normalization and the
annulus identity imply the finite-bar unit-in-image criterion. The existing unit-pair
strict-model theorem then proves generation in the intrinsic source envelope.

CE09 (construction-existence): source twisted units come from a unit-pair model with
explicit unary and operation identifications, rather than a strict-unit assertion on
chord cochains. A mixed unit-action chain homotopy implies unit preservation by the
SAME extended functor by evaluation on the target identity.

AD11 (adaptation): a chain-homotopy commutative pearl/chord square transfers Smith's
special torus quasi-isomorphism to the actual functor's torus map. No map is replaced
by a bijective Koszul map without a displayed chain comparison.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
open JainFirst.Floer

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section ChainComparison

variable {k A B Z : Type*} [CommRing k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup Z] [Module k Z]
  (d : Module.End k A) (e : Module.End k B) (c : Module.End k Z)
  (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hc : c ∘ₗ c = 0)

/-- AD11, adaptation: an actual chain-homotopy square transfers bijectivity. The two
bijective inputs are the pearl/chord comparison and Smith's SPECIAL pearl unary map,
not the desired chord functor map. -/
theorem homologyMap_bijective_of_comparison_homotopy
    (p : A →ₗ[k] B) (s : A →ₗ[k] Z) (f : B →ₗ[k] Z) (h : A →ₗ[k] Z)
    (hp : p ∘ₗ d = e ∘ₗ p) (hs : s ∘ₗ d = c ∘ₗ s) (hf : f ∘ₗ e = c ∘ₗ f)
    (hcomm : f ∘ₗ p - s = c ∘ₗ h + h ∘ₗ d)
    (hP : Function.Bijective (homologyMap p hd he hp))
    (hS : Function.Bijective (homologyMap s hd hc hs)) :
    Function.Bijective (homologyMap f he hc hf) := by
  have hfp : (f ∘ₗ p) ∘ₗ d = c ∘ₗ (f ∘ₗ p) := by
    rw [LinearMap.comp_assoc, hp, ← LinearMap.comp_assoc, hf, LinearMap.comp_assoc]
  have hEq := homologyMap_eq_of_sub_eq (f ∘ₗ p) s h hd hc hfp hs hcomm
  rw [homologyMap_comp f p hd he hc hp hf] at hEq
  have hcomp : Function.Bijective
      ((homologyMap f he hc hf) ∘ (homologyMap p hd he hp)) := by
    change Function.Bijective
      ((homologyMap f he hc hf) ∘ₗ (homologyMap p hd he hp))
    rw [hEq]
    exact hS
  exact ⟨fun x y hxy ↦ by
    obtain ⟨a, rfl⟩ := hP.surjective x
    obtain ⟨b, rfl⟩ := hP.surjective y
    exact congrArg (homologyMap p hd he hp) (hcomp.injective hxy),
    hcomp.surjective.of_comp⟩

end ChainComparison

section MixedUnit

universe u v u' v' w

variable {k : Type w} [CommRing k] [CharP k 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (D : ParityDGCategory Q') (F : C.ParityFunctor D.toAInfinity)
  (U : C.CohomologicalUnits)

/-- CE09, construction-existence: the precise mixed unit-action boundary equation.
The operator is supplied by a forgetting-unit family; it is required on every cochain.
Its evaluation on the identity, rather than an assumed unit-class equality, is used below. -/
def MixedUnitAction (κ : ∀ X, Module.End k (Q'.hom (F.obj X) (F.obj X))) : Prop :=
  ∀ X a, D.d _ _ (κ X a) + κ X (D.d _ _ a) =
    D.comp _ _ _ (F.component.first X X (U.cycle X).val) a - a

/-- CE09, construction-existence: the mixed unit-action equation supplies an explicit
primitive for the difference between the actual unary unit image and the DG identity. -/
theorem unitPreservingHomotopy_of_mixedUnitAction
    (κ : ∀ X, Module.End k (Q'.hom (F.obj X) (F.obj X)))
    (hκ : MixedUnitAction C D F U κ) :
    V4.UnitPreservingHomotopy C D.toAInfinity F U D.units := by
  intro X
  refine ⟨κ X (D.id _), ?_⟩
  have h := hκ X (D.id _)
  rw [D.d_id, map_zero, add_zero, D.comp_id] at h
  rw [ParityDGCategory.toAInfinity_differential]
  exact h

end MixedUnit

section HomotopyUnitAction

universe u v u' v' w

variable {k : Type w} [CommRing k] [CharP k 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (D : AInfinityCategory Q') (F : C.ParityFunctor D)
  (U : C.CohomologicalUnits) (W : D.CohomologicalUnits)

/-- CE09, construction-existence: a mixed left-action homotopy is sufficient even when
the target has only cohomological units. Applied to `twistedFunctor`, this concerns
the actual intrinsic twisted categories and supplies exactly the V4 unit homotopy. -/
theorem unitPreservingHomotopy_of_action_homotopy
    (κ : ∀ X, Module.End k (Q'.hom (F.obj X) (F.obj X)))
    (hκ : ∀ X a, D.m.differential _ _ (κ X a) + κ X (D.m.differential _ _ a) =
      D.m.comp _ _ _ (F.component.first X X (U.cycle X).val) a - a) :
    V4.UnitPreservingHomotopy C D F U W := by
  intro X
  have hc := LinearMap.mem_ker.mp (W.cycle (F.obj X)).property
  have h := hκ X (W.cycle (F.obj X)).val
  rw [hc, map_zero, add_zero] at h
  obtain ⟨b, hb⟩ := W.right _ _ (F.mapCycle (U.cycle X))
  refine ⟨κ X (W.cycle (F.obj X)).val - b, ?_⟩
  rw [map_sub, h, hb]
  change _ - (D.m.comp _ _ _ (F.component.first X X (U.cycle X).val)
    (W.cycle (F.obj X)).val - F.component.first X X (U.cycle X).val) = _
  abel

end HomotopyUnitAction

section Cardy

variable {k : Type} [Field k] [CharP k 2] {O : Type}
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits) (T : O)
  {QH HH H : Type} [AddCommGroup QH] [Module k QH]
  [AddCommGroup HH] [Module k HH] [AddCommGroup H] [Module k H]

/-- CE09, construction-existence: the intrinsic twisted units obtained from the specified
unit-pair model. The inclusion's cohomology bijectivity is proved by the unary contraction. -/
def unitPairTwistedUnits
    (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (Up : Cp.StrictUnits)
    (hd : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C U X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j))) :
    (twistedCategory C).CohomologicalUnits :=
  (HomotopyUnitExtension.inclusionFunctor C Cp hop).twistedCohomologicalUnitsOfStrictTarget
    (HomotopyUnitExtension.inclusionFunctor_cohomologyMap_bijective C U Cp hd hop) Up

/-- AD10, adaptation: the adjointness and annulus equations imply the bar unit criterion.
In applications `co`, `oc` and `coZero` are the counted maps of `Counted` and `OpenClosed`.
This lemma assumes neither generation nor a bar preimage of any unit. -/
theorem barUnit_mem_range_of_cardy
    (one : QH) (co : QH →ₗ[k] HH) (oc : H →ₗ[k] QH)
    (quantumPairing : QH ≃ₗ[k] Module.Dual k QH)
    (hochPairing : HH →ₗ[k] Module.Dual k H)
    (hco : Function.Injective co) (hpair : Set.InjOn hochPairing (Set.range co))
    (hadj : ∀ q z, quantumPairing q (oc z) = hochPairing (co q) z)
    (coZero : ∀ X, QH →ₗ[k] C.HomCohomology X X)
    (annulus : ∀ X, H →ₗ[k] TwoSidedBar.HomologyZero C X T X)
    (hunit : ∀ X, coZero X one = (U.unitClass X).val)
    (hcardy : ∀ X z, (TwoSidedBar.evaluateHomology C X T X (annulus X z)).val =
      coZero X (oc z)) :
    ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X T X) := by
  have hinj : Function.Injective (hochPairing ∘ₗ co) := by
    intro a b hab
    exact hco (hpair ⟨a, rfl⟩ ⟨b, rfl⟩ hab)
  obtain ⟨z, hz⟩ := openClosed_surjective_of_closedOpen_injective oc co quantumPairing
    hochPairing hadj hinj one
  intro X
  refine ⟨annulus X z, Subtype.ext ?_⟩
  rw [hcardy, hz, hunit]

/-- AD10 / CE09, adaptation / construction-existence: the Cardy calculation and a
specified e-plus/f strict model produce actual intrinsic generation and source units.
Every strict-model comparison requirement is an explicit equality of actual operations. -/
theorem torusSplitGenerates_of_cardy_unitPair
    (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C))
    (Up : Cp.StrictUnits)
    (hd : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C U X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
    (p : Cp.ParityFunctor C) (hpobj : p.obj = id)
    (hpfirst : ∀ X Y, HEq (p.component.first X Y)
      (HomotopyUnitExtension.projectHom C U X Y))
    [∀ X, Module.Finite k (Q.hom T X)]
    (one : QH) (co : QH →ₗ[k] HH) (oc : H →ₗ[k] QH)
    (quantumPairing : QH ≃ₗ[k] Module.Dual k QH)
    (hochPairing : HH →ₗ[k] Module.Dual k H)
    (hco : Function.Injective co) (hpair : Set.InjOn hochPairing (Set.range co))
    (hadj : ∀ q z, quantumPairing q (oc z) = hochPairing (co q) z)
    (coZero : ∀ X, QH →ₗ[k] C.HomCohomology X X)
    (annulus : ∀ X, H →ₗ[k] TwoSidedBar.HomologyZero C X T X)
    (hunit : ∀ X, coZero X one = (U.unitClass X).val)
    (hcardy : ∀ X z, (TwoSidedBar.evaluateHomology C X T X (annulus X z)).val =
      coZero X (oc z)) :
    V3.TorusSplitGenerates C
      ((HomotopyUnitExtension.inclusionFunctor C Cp hop).twistedCohomologicalUnitsOfStrictTarget
          (HomotopyUnitExtension.inclusionFunctor_cohomologyMap_bijective C U Cp hd hop)
          Up) T :=
  V3.torusSplitGenerates_of_unit_mem_image_of_unitPairModel C U Cp hd hop Up p hpobj
    hpfirst T (barUnit_mem_range_of_cardy C U T one co oc quantumPairing hochPairing
      hco hpair hadj coZero annulus hunit hcardy)

end Cardy

end JainFirst.PaperFaithful.CO
