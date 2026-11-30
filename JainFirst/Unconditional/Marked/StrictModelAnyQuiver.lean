module

public import JainFirst.Unconditional.Marked.StrictModelUnits
import all JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.ParityStrictFunctor
import all JainFirst.ParityBarStrictMap
import all JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V4.Cards.AlgebraUnits
import all JainFirst.ParityDGCategory
import all JainFirst.TwistedUnits

/-!
# Strict models on an arbitrary quiver

The e⁺/f quiver `HomotopyUnitExtension.quiver C` is not needed by the consumers of a strict
model: twisted units descend along any Hom quasi-isomorphism into a strictly unital category
(`twistedCohomologicalUnitsOfStrictTarget`), and generation transfers along any strict
comparison together with a reverse quasi-isomorphism
(`V3.torusSplitGenerates_of_unit_mem_image_of_strictComparisons`).

`StrictModelExtensionOn C B F Q' A` asks for a strictly unital `Cp` on a parity quiver `Q'`
over the objects of `C`, a strict comparison `i : C → Cp` (even, commuting with every
positive-arity operation) that is a quasi-isomorphism on every Hom, a reverse parity functor
`pback : Cp → C` with identity object map that is a quasi-isomorphism on every Hom, finite Homs
out of `A` in `Q'`, and an extension `G : Cp → B` of `F` along `i`.

This matters for P-STRICT+: on the fixed e⁺/f quiver, a strictification route through a strict
model of `C` on its own quiver is blocked by objects whose endomorphism complex has no nonzero
closed even vector (`PaperFaithful.CO2.FixedUnaryObstruction`); on a stabilised quiver it is not.

`directComparison_of_strictModelExtensionOn` gives the direct endpoint from D-G, base unit
preservation and this input. It is an intermediate result: the input is open.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
open JainFirst.AInfinityCategory.FunctorComponents

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v v' u'' v'' w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  {O'' : Type u''} {Q'' : ParityLinearQuiver.{u'', v'', w} K O''} (B : ParityDGCategory Q'')
  (F : C.ParityFunctor B.toAInfinity)

/-- P-STRICT+ on an arbitrary quiver `Q'` over the objects of `C`. -/
@[expose] def StrictModelExtensionOn (Q' : ParityLinearQuiver.{u, v', w} K O) (A : O) : Prop :=
  ∃ (Cp : AInfinityCategory Q') (_Up : Cp.StrictUnits)
    (i : ∀ X Y, Q.hom X Y →ₗ[K] Q'.hom X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      i (X 0) (X (Fin.last n)) (C.m n X x) = Cp.m n X (fun j ↦ i _ _ (x j)))
    (hgrade : ∀ (X Y : O) (p : ZMod 2) (a : Q.hom X Y),
      a ∈ (Q.grading X Y).piece p → i X Y a ∈ (Q'.grading X Y).piece p)
    (_hi : ∀ X Y,
      Function.Bijective ((StrictComparison.functor C Cp i hop hgrade).cohomologyMap X Y))
    (pback : Cp.ParityFunctor C) (G : Cp.ParityFunctor B.toAInfinity),
    (∀ X Y, Function.Bijective (pback.cohomologyMap X Y)) ∧ pback.obj = id ∧
      (∀ X, Module.Finite K (Q'.hom A X)) ∧
      G.obj = F.obj ∧ ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
        (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
        HEq (F.component n X x) (G.component n X (fun j ↦ i _ _ (x j)))

/-- P-TWU for a strict comparison into an arbitrary strict model. -/
theorem twistedUnitPreserving_of_strictExtension (U₀ : C.CohomologicalUnits)
    {Q' : ParityLinearQuiver.{u, v', w} K O} (Cp : AInfinityCategory Q') (Up : Cp.StrictUnits)
    (i : ∀ X Y, Q.hom X Y →ₗ[K] Q'.hom X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      i (X 0) (X (Fin.last n)) (C.m n X x) = Cp.m n X (fun j ↦ i _ _ (x j)))
    (hgrade : ∀ (X Y : O) (p : ZMod 2) (a : Q.hom X Y),
      a ∈ (Q.grading X Y).piece p → i X Y a ∈ (Q'.grading X Y).piece p)
    (hi : ∀ X Y,
      Function.Bijective ((StrictComparison.functor C Cp i hop hgrade).cohomologyMap X Y))
    (G : Cp.ParityFunctor B.toAInfinity) (hGobj : G.obj = F.obj)
    (hGcomp : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HEq (F.component n X x) (G.component n X (fun j ↦ i _ _ (x j))))
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U₀ B.units) :
    V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
      (twistedFunctor C B.toAInfinity F)
      ((StrictComparison.functor C Cp i hop hgrade).twistedCohomologicalUnitsOfStrictTarget
        hi Up)
      (V4.twistedDgUnits B) := by
  obtain ⟨gobj, gcomp, gdeg, gchain, gbin, ghigher⟩ := G
  subst hGobj
  let G' : Cp.ParityFunctor B.toAInfinity := ⟨F.obj, gcomp, gdeg, gchain, gbin, ghigher⟩
  let I := StrictComparison.functor C Cp i hop hgrade
  have hI : HigherVanish I.component := fun n hn X ↦ StrictComparison.components_eq_zero i hn X
  have hobj : F.obj = G'.obj ∘ I.obj := rfl
  have hcomp : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HEq (F.component n X x)
        (G'.component n (I.obj ∘ X) (fun j ↦ I.component.first _ _ (x j))) := by
    intro n hn X x
    have hx : (fun j ↦ I.component.first (X j.castSucc) (X j.succ) (x j)) =
        fun j ↦ i _ _ (x j) :=
      funext fun j ↦
        LinearMap.congr_fun (StrictComparison.functor_first C Cp i hop hgrade _ _) (x j)
    change HEq _ (gcomp n X (fun j ↦ I.component.first (X j.castSucc) (X j.succ) (x j)))
    rw [hx]
    exact hGcomp n hn X x
  have hfirst1 : ∀ X (a : Q.hom X X), gcomp.first X X (i X X a) = F.component.first X X a := by
    intro X a
    let x : ∀ j : Fin 1, Q.hom (![X, X] j.castSucc) (![X, X] j.succ) :=
      Fin.snoc (fun j ↦ j.elim0) a
    have h := eq_of_heq (hGcomp 1 one_pos ![X, X] x)
    have h1 := component_one_eq_first F.component ![X, X] x
    have h2 := component_one_eq_first gcomp ![X, X] (fun j ↦ i _ _ (x j))
    exact (h2.symm.trans h.symm).trans h1
  have hGu : V4.UnitPreservingHomotopy Cp B.toAInfinity G' Up.toCohomologicalUnits
      (V4.dgStrictUnits B).toCohomologicalUnits := by
    intro X
    obtain ⟨b, hb'⟩ : ∃ b : Q'.hom X X,
        Cp.m.differential X X b = i X X (U₀.cycle X).val - Up.unit X := by
      obtain ⟨b, hb⟩ := (V4.unitPreservingHomotopy_iff C Cp I U₀ Up.toCohomologicalUnits).mpr
        (I.isCohomologicallyUnital_of_surjective U₀ Up.toCohomologicalUnits
          (fun X ↦ (hi X X).surjective)) X
      refine ⟨b, hb.trans ?_⟩
      exact congrArg (· - Up.unit X)
        (LinearMap.congr_fun (StrictComparison.functor_first C Cp i hop hgrade X X) _)
    obtain ⟨h, hh⟩ := hF X
    refine ⟨h - gcomp.first X X b, ?_⟩
    have hc := gchain X X b
    change B.toAInfinity.m.differential _ _ (h - gcomp.first X X b) =
      gcomp.first X X (Up.unit X) - B.id (F.obj X)
    rw [map_sub, ← hc, hb', map_sub, hh]
    change F.component.first X X (U₀.cycle X).val - B.id (F.obj X) -
        (gcomp.first X X (i X X (U₀.cycle X).val) -
          gcomp.first X X (Up.unit X)) = _
    rw [hfirst1]
    abel
  have h₁ : V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory Cp)
      (twistedFunctor C Cp I) (I.twistedCohomologicalUnitsOfStrictTarget hi Up)
      (twistedUnits Cp Up) :=
    (V4.unitPreservingHomotopy_iff _ _ _ _ _).mpr
      (I.twistedCohomologicalUnitsOfStrictTarget_isUnital _ Up)
  have h₂ : V4.UnitPreservingHomotopy (twistedCategory Cp) (twistedCategory B.toAInfinity)
      (twistedFunctor Cp B.toAInfinity G') (twistedUnits Cp Up) (V4.twistedDgUnits B) :=
    (V4.unitPreservingHomotopy_iff _ _ _ _ _).mpr
      (twistedFunctor_isCohomologicallyUnital Up (V4.dgStrictUnits B) G'
        ((V4.unitPreservingHomotopy_iff _ _ _ _ _).mp hGu))
  exact twistedUnitPreserving_of_comp I G' hI F hobj hcomp _ _ _ h₁ h₂

/-- The direct endpoint from a strict model on any quiver, D-G and base unit preservation.
Intermediate: `StrictModelExtensionOn` is the remaining pure-algebra input. -/
theorem directComparison_of_strictModelExtensionOn {Q' : ParityLinearQuiver.{u, v', w} K O}
    (A : O) (U₀ : C.CohomologicalUnits) (hS : StrictModelExtensionOn C B F Q' A)
    (hG : ∀ X, U₀.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X))
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U₀ B.units) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U A := by
  obtain ⟨Cp, Up, i, hop, hgrade, hi, pback, G, hpb, hpobj, hfin, hGobj, hGcomp⟩ := hS
  let I := StrictComparison.functor C Cp i hop hgrade
  refine ⟨I.twistedCohomologicalUnitsOfStrictTarget hi Up, V4.twistedDgUnits B,
    twistedUnitPreserving_of_strictExtension C B F U₀ Cp Up i hop hgrade hi G hGobj hGcomp hF,
    ?_⟩
  have hunit : ∀ X, TwoSidedBar.homCohomologyMap C Cp i hop X X (U₀.unitClass X) =
      (Up.toCohomologicalUnits.unitClass X).val := by
    intro X
    have h := (StrictComparison.functor C Cp i hop hgrade).isCohomologicallyUnital_of_surjective
      U₀ Up.toCohomologicalUnits (fun X ↦ (hi X X).surjective) X
    simpa only [ParityFunctor.IsCohomologicallyUnital, ParityFunctor.cohomologyMap,
      StrictComparison.functor_first, StrictComparison.functor_obj,
      TwoSidedBar.homCohomologyMap, CohomologicalUnits.unitClass] using h
  have hObj : Function.Surjective pback.obj := by
    rw [hpobj]
    exact Function.surjective_id
  have : ∀ X, Module.Finite K (Q'.hom A X) := hfin
  have h := V3.torusSplitGenerates_of_unit_mem_image_of_strictComparisons C Cp U₀ Up pback hpb
    hObj I hi i hop hgrade hunit A hG
  simpa only [congrFun hpobj A, id_eq] using h

end JainFirst.Unconditional.Marked
