module

public import JainFirst.Unconditional.Marked.StrictPrecomposition
public import JainFirst.Unconditional.Marked.DirectComparison
public import JainFirst.Floer.V4.Cards.AlgebraUnits
import all JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.HomotopyUnitQuiver
import all JainFirst.ParityStrictFunctor
import all JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V4.Cards.AlgebraUnits
import all JainFirst.ParityDGCategory
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.TwistedUnits
import all JainFirst.PaperFaithful.CO.Comparison

/-!
# Twisted unit preservation from an extension to the strict model (package P-TWU)

`StrictModelExtension C B F U₀` is the pure-algebra input P-STRICT+ for the given functor:
an e⁺/f strict model `Cp` of the units `U₀` (exactly the data of
`UnitPairStrictification C U₀`) together with a parity functor `G : Cp → B` with
`G.obj = F.obj` and `Gₙ(i x₁, …, i xₙ) = Fₙ(x₁, …, xₙ)` for the Hom inclusion `i`, in every
positive arity.

`twistedUnitPreserving_of_extension` (P-TWU): from such `G` and base unit preservation
`V4.UnitPreservingHomotopy C B F U₀ B.units`, the twisted extension of `F` sends the
unit-pair twisted units of `Tw C` to the DG twisted units of `Tw B` up to homotopy.
The proof factors `F` through the strict inclusion `C → Cp`
(`Marked.twistedUnitPreserving_of_comp`); `G` preserves units because `e⁺` is cohomologous
to the included old unit, and its twisted extension preserves units by
`OneSidedTwistedComplex.twistedFunctor_isCohomologicallyUnital`.

`directComparison_of_strictModelExtension` is the assembly: D-U, D-G and base unit
preservation, together with `StrictModelExtension`, give the direct endpoint. It is an
intermediate result: `StrictModelExtension` is the remaining pure-algebra input.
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

section General

universe u v u' v' w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  (C : AInfinityCategory Q) (B : ParityDGCategory Q') (F : C.ParityFunctor B.toAInfinity)

/-- A parity functor on the strict model extends `F` along the Hom inclusion, in every
positive arity, with the same object map. This is the data (ii) of P-STRICT+. -/
@[expose] def ExtendsAlongInclusion (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C))
    (G : Cp.ParityFunctor B.toAInfinity) : Prop :=
  G.obj = F.obj ∧ ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
    HEq (F.component n X x)
      (G.component n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))

/-- P-TWU: base unit preservation and an extension of `F` to the strict model give unit
preservation of the twisted extension of `F`, for the unit-pair twisted units. -/
theorem twistedUnitPreserving_of_extension (U₀ : C.CohomologicalUnits)
    (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (Up : Cp.StrictUnits)
    (hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C U₀ X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
    (G : Cp.ParityFunctor B.toAInfinity) (hG : ExtendsAlongInclusion C B F Cp G)
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U₀ B.units) :
    V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
      (twistedFunctor C B.toAInfinity F)
      ((HomotopyUnitExtension.inclusionFunctor C Cp hop).twistedCohomologicalUnitsOfStrictTarget
        (HomotopyUnitExtension.inclusionFunctor_cohomologyMap_bijective C U₀ Cp hdp hop) Up)
      (V4.twistedDgUnits B) := by
  obtain ⟨hGobj, hGcomp⟩ := hG
  obtain ⟨gobj, gcomp, gdeg, gchain, gbin, ghigher⟩ := G
  subst hGobj
  let G' : Cp.ParityFunctor B.toAInfinity := ⟨F.obj, gcomp, gdeg, gchain, gbin, ghigher⟩
  let I := HomotopyUnitExtension.inclusionFunctor C Cp hop
  have hI : HigherVanish I.component := fun n hn X ↦
    StrictComparison.components_eq_zero (HomotopyUnitExtension.includeHom C) hn X
  have hobj : F.obj = G'.obj ∘ I.obj := rfl
  have hcomp : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HEq (F.component n X x)
        (G'.component n (I.obj ∘ X) (fun j ↦ I.component.first _ _ (x j))) := by
    intro n hn X x
    have hx : (fun j ↦ I.component.first (X j.castSucc) (X j.succ) (x j)) =
        fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j) :=
      funext fun j ↦ LinearMap.congr_fun
        (HomotopyUnitExtension.inclusionFunctor_first C Cp hop _ _) (x j)
    change HEq _ (gcomp n X (fun j ↦ I.component.first (X j.castSucc) (X j.succ) (x j)))
    rw [hx]
    exact hGcomp n hn X x
  -- The unary components agree on included cochains.
  have hfirst1 : ∀ X (a : Q.hom X X),
      gcomp.first X X (HomotopyUnitExtension.includeHom C X X a) = F.component.first X X a := by
    intro X a
    let x : ∀ j : Fin 1, Q.hom (![X, X] j.castSucc) (![X, X] j.succ) :=
      Fin.snoc (fun j ↦ j.elim0) a
    have h := eq_of_heq (hGcomp 1 one_pos ![X, X] x)
    have h1 := component_one_eq_first F.component ![X, X] x
    have h2 := component_one_eq_first gcomp ![X, X]
      (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j))
    exact (h2.symm.trans h.symm).trans h1
  -- `G'` preserves units: `e⁺` is cohomologous to the included old unit.
  have hGu : V4.UnitPreservingHomotopy Cp B.toAInfinity G' Up.toCohomologicalUnits
      (V4.dgStrictUnits B).toCohomologicalUnits := by
    intro X
    obtain ⟨b, hb'⟩ : ∃ b : (HomotopyUnitExtension.quiver C).hom X X,
        Cp.m.differential X X b =
          HomotopyUnitExtension.includeHom C X X (U₀.cycle X).val - Up.unit X := by
      obtain ⟨b, hb⟩ := (V4.unitPreservingHomotopy_iff C Cp I U₀ Up.toCohomologicalUnits).mpr
        (HomotopyUnitExtension.inclusionFunctor_isCohomologicallyUnital C U₀ Cp hdp hop
          Up.toCohomologicalUnits) X
      refine ⟨b, hb.trans ?_⟩
      exact congrArg (· - Up.unit X)
        (LinearMap.congr_fun (HomotopyUnitExtension.inclusionFunctor_first C Cp hop X X) _)
    obtain ⟨h, hh⟩ := hF X
    refine ⟨h - gcomp.first X X b, ?_⟩
    have hc := gchain X X b
    change B.toAInfinity.m.differential _ _ (h - gcomp.first X X b) =
      gcomp.first X X (Up.unit X) - B.id (F.obj X)
    rw [map_sub, ← hc, hb', map_sub, hh]
    change F.component.first X X (U₀.cycle X).val - B.id (F.obj X) -
        (gcomp.first X X (HomotopyUnitExtension.includeHom C X X (U₀.cycle X).val) -
          gcomp.first X X (Up.unit X)) = _
    rw [hfirst1]
    abel
  have h₁ : V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory Cp)
      (twistedFunctor C Cp I)
      (I.twistedCohomologicalUnitsOfStrictTarget
        (HomotopyUnitExtension.inclusionFunctor_cohomologyMap_bijective C U₀ Cp hdp hop) Up)
      (twistedUnits Cp Up) :=
    (V4.unitPreservingHomotopy_iff _ _ _ _ _).mpr
      (I.twistedCohomologicalUnitsOfStrictTarget_isUnital _ Up)
  have h₂ : V4.UnitPreservingHomotopy (twistedCategory Cp) (twistedCategory B.toAInfinity)
      (twistedFunctor Cp B.toAInfinity G') (twistedUnits Cp Up) (V4.twistedDgUnits B) :=
    (V4.unitPreservingHomotopy_iff _ _ _ _ _).mpr
      (twistedFunctor_isCohomologicallyUnital Up (V4.dgStrictUnits B) G'
        ((V4.unitPreservingHomotopy_iff _ _ _ _ _).mp hGu))
  exact twistedUnitPreserving_of_comp I G' hI F hobj hcomp _ _ _ h₁ h₂

/-- P-TWU in the choice-free form consumed by `directComparison_of_units`. -/
theorem twistedUnitPreservation_of_extension (U₀ : C.CohomologicalUnits)
    (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (Up : Cp.StrictUnits)
    (hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C U₀ X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
    (G : Cp.ParityFunctor B.toAInfinity) (hG : ExtendsAlongInclusion C B F Cp G)
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U₀ B.units) :
    TwistedUnitPreservation C B F :=
  ⟨_, twistedUnitPreserving_of_extension C B F U₀ Cp Up hdp hop G hG hF⟩

/-- P-STRICT+ for the given functor: an e⁺/f strict model of `U₀` with a reverse functor
(the data of `UnitPairStrictification C U₀`) and an extension of `F` to the model. -/
@[expose] def StrictModelExtension (U₀ : C.CohomologicalUnits) : Prop :=
  ∃ (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (_Up : Cp.StrictUnits)
    (_hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C U₀ X Y)
    (_hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
    (pback : Cp.ParityFunctor C) (G : Cp.ParityFunctor B.toAInfinity),
    pback.obj = id ∧
      (∀ X Y, HEq (pback.component.first X Y) (HomotopyUnitExtension.projectHom C U₀ X Y)) ∧
      ExtendsAlongInclusion C B F Cp G

/-- The strict-model part of `StrictModelExtension` is `UnitPairStrictification`. -/
theorem unitPairStrictification_of_strictModelExtension (U₀ : C.CohomologicalUnits)
    (h : StrictModelExtension C B F U₀) : UnitPairStrictification C U₀ := by
  obtain ⟨Cp, Up, hdp, hop, pback, _G, hpobj, hpfirst, _⟩ := h
  exact ⟨Cp, Up, hdp, hop, pback, hpobj, hpfirst⟩

/-- D-P from P-STRICT+ and base unit preservation. -/
theorem twistedUnitPreservation_of_strictModelExtension (U₀ : C.CohomologicalUnits)
    (h : StrictModelExtension C B F U₀)
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U₀ B.units) :
    TwistedUnitPreservation C B F := by
  obtain ⟨Cp, Up, hdp, hop, _pback, G, _, _, hG⟩ := h
  exact twistedUnitPreservation_of_extension C B F U₀ Cp Up hdp hop G hG hF

/-- Unit classes do not depend on the family of cohomological units. -/
theorem unitClass_eq_of_units (U U' : C.CohomologicalUnits) (X : O) :
    U.unitClass X = U'.unitClass X := by
  apply Subtype.ext
  change C.cohomologyClass X X (U.cycle X) = C.cohomologyClass X X (U'.cycle X)
  exact (C.cohomologyClass_eq_iff X X _ _).mpr (cohomologicalUnits_sub_mem_range C U U' X)

end General

section Direct

universe u' v'

variable {k : Type} [Field k] [CharP k 2] {O : Type}
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q)
  {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', 0} k O'} (B : ParityDGCategory Q')
  (F : C.ParityFunctor B.toAInfinity) (A : O) [∀ X, Module.Finite k (Q.hom A X)]

/-- P-TWU for the literal unit-pair twisted units `CO.unitPairTwistedUnits`. -/
theorem unitPairTwistedUnits_preserved (U₀ : C.CohomologicalUnits)
    (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (Up : Cp.StrictUnits)
    (hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C U₀ X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
    (G : Cp.ParityFunctor B.toAInfinity) (hG : ExtendsAlongInclusion C B F Cp G)
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U₀ B.units) :
    V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
      (twistedFunctor C B.toAInfinity F) (CO.unitPairTwistedUnits C U₀ Cp Up hdp hop)
      (V4.twistedDgUnits B) :=
  twistedUnitPreserving_of_extension C B F U₀ Cp Up hdp hop G hG hF

/-- The assembly for the direct endpoint: D-U (`U₀`), P-STRICT+ for `F`, D-G and base unit
preservation give the Gate 8 output. Intermediate: `StrictModelExtension` is open. -/
theorem directComparison_of_strictModelExtension (U₀ : C.CohomologicalUnits)
    (hS : StrictModelExtension C B F U₀)
    (hG : ∀ X, U₀.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X))
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U₀ B.units) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U A :=
  directComparison_of_units C B F A U₀
    (unitPairStrictification_of_strictModelExtension C B F U₀ hS) hG
    (twistedUnitPreservation_of_strictModelExtension C B F U₀ hS hF)

/-- The same with the torus clause of base unit preservation obtained from surjectivity of
`F.cohomologyMap A A` (package P-UT); the other objects keep their explicit homotopies. -/
theorem directComparison_of_strictModelExtension_of_surjective (U₀ : C.CohomologicalUnits)
    (hS : StrictModelExtension C B F U₀)
    (hG : ∀ X, U₀.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X))
    (hA : Function.Surjective (F.cohomologyMap A A))
    (hother : ∀ X, X ≠ A → ∃ b : Q'.hom (F.obj X) (F.obj X),
      B.toAInfinity.m.differential _ _ b = F.component.first X X (U₀.cycle X).val -
        (B.units.cycle (F.obj X)).val) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U A :=
  directComparison_of_strictModelExtension C B F A U₀ hS hG
    (unitPreservingHomotopy_of_surjective_at F U₀ B.units A hA hother)

/-- Unit-independent assembly: D-G and base unit preservation may be stated for any family of
cohomological units `U`, while the strict model may be built for any other family `U₀`. -/
theorem directComparison_of_exists_strictModelExtension (U : C.CohomologicalUnits)
    (hS : ∃ U₀ : C.CohomologicalUnits, StrictModelExtension C B F U₀)
    (hG : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X))
    (hF : V4.UnitPreservingHomotopy C B.toAInfinity F U B.units) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U A := by
  obtain ⟨U₀, hS⟩ := hS
  refine directComparison_of_strictModelExtension C B F A U₀ hS (fun X ↦ ?_)
    (unitPreservingHomotopy_of_source_units _ _ _ U U₀ _ hF)
  rw [unitClass_eq_of_units C U₀ U X]
  exact hG X

end Direct

end JainFirst.Unconditional.Marked
