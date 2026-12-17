module

public import JainFirst.TwistedUnits
public import JainFirst.TwistedHigherShift
public import JainFirst.Floer.CompletedMirrorComparison
public import JainFirst.Floer.Cards.TorusAlgebraBaseChange
public import JainFirst.MatrixFactorizationDG
import all JainFirst.TwistedTransportCategory
import all JainFirst.TwistedComplexComparison
import all JainFirst.TwistedComplexShifts
import all JainFirst.TwistedComplexHom
import all JainFirst.TwistedSplitGeneration
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.ParityKaroubiCohomology
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.AInfinityCohomology
import all JainFirst.CurvedAInfinity
import all JainFirst.Floer.CompletedMirrorComparison
import all TauCeti.Algebra.Homology.SquareZero

/-!
# The intrinsic split-closed twisted envelope

There is no freely chosen realization category or shifted-Hom comparison in this interface.
The envelope is the Karoubi completion of the even cohomology of `twistedCategory C`, and
the extension is `twistedFunctor C D F`. Generation is a retract statement in this very
category. Units and preservation of their classes remain explicit open inputs. Strict
models discharge the latter by the already checked `TwistedUnits` construction.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents TauCeti
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V3

universe u v u' v' w

variable {k : Type w} {O : Type u} {O' : Type u'} [CommRing k] [CharP k 2]
  {Q : ParityLinearQuiver.{u, v, w} k O}
  {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (D : AInfinityCategory Q')

/-- The source's own split-closed category of twisted complexes. -/
abbrev SplitEnvelope (U : (twistedCategory C).CohomologicalUnits) :=
  Karoubi ((twistedCategory C).CohomologyCategory U)

/-- Embed an original object as the untwisted one-summand complex with identity idempotent. -/
abbrev original (U : (twistedCategory C).CohomologicalUnits) (X : O) : SplitEnvelope C U :=
  (toKaroubi _).obj ⟨single C X 0⟩

/-- Every original object is a retract of a twisted complex built from the generator.
`BuiltFrom` permits arbitrary parity shifts and a finite triangular twisting matrix. -/
def TorusSplitGenerates (U : (twistedCategory C).CohomologicalUnits) (T : O) : Prop :=
  ∀ X : O, ∃ A : SplitEnvelope C U, A.X.obj.BuiltFrom T ∧
    Nonempty (Retract (original C U X) A)

/-- The formal-summand phrasing is exactly the retract-of-a-twisted-complex statement. -/
theorem torusSplitGenerates_iff_retract_twisted
    (U : (twistedCategory C).CohomologicalUnits) (T : O) :
    TorusSplitGenerates C U T ↔
      ∀ X : O, ∃ A : C.OneSidedTwistedComplex, A.BuiltFrom T ∧
        Nonempty (Retract (original C U X) ((toKaroubi _).obj ⟨A⟩)) := by
  constructor
  · intro h X
    obtain ⟨A, hA, ⟨rA⟩⟩ := h X
    exact ⟨A.X.obj, hA, ⟨rA.trans (Karoubi.retract A)⟩⟩
  · intro h X
    obtain ⟨A, hA, hr⟩ := h X
    exact ⟨(toKaroubi _).obj ⟨A⟩, hA, hr⟩

/-- Intrinsic extension and generation, with all unit witnesses explicitly bound.
The cohomological route allows a transported homotopy-unit model; it does not assert strict
identities for Hamiltonian-chord cochains. -/
def ExactCountExtension' (F : C.ParityFunctor D) (T : O) : Prop :=
  ∃ (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits),
    (twistedFunctor C D F).IsCohomologicallyUnital U V ∧ TorusSplitGenerates C U T

/-- A strict model gives the intrinsic extension input, without new extension machinery. -/
theorem exactCountExtension'_of_strictUnits (F : C.ParityFunctor D)
    (U : C.StrictUnits) (V : D.StrictUnits) (T : O)
    (hF : F.IsCohomologicallyUnital U.toCohomologicalUnits V.toCohomologicalUnits)
    (hT : TorusSplitGenerates C (twistedUnits C U) T) : ExactCountExtension' C D F T :=
  ⟨twistedUnits C U, twistedUnits D V,
    twistedFunctor_isCohomologicallyUnital U V F hF, hT⟩

/-- The integrated strict-unit comparison applies directly in the intrinsic split envelope.
This is the strict-model discharge route, separate from any strict claim on chord cochains. -/
theorem originalSplitComparison_of_strictUnits (F : C.ParityFunctor D)
    (U : C.StrictUnits) (V : D.StrictUnits) (T : O)
    (hF : F.IsCohomologicallyUnital U.toCohomologicalUnits V.toCohomologicalUnits)
    (hgen : TorusSplitGenerates C (twistedUnits C U) T)
    (hT : Function.Bijective (F.cohomologyMap T T)) (X Y : O) (p : ZMod 2) :
    Function.Bijective ((twistedFunctor C D F).splitCohomologyMapAt
      (twistedFunctor_isCohomologicallyUnital U V F hF)
      (original C (twistedUnits C U) X) (original C (twistedUnits C U) Y) p) := by
  obtain ⟨A, hA, ⟨rA⟩⟩ := hgen X
  obtain ⟨B, hB, ⟨rB⟩⟩ := hgen Y
  exact twistedSplitHomComparison_bijective_of_strictUnits U V F T hT hF hA hB rA rB p

private theorem originalSplitComparison (F : C.ParityFunctor D)
    (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits) (T : O)
    (hF : (twistedFunctor C D F).IsCohomologicallyUnital U V)
    (hgen : TorusSplitGenerates C U T)
    (hT : Function.Bijective (F.cohomologyMap T T)) (X Y : O) (p : ZMod 2) :
    Function.Bijective ((twistedFunctor C D F).splitCohomologyMapAt hF
      (original C U X) (original C U Y) p) := by
  obtain ⟨A, hA, ⟨rA⟩⟩ := hgen X
  obtain ⟨B, hB, ⟨rB⟩⟩ := hgen Y
  exact twistedSplitHomComparison_bijective F T hT (U := U) (V := V) hF
    (P := original C U X) (P₀ := A) (Q₀ := original C U Y) (Q₁ := B) hA hB rA rB p

private theorem bijective_of_parities (F : C.ParityFunctor D) (X Y : O)
    (h : ∀ p, Function.Bijective (F.cohomologyMapAt X Y p)) :
    Function.Bijective (F.cohomologyMap X Y) := by
  classical
  let G := C.cohomologyGrading X Y
  let H := D.cohomologyGrading (F.obj X) (F.obj Y)
  have hg : TauCeti.LinearMap.IsHomogeneous (F.cohomologyMap X Y)
      G.piece H.piece (0 : ZMod 2) :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [add_zero] using F.cohomologyMap_mem_grade hx
  constructor
  · intro a b hab
    apply (DirectSum.decompose G.piece).injective
    ext p
    apply congrArg Subtype.val
    apply (h p).injective
    apply Subtype.ext
    change F.cohomologyMap X Y (DirectSum.decompose G.piece a p) =
      F.cohomologyMap X Y (DirectSum.decompose G.piece b p)
    rw [hg.map_decompose, hg.map_decompose, hab]
  · intro b
    choose a ha using fun p ↦ (h p).surjective (DirectSum.decompose H.piece b p)
    refine ⟨∑ p ∈ (DirectSum.decompose H.piece b).support, (a p).val, ?_⟩
    rw [map_sum]
    simp_rw [show ∀ p, F.cohomologyMap X Y (a p).val =
      (DirectSum.decompose H.piece b p).val from fun p ↦ congrArg Subtype.val (ha p)]
    exact DirectSum.sum_support_decompose H.piece b

private theorem bijectiveAt_of_split (F : C.ParityFunctor D)
    {U : C.CohomologicalUnits} {V : D.CohomologicalUnits}
    (hF : F.IsCohomologicallyUnital U V) (X Y : C.CohomologyCategory U) (p : ZMod 2)
    (h : Function.Bijective (F.splitCohomologyMapAt hF
      ((toKaroubi _).obj X) ((toKaroubi _).obj Y) p)) :
    Function.Bijective (F.cohomologyMapAt X.obj Y.obj p) := by
  let P := (toKaroubi _).obj X
  let S := (toKaroubi _).obj Y
  let G := F.splitCohomologyFunctor hF
  let e := splitHomCohomologyAt_toKaroubiEquiv X Y p
  have hleft (a : D.HomCohomology (F.obj X.obj) (F.obj Y.obj)) :
      D.cohomologyComp _ _ _
        (D.cohomologyClass _ _ (V.cycle (F.obj X.obj))) a = a := by
    obtain ⟨z, rfl⟩ := D.cohomologyClass_surjective _ _ a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact V.left _ _ z
  have hright (a : D.HomCohomology (F.obj X.obj) (F.obj Y.obj)) :
      D.cohomologyComp _ _ _ a
        (D.cohomologyClass _ _ (V.cycle (F.obj Y.obj))) = a := by
    obtain ⟨z, rfl⟩ := D.cohomologyClass_surjective _ _ a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact V.right _ _ z
  constructor
  · intro a b hab
    have hs : F.splitCohomologyMapAt hF P S p (e.symm a) =
        F.splitCohomologyMapAt hF P S p (e.symm b) := by
      apply Subtype.ext
      exact hab
    exact e.symm.injective (h.injective hs)
  · intro b
    have hb : b ∈ splitHomCohomologyAt (G.obj P) (G.obj S) p := by
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change D.cohomologyComp _ _ _
        (D.cohomologyComp _ _ _
          (F.cohomologyMap X.obj X.obj (C.cohomologyClass _ _ (U.cycle X.obj))) b.val)
        (F.cohomologyMap Y.obj Y.obj (C.cohomologyClass _ _ (U.cycle Y.obj))) - b.val = 0
      rw [hF, hF, hleft, hright, sub_self]
    obtain ⟨a, ha⟩ := h.surjective ⟨b, hb⟩
    exact ⟨e a, congrArg Subtype.val ha⟩

private theorem comparison_of_realization (F : C.ParityFunctor D)
    (TC : AInfinityCategory (homQuiver C)) (TD : AInfinityCategory (homQuiver D))
    (G : TC.ParityFunctor TD) (U : TC.CohomologicalUnits) (V : TD.CohomologicalUnits)
    (T : O) (hG : G.IsCohomologicallyUnital U V)
    (hC : ∀ A B, TC.m.differential A B = homDifferential A B)
    (hD : ∀ A B, TD.m.differential A B = homDifferential A B)
    (hObj : ∀ A, G.obj A = map F A)
    (hUnary : ∀ A B, HEq (G.component.first A B) (mapHomLinear F A B))
    (hgen : ∀ X : O, ∃ A : Karoubi (TC.CohomologyCategory U), A.X.obj.BuiltFrom T ∧
      Nonempty (Retract ((toKaroubi _).obj ⟨single C X 0⟩) A))
    (hT : Function.Bijective (F.cohomologyMap T T)) (X Y : O) :
    Function.Bijective (F.cohomologyMap X Y) := by
  let A := single C X 0
  let B := single C Y 0
  obtain ⟨P, hP, ⟨rP⟩⟩ := hgen X
  obtain ⟨S, hS, ⟨rS⟩⟩ := hgen Y
  have hTotal : Function.Bijective (G.cohomologyMap A B) := by
    apply bijective_of_parities TC TD G A B
    intro p
    apply bijectiveAt_of_split TC TD G (U := U) (V := V) hG ⟨A⟩ ⟨B⟩ p
    exact splitHomComparison_bijective_of_generator F T hT
      (TC := TC) (TD := TD) G (U := U) (V := V) hG hC hD hObj hUnary
      (P := (toKaroubi _).obj ⟨A⟩) (P₀ := P)
      (Q₀ := (toKaroubi _).obj ⟨B⟩) (Q₁ := S) hP hS rP rS p
  have hm : Function.Bijective (mapHomCohomology F A B) := by
    have he : HEq (homDifferential (map F A) (map F B))
        (TD.m.differential (G.obj A) (G.obj B)) :=
      (homDifferential_heq (hObj A).symm (hObj B).symm).trans
        (heq_of_eq (hD (G.obj A) (G.obj B)).symm)
    exact homologyMap_bijective_of_agreement (C := C) (D := D)
      (f := mapHomLinear F A B) (f' := G.component.first A B)
      (hObj A).symm (hObj B).symm
      (homDifferential_sq A B) (TC.differential_sq A B)
      (homDifferential_sq _ _) (TD.differential_sq _ _)
      (mapHomLinear_homDifferential F A B) (LinearMap.ext fun x ↦ G.chain A B x)
      (hC A B).symm he (hUnary A B).symm hTotal
  have heq : (mappedSingleHomCohomologyEquiv F X Y 0 0) ∘
      mapHomCohomology F A B =
      F.cohomologyMap X Y ∘ singleHomCohomologyEquiv X Y 0 0 :=
    funext (mappedSingleHomCohomologyEquiv_natural F X Y 0 0)
  have h := (mappedSingleHomCohomologyEquiv F X Y 0 0).bijective.comp hm
  rw [heq] at h
  exact (Function.Bijective.of_comp_iff _
    (singleHomCohomologyEquiv (C := C) X Y 0 0).bijective).mp h

/-- Intrinsic torus generation propagates the specified functor's own cohomology map.
No fully faithful realization or comparison on other pairs is an input. -/
theorem cohomologyMap_bijective_of_exactCountExtension' (F : C.ParityFunctor D) (T : O)
    (hext : ExactCountExtension' C D F T)
    (hT : Function.Bijective (F.cohomologyMap T T)) (X Y : O) :
    Function.Bijective (F.cohomologyMap X Y) := by
  obtain ⟨U, V, hF, hgen⟩ := hext
  exact comparison_of_realization C D F (twistedCategory C) (twistedCategory D)
    (twistedFunctor C D F) U V T hF twistedCategory_differential
    twistedCategory_differential (twistedFunctor_obj F)
    (fun A B ↦ heq_of_eq (twistedFunctor_first F A B)) hgen hT X Y

end JainFirst.Floer.V3

namespace JainFirst.Floer.V3

/-- The completed mirror comparison is derived from intrinsic generation and the same
functor's torus map. This is a consequence, never an open premise of the tightened root. -/
theorem completedComparison_of_exactCountExtension'
    {k ι P : Type} [Field k] [CharP k 2] [Fintype ι]
    {Q : ParityLinearQuiver.{0, 0, 0} k P} (C : AInfinityCategory Q)
    (q : ι → k) (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := algebraMap (EquatorJacobian.Laurent ι k) (EquatorJacobian.Completion roots)
        (EquatorJacobian.laurentPotential q))).toAInfinity)
    (T : P)
    (hext : ExactCountExtension' C (MatrixFactorization.dgCategoryOver (K := k)
      (w := algebraMap (EquatorJacobian.Laurent ι k) (EquatorJacobian.Completion roots)
        (EquatorJacobian.laurentPotential q))).toAInfinity F T)
    (hgen : Function.Bijective (F.cohomologyMap T T)) : HasCompletedMirrorComparison C q := by
  have hAll := cohomologyMap_bijective_of_exactCountExtension' C _ F T hext hgen
  exact ⟨roots, hroot, F.obj, ⟨fun X Y p ↦ LinearEquiv.ofBijective
    (F.matrixFactorizationCohomologyMap X Y p)
      (F.matrixFactorizationCohomologyMap_bijective X Y (hAll X Y) p)⟩⟩

end JainFirst.Floer.V3
