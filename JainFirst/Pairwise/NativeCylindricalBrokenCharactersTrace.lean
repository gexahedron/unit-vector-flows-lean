module

public import JainFirst.Pairwise.NativeCylindricalTraceCharacters
import all JainFirst.Pairwise.NativeCylindricalTraceIncomingPair
import all JainFirst.EquatorTorusHomology

/-!
# The original trace character on absolute classes

The genuine incoming slice and its projection induce the identity on the
absolute homology of the noncompact trace ambient. Naturality and the
proved four-hemisphere normalization therefore identify the original
half-Maslov character on every absolute class with twice the sum of the
two original sphere degrees. No compatibility of independently selected
characters is supplied.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti
open scoped BigOperators unitInterval

namespace JainFirst.Pairwise.NativeCylindricalBroken.Characters

open GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "TraceAmbient" => (ℂ × (UnitSphere × UnitSphere))
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) Zₘ

/-- Read one original sphere coordinate, leaving its orientation unchanged. -/
def traceSphereCoordinate (i : Fin 2) : C(TraceAmbient, UnitSphere) :=
  ⟨fun p ↦ ![p.2.1, p.2.2] i, by
    fin_cases i <;> fun_prop⟩

/-- The native integral degree of one of the two actual sphere factors. -/
def traceSphereDegree (i : Fin 2) : (H₂).obj (TopCat.of TraceAmbient) ⟶ Zₘ :=
  (H₂).map (TopCat.ofHom (traceSphereCoordinate i)) ≫ sphereTwoHomologyIso.hom

/-- The ambient restriction required by the original selected-edge graph
background. Both sphere factors have the same factor two. -/
def traceAmbientDegree : (H₂).obj (TopCat.of TraceAmbient) ⟶ Zₘ :=
  (2 : ℤ) • (traceSphereDegree 0 + traceSphereDegree 1)

@[simp] theorem traceAmbientDegree_apply (a : IntegralSecondHomology TraceAmbient) :
    traceAmbientDegree a = 2 * (traceSphereDegree 0 a + traceSphereDegree 1 a) := by
  simp [traceAmbientDegree]
  ring

private theorem incoming_slice_absolute_identity {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    (H₂).map (TopPair.Hom.fst (cylindricalTraceIncomingProjectionPair hR hsmall hq)) ≫
      (H₂).map (TopPair.Hom.fst (cylindricalTraceIncomingSlicePair hR hsmall hq ≫
        cylindricalTraceIncomingPairMap hR hsmall hq)) =
      𝟙 ((H₂).obj (TopCat.of TraceAmbient)) := by
  let g : TopCat.of TraceAmbient ⟶ (equatorTorusPair 2).fst :=
    TopPair.Hom.fst (cylindricalTraceIncomingProjectionPair hR hsmall hq)
  let f : (equatorTorusPair 2).fst ⟶ TopCat.of TraceAmbient :=
    TopPair.Hom.fst (cylindricalTraceIncomingSlicePair hR hsmall hq ≫
    cylindricalTraceIncomingPairMap hR hsmall hq)
  have hcomp (p : TraceAmbient) : (g ≫ f) p = (cylindricalTraceIncomingPlanar q, p.2) := by
    change (cylindricalTraceIncomingPlanar q,
      OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm p.2.1),
      OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm p.2.2)) = _
    simp
  let H : TopCat.Homotopy (𝟙 (TopCat.of TraceAmbient)) (g ≫ f) :=
    { toFun := fun p ↦
        ((1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • cylindricalTraceIncomingPlanar q, p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ by simp
      map_one_left := fun p ↦ by simpa using (hcomp p).symm }
  have h := H.congr_homologyMap_singularChainComplexFunctor Zₘ 2
  change (H₂).map (𝟙 (TopCat.of TraceAmbient)) = (H₂).map (g ≫ f) at h
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at h
  exact h.symm

private theorem incoming_projection_hemisphere_absolute {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q)
    (a : IntegralSecondHomology TraceAmbient) (i : Fin 2) (b : Bool) :
    torusHemisphereDegree (i, b)
      ((equatorTorusPair 2).singularHomologyπ Zₘ 2
        ((H₂).map (TopPair.Hom.fst (cylindricalTraceIncomingProjectionPair hR hsmall hq)) a)) =
      traceSphereDegree i a := by
  let g : TopCat.of TraceAmbient ⟶ (equatorTorusPair 2).fst :=
    TopPair.Hom.fst (cylindricalTraceIncomingProjectionPair hR hsmall hq)
  let pr := equatorTorusProjection i
  let round : TopCat.of (OnePoint ℂ) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere))
  have hπ := ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality pr Zₘ 2) ((H₂).map g a)
  simp only [ConcreteCategory.comp_apply] at hπ
  change hemisphereDegree b (TopPair.singularHomologyMap pr Zₘ 2
    ((equatorTorusPair 2).singularHomologyπ Zₘ 2 ((H₂).map g a))) = _
  erw [← hπ, hemisphereDegree_absolute]
  change (((H₂).map g ≫ (H₂).map (TopPair.Hom.fst pr) ≫ (H₂).map round) ≫
    sphereTwoHomologyIso.hom) a = (traceSphereDegree i) a
  have hc : g ≫ TopPair.Hom.fst pr ≫ round = TopCat.ofHom (traceSphereCoordinate i) := by
    apply TopCat.ext
    intro p
    change OnePoint.homeomorphSphere
      (TopPair.Hom.fst (equatorTorusProjection i) (g p)) = traceSphereCoordinate i p
    rw [equatorTorusProjection_apply]
    fin_cases i <;>
      change OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm _) = _ <;>
      simp [traceSphereCoordinate]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hc]
  rfl

/-- On every absolute class the original trace half-Maslov character is
exactly the original selected-edge sphere background. -/
theorem traceHalfMaslov_absolute {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (a : IntegralSecondHomology TraceAmbient) :
    cylindricalTraceHalfMaslov hR hsmall
      ((cylindricalTracePair hR).singularHomologyπ Zₘ 2 a) = traceAmbientDegree a := by
  let q := 5 * R + 1
  have hq : 5 * R < q := by dsimp [q]; linarith
  let f := cylindricalTraceIncomingSlicePair hR hsmall hq ≫
    cylindricalTraceIncomingPairMap hR hsmall hq
  let g : TopCat.of TraceAmbient ⟶ (equatorTorusPair 2).fst :=
    TopPair.Hom.fst (cylindricalTraceIncomingProjectionPair hR hsmall hq)
  let b := (H₂).map g a
  have hπ := ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality f Zₘ 2) b
  have hi := ConcreteCategory.congr_hom (incoming_slice_absolute_identity hR hsmall hq) a
  have hb : cylindricalTraceModelPush hR hsmall hq
      ((equatorTorusPair 2).singularHomologyπ Zₘ 2 b) =
      (cylindricalTracePair hR).singularHomologyπ Zₘ 2 a := by
    exact hπ.symm.trans (congrArg ((cylindricalTracePair hR).singularHomologyπ Zₘ 2) hi)
  rw [← hb, cylindricalTraceHalfMaslov_incoming]
  have hdeg (i : Fin 2) (k : Bool) :
      torusHemisphereDegree (i, k) ((equatorTorusPair 2).singularHomologyπ Zₘ 2 b) =
        traceSphereDegree i a := incoming_projection_hemisphere_absolute hR hsmall hq a i k
  calc
    _ = 2 * (traceSphereDegree 0 a + traceSphereDegree 1 a) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, hdeg]
      ring
    _ = traceAmbientDegree a := (traceAmbientDegree_apply a).symm

end JainFirst.Pairwise.NativeCylindricalBroken.Characters

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceHalfMaslov_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceHalfMaslov_absolute
