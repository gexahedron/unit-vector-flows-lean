module

public import JainFirst.Pairwise.NativeCylindricalTraceIncomingTangents
public import JainFirst.EquatorTorusHomology
import all JainFirst.EquatorTorusHomology

/-!
# The explicit hemisphere generators at the incoming trace end

The literal incoming pair deformation retracts onto the plane slice with its
two sphere factors. Equator-torus classes in that slice give all relative
second-homology classes at the incoming end, and hence on the complete trace.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "X₃" => (ℂ × (UnitSphere × UnitSphere))
local notation "Zₘ" => ModuleCat.of ℤ ℤ

private def traceIncomingSlice {R : ℝ} (q : cylindricalTraceIncomingTail R) :
    C((Fin 2 → OnePoint ℂ), X₃) :=
  ⟨fun p ↦ (cylindricalTraceIncomingPlanar q.val,
    (OnePoint.homeomorphSphere (p 0), OnePoint.homeomorphSphere (p 1))),
    continuous_const.prodMk
      ((OnePoint.homeomorphSphere.continuous.comp (continuous_apply 0)).prodMk
        (OnePoint.homeomorphSphere.continuous.comp (continuous_apply 1)))⟩

private def traceIncomingBoundaryCoordinates (p : equatorTorus 2) : Circle × Circle :=
  let w := (equatorTorusHomeomorph 2).symm p
  cylindricalTraceIncomingCircleCoordinates (w 0, w 1)

private theorem continuous_traceIncomingBoundaryCoordinates :
    Continuous traceIncomingBoundaryCoordinates := by
  have hw (i : Fin 2) : Continuous fun p : equatorTorus 2 ↦ (equatorTorusHomeomorph 2).symm p i :=
    (continuous_apply i).comp (equatorTorusHomeomorph 2).symm.continuous
  unfold traceIncomingBoundaryCoordinates cylindricalTraceIncomingCircleCoordinates
  simpa only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv, inv_inv] using
    ((hw 0).inv.mul (hw 1)).prodMk (hw 1).inv

/-- The two-complex-sphere pair maps to the literal incoming pair, fixing its
planar coordinate and using its original boundary coordinate labels. -/
def cylindricalTraceIncomingSlicePair {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : equatorTorusPair 2 ⟶ cylindricalTraceIncomingPair hR hsmall hq :=
  TopPair.ofHom (TopCat.ofHom (traceIncomingSlice ⟨q, hq⟩))
    (TopCat.ofHom ⟨traceIncomingBoundaryCoordinates, continuous_traceIncomingBoundaryCoordinates⟩)
    (by
      apply TopCat.ext
      intro p
      symm
      have hx (i : Fin 2) : ((((equatorTorusHomeomorph 2).symm p i : Circle) : ℂ) : OnePoint ℂ) = p.val i := by
        have he := congrArg Subtype.val ((equatorTorusHomeomorph 2).apply_symm_apply p)
        exact congrFun (by simpa only [coe_equatorTorusHomeomorph_apply] using he) i
      let a := (equatorTorusHomeomorph 2).symm p
      change (cylindricalTraceIncomingPlanar q,
        OnePoint.homeomorphSphere (p.val 0), OnePoint.homeomorphSphere (p.val 1)) =
        traceIncomingCylindricalTorusAmbient hR hsmall hq
          (cylindricalTraceIncomingCircleCoordinates (a 0, a 1))
      change _ = (traceIncomingCylindricalTorusMap hR hsmall hq _).val
      rw [traceIncomingCylindricalTorusMap_val, cylindricalTraceIncomingPlanar_eq hR ⟨q, hq⟩,
        ← hx 0, ← hx 1]
      exact congrArg (Prod.mk (cylindricalTraceIncomingPlanar q))
        (cylindricalTraceIncomingCircleCoordinates_eq (a 0, a 1)).symm)

@[simp] theorem cylindricalTraceIncomingSlicePair_fst {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (p : Fin 2 → OnePoint ℂ) :
    TopPair.Hom.fst (cylindricalTraceIncomingSlicePair hR hsmall hq) p =
      (cylindricalTraceIncomingPlanar q,
        OnePoint.homeomorphSphere (p 0), OnePoint.homeomorphSphere (p 1)) := by
  change traceIncomingSlice ⟨q, hq⟩ p = _
  rfl

private def traceIncomingProjection : C(X₃, (Fin 2 → OnePoint ℂ)) :=
  ⟨fun p ↦ ![OnePoint.homeomorphSphere.symm p.2.1, OnePoint.homeomorphSphere.symm p.2.2],
    continuous_pi fun i ↦ by
      fin_cases i
      · exact OnePoint.homeomorphSphere.symm.continuous.comp (continuous_fst.comp continuous_snd)
      · exact OnePoint.homeomorphSphere.symm.continuous.comp (continuous_snd.comp continuous_snd)⟩

private def traceIncomingProjectionBoundary (p : Circle × Circle) : equatorTorus 2 :=
  equatorTorusHomeomorph 2 ![(p.1 * p.2)⁻¹, p.2⁻¹]

private theorem continuous_traceIncomingProjectionBoundary : Continuous traceIncomingProjectionBoundary := by
  apply (equatorTorusHomeomorph 2).continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_fst.mul continuous_snd).inv
  · exact continuous_snd.inv

/-- Forgetting the planar coordinate and passing to complex sphere coordinates
is the inverse of the slice up to relative homotopy. -/
def cylindricalTraceIncomingProjectionPair {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : cylindricalTraceIncomingPair hR hsmall hq ⟶ equatorTorusPair 2 :=
  TopPair.ofHom (TopCat.ofHom traceIncomingProjection)
    (TopCat.ofHom ⟨traceIncomingProjectionBoundary, continuous_traceIncomingProjectionBoundary⟩)
    (by
      apply TopCat.ext
      intro p
      symm
      have hp := traceIncomingCylindricalTorusMap_val hR hsmall hq p
      change (traceIncomingCylindricalTorusAmbient hR hsmall hq) p = _ at hp
      change traceIncomingProjection (traceIncomingCylindricalTorusAmbient hR hsmall hq p) =
        (traceIncomingProjectionBoundary p).val
      rw [hp]
      change traceIncomingProjection (_, nativeCircleBundle (surgeryEquator p.1, p.2)) = _
      rw [nativeCircleBundle_surgeryEquator_eq_round, traceIncomingProjectionBoundary,
        coe_equatorTorusHomeomorph_apply]
      funext i
      fin_cases i <;> simp [traceIncomingProjection, equatorTorusInclusion, cylindricalTraceRoundEquator])

/-- The actual map of relative second homology from the equator-torus pair is
surjective. The exhibited contraction fixes every actual incoming boundary point. -/
theorem cylindricalTraceIncomingSlicePair_homologyTwo_surjective {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    Function.Surjective (TopPair.singularHomologyMap
      (cylindricalTraceIncomingSlicePair hR hsmall hq) Zₘ 2) := by
  let P := cylindricalTraceIncomingPair hR hsmall hq
  let f := cylindricalTraceIncomingSlicePair hR hsmall hq
  let g := cylindricalTraceIncomingProjectionPair hR hsmall hq
  have hfst (p : X₃) : TopPair.Hom.fst (g ≫ f) p = (cylindricalTraceIncomingPlanar q, p.2) := by
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, cylindricalTraceIncomingSlicePair_fst]
    change (cylindricalTraceIncomingPlanar q,
      OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm p.2.1),
      OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm p.2.2)) = _
    simp
  have hz (p : Circle × Circle) : (P.map p).1 = cylindricalTraceIncomingPlanar q :=
    cylindricalTraceIncomingPlanar_eq hR ⟨q, hq⟩
  have hsnd (p : Circle × Circle) : TopPair.Hom.snd (g ≫ f) p = p := by
    apply P.isEmbedding_map.injective
    rw [TopPair.Hom.w_apply, hfst]
    exact Prod.ext (hz p).symm rfl
  let H : C(I × X₃, X₃) :=
    ⟨fun p ↦ ((1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • cylindricalTraceIncomingPlanar q, p.2.2),
      by fun_prop⟩
  have Hrel (t : I) (p : Circle × Circle) : H (t, P.map p) = P.map p := by
    apply Prod.ext
    · change (1 - (t : ℝ)) • (P.map p).1 + (t : ℝ) • cylindricalTraceIncomingPlanar q = (P.map p).1
      rw [hz, ← add_smul, sub_add_cancel, one_smul]
    · rfl
  let HP : TopPair.Homotopy (𝟙 P) (g ≫ f) :=
    { fst :=
        { toFun := H
          continuous_toFun := H.continuous
          map_zero_left := fun p ↦ by simp [H]
          map_one_left := fun p ↦ by
            change H (1, p) = TopPair.Hom.fst (g ≫ f) p
            rw [hfst]
            simp [H] }
      snd :=
        { toFun := fun p ↦ p.2
          continuous_toFun := continuous_snd
          map_zero_left := fun _ ↦ rfl
          map_one_left := fun p ↦ (hsnd p).symm }
      w := by
        apply TopCat.ext
        intro p
        exact Hrel (TopCat.I.homeomorph p.2) p.1 }
  have hh := HP.congr_singularHomologyMap Zₘ 2
  rw [TopPair.singularHomologyMap_id, TopPair.singularHomologyMap_comp] at hh
  intro a
  refine ⟨TopPair.singularHomologyMap g Zₘ 2 a, ?_⟩
  exact (ConcreteCategory.congr_hom hh a).symm

/-- Every trace relative class is the pushforward of a class generated by the
four standard complex-oriented coordinate hemispheres. -/
theorem cylindricalTraceHemispherePair_homologyTwo_surjective {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    Function.Surjective (TopPair.singularHomologyMap
      (cylindricalTraceIncomingSlicePair hR hsmall hq ≫
        cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2) := by
  rw [TopPair.singularHomologyMap_comp]
  exact (cylindricalTraceIncomingPairMap_homologyTwo_surjective hR hsmall hq).comp
    (cylindricalTraceIncomingSlicePair_homologyTwo_surjective hR hsmall hq)

end JainFirst.Pairwise.GraphTrace
