module

public import JainFirst.Pairwise.NativeCylindricalTraceIncomingPair
public import JainFirst.Pairwise.NativeCylindricalTraceArea
import JainFirst.EquatorAreaSymmetry
import all JainFirst.EquatorTorusHomology
import all JainFirst.EquatorRelativeArea
import all JainFirst.RelativeAreaValues
import all JainFirst.Native.BlockC2RelativeNaturality

/-! Area of the four actual incoming hemisphere generators. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "X₃" => (ℂ × (UnitSphere × UnitSphere))
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

private def traceIncomingRoundFactor (z : ℂ) (i : Fin 2) (x : UnitSphere) : X₃ :=
  if i = 0 then (z, x, roundCircleInclusion 1) else (z, roundCircleInclusion 1, x)

private theorem traceIncomingRoundFactor_smooth (z : ℂ) (i : Fin 2) :
    ContMDiff (𝓡 2) Iₘ ∞ (traceIncomingRoundFactor z i) := by
  fin_cases i
  · change ContMDiff (𝓡 2) Iₘ ∞ (fun x : UnitSphere ↦ (z, x, roundCircleInclusion 1))
    exact (contMDiff_const (c := z)).prodMk
      (contMDiff_id.prodMk (contMDiff_const (c := roundCircleInclusion 1)))
  · change ContMDiff (𝓡 2) Iₘ ∞ (fun x : UnitSphere ↦ (z, roundCircleInclusion 1, x))
    exact (contMDiff_const (c := z)).prodMk
      ((contMDiff_const (c := roundCircleInclusion 1)).prodMk contMDiff_id)

private theorem traceIncomingRoundFactor_pullback (z : ℂ) (i : Fin 2) :
    mpullback (𝓡 2) Iₘ (traceIncomingRoundFactor z i) nativeLiftedCollarForm.val =
      sphereAreaForm.val := by
  fin_cases i
  · change mpullback (𝓡 2) Iₘ (fun x ↦ (z, id x, roundCircleInclusion 1))
      (stdComplexSymplecticForm.constSmooth.prod (sphereAreaForm.prod sphereAreaForm)).val = _
    rw [mpullback_prod_twoForm contMDiff_const (contMDiff_id.prodMk contMDiff_const),
      mpullback_prod_twoForm contMDiff_id contMDiff_const]
    simp only [mpullback_id, mpullback_const_twoForm, zero_add, add_zero]
  · change mpullback (𝓡 2) Iₘ (fun x ↦ (z, roundCircleInclusion 1, id x))
      (stdComplexSymplecticForm.constSmooth.prod (sphereAreaForm.prod sphereAreaForm)).val = _
    rw [mpullback_prod_twoForm contMDiff_const (contMDiff_const.prodMk contMDiff_id),
      mpullback_prod_twoForm contMDiff_const contMDiff_id]
    simp only [mpullback_id, mpullback_const_twoForm, zero_add]

private def traceIncomingRoundFactorBoundary (i : Fin 2) (w : Circle) : Circle × Circle :=
  cylindricalTraceIncomingCircleCoordinates (if i = 0 then (w, 1) else (1, w))

private theorem traceIncomingRoundFactorBoundary_smooth (i : Fin 2) :
    ContMDiff (𝓡 1) Iₜ ∞ (traceIncomingRoundFactorBoundary i) := by
  fin_cases i
  · have h : (traceIncomingRoundFactorBoundary 0) = fun w : Circle ↦ (w⁻¹, 1) := by
      funext w
      simp [traceIncomingRoundFactorBoundary, cylindricalTraceIncomingCircleCoordinates]
    change ContMDiff (𝓡 1) Iₜ ∞ (traceIncomingRoundFactorBoundary 0)
    rw [h]
    exact (contMDiff_inv (𝓡 1) ∞).prodMk contMDiff_const
  · have h : (traceIncomingRoundFactorBoundary 1) = fun w : Circle ↦ (w, w⁻¹) := by
      funext w
      simp [traceIncomingRoundFactorBoundary, cylindricalTraceIncomingCircleCoordinates]
    change ContMDiff (𝓡 1) Iₜ ∞ (traceIncomingRoundFactorBoundary 1)
    rw [h]
    exact contMDiff_id.prodMk (contMDiff_inv (𝓡 1) ∞)

private theorem traceIncomingRoundFactor_square {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (i : Fin 2) :
    traceIncomingRoundFactor (cylindricalTraceIncomingPlanar q) i ∘ roundCircleInclusion =
      traceIncomingCylindricalTorusAmbient hR hsmall hq ∘ traceIncomingRoundFactorBoundary i := by
  funext w
  change traceIncomingRoundFactor (cylindricalTraceIncomingPlanar q) i (roundCircleInclusion w) =
    (traceIncomingCylindricalTorusMap hR hsmall hq (traceIncomingRoundFactorBoundary i w)).val
  rw [traceIncomingCylindricalTorusMap_val, cylindricalTraceIncomingPlanar_eq hR ⟨q, hq⟩]
  change _ = (cylindricalTraceIncomingPlanar q,
    nativeCircleBundle (surgeryEquator (traceIncomingRoundFactorBoundary i w).1,
      (traceIncomingRoundFactorBoundary i w).2))
  rw [traceIncomingRoundFactorBoundary, cylindricalTraceIncomingCircleCoordinates_eq]
  fin_cases i <;> rfl

private def traceIncomingRoundFactorPair {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (i : Fin 2) :
    roundCirclePair ⟶ cylindricalTraceIncomingPair hR hsmall hq :=
  Native.Slice.Block.continuousRelativePairMap smooth_roundCircleInclusion
    embedding_roundCircleInclusion (contMDiff_traceIncomingCylindricalTorusAmbient hR hsmall hq)
    (traceIncomingCylindricalTorusAmbient_isEmbedding hR hsmall hq)
    (traceIncomingRoundFactor_smooth _ i) (traceIncomingRoundFactorBoundary_smooth i)
    (traceIncomingRoundFactor_square hR hsmall hq i)

private theorem traceIncomingRoundFactorPair_area {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (i : Fin 2) :
    TopPair.singularHomologyMap (traceIncomingRoundFactorPair hR hsmall hq i) Zₘ 2 ≫
      cylindricalTraceIncomingRelativeArea hR hsmall hq = roundArea :=
  Native.Slice.Block.relativeArea_naturality smooth_roundCircleInclusion
    embedding_roundCircleInclusion (contMDiff_traceIncomingCylindricalTorusAmbient hR hsmall hq)
    (traceIncomingCylindricalTorusAmbient_isEmbedding hR hsmall hq)
    (traceIncomingRoundFactor_smooth _ i) (traceIncomingRoundFactorBoundary_smooth i)
    (traceIncomingRoundFactor_square hR hsmall hq i)
    sphereAreaForm sphere_area_closed circle_pullback_area
    nativeLiftedCollarForm cylindricalTraceAmbientForm_closed
    (cylindricalTraceIncomingTorus_pullback_zero hR hsmall hq) (traceIncomingRoundFactor_pullback _ i)

private theorem traceIncomingFactor_comp_slice {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (i : Fin 2) :
    equatorTorusFactor 1 i ≫ cylindricalTraceIncomingSlicePair hR hsmall hq =
      roundCirclePairIso.hom ≫ traceIncomingRoundFactorPair hR hsmall hq i := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, cylindricalTraceIncomingSlicePair_fst,
    equatorTorusFactor_apply, equatorTorusFactor_apply, TopPair.Hom.fst_comp,
    TopCat.comp_app, roundCirclePairIso_hom_fst]
  change _ = traceIncomingRoundFactor (cylindricalTraceIncomingPlanar q) i (OnePoint.homeomorphSphere p)
  fin_cases i <;> simp [traceIncomingRoundFactor, equatorTorusInclusion, roundCircleInclusion]

/-- The area character on the literal incoming pair takes the value `2π` on
all four complex-oriented hemisphere classes, from actual relative integration. -/
theorem cylindricalTraceIncoming_area_hemisphere {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (v : Fin 2 × Bool) :
    cylindricalTraceIncomingRelativeArea hR hsmall hq
      (TopPair.singularHomologyMap (cylindricalTraceIncomingSlicePair hR hsmall hq) Zₘ 2
        (hemisphereClass v)) = 2 * Real.pi := by
  let d := (EquatorDisc.standard v.2 1).relClass
  have h : cylindricalTraceIncomingRelativeArea hR hsmall hq
        (TopPair.singularHomologyMap (cylindricalTraceIncomingSlicePair hR hsmall hq) Zₘ 2
          (hemisphereClass v)) = equatorRelativeArea d := by
    rw [hemisphereClass]
    change (TopPair.singularHomologyMap (equatorTorusFactor 1 v.1) Zₘ 2 ≫
      TopPair.singularHomologyMap (cylindricalTraceIncomingSlicePair hR hsmall hq) Zₘ 2 ≫
      cylindricalTraceIncomingRelativeArea hR hsmall hq) d = _
    rw [← Category.assoc, ← TopPair.singularHomologyMap_comp,
      traceIncomingFactor_comp_slice, TopPair.singularHomologyMap_comp, Category.assoc,
      traceIncomingRoundFactorPair_area]
    rfl
  rw [h]
  change equatorRelativeArea (EquatorDisc.standard v.2 1).relClass = _
  rw [equatorRelativeArea_eq_hemisphereDegrees]
  cases v.2 <;> erw [EquatorDisc.hemisphereDegree_standard, EquatorDisc.hemisphereDegree_standard] <;> simp

end JainFirst.Pairwise.GraphTrace
