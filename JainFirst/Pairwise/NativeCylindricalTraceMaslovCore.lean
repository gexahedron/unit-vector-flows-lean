module

public import JainFirst.Pairwise.NativeCylindricalTraceAtlas
public import JainFirst.Pairwise.NativeCylindricalTraceRelativeHomology
public import JainFirst.SphereProductMaslovSections
import all JainFirst.SphereProductMaslovSections
import all JainFirst.DeterminantSquareSection
import all TauCeti.Geometry.Symplectic.Complex.Module.Basic

/-!
# The geometric determinant character of the actual cylindrical trace

Reading the accepted smooth Lagrangian atlas in the product complex atlas
identifies its tangent planes with real forms of the complex tangent space.
The positive determinant rays give the boundary section of the squared
complex determinant line; relative winding is taken on the literal trace pair.
-/

public noncomputable section

open Bundle Set Topology TopologicalSpace TauCeti CategoryTheory
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "X₃" => (ℂ × (UnitSphere × UnitSphere))
local notation "Y₃" => (ℂ × RiemannSphereProduct)
local notation "F₃" => (ℂ × (ℂ × ℂ))
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iᵥ" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "I꜀" => 𝓘(ℝ, F₃)
local notation "Iₚ" => ModelWithCorners.prod 𝓘(ℝ, ℂ)
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ))
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Use the atlas from the proper Lagrangian theorem on the exact cylindrical carrier. -/
abbrev cylindricalTraceDeterminantAtlas {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  (cylindricalTrace_isProperLagrangian hR (by linarith)).choose

theorem cylindricalTraceDeterminantAtlas_isManifold {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    letI := cylindricalTraceDeterminantAtlas hR hsmall
    IsManifold Iᵥ ∞ (cylindricalTrace hR) :=
  (cylindricalTrace_isProperLagrangian hR (by linarith)).choose_spec.1

theorem cylindricalTraceDeterminantAtlas_isLagrangian {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    letI := cylindricalTraceDeterminantAtlas hR hsmall
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding Iᵥ
      (Subtype.val : cylindricalTrace hR → X₃) :=
  (cylindricalTrace_isProperLagrangian hR (by linarith)).choose_spec.2.1

theorem contMDiff_cylindricalTraceDeterminant_inclusion {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    letI := cylindricalTraceDeterminantAtlas hR hsmall
    ContMDiff Iᵥ Iₘ ∞ (Subtype.val : cylindricalTrace hR → X₃) := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  exact (cylindricalTraceDeterminantAtlas_isLagrangian hR hsmall).isSmoothEmbedding.contMDiff


/-- Product complex charts on the plane and the two Riemann spheres. -/
@[reducible] instance cylindricalTraceComplexChartedSpace : ChartedSpace F₃ Y₃ :=
  prodChartedSpace ℂ ℂ (ℂ × ℂ) RiemannSphereProduct

/-- The ambient coordinate space is a complex three-manifold. -/
instance cylindricalTraceComplexIsManifold : IsManifold 𝓘(ℂ, F₃) ∞ Y₃ := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ × ℂ)) ℂ RiemannSphereProduct

private def traceSphereCoordinates : Y₃ ≃ₘ⟮Iₚ, Iₘ⟯ X₃ where
  toEquiv := (Equiv.refl ℂ).prodCongr sphereDiffeomorph₂.toEquiv
  contMDiff_toFun := contMDiff_id.prodMap sphereDiffeomorph₂.contMDiff
  contMDiff_invFun := contMDiff_id.prodMap sphereDiffeomorph₂.symm.contMDiff

/-- The actual ambient complex coordinates, with the plane factor unchanged. -/
def cylindricalTraceRiemannCoordinates : C(X₃, Y₃) :=
  ⟨traceSphereCoordinates.symm, traceSphereCoordinates.symm.continuous⟩

theorem cylindricalTraceRiemannCoordinates_injective :
    Function.Injective cylindricalTraceRiemannCoordinates := traceSphereCoordinates.symm.injective

@[simp] theorem cylindricalTraceRiemannCoordinates_apply (p : X₃) :
    cylindricalTraceRiemannCoordinates p = (p.1, antidiagonalRiemannCoordinates p.2) := by
  change (p.1, sphereDiffeomorph₂.symm p.2) = (p.1, sphereDiffeomorph₂.symm p.2)
  rfl

private def traceComplexForm : SmoothTwoForm Iₚ Y₃ :=
  stdComplexSymplecticForm.constSmooth.prod (sphereForm.prod sphereForm)

private theorem traceComplexForm_nonDegenerate : traceComplexForm.IsNondegenerate :=
  (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).prod
    (sphereForm_nonDegenerate.prod sphereForm_nonDegenerate)

private theorem traceSphereCoordinates_pullback :
    SmoothForm.mpullback traceSphereCoordinates traceSphereCoordinates.contMDiff
      nativeLiftedCollarForm = traceComplexForm := by
  change SmoothForm.mpullback (Prod.map (id : ℂ → ℂ) sphereDiffeomorph₂)
    (contMDiff_id.prodMap sphereDiffeomorph₂.contMDiff)
    (stdComplexSymplecticForm.constSmooth.prod (sphereAreaForm.prod sphereAreaForm)) = _
  rw [SmoothTwoForm.mpullback_prodMap_prod contMDiff_id sphereDiffeomorph₂.contMDiff,
    SmoothForm.mpullback_id, sphereDiffeomorph₂_pullback]
  rfl

private theorem traceComplexForm_tames (p : Y₃) :
    (traceComplexForm_nonDegenerate.symplecticFormAt p).Tames
      (AlmostComplexStructure.ofComplexModule F₃) := by
  apply prodForm_tames
    (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm)
    (sphereForm_nonDegenerate.prod sphereForm_nonDegenerate) p
  · rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt]
    exact stdComplexSymplecticForm_tames
  · exact prodForm_tames sphereForm_nonDegenerate sphereForm_nonDegenerate p.2
      (sphereForm_tames p.2.1) (sphereForm_tames p.2.2)

/-- The actual tangent image of the accepted trace atlas in complex coordinates. -/
@[expose] def cylindricalTraceComplexTangentPlane {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (x : cylindricalTrace hR) : Submodule ℝ F₃ := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  exact (mfderiv Iᵥ I꜀
    (fun y : cylindricalTrace hR ↦ cylindricalTraceRiemannCoordinates y.val) x).toLinearMap.range

/-- The accepted trace inclusion read in the actual product complex atlas. -/
theorem contMDiff_cylindricalTraceRiemannEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    letI := cylindricalTraceDeterminantAtlas hR hsmall
    ContMDiff Iᵥ I꜀ ∞
      (fun x : cylindricalTrace hR ↦ cylindricalTraceRiemannCoordinates x.val) := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  rw [modelWithCornersSelf_prod (E := ℂ) (F := ℂ × ℂ),
    modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact traceSphereCoordinates.symm.contMDiff.comp
    (contMDiff_cylindricalTraceDeterminant_inclusion hR hsmall)

/-- The accepted trace is totally real for the round product complex structure. -/
theorem cylindricalTraceComplexTangentPlane_isRealForm {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (x : cylindricalTrace hR) :
    IsComplexRealForm (cylindricalTraceComplexTangentPlane hR hsmall x) := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  let := cylindricalTraceDeterminantAtlas_isManifold hR hsmall
  have hLag : traceComplexForm_nonDegenerate.IsLagrangianMap Iᵥ
      (traceSphereCoordinates.symm ∘ (Subtype.val : cylindricalTrace hR → X₃)) := by
    apply (traceComplexForm_nonDegenerate.isLagrangianMap_diffeomorph_comp_iff
      (hσ₂ := nativeLiftedCollarNondegenerate) traceSphereCoordinates
      traceSphereCoordinates_pullback).mp
    convert (cylindricalTraceDeterminantAtlas_isLagrangian hR hsmall).isLagrangianMap using 1
    funext y
    exact traceSphereCoordinates.apply_symm_apply y.val
  unfold cylindricalTraceComplexTangentPlane
  rw [modelWithCornersSelf_prod (E := ℂ) (F := ℂ × ℂ),
    modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  have hpoint := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hLag x
  exact hpoint.isMaximalTotallyReal_of_tames
    (traceComplexForm_tames (cylindricalTraceRiemannCoordinates x.val))

/-- The actual product complex tangent determinant-square line over the ambient space. -/
abbrev cylindricalTraceDeterminantSquareCore {R : ℝ} (hR : 0 < R) :=
  squaredDeterminantCore (pairComplexTangentCore (P := cylindricalTracePair hR)
    (F := F₃) cylindricalTraceRiemannCoordinates)

open scoped unitInterval in
/-- A fixed real form for reading the three-dimensional determinant phase. -/
theorem cylindricalTraceDeterminantReference :
    IsComplexRealForm (trineDiscMaslovLoop 0) := trineDeterminantReference

private theorem exists_cylindricalTraceDeterminantSquareSection {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    ∃ sec : ∀ p : X₃, (cylindricalTraceDeterminantSquareCore hR).Fiber p,
      Continuous (fun p ↦ (⟨p, sec p⟩ : (cylindricalTraceDeterminantSquareCore hR).TotalSpace)) ∧
        ∀ x : cylindricalTrace hR, (sec x.val : ℂ) ∈
          determinantSquareRay cylindricalTraceDeterminantReference
            (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x) := by
  let := cylindricalTraceDeterminantAtlas hR hsmall
  let := cylindricalTraceDeterminantAtlas_isManifold hR hsmall
  let : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTracePair hR).snd :=
    cylindricalTraceDeterminantAtlas hR hsmall
  let : IsManifold Iᵥ ∞ (cylindricalTracePair hR).snd :=
    cylindricalTraceDeterminantAtlas_isManifold hR hsmall
  let : NormalSpace (cylindricalTracePair hR).fst := inferInstanceAs (NormalSpace X₃)
  let : ParacompactSpace (cylindricalTracePair hR).fst := inferInstanceAs (ParacompactSpace X₃)
  let : NormalSpace (cylindricalTracePair hR).snd := inferInstanceAs (NormalSpace (cylindricalTrace hR))
  let : ParacompactSpace (cylindricalTracePair hR).snd :=
    (isClosed_cylindricalTrace hR (by linarith)).isClosedEmbedding_subtypeVal.paracompactSpace
  have hi (x : cylindricalTrace hR) : Function.Injective
      (mfderiv Iᵥ I꜀
        (fun y : cylindricalTrace hR ↦ cylindricalTraceRiemannCoordinates y.val) x) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := ℂ × ℂ),
    modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact (traceSphereCoordinates.symm.mfderiv_diffeomorph_comp_injective_iff
      (K := Iᵥ) (by simp)).2
      ((cylindricalTraceDeterminantAtlas_isLagrangian hR hsmall).isImmersion.mfderiv_injective (by simp) x)
  exact exists_tangentDeterminantSquareSection (P := cylindricalTracePair hR) (F := F₃)
    (J := Iᵥ) cylindricalTraceRiemannCoordinates
    (by
      change IsClosed (range (Subtype.val : cylindricalTrace hR → X₃))
      simpa using isClosed_cylindricalTrace hR (by linarith))
    (contMDiff_cylindricalTraceRiemannEmbedding hR hsmall) hi
    (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall) cylindricalTraceDeterminantReference

/-- The geometric determinant section on the literal trace pair. -/
def cylindricalTraceDeterminantSquareSection {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : cylindricalTracePair hR ⟶
      thomPair ℂ (cylindricalTraceDeterminantSquareCore hR).Fiber :=
  determinantSquareSectionPairMap (C := cylindricalTraceDeterminantSquareCore hR)
    (exists_cylindricalTraceDeterminantSquareSection hR hsmall).choose
    (exists_cylindricalTraceDeterminantSquareSection hR hsmall).choose_spec.1
    (fun x ↦ ne_zero_of_mem_determinantSquareRay
      ((exists_cylindricalTraceDeterminantSquareSection hR hsmall).choose_spec.2 x))

/-- Winding of the squared determinant of the actual trace tangent planes. -/
def cylindricalTraceRelativeMaslov {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (cylindricalTracePair hR).singularHomology Zₘ 2 ⟶ Zₘ :=
  complexLineSectionWinding (cylindricalTraceDeterminantSquareSection hR hsmall)

/-- The determinant section is over the identity, so its winding refers to the
same literal ambient pair as the geometric area construction. -/
theorem cylindricalTraceDeterminantSquareSection_proj {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : X₃) :
    (TopPair.Hom.fst (cylindricalTraceDeterminantSquareSection hR hsmall) p).proj = p := by
  rw [cylindricalTraceDeterminantSquareSection, determinantSquareSectionPairMap_fst_apply]

/-- Along the actual trace, the section is in the positive tangent determinant ray. -/
theorem cylindricalTraceDeterminantSquareSection_ray {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (x : cylindricalTrace hR) :
    (TopPair.Hom.fst (cylindricalTraceDeterminantSquareSection hR hsmall) x.val).2 ∈
      determinantSquareRay cylindricalTraceDeterminantReference
        (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x) :=
  (exists_cylindricalTraceDeterminantSquareSection hR hsmall).choose_spec.2 x

end JainFirst.Pairwise.GraphTrace
