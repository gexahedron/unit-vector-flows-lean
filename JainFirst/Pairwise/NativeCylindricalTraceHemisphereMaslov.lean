module

public import JainFirst.Pairwise.NativeCylindricalTraceIncomingPair
public import JainFirst.DeterminantSquareFrame
import all JainFirst.Pairwise.NativeCylindricalTraceIncomingTangents
import all JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
import all JainFirst.EquatorTorusHomology
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.TotallyReal.Maslov.Map
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Prod
import all JainFirst.DeterminantSquareSection
import all JainFirst.EquatorDisc
import all TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Maslov winding of the actual incoming hemisphere generators

The extending frame is the product of the ordinary planar chart and the
specified two hemisphere charts. Its boundary plane is the fixed planar
real line plus the two circle tangent lines, one making a full turn. The
inverted hemisphere uses the reciprocal chart, whose derivative carries the
same circle tangent line to the actual affine line at the reciprocal point.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "X₃" => (ℂ × (UnitSphere × UnitSphere))
local notation "Y₃" => (ℂ × RiemannSphereProduct)
local notation "F₃" => (ℂ × (ℂ × ℂ))
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => ModelWithCorners.prod Iℝ (ModelWithCorners.prod Iℝ Iℝ)
local notation "D₂" => maslovDiskPair
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual map of pairs of an inserted hemisphere. -/
private def traceEquatorHemisphereMap {n : ℕ} (v : Fin n × Bool) :
    D₂ ⟶ equatorTorusPair n :=
  (EquatorDisc.standard v.2 1).pairMap ≫ equatorTorusFactor 1 v.1

/-- This actual disk represents the previously constructed hemisphere basis class. -/
private theorem traceEquatorHemisphereMap_class {n : ℕ} (v : Fin n × Bool) :
    TopPair.singularHomologyMap (traceEquatorHemisphereMap v) Zₘ 2
      complexOrientedDiskClass = hemisphereClass v := by
  rw [traceEquatorHemisphereMap, TopPair.singularHomologyMap_comp]
  rfl

/-- The product pole that specifies an extending chart for one hemisphere. -/
private def traceEquatorHemispherePole {n : ℕ} (v : Fin n × Bool) : Fin n → OnePoint ℂ :=
  fun j ↦ hemispherePole (if j = v.1 then v.2 else false)

/-- Chart transitions supply a continuous ambient frame over any map whose
image is contained in the chosen bundle chart. -/
private def traceBundleCoreChartFrame {B X F ι : Type} [TopologicalSpace B] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (C : VectorBundleCore ℂ B F ι) (f : C(X, B)) (i : ι)
    (hi : ∀ x, f x ∈ C.baseSet i) (x : X) : F ≃L[ℂ] F :=
  bundleCoreCoordEquiv C (hi x) (C.mem_baseSet_at (f x))

/-- The chart frame is continuous in the actual bundle topology. -/
private theorem continuous_traceBundleCoreChartFrame {B X F ι : Type}
    [TopologicalSpace B] [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (C : VectorBundleCore ℂ B F ι) (f : C(X, B)) (i : ι)
    (hi : ∀ x, f x ∈ C.baseSet i) :
    Continuous (fun q : X × F ↦ (⟨f q.1, traceBundleCoreChartFrame C f i hi q.1 q.2⟩ : C.TotalSpace)) := by
  let g : C(X × F, B) := ⟨fun q ↦ f q.1, f.continuous.comp continuous_fst⟩
  exact continuousOn_univ.1 (continuousOn_core_mk_coordChange C g
    continuous_snd.continuousOn (fun q _ ↦ hi q.1))

private abbrev TraceCore {R : ℝ} (hR : 0 < R) :=
  pairComplexTangentCore (P := cylindricalTracePair hR) (F := F₃) cylindricalTraceRiemannCoordinates

private def traceHemisphereMap {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) (v : Fin 2 × Bool) : D₂ ⟶ cylindricalTracePair hR :=
  traceEquatorHemisphereMap v ≫ cylindricalTraceIncomingSlicePair hR hsmall hq ≫
    cylindricalTraceIncomingPairMap hR hsmall hq

private def traceHemisphereCenter (q : ℝ) (v : Fin 2 × Bool) : Y₃ :=
  (cylindricalTraceIncomingPlanar q,
    traceEquatorHemispherePole v 0, traceEquatorHemispherePole v 1)

private theorem traceHemisphereCoordinates {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) (v : Fin 2 × Bool) (x : (D₂).fst) :
    cylindricalTraceRiemannCoordinates (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x) =
      (cylindricalTraceIncomingPlanar q,
        TopPair.Hom.fst (traceEquatorHemisphereMap v) x 0,
        TopPair.Hom.fst (traceEquatorHemisphereMap v) x 1) := by
  rw [traceHemisphereMap, TopPair.Hom.fst_comp, TopCat.comp_app, TopPair.Hom.fst_comp,
    TopCat.comp_app]
  change cylindricalTraceRiemannCoordinates
    (TopPair.Hom.fst (cylindricalTraceIncomingSlicePair hR hsmall hq)
      (TopPair.Hom.fst (traceEquatorHemisphereMap v) x)) = _
  rw [cylindricalTraceIncomingSlicePair_fst, cylindricalTraceRiemannCoordinates_apply,
    antidiagonalRiemannCoordinates_apply]
  simp

private theorem traceHemisphereChart_mem {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) (v : Fin 2 × Bool) (x : (D₂).fst) :
    TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x ∈
      (TraceCore hR).baseSet (achart F₃ (traceHemisphereCenter q v)) := by
  change cylindricalTraceRiemannCoordinates
      (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x) ∈
    (chartAt F₃ (traceHemisphereCenter q v)).source
  rw [traceHemisphereCoordinates]
  change cylindricalTraceIncomingPlanar q ∈ (chartAt ℂ (cylindricalTraceIncomingPlanar q)).source ∧
    (TopPair.Hom.fst (traceEquatorHemisphereMap v) x 0 ∈
      (chartAt ℂ (traceEquatorHemispherePole v 0)).source ∧
    TopPair.Hom.fst (traceEquatorHemisphereMap v) x 1 ∈
      (chartAt ℂ (traceEquatorHemispherePole v 1)).source)
  have he (j : Fin 2) : TopPair.Hom.fst (traceEquatorHemisphereMap v) x j ∈
      (chartAt ℂ (traceEquatorHemispherePole v j)).source := by
    rw [traceEquatorHemisphereMap, TopPair.Hom.fst_comp, TopCat.comp_app, equatorTorusFactor_apply]
    by_cases hj : j = v.1
    · simp only [hj, ite_true, traceEquatorHemispherePole, chartAt_hemispherePole]
      change EquatorDisc.standard v.2 1 (diskComplexParameter x) ∈ (hemisphereChart v.2).source
      rw [EquatorDisc.standard_apply]
      exact (hemisphereChart v.2).map_target (by simp)
    · simp only [hj, ite_false, traceEquatorHemispherePole, chartAt_hemispherePole,
        equatorTorusInclusion, ContinuousMap.coe_mk, Pi.one_apply, Circle.coe_one]
      simp [hemisphereChart]
  exact ⟨mem_chart_source _ _, he 0, he 1⟩

private def traceHemisphereFrame {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) (v : Fin 2 × Bool) (x : (D₂).fst) : F₃ ≃L[ℂ] F₃ :=
  traceBundleCoreChartFrame (TraceCore hR) (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v)).hom
    (achart F₃ (traceHemisphereCenter q v)) (traceHemisphereChart_mem hR hsmall hq v) x

private theorem continuous_traceHemisphereFrame {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) (v : Fin 2 × Bool) :
    Continuous (fun p : (D₂).fst × F₃ ↦ (⟨TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) p.1,
      traceHemisphereFrame hR hsmall hq v p.1 p.2⟩ : (TraceCore hR).TotalSpace)) :=
  continuous_traceBundleCoreChartFrame _ _ _ _

private def imaginaryLineFrame : ℂ ≃L[ℂ] ℂ :=
  (LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero).toContinuousLinearEquiv

private def traceSphereTangentLoop (b : Bool) : TotallyRealLoop ℂ :=
  (TotallyRealLoop.rotationZPow isMaximalTotallyReal_span_one (if b then 2 else 0)).map
    (fun _ ↦ imaginaryLineFrame) continuous_const rfl

private theorem traceSphereTangentLoop_apply (b : Bool) (t : I) :
    traceSphereTangentLoop b t = cylindricalTraceRoundEquatorLine (if b then Circle.expLoop t else 1) := by
  rw [traceSphereTangentLoop, TotallyRealLoop.map_apply, TotallyRealLoop.rotationZPow_apply,
    Submodule.map_span, Set.image_singleton, Submodule.map_span, Set.image_singleton]
  change ℝ ∙ (Complex.I * (Complex.exp ((Real.pi * (↑(if b then (2 : ℤ) else 0) : ℝ) * t : ℝ) *
    Complex.I) * 1)) = _
  cases b
  · simp [cylindricalTraceRoundEquatorLine]
  · simp only [ite_true, Int.cast_ofNat, mul_one, cylindricalTraceRoundEquatorLine, Circle.expLoop_apply,
      Circle.coe_exp]
    rw [show Real.pi * 2 * (t : ℝ) = 2 * Real.pi * (t : ℝ) by ring]

private def traceHemisphereLoop (i : Fin 2) : TotallyRealLoop F₃ :=
  (TotallyRealLoop.const isMaximalTotallyReal_span_one).prod
    ((traceSphereTangentLoop (decide (0 = i))).prod (traceSphereTangentLoop (decide (1 = i))))

private theorem traceHemisphereLoop_index (i : Fin 2) : (traceHemisphereLoop i).maslovIndex = 2 := by
  fin_cases i <;> simp [traceHemisphereLoop, traceSphereTangentLoop,
    TotallyRealLoop.maslovIndex_map_const, TotallyRealLoop.maslovIndex_rotationZPow]

private theorem traceHemisphereLoop_apply (i : Fin 2) (t : I) :
    traceHemisphereLoop i t = (ℝ ∙ (1 : ℂ)).prod
      ((cylindricalTraceRoundEquatorLine (if (0 : Fin 2) = i then Circle.expLoop t else 1)).prod
       (cylindricalTraceRoundEquatorLine (if (1 : Fin 2) = i then Circle.expLoop t else 1))) := by
  simp [traceHemisphereLoop, traceSphereTangentLoop_apply]

private def hemisphereToAffine (b : Bool) (w : Circle) : Circle := if b then w⁻¹ else w

private theorem hemisphereChart_symm_affineCircle (b : Bool) (w : Circle) :
    (hemisphereChart b).symm (w : ℂ) = ((hemisphereToAffine b w : ℂ) : OnePoint ℂ) := by
  cases b
  · exact OnePoint.affineChart_symm_apply _
  · exact OnePoint.invChart_symm_of_ne_zero (Circle.coe_ne_zero w)

private def traceHemisphereChartCircle (i j : Fin 2) (t : I) : Circle :=
  if j = i then Circle.expLoop t else 1

private def traceHemisphereAffineCircle (v : Fin 2 × Bool) (j : Fin 2) (t : I) : Circle :=
  hemisphereToAffine (if j = v.1 then v.2 else false) (traceHemisphereChartCircle v.1 j t)

private theorem traceEquatorHemisphere_boundary (v : Fin 2 × Bool) (j : Fin 2) (t : I) :
    TopPair.Hom.fst (traceEquatorHemisphereMap v) ((D₂).map (maslovDiskBoundaryPoint t)) j =
      ((traceHemisphereAffineCircle v j t : ℂ) : OnePoint ℂ) := by
  rw [traceEquatorHemisphereMap, TopPair.Hom.fst_comp, TopCat.comp_app, equatorTorusFactor_apply]
  by_cases hj : j = v.1
  · simp only [hj, ite_true, traceHemisphereAffineCircle, traceHemisphereChartCircle]
    change EquatorDisc.standard v.2 1 (diskComplexParameter ((D₂).map (maslovDiskBoundaryPoint t))) = _
    rw [EquatorDisc.standard_apply, Circle.coe_one, one_mul, diskComplexParameter_maslovDiskBoundaryPoint]
    exact hemisphereChart_symm_affineCircle _ _
  · simp [hj, equatorTorusInclusion, traceHemisphereAffineCircle, traceHemisphereChartCircle,
      hemisphereToAffine]

private theorem tangentCoordChange_hemisphere_maps_equator (b : Bool) (w : Circle) :
    let x := ((hemisphereToAffine b w : ℂ) : OnePoint ℂ)
    (cylindricalTraceRoundEquatorLine w).map (tangentCoordChange Iℝ (hemispherePole b) x x).toLinearMap =
      cylindricalTraceRoundEquatorLine (hemisphereToAffine b w) := by
  cases b
  · dsimp [hemisphereToAffine]
    have he : achart ℂ (hemispherePole false) = achart ℂ ((w : ℂ) : OnePoint ℂ) := by
      apply Subtype.ext
      simp [coe_achart, chartAt_hemispherePole, OnePoint.chartAt_coe, hemisphereChart]
    change (cylindricalTraceRoundEquatorLine w).map ((tangentBundleCore Iℝ (OnePoint ℂ)).coordChange
      (achart ℂ (hemispherePole false)) (achart ℂ ((w : ℂ) : OnePoint ℂ))
      ((w : ℂ) : OnePoint ℂ)).toLinearMap = _
    rw [he]
    have hd : (tangentBundleCore Iℝ (OnePoint ℂ)).coordChange
        (achart ℂ ((w : ℂ) : OnePoint ℂ)) (achart ℂ ((w : ℂ) : OnePoint ℂ))
        ((w : ℂ) : OnePoint ℂ) = ContinuousLinearMap.id ℝ ℂ :=
      ContinuousLinearMap.ext ((tangentBundleCore Iℝ (OnePoint ℂ)).coordChange_self _ _
        (mem_achart_source _ _))
    rw [hd]
    exact Submodule.map_id _
  · dsimp [hemisphereToAffine]
    rw [cylindricalTraceRoundEquatorLine, cylindricalTraceRoundEquatorLine, Submodule.map_span, Set.image_singleton]
    change (ℝ ∙ tangentCoordChange Iℝ (OnePoint.infty : OnePoint ℂ)
      ((w⁻¹ : Circle) : OnePoint ℂ) ((w⁻¹ : Circle) : OnePoint ℂ) (Complex.I * (w : ℂ))) = _
    rw [OnePoint.tangentCoordChange_infty_coe (Circle.coe_ne_zero w⁻¹)]
    have hw : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
    have he : -((w⁻¹ : Circle) : ℂ) ^ 2 * (Complex.I * (w : ℂ)) =
        (-1 : ℝ) • (Complex.I * ((w⁻¹ : Circle) : ℂ)) := by
      rw [Complex.real_smul, Circle.coe_inv, Complex.ofReal_neg, Complex.ofReal_one]
      field_simp [hw]
    rw [he, Submodule.span_singleton_smul_eq (by norm_num : IsUnit (-1 : ℝ))]

private theorem traceHemisphereFrame_tangentCoordChange {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (v : Fin 2 × Bool) (x : (D₂).fst) :
    let p := cylindricalTraceRiemannCoordinates (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x)
    (traceHemisphereFrame hR hsmall hq v x).toLinearEquiv.toLinearMap.restrictScalars ℝ =
      (tangentCoordChange 𝓘(ℝ, F₃) (traceHemisphereCenter q v) p p).toLinearMap := by
  let p := cylindricalTraceRiemannCoordinates (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x)
  have hmem : p ∈ (chartAt F₃ (traceHemisphereCenter q v)).source :=
    traceHemisphereChart_mem hR hsmall hq v x
  apply LinearMap.ext
  intro a
  change tangentCoordChange 𝓘(ℂ, F₃) (traceHemisphereCenter q v) p p a = _
  exact (DFunLike.congr_fun
    (tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨hmem, mem_chart_source F₃ p⟩) a).symm

private theorem trace_tangentCoordChange_eq_of_model_eq
    (I₁ I₂ : ModelWithCorners ℝ F₃ F₃) (h : I₁ = I₂)
    [IsManifold I₁ 1 Y₃] [IsManifold I₂ 1 Y₃] (a b z : Y₃) :
    tangentCoordChange I₁ a b z = tangentCoordChange I₂ a b z := by
  subst I₂
  rfl

private theorem traceHemisphereFrame_maps_planes {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (v : Fin 2 × Bool) (t : I) :
    let x := (D₂).map (maslovDiskBoundaryPoint t)
    (traceHemisphereLoop v.1 t).map
      ((traceHemisphereFrame hR hsmall hq v x).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        cylindricalTraceComplexTangentPlane hR hsmall
          (TopPair.Hom.snd (traceHemisphereMap hR hsmall hq v) (maslovDiskBoundaryPoint t)) := by
  let x := (D₂).map (maslovDiskBoundaryPoint t)
  let p : cylindricalTraceIncomingTail R × (Circle × Circle) :=
    (⟨q, hq⟩, traceHemisphereAffineCircle v 0 t, traceHemisphereAffineCircle v 1 t)
  have hN : cylindricalTraceRiemannCoordinates
      (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x) =
    (cylindricalTraceIncomingPlanar q,
      ((p.2.1 : ℂ) : OnePoint ℂ), ((p.2.2 : ℂ) : OnePoint ℂ)) := by
    rw [traceHemisphereCoordinates, traceEquatorHemisphere_boundary, traceEquatorHemisphere_boundary]
  have hcmp : TopPair.Hom.snd (traceHemisphereMap hR hsmall hq v) (maslovDiskBoundaryPoint t) =
      cylindricalTraceIncomingCylinder hR hsmall p := by
    apply Subtype.ext
    change (cylindricalTracePair hR).map (TopPair.Hom.snd (traceHemisphereMap hR hsmall hq v)
      (maslovDiskBoundaryPoint t)) = cylindricalTraceIncomingCylinderAmbient p
    rw [TopPair.Hom.w_apply]
    apply cylindricalTraceRiemannCoordinates_injective
    change cylindricalTraceRiemannCoordinates
      (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x) = _
    rw [hN, cylindricalTraceIncomingCylinderAmbient, cylindricalTraceRiemannCoordinates_apply,
      antidiagonalRiemannCoordinates_apply]
    change _ = (cylindricalTraceIncomingPlanar q,
      OnePoint.homeomorphSphere.symm (OnePoint.homeomorphSphere ((p.2.1 : ℂ) : OnePoint ℂ)),
      OnePoint.homeomorphSphere.symm (OnePoint.homeomorphSphere ((p.2.2 : ℂ) : OnePoint ℂ)))
    simp
  have hframe := traceHemisphereFrame_tangentCoordChange hR hsmall hq v x
  dsimp only at hframe ⊢
  rw [hcmp, cylindricalTraceIncomingComplexTangent_split, hframe, traceHemisphereLoop_apply]
  let a := traceHemisphereCenter q v
  let b := cylindricalTraceRiemannCoordinates (TopPair.Hom.fst (traceHemisphereMap hR hsmall hq v) x)
  have hab : b ∈ (chartAt F₃ a).source := traceHemisphereChart_mem hR hsmall hq v x
  have hbb : b ∈ (chartAt F₃ b).source := mem_chart_source _ _
  let : IsManifold Iₚ 1 Y₃ := by
    rw [← modelWithCornersSelf_prod (E := ℂ) (F := ℂ),
      ← modelWithCornersSelf_prod (E := ℂ) (F := ℂ × ℂ)]
    infer_instance
  have hchange : tangentCoordChange 𝓘(ℝ, F₃) a b b = tangentCoordChange Iₚ a b b :=
    trace_tangentCoordChange_eq_of_model_eq 𝓘(ℝ, F₃) Iₚ (by
      rw [modelWithCornersSelf_prod (E := ℂ) (F := ℂ × ℂ),
        modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]) a b b
  rw [hchange, TauCeti.Manifold.tangentCoordChange_prod (p := a) (q := b) (z := b)
      ⟨by simpa only [extChartAt_source] using hab, by simpa only [extChartAt_source] using hbb⟩]
  have hs : b.2 ∈ (extChartAt (ModelWithCorners.prod Iℝ Iℝ) a.2).source ∩
      (extChartAt (ModelWithCorners.prod Iℝ Iℝ) b.2).source := by
    rw [extChartAt_source, extChartAt_source]
    exact ⟨hab.2, hbb.2⟩
  rw [TauCeti.Manifold.tangentCoordChange_prod hs]
  have hp : tangentCoordChange Iℝ a.1 b.1 b.1 = ContinuousLinearMap.id ℝ ℂ := by
    exact tangentBundleCore_coordChange_model_space _ _ _
  rw [hp]
  change (Submodule.prod (ℝ ∙ (1 : ℂ))
      ((cylindricalTraceRoundEquatorLine (traceHemisphereChartCircle v.1 0 t)).prod
        (cylindricalTraceRoundEquatorLine (traceHemisphereChartCircle v.1 1 t)))).map
    ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap
      ((tangentCoordChange Iℝ a.2.1 b.2.1 b.2.1).toLinearMap.prodMap
       (tangentCoordChange Iℝ a.2.2 b.2.2 b.2.2).toLinearMap)) = _
  rw [LinearMap.prodMap_map_prod, LinearMap.prodMap_map_prod, Submodule.map_id]
  dsimp only [a, b, traceHemisphereCenter, traceEquatorHemispherePole]
  rw [hN]
  exact congrArg (fun L : Submodule ℝ (ℂ × ℂ) ↦ (ℝ ∙ (1 : ℂ)).prod L)
    (congrArg₂ (fun L K : Submodule ℝ ℂ ↦ L.prod K)
      (tangentCoordChange_hemisphere_maps_equator _ _) (tangentCoordChange_hemisphere_maps_equator _ _))

/-- The actual tangent determinant character equals two on each explicit
incoming hemisphere class. -/
theorem cylindricalTraceMaslov_hemisphere {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (v : Fin 2 × Bool) :
    cylindricalTraceRelativeMaslov hR hsmall
      (TopPair.singularHomologyMap (cylindricalTraceIncomingSlicePair hR hsmall hq ≫
        cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 (hemisphereClass v)) = 2 := by
  rw [← traceEquatorHemisphereMap_class]
  have he := TopPair.singularHomologyMap_comp (traceEquatorHemisphereMap v) Zₘ
    (cylindricalTraceIncomingSlicePair hR hsmall hq ≫
      cylindricalTraceIncomingPairMap hR hsmall hq) 2
  have hclass := ConcreteCategory.congr_hom he complexOrientedDiskClass
  rw [ModuleCat.comp_apply] at hclass
  rw [← show TopPair.singularHomologyMap (traceHemisphereMap hR hsmall hq v) Zₘ 2
      complexOrientedDiskClass = _ from hclass]
  change complexLineSectionWinding (cylindricalTraceDeterminantSquareSection hR hsmall)
    (TopPair.singularHomologyMap (traceHemisphereMap hR hsmall hq v) Zₘ 2 complexOrientedDiskClass) = 2
  exact (complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame
    (C := TraceCore hR) (cylindricalTraceDeterminantSquareSection hR hsmall)
    (cylindricalTraceDeterminantSquareSection_proj hR hsmall)
    (cylindricalTraceComplexTangentPlane hR hsmall)
    (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall)
    cylindricalTraceDeterminantReference (cylindricalTraceDeterminantSquareSection_ray hR hsmall)
    (traceHemisphereMap hR hsmall hq v) (traceHemisphereFrame hR hsmall hq v)
    (continuous_traceHemisphereFrame hR hsmall hq v) (traceHemisphereLoop v.1)
    (traceHemisphereFrame_maps_planes hR hsmall hq v)).trans (traceHemisphereLoop_index v.1)

end JainFirst.Pairwise.GraphTrace
