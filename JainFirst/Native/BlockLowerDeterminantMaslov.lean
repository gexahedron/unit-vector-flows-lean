module

public import JainFirst.Native.BlockC2LowerArea
public import JainFirst.Native.BlockTangentDeterminant
import JainFirst.Native.BlockComplexRotation
public import JainFirst.Floer.PolygonCapExtension
public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Native.BlockC2LowerArea
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.BlockFTangents
import all JainFirst.Unconditional.Polygon.Index.TorusMaslov
import all JainFirst.DeterminantSquareSection
import all JainFirst.EquatorTorusHomology
import all JainFirst.EquatorDisc

/-! The determinant-square winding on the actual lower tilted torus. -/

public noncomputable section

open Bundle CategoryTheory Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open JainFirst.TiltedTorus JainFirst.Unconditional.Polygon.Index
open scoped Classical ContDiff Manifold TauCeti.ComplexManifold unitInterval BigOperators

namespace JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "D" => Fin 3
local notation "M" => (D → UnitSphere)
local notation "F" => (D → ℂ)
local notation "J" => 𝓘(ℝ, F)
local notation "T" => TopPair.ofSubset (X := TopCat.of M) (cliffordTorus D)
local notation "Tₜ" t:max => TopPair.ofSubset (X := TopCat.of M) (vertexTorus t)
local notation "Q" => maslovDiskPair
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "C₀" => roundComplexTangentCore D
local notation "E₀" => potentialSphereCoordinates D
set_option quotPrecheck false in
local notation "W" => thomPair ℂ (roundDeterminantCore D).Fiber

private def lowerRotationPair (t : ℝ) : T ⟶ Tₜ t :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨productRotation (Torus.vertexRotations t), (productRotation (Torus.vertexRotations t)).continuous⟩)
    (fun _ hx ↦ Torus.movedSupport_vertexRotations t ▸ mapsTo_rotation _ _ hx)

private def lowerRoundPair (t : ℝ) : equatorTorusPair 3 ⟶ Tₜ t :=
  Torus.roundPair ≫ lowerRotationPair t

private theorem lowerRoundPair_fst (t : ℝ) (p : (equatorTorusPair 3).fst) :
    TopPair.Hom.fst (lowerRoundPair t) p =
      productRotation (Torus.vertexRotations t) (fun i ↦ OnePoint.homeomorphSphere (p i)) := rfl

private theorem lowerRotationPair_fst (t : ℝ) (p : M) :
    TopPair.Hom.fst (lowerRotationPair t) p = productRotation (Torus.vertexRotations t) p := rfl

private theorem lowerComplexPair_fst (t : ℝ) (p : M) :
    TopPair.Hom.fst (blockLowerComplexPair t) p =
      fun i ↦ OnePoint.homeomorphSphere.symm ((productRotation (Torus.vertexRotations t)).symm p i) := rfl

private theorem lowerComplexRound (t : ℝ) :
    blockLowerComplexPair t ≫ lowerRoundPair t = 𝟙 (Tₜ t) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, lowerRoundPair_fst, lowerComplexPair_fst,
    TopPair.Hom.fst_id, TopCat.id_app]
  simp only [Homeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]

private def equatorProductHemisphere (d : D) (b : Bool) : Q ⟶ equatorTorusPair 3 :=
  (EquatorDisc.standard b 1).pairMap ≫ equatorTorusFactor 1 d

private def roundLowerHemisphere (d : D) (b : Bool) : Q ⟶ T :=
  equatorProductHemisphere d b ≫ Torus.roundPair

private def tiltedLowerHemisphere (t : ℝ) (d : D) (b : Bool) : Q ⟶ Tₜ t :=
  roundLowerHemisphere d b ≫ lowerRotationPair t

private theorem tiltedLowerHemisphere_class (t : ℝ) (d : D) (b : Bool) :
    TopPair.singularHomologyMap (tiltedLowerHemisphere t d b) Zₘ 2 complexOrientedDiskClass =
      TopPair.singularHomologyMap (lowerRoundPair t) Zₘ 2 (hemisphereClass (d, b)) := by
  rw [tiltedLowerHemisphere, roundLowerHemisphere, Category.assoc, ← lowerRoundPair,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
  rw [equatorProductHemisphere, hemisphereClass, EquatorDisc.relClass,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]

private theorem roundLowerHemisphere_coordinates (d : D) (b : Bool) (z : (Q).fst) (i : D) :
    (E₀) (TopPair.Hom.fst (roundLowerHemisphere d b) z) i =
      if i = d then (hemisphereChart b).symm (diskComplexParameter z) else ((1 : ℂ) : OnePoint ℂ) := by
  rw [potentialSphereCoordinates_apply, roundLowerHemisphere, TopPair.Hom.fst_comp, TopCat.comp_app,
    Torus.roundPair, TopPair.ofSubsetMap_fst_apply]
  change OnePoint.homeomorphSphere.symm (OnePoint.homeomorphSphere
    (TopPair.Hom.fst (equatorProductHemisphere d b) z i)) = _
  rw [Homeomorph.symm_apply_apply, equatorProductHemisphere, TopPair.Hom.fst_comp, TopCat.comp_app,
    equatorTorusFactor_apply]
  by_cases hi : i = d
  · simp only [hi, ite_true, EquatorDisc.pairMap_fst_apply, EquatorDisc.standard_apply,
      Circle.coe_one, one_mul]
  · simp [hi, equatorTorusInclusion]

private theorem equatorTorusRelativeMaslov_hemisphere (v : D × Bool) :
    equatorTorusRelativeMaslov 3 (hemisphereClass v) = 2 := by
  rw [equatorTorusRelativeMaslov_eq_sum]
  change (2 : ℤ) * (∑ i : D × Bool, (torusHemisphereDegree i (hemisphereClass v) : ℤ)) = 2
  rw [Finset.sum_eq_single v]
  · rw [torusHemisphereDegree_hemisphereClass]
    simp
  · intro i _ hi
    rw [torusHemisphereDegree_hemisphereClass]
    simp [hi]
  · simp

private def lowerRoundImaginaryFrame : F ≃L[ℂ] F :=
  ContinuousLinearEquiv.piCongrRight fun _ : D ↦
    (LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero).toContinuousLinearEquiv

private theorem lowerRoundPlane_in_imaginaryFrame (d : D) (τ : I) :
    let k (i : D) : ℤ := if i = d then 2 else 0
    ((DiscSobolev.splitRotatingLoop k) τ).map
      (lowerRoundImaginaryFrame.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      Submodule.pi Set.univ (fun i ↦
        equatorTangentLine (if i = d then Circle.expLoop τ else 1)) := by
  let k (i : D) : ℤ := if i = d then 2 else 0
  change ((DiscSobolev.splitRotatingLoop k) τ).map _ = _
  rw [DiscSobolev.splitRotatingLoop_apply, DiscSobolev.splitRotatingPlanes, lowerRoundImaginaryFrame,
    piPlane_map_product]
  apply congrArg (Submodule.pi Set.univ)
  funext i
  have hl (z : ℂ) :
      ((ℝ ∙ z).map (((LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero :
          ℂ ≃ₗ[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)) = ℝ ∙ (Complex.I * z) := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  change ((DiscSobolev.rotatingLine (k i) (Circle.expLoop τ)).map
    (((LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero :
      ℂ ≃ₗ[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)) = _
  by_cases hi : i = d
  · simp [k, hi, DiscSobolev.rotatingLine_two_eq_span, equatorTangentLine, hl]
  · simp [k, hi, DiscSobolev.rotatingLine_zero_eq_span, equatorTangentLine, hl]

private def unrotatedLowerPlane (p : D → Circle) : Submodule ℝ F :=
  (mfderiv LowerModel J (E₀ ∘ torusBraneParam) p).toLinearMap.range

private theorem unrotatedLowerPlane_in_chart (p : D → Circle) (q : M)
    (h : torusBraneParam p ∈ (C₀).baseSet ((C₀).indexAt q)) :
    (unrotatedLowerPlane p).map ((coreChartFrame (P := T) C₀ ((C₀).indexAt q)
      (torusBraneParam p) : F →ₗ[ℂ] F).restrictScalars ℝ) =
    (mfderiv LowerModel J
      (extChartAt J ((E₀) q) ∘ E₀ ∘ torusBraneParam) p).toLinearMap.range := by
  let p' := (E₀) (torusBraneParam p)
  let q' := (E₀) q
  have hc : p' ∈ (chartAt F q').source := h
  have hdf : MDifferentiableAt LowerModel J (E₀ ∘ torusBraneParam) p :=
    ((E₀).contMDiff.comp contMDiff_torusBraneParam).mdifferentiableAt (by simp)
  rw [mfderiv_comp p (mdifferentiableAt_extChartAt hc) hdf,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, unrotatedLowerPlane]
  congr 1
  apply LinearMap.ext
  intro v
  let tr := trivializationAt F (TangentSpace J) q'
  have ht : tr.continuousLinearMapAt ℝ p' = mfderiv J J (extChartAt J q') p' :=
    TangentBundle.continuousLinearMapAt_trivializationAt hc
  change (coreChartFrame (P := T) C₀ ((C₀).indexAt q) (torusBraneParam p)) v =
    (mfderiv J J (extChartAt J q') p') v
  calc
    _ = tr.continuousLinearMapAt ℝ p' v := by
      dsimp only [tr]
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hc]
      have hf := congrArg (fun e : F ≃ₗ[ℂ] F ↦ e v) (coreChartFrame_of_mem (P := T) C₀ h)
      refine hf.trans ?_
      change tangentCoordChange 𝓘(ℂ, F) p' q' p' v = tangentCoordChange J p' q' p' v
      exact (DFunLike.congr_fun
        (tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨mem_chart_source F p', hc⟩) v).symm
    _ = _ := DFunLike.congr_fun ht v

private def lowerHemisphereLoop (d : D) : TotallyRealLoop F :=
  DiscSobolev.splitRotatingLoop (fun i : D ↦ if i = d then 2 else 0)

private theorem lowerHemisphereLoop_index (d : D) : (lowerHemisphereLoop d).maslovIndex = 2 := by
  unfold lowerHemisphereLoop
  rw [DiscSobolev.maslovIndex_splitRotatingLoop, Finset.sum_eq_single d]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem exists_roundLowerHemisphereFrame (d : D) (b : Bool) :
    ∃ R : (Q).fst → F ≃L[ℂ] F,
      (∀ v : F, Continuous (fun z ↦
        (⟨TopPair.Hom.fst (roundLowerHemisphere d b) z, R z v⟩ : (C₀).TotalSpace))) ∧
      ∀ (τ : I) (a : D → Circle),
        torusBraneParam a = TopPair.Hom.fst (roundLowerHemisphere d b) ((Q).map (maslovDiskBoundaryPoint τ)) →
        ((lowerHemisphereLoop d) τ).map
          ((R ((Q).map (maslovDiskBoundaryPoint τ))).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          unrotatedLowerPlane a := by
  let u := roundLowerHemisphere d b
  let f : C((Q).fst, M) := (TopPair.Hom.fst u).hom
  let ε (i : D) := if i = d then b else false
  let q := (E₀).symm (torusChartReference D ε)
  have hq : (E₀) q = torusChartReference D ε := (E₀).apply_symm_apply _
  have hmem (z : (Q).fst) : f z ∈ (C₀).baseSet ((C₀).indexAt q) := by
    change (E₀) (TopPair.Hom.fst (roundLowerHemisphere d b) z) ∈ (chartAt F ((E₀) q)).source
    rw [hq, torusChart_source]
    intro i
    rw [roundLowerHemisphere_coordinates]
    by_cases hi : i = d
    · simp only [ε, hi, ite_true]
      exact (hemisphereChart b).map_target (by simp)
    · simp [ε, hi, hemisphereChart]
  let B (z : (Q).fst) := bundleCoreCoordEquiv C₀ (hmem z) ((C₀).mem_baseSet_at (f z))
  let B' (z : (Q).fst) := bundleCoreCoordEquiv C₀ ((C₀).mem_baseSet_at (f z)) (hmem z)
  let R (z : (Q).fst) := lowerRoundImaginaryFrame.trans (B z)
  refine ⟨R, ?_, ?_⟩
  · intro v
    exact continuousOn_univ.1 (continuousOn_core_mk_coordChange C₀ f
      (a := fun _ ↦ lowerRoundImaginaryFrame v) continuousOn_const (fun z _ ↦ hmem z))
  · intro τ a ha
    let z := (Q).map (maslovDiskBoundaryPoint τ)
    have he : torusBraneParam a = f z := ha
    have hmem' : torusBraneParam a ∈ (C₀).baseSet ((C₀).indexAt q) := he.symm ▸ hmem z
    have hins : (B' z).symm = B z := ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
    have hB : (B' z).toLinearEquiv = coreChartFrame (P := T) C₀ ((C₀).indexAt q) (f z) :=
      (coreChartFrame_of_mem (P := T) C₀ (hmem z)).symm
    have hchart (i : D) : extChartAt J (torusChartReference D ε) ((E₀) (torusBraneParam a)) i =
        ((if i = d then Circle.expLoop τ else 1 : Circle) : ℂ) := by
      rw [ha, torusChart_apply, roundLowerHemisphere_coordinates]
      by_cases hi : i = d
      · simp only [ε, hi, ite_true]
        rw [hemisphereChart_apply_symm, diskComplexParameter_maslovDiskBoundaryPoint]
      · simp [ε, hi, hemisphereChart]
    have hplane : ((lowerHemisphereLoop d) τ).map
        (lowerRoundImaginaryFrame.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (unrotatedLowerPlane a).map ((B' z).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
      change ((DiscSobolev.splitRotatingLoop (fun i : D ↦ if i = d then 2 else 0)) τ).map _ = _
      rw [lowerRoundPlane_in_imaginaryFrame, hB, ← he,
        unrotatedLowerPlane_in_chart a q hmem', hq, torusChartDifferential_range]
      apply congrArg (Submodule.pi Set.univ)
      funext i
      apply congrArg equatorTangentLine
      apply Circle.ext
      exact (hchart i).symm.trans (torusChart_torusBrane_apply D ε a i)
    change ((lowerHemisphereLoop d) τ).map ((lowerRoundImaginaryFrame.toLinearEquiv.trans
      (B z).toLinearEquiv : F ≃ₗ[ℂ] F).toLinearMap.restrictScalars ℝ) = unrotatedLowerPlane a
    rw [LinearEquiv.coe_trans, LinearMap.restrictScalars_comp, Submodule.map_comp, hplane, ← hins]
    exact (Submodule.map_symm_eq_iff ((B' z).toLinearEquiv.restrictScalars ℝ)).2 rfl

private theorem roundRay_congr {L₁ L₂ : Submodule ℝ F}
    (h₁ : IsComplexRealForm L₁) (h₂ : IsComplexRealForm L₂) (h : L₁ = L₂) :
    determinantSquareRay (roundReferencePlane_isRealForm D) h₁ =
      determinantSquareRay (roundReferencePlane_isRealForm D) h₂ := by
  subst L₂
  rfl

private theorem tiltedLowerHemisphere_winding (t : ℝ) (s : Tₜ t ⟶ W)
    (hproj : ∀ x : M, (TopPair.Hom.fst s x).proj = x)
    (hL : ∀ a : D → Circle,
      IsComplexRealForm (mfderiv LowerModel J (E₀ ∘ lowerParam t) a).toLinearMap.range)
    (hs : ∀ a : D → Circle, ((TopPair.Hom.fst s (lowerParam t a)).2 : ℂ) ∈
      determinantSquareRay (roundReferencePlane_isRealForm D) (hL a))
    (d : D) (b : Bool) :
    complexLineSectionWinding s
      (TopPair.singularHomologyMap (tiltedLowerHemisphere t d b) Zₘ 2 complexOrientedDiskClass) = 2 := by
  let u₀ := roundLowerHemisphere d b
  let u := tiltedLowerHemisphere t d b
  let f₀ : C((Q).fst, M) := (TopPair.Hom.fst u₀).hom
  let f : C((Q).fst, M) := (TopPair.Hom.fst u).hom
  let g := Torus.vertexRotations t
  have hf (z : (Q).fst) : f z = productRotation g (f₀ z) :=
    lowerRotationPair_fst t (f₀ z)
  obtain ⟨R₀, hR₀, hL₀⟩ := exists_roundLowerHemisphereFrame d b
  let R (z : (Q).fst) : F ≃L[ℂ] F := (R₀ z).trans (roundRotationComplexDerivative g (f₀ z))
  have hR (v : F) : Continuous (fun z ↦ (⟨f z, R z v⟩ : (C₀).TotalSpace)) :=
    (roundComplexTangentCore_continuous_rotation g f₀ (fun z ↦ R₀ z v) (hR₀ v)).congr
      (fun z ↦ congrArg (fun p ↦ (⟨p, R z v⟩ : (C₀).TotalSpace)) (hf z).symm)
  let Λ := lowerHemisphereLoop d
  let w := u ≫ s
  have hbase (z : (Q).fst) : (TopPair.Hom.fst w z).proj = f z := by
    change (TopPair.Hom.fst (u ≫ s) z).proj = f z
    rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    exact hproj _
  have hphase (τ : I) : let z := (Q).map (maslovDiskBoundaryPoint τ)
      ((TopPair.Hom.fst w z).2 : ℂ) ∈ determinantSquareRay (roundReferencePlane_isRealForm D)
        ((Λ.isMaximalTotallyReal τ).map_linearEquiv (R z).toLinearEquiv) := by
    let q := maslovDiskBoundaryPoint τ
    let z := (Q).map q
    have hb : f₀ z ∈ range (torusBraneParam : (D → Circle) → M) := by
      rw [range_torusBraneParam]
      change TopPair.Hom.fst u₀ ((Q).map q) ∈ cliffordTorus D
      rw [← TopPair.Hom.w_apply u₀ q]
      exact (TopPair.Hom.snd u₀ q : cliffordTorus D).property
    obtain ⟨a, ha⟩ := hb
    have hy : lowerParam t a = f z :=
      (congrArg (productRotation g) ha).trans (hf z).symm
    have hdf : MDifferentiableAt LowerModel (sphereProductModel D) torusBraneParam a :=
      contMDiff_torusBraneParam.mdifferentiableAt (by simp)
    have he : (Λ τ).map ((R z).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (mfderiv LowerModel J (E₀ ∘ lowerParam t) a).toLinearMap.range := by
      change (Λ τ).map (((R₀ z).toLinearEquiv.trans
        (roundRotationComplexDerivative g (f₀ z)).toLinearEquiv : F ≃ₗ[ℂ] F).toLinearMap.restrictScalars ℝ) = _
      rw [LinearEquiv.coe_trans, LinearMap.restrictScalars_comp, Submodule.map_comp, hL₀ τ a ha, ← ha]
      exact (roundRotationComplexDerivative_range g hdf).symm
    have hRay := roundRay_congr ((Λ.isMaximalTotallyReal τ).map_linearEquiv (R z).toLinearEquiv) (hL a) he
    change ((TopPair.Hom.fst (u ≫ s) z).2 : ℂ) ∈ _
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, hRay]
    change ((TopPair.Hom.fst s (f z)).2 : ℂ) ∈ _
    rw [← hy]
    exact hs a
  change (TopPair.singularHomologyMap u Zₘ 2 ≫ complexLineSectionWinding s) complexOrientedDiskClass = 2
  rw [complexLineSectionWinding_comp]
  exact (determinantBoundaryWinding_eq_maslov C₀ f R hR w hbase Λ
    (roundReferencePlane_isRealForm D) hphase).trans (lowerHemisphereLoop_index d)

/-- The actual native lower Maslov pairing is the determinant-square winding
of any common-core section whose boundary values belong to the tangent rays. -/
theorem lowerDeterminantSectionWinding_eq_lowerMaslov_of_ray (t : ℝ) (s : Tₜ t ⟶ W)
    (hproj : ∀ x : M, (TopPair.Hom.fst s x).proj = x)
    (hL : ∀ a : D → Circle,
      IsComplexRealForm (mfderiv LowerModel J (E₀ ∘ lowerParam t) a).toLinearMap.range)
    (hs : ∀ a : D → Circle, ((TopPair.Hom.fst s (lowerParam t a)).2 : ℂ) ∈
      determinantSquareRay (roundReferencePlane_isRealForm D) (hL a))
    (B : DiscClass (vertexTorus t)) :
    complexLineSectionWinding s B = Native.BlockG.lowerMaslov t B := by
  let r := TopPair.singularHomologyMap (lowerRoundPair t) Zₘ 2
  let e := TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2
  have hi : e ≫ r = 𝟙 _ := by
    dsimp only [e, r]
    rw [← TopPair.singularHomologyMap_comp, lowerComplexRound, TopPair.singularHomologyMap_id]
  have hw : r ≫ complexLineSectionWinding s = equatorTorusRelativeMaslov 3 := by
    apply ModuleCat.hom_ext
    apply (equatorTorusHemisphereBasis 3).ext
    rintro ⟨d, b⟩
    rw [equatorTorusHemisphereBasis_apply]
    change complexLineSectionWinding s (r (hemisphereClass (d, b))) =
      equatorTorusRelativeMaslov 3 (hemisphereClass (d, b))
    rw [equatorTorusRelativeMaslov_hemisphere, ← tiltedLowerHemisphere_class]
    exact tiltedLowerHemisphere_winding t s hproj hL hs d b
  rw [block_lower_maslov_eq_equator, ← hw]
  change complexLineSectionWinding s B = ((e ≫ r) ≫ complexLineSectionWinding s) B
  rw [hi, Category.id_comp]

/-- The selected common tangent determinant section gives the exact native
lower Maslov index on every integral relative class and at every tilt. -/
theorem blockLowerDeterminantWinding_eq_lowerMaslov (t : ℝ) (B : DiscClass (vertexTorus t)) :
    complexLineSectionWinding (blockLowerDeterminantPairMap t) B = Native.BlockG.lowerMaslov t B :=
  lowerDeterminantSectionWinding_eq_lowerMaslov_of_ray t (blockLowerDeterminantPairMap t)
    (blockLowerDeterminantPairMap_proj t) (blockLowerComplexPlane_isRealForm t)
    (blockLowerDeterminantPairMap_ray t) B

end JainFirst.Native.Slice.Block
