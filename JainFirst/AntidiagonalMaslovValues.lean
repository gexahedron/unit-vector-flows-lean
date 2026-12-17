module

public import JainFirst.SphereProductMaslovSections
public import JainFirst.MaslovDiscClassSigns
import all JainFirst.SphereProductMaslovSections
import all JainFirst.AntidiagonalMaslov
import all JainFirst.AntidiagonalCapClass
import all JainFirst.DeterminantSquareBundle
import all JainFirst.DeterminantSquareSection
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Maslov evaluation on the antidiagonal cap

The first tangent factor uses the extending cap frame and the second factor is
constant. Its squared determinant frame reads the boundary section as the
phase of the checked antidiagonal Maslov loop.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Metric Set TauCeti WithLp
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold unitInterval ComplexConjugate

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "V₂" => (ℂ × ℂ)
local notation "Iℝ" => 𝓘(ℝ, V₂)
local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "D₂" => maslovDiskPair

private theorem roundCoordinates_antipode (x : OnePoint ℂ) :
    OnePoint.homeomorphSphere (OnePoint.antipode x) = -OnePoint.homeomorphSphere x := by
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  change ofLp (OnePoint.homeomorphSphere (OnePoint.antipode x) : Vec3) =
    ofLp (-(OnePoint.homeomorphSphere x : Vec3))
  rw [OnePoint.coe_homeomorphSphere, ofLp_neg, OnePoint.coe_homeomorphSphere,
    ofLp_toLp, ofLp_toLp, OnePoint.sphereCoords_antipode]

private theorem antipodalCoordinates (x : UnitSphere) :
    antidiagonalRiemannCoordinates (x, -x) =
      (OnePoint.homeomorphSphere.symm x, OnePoint.antipode (OnePoint.homeomorphSphere.symm x)) := by
  rw [antidiagonalRiemannCoordinates_apply]
  congr 1
  apply OnePoint.homeomorphSphere.injective
  rw [roundCoordinates_antipode, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

private theorem antidiagonalCoordinates_north :
    antidiagonalRiemannCoordinates (roundSphereNorth, -roundSphereNorth) =
      (OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)) := by
  rw [antipodalCoordinates, roundSphereNorth_eq_homeomorphSphere_infty, Homeomorph.symm_apply_apply,
    OnePoint.antipode_infty]

/-- At the cap boundary the actual antidiagonal tangent plane is the negative-conjugation graph. -/
theorem antidiagonalRiemannTangentPlane_north :
    antidiagonalRiemannTangentPlane roundSphereNorth = antidiagonalChartPlane := by
  let g (x : UnitSphere) := antidiagonalRiemannCoordinates (x, -x)
  let p := g roundSphereNorth
  let χ := extChartAt Iℝ p
  let f : V₂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ) +
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hp : p = (OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)) := antidiagonalCoordinates_north
  have hz : ∀ᶠ x in 𝓝 roundSphereNorth, f (χ (g x)) = 0 := by
    have ho : OnePoint.invChart.source ∈ 𝓝 p.1 := by
      apply OnePoint.invChart.open_source.mem_nhds
      rw [hp, OnePoint.invChart_source]
      exact OnePoint.infty_ne_coe 0
    filter_upwards [contMDiff_antidiagonalRiemannEmbedding.continuous.fst.continuousAt
      |>.preimage_mem_nhds ho] with x hx
    let y := OnePoint.homeomorphSphere.symm x
    have hx' : y ∈ OnePoint.invChart.source := by
      change (g x).1 ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source at hx
      rw [show g x = _ from antipodalCoordinates x] at hx
      exact hx
    have hxy : OnePoint.antipode y =
        ((-conj (OnePoint.invChart y) : ℂ) : OnePoint ℂ) := by
      calc
        _ = OnePoint.antipode (OnePoint.invChart.symm (OnePoint.invChart y)) :=
          congrArg OnePoint.antipode (OnePoint.invChart.left_inv hx').symm
        _ = _ := antipode_invChart_symm_eq_affine _
    have hchart : χ (g x) =
        (OnePoint.invChart y, OnePoint.affineChart (OnePoint.antipode y)) := by
      change extChartAt Iℝ p (g x) = _
      rw [hp, show g x = _ from antipodalCoordinates x]
      simp [y, OnePoint.chartAt_infty, OnePoint.chartAt_coe]
    rw [hchart, hxy, OnePoint.affineChart_coe]
    change -conj (OnePoint.invChart y) + conj (OnePoint.invChart y) = 0
    exact neg_add_cancel _
  have hle := range_mfderiv_le_ker_chart_function
    (contMDiff_antidiagonalRiemannEmbedding.mdifferentiableAt (by simp))
      f.differentiable.differentiableAt hz
  have hker : f.ker = antidiagonalChartPlane := by
    ext v
    rw [mem_antidiagonalChartPlane]
    exact eq_neg_iff_add_eq_zero.symm
  rw [f.fderiv, hker] at hle
  apply Submodule.eq_of_le_of_finrank_eq hle
  change Module.finrank ℝ (antidiagonalRiemannTangentPlane roundSphereNorth) = _
  have hh := antidiagonalRiemannTangentPlane_isComplexRealForm roundSphereNorth
  exact hh.finrank_eq_finrank_complex.trans
    isMaximalTotallyReal_antidiagonalChartPlane.finrank_eq_finrank_complex.symm

private theorem cap_coordinates (z : (D₂).fst) :
    antidiagonalRiemannCoordinates (TopPair.Hom.fst antidiagonalCapPairMap z) =
      antidiagonalCapDisc (antidiagonalCapParameter z) := by
  rw [antidiagonalCapPairMap_fst_apply, antidiagonalRiemannCoordinates_apply]
  simp only [Homeomorph.symm_apply_apply]

private def capFrame (z : (D₂).fst) : TangentBundle Iℂ (OnePoint ℂ) :=
  ⟨antidiagonalCapSphere (antidiagonalCapParameter z),
    antidiagonalCapFrameVector (antidiagonalCapParameter z)⟩

private def capFrameCoordinate (z : (D₂).fst) : ℂ := (capFrame z).2

private theorem continuous_capFrame : Continuous capFrame := by
  have h : Continuous antidiagonalCapParameter := diskComplexParameter.continuous.subtype_mk _
  exact continuous_antidiagonalCapFrame.comp h

private theorem det_complex_line (A : ℂ →L[ℂ] ℂ) : A.det = A 1 := by
  have h : A.toLinearMap = LinearMap.mulLeft ℂ (A 1) := by
    apply LinearMap.ext
    intro z
    change A z = A 1 * z
    have hz := A.map_smul z (1 : ℂ)
    change A (z * 1) = z * A 1 at hz
    rw [mul_one, mul_comm z (A 1)] at hz
    exact hz
  change LinearMap.det A.toLinearMap = A 1
  rw [h, LinearMap.det_mulLeft]

private def antidiagonalDiskFrame :
    C((D₂).fst, antidiagonalDeterminantSquareCore.TotalSpace) := by
  let u := (TopPair.Hom.fst antidiagonalCapPairMap).hom
  let v (z : (D₂).fst) : antidiagonalDeterminantSquareCore.TotalSpace :=
    ⟨u z, (capFrameCoordinate z) ^ 2⟩
  refine ⟨v, continuous_iff_continuousAt.mpr fun z => ?_⟩
  refine (FiberBundle.continuousAt_totalSpace ℂ v).2 ⟨u.continuous.continuousAt, ?_⟩
  let p : RiemannSphereProduct := antidiagonalRiemannCoordinates (u z)
  let q (w : (D₂).fst) : RiemannSphereProduct := antidiagonalRiemannCoordinates (u w)
  have hp (w : (D₂).fst) : q w = ((capFrame w).proj, ((0 : ℂ) : OnePoint ℂ)) := by
    rw [show q w = _ from cap_coordinates w, antidiagonalCapDisc_apply]
    rfl
  have hcont : ContinuousAt capFrame z := continuous_capFrame.continuousAt
  have h₁ := ((FiberBundle.continuousAt_totalSpace ℂ capFrame).1 hcont).2.pow 2
  refine h₁.congr ?_
  have hsrc : (chartAt V₂ p).source ∈ 𝓝 p :=
    (chartAt V₂ p).open_source.mem_nhds (mem_chart_source V₂ p)
  have hq : Continuous q := antidiagonalRiemannCoordinates.continuous.comp u.continuous
  filter_upwards [hq.continuousAt.preimage_mem_nhds hsrc] with w hw
  symm
  change antidiagonalDeterminantSquareCore.coordChange
      (achart V₂ (q w)) (achart V₂ p) (u w) ((capFrameCoordinate w) ^ 2) = _
  rw [squaredDeterminantCore_coordChange_apply]
  change (tangentCoordChange 𝓘(ℂ, V₂) (q w) p (q w)).det ^ 2 * (capFrameCoordinate w) ^ 2 = _
  have hw' : q w ∈ (extChartAt (ModelWithCorners.prod Iℂ Iℂ) (q w)).source ∩
      (extChartAt (ModelWithCorners.prod Iℂ Iℂ) p).source := by
    simpa only [extChartAt_source] using
      (show q w ∈ (chartAt V₂ (q w)).source ∩ (chartAt V₂ p).source from
        ⟨mem_chart_source V₂ _, hw⟩)
  let : IsManifold (ModelWithCorners.prod Iℂ Iℂ) ∞ RiemannSphereProduct :=
    isManifold_riemannSphereProduct_prod
  have hcoord : tangentCoordChange 𝓘(ℂ, V₂) (q w) p (q w) =
      tangentCoordChange (ModelWithCorners.prod Iℂ Iℂ) (q w) p (q w) := by
    simp only [tangentCoordChange_def, modelWithCornersSelf_prod]
  rw [hcoord, Manifold.tangentCoordChange_prod hw']
  have h₂ : (tangentCoordChange Iℂ (q w).2 p.2 (q w).2) = ContinuousLinearMap.id ℂ ℂ := by
    rw [show p = q z from rfl, hp w, hp z]
    exact ContinuousLinearMap.ext fun _ => tangentCoordChange_self (mem_extChartAt_source _)
  rw [h₂, ← mul_pow]
  let A := tangentCoordChange Iℂ (q w).1 p.1 (q w).1
  have hdet : (A.prodMap (ContinuousLinearMap.id ℂ ℂ)).det = A 1 := by
    rw [show (A.prodMap (ContinuousLinearMap.id ℂ ℂ)).det =
      LinearMap.det (A.toLinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) from rfl,
      LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact det_complex_line A
  rw [hdet]
  congr 1
  change A 1 * capFrameCoordinate w =
    tangentCoordChange Iℂ (capFrame w).proj (capFrame z).proj (capFrame w).proj (capFrame w).2
  have hA : A = tangentCoordChange Iℂ (capFrame w).proj (capFrame z).proj (capFrame w).proj := by
    change tangentCoordChange Iℂ (q w).1 (q z).1 (q w).1 = _
    rw [hp w, hp z]
  rw [← hA]
  have hh := A.map_smul (capFrameCoordinate w) (1 : ℂ)
  change A (capFrameCoordinate w * 1) = capFrameCoordinate w * A 1 at hh
  rw [mul_one, mul_comm (capFrameCoordinate w) (A 1)] at hh
  exact hh.symm

private theorem antidiagonalDiskFrame_nonzero (z : (D₂).fst) :
    (antidiagonalDiskFrame z).2 ≠ 0 := by
  change (capFrameCoordinate z) ^ 2 ≠ 0
  exact pow_ne_zero _ (antidiagonalCapFrameVector_ne_zero (antidiagonalCapParameter z))

private theorem capParameter_boundary (t : I) :
    antidiagonalCapParameter ((D₂).map (maslovDiskBoundaryPoint t)) =
      antidiagonalCapBoundary (Circle.expLoop t) :=
  Subtype.ext (diskComplexParameter_maslovDiskBoundaryPoint t)

private theorem cap_boundary (t : I) :
    TopPair.Hom.fst antidiagonalCapPairMap ((D₂).map (maslovDiskBoundaryPoint t)) =
      (roundSphereNorth, -roundSphereNorth) := by
  rw [antidiagonalCapPairMap_fst_apply, capParameter_boundary, antidiagonalCapDisc_apply,
    antidiagonalCapSphere_boundary, ← roundSphereNorth_eq_homeomorphSphere_infty]
  exact Prod.ext rfl affineRoundSphere_zero_eq_neg_roundSphereNorth

/-- The extending cap frame reads the antidiagonal section as the phase of the explicit loop. -/
theorem antidiagonalRelativeMaslov_capCoordinates :
    ∃ (f : D₂ ⟶ complexPuncturedPair)
      (v : C((D₂).fst, antidiagonalDeterminantSquareCore.TotalSpace)) (hv : ∀ z, (v z).2 ≠ 0),
      antidiagonalCapPairMap ≫ antidiagonalDeterminantSquareSection = scaleFramePairMap f v hv ∧
      (∀ t : I, (puncturedComplexDirection (TopPair.Hom.snd f (maslovDiskBoundaryPoint t)) : ℂ) =
        isMaximalTotallyReal_antidiagonalChartPlane.maslovPhase
          (antidiagonalCapMaslovLoop.isMaximalTotallyReal t)) ∧
      antidiagonalRelativeMaslov (TopPair.singularHomologyMap antidiagonalCapPairMap Zₘ 2
        complexOrientedDiskClass) = antidiagonalCapMaslovLoop.maslovIndex := by
  have hproj (z : (D₂).fst) :
      (TopPair.Hom.fst (antidiagonalCapPairMap ≫ antidiagonalDeterminantSquareSection) z).proj =
        (antidiagonalDiskFrame z).proj := by
    change (TopPair.Hom.fst antidiagonalDeterminantSquareSection
      (TopPair.Hom.fst antidiagonalCapPairMap z)).proj = TopPair.Hom.fst antidiagonalCapPairMap z
    exact antidiagonalDeterminantSquareSection_proj _
  have hphase (t : I) : let z := (D₂).map (maslovDiskBoundaryPoint t)
      @Div.div ℂ inferInstance
        (TopPair.Hom.fst (antidiagonalCapPairMap ≫ antidiagonalDeterminantSquareSection) z).2
        (antidiagonalDiskFrame z).2 ∈ determinantSquareRay
          isMaximalTotallyReal_antidiagonalChartPlane
          (antidiagonalCapMaslovLoop.isMaximalTotallyReal t) := by
    let z := (D₂).map (maslovDiskBoundaryPoint t)
    let w : Circle := Circle.expLoop t
    let A := (antidiagonalBoundaryInverseFrame w).toLinearEquiv
    let s : ℂ := (TopPair.Hom.fst antidiagonalDeterminantSquareSection
      (roundSphereNorth, -roundSphereNorth)).2
    have hform := antidiagonalRiemannTangentPlane_isComplexRealForm roundSphereNorth
    have hA : (antidiagonalRiemannTangentPlane roundSphereNorth).map
        ((A : V₂ →ₗ[ℂ] V₂).restrictScalars ℝ) = antidiagonalCapMaslovLoop t := by
      rw [antidiagonalRiemannTangentPlane_north, antidiagonalCapMaslovLoop_apply]
    have hr := mul_mem_determinantSquareRay_map isMaximalTotallyReal_antidiagonalChartPlane
      hform A (antidiagonalDeterminantSquareSection_ray roundSphereNorth)
    have he := isMaximalTotallyReal_antidiagonalChartPlane.maslovPhase_congr
      (hform.map_linearEquiv A) (antidiagonalCapMaslovLoop.isMaximalTotallyReal t) hA
    change @Div.div ℂ inferInstance (TopPair.Hom.fst antidiagonalDeterminantSquareSection
      (TopPair.Hom.fst antidiagonalCapPairMap z)).2 ((capFrameCoordinate z) ^ 2) ∈ _
    rw [show TopPair.Hom.fst antidiagonalCapPairMap z = _ from cap_boundary t]
    have hnorm : Complex.normSq (w : ℂ) = 1 := by simp [← Complex.sq_norm]
    have hcap : capFrameCoordinate z = -((w : ℂ) ^ 2)⁻¹ := by
      change antidiagonalCapFrameVector (antidiagonalCapParameter z) = _
      rw [show antidiagonalCapParameter z = _ from capParameter_boundary t]
      simp only [antidiagonalCapFrameVector, antidiagonalCapFrameCoefficient,
        antidiagonalCapBoundary_coe]
      rw [hnorm, ite_eq_right (lt_irrefl (1 : ℝ))]
    rw [hcap]
    change LinearMap.det (antidiagonalBoundaryInverseFrame w).toLinearEquiv.toLinearMap ^ 2 *
      (s : ℂ) ∈ _ at hr
    rw [det_antidiagonalBoundaryInverseFrame] at hr
    have hread : (s : ℂ) / (-((w : ℂ) ^ 2)⁻¹) ^ 2 = (-((w : ℂ) ^ 2)) ^ 2 * s := by
      rw [neg_sq, neg_sq, inv_pow, div_inv_eq_mul, mul_comm]
    change (s : ℂ) / (-((w : ℂ) ^ 2)⁻¹) ^ 2 ∈ _
    rw [hread]
    simpa only [determinantSquareRay, he] using hr
  obtain ⟨f, hf, hdir, hwind⟩ := determinantSquareSection_diskCoordinates
    (C := antidiagonalDeterminantSquareCore) antidiagonalDeterminantSquareSection
    antidiagonalCapPairMap antidiagonalDiskFrame
    antidiagonalDiskFrame_nonzero hproj antidiagonalCapMaslovLoop
    isMaximalTotallyReal_antidiagonalChartPlane hphase
  exact ⟨f, antidiagonalDiskFrame, antidiagonalDiskFrame_nonzero, hf, hdir, hwind⟩

/-- Every normalized antidiagonal sphere factor has Maslov index four. -/
theorem antidiagonalRelativeMaslov_sphereFactor (p : UnitSphere) (j : Bool) :
    antidiagonalRelativeMaslov (antidiagonalSphereFactorClass p j) = 4 := by
  obtain ⟨_, _, _, _, _, h⟩ := antidiagonalRelativeMaslov_capCoordinates
  rw [antidiagonalSphereFactorClass_eq_complexOrientedCapClass, h,
    maslovIndex_antidiagonalCapMaslovLoop]

end JainFirst
