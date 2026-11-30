module

public import JainFirst.Floer.Disc
public import JainFirst.StripRelativeClassSmooth
public import JainFirst.StripEnergyClassFinalArea
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.MeasureTheory.Integral.PolarCoord
import all JainFirst.DiscLocalHomology
import all JainFirst.StripRelativeClassSquare
import all Mathlib.Topology.Category.TopCat.Sphere

/-!
# A smooth polar representative of the oriented disc

The polar square uses a smooth transition in the radial coordinate, so its image stays in the
closed disc even outside the square. Its two radial edges cancel. Adding a constant triangle at
the centre cancels the remaining constant edge in the unnormalized singular complex. The
connecting map identifies the resulting relative cycle with `complexOrientedDiskClass`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex MeasureTheory Metric Set
open TauCeti TauCeti.HurewiczOne
open scoped ContDiff Manifold Simplicial unitInterval

namespace JainFirst.DiscAreaComparison

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "χ" => Real.smoothTransition
local notation "Cₛ" X:max => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

/-- A polar parameter with a smooth collar at the centre and the boundary. -/
def polarParam (z : ℝ × ℝ) : ℂ := circleMap 0 (χ z.1) (2 * Real.pi * z.2)

/-- The collared polar map is smooth on the whole plane. -/
theorem contDiff_polarParam : ContDiff ℝ ∞ polarParam := by
  have hr : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (χ z.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (2 * Real.pi * z.2 : ℝ)) := by fun_prop
  have ht' : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ ((2 * Real.pi * z.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ht
  unfold polarParam circleMap
  exact contDiff_const.add (hr.mul ((ht'.mul contDiff_const).cexp))

/-- The collared polar map takes the whole plane into the closed unit disc. -/
theorem polarParam_mem (z : ℝ × ℝ) : polarParam z ∈ Floer.closedDisc := by
  rw [mem_closedBall_zero_iff, polarParam, norm_circleMap_zero,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The centre of the polar square is constant. -/
theorem polarParam_zero (t : ℝ) : polarParam (0, t) = 0 := by
  simp [polarParam, Real.smoothTransition.zero_of_nonpos le_rfl, circleMap]

/-- The outer edge of the polar square is the forward circle. -/
theorem polarParam_one (t : ℝ) : polarParam (1, t) = circleMap 0 1 (2 * Real.pi * t) := by
  rw [polarParam, Real.smoothTransition.one_of_one_le le_rfl]

/-- The two radial edges of the polar square agree. -/
theorem polarParam_radial (r : ℝ) : polarParam (r, 0) = polarParam (r, 1) := by
  simp only [polarParam, mul_zero, mul_one]
  exact (periodic_circleMap 0 (χ r) 0).symm.trans (by rw [zero_add])

private theorem diskComplexParameter_injective : Function.Injective diskComplexParameter := by
  intro x y h
  apply ULift.ext
  apply Subtype.ext
  exact Complex.orthonormalBasisOneI.repr.symm.injective h

private def diskPoint (z : ℂ) (hz : z ∈ Floer.closedDisc) : TopCat.disk.{0} 2 :=
  ULift.up ⟨Complex.orthonormalBasisOneI.repr z, by
    rw [mem_closedBall_zero_iff]
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp hz⟩

private theorem diskComplexParameter_diskPoint (z : ℂ) (hz : z ∈ Floer.closedDisc) :
    diskComplexParameter (diskPoint z hz) = z :=
  Complex.orthonormalBasisOneI.repr.symm_apply_apply z

/-- The collared polar square, with values in the standard topological disc. -/
def polarSource : C(I × I, TopCat.disk.{0} 2) :=
  ⟨fun p ↦ diskPoint (polarParam (p.1, p.2)) (polarParam_mem _), by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    exact Complex.orthonormalBasisOneI.repr.continuous.comp
      (contDiff_polarParam.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))⟩

/-- Reading the polar source in complex coordinates gives the collared polar parameter. -/
theorem diskComplexParameter_polarSource (p : I × I) :
    diskComplexParameter (polarSource p) = polarParam (p.1, p.2) :=
  diskComplexParameter_diskPoint _ (polarParam_mem _)

private def sourceCentre : TopCat.disk.{0} 2 := diskPoint 0 (by simp)

/-- The forward circle loop, read on the boundary of the standard topological disc. -/
def sourceBoundaryLoop : @Path (TopCat.diskBoundary.{0} 2) inferInstance
    (sphereOneIsoCircleUnlifted.inv (1 : Circle) : TopCat.diskBoundary.{0} 2)
    (sphereOneIsoCircleUnlifted.inv (1 : Circle) : TopCat.diskBoundary.{0} 2) :=
  Circle.expLoop.map sphereOneIsoCircleUnlifted.inv.hom.continuous

private theorem polarSource_outer (t : I) :
    polarSource (1, t) = TopCat.diskBoundaryInclusion 2 (sourceBoundaryLoop t) := by
  apply diskComplexParameter_injective
  rw [diskComplexParameter_polarSource, Set.Icc.coe_one, polarParam_one,
    diskComplexParameter_boundary_eq_circle]
  change circleMap 0 1 (2 * Real.pi * t) =
    (sphereOneIsoCircleUnlifted.hom
      (sphereOneIsoCircleUnlifted.inv (Circle.expLoop t)) : ℂ)
  rw [Iso.inv_hom_id_apply, Circle.expLoop_apply]
  simp [circleMap, Circle.coe_exp]

/-- A constant singular triangle has the constant singular edge as boundary. -/
theorem d_constantTriangle {X : TopCat.{0}} (x : X) :
    (Cₛ X).d 2 1 (squareSimplexChain (ContinuousMap.const _ x)) =
      squareSimplexChain (ContinuousMap.const _ x) := by
  rw [d_squareSimplexChain_two]
  simp

/-- The polar square completed by a constant triangle at the centre. -/
def sourceChain : (Cₛ (TopCat.disk.{0} 2)).X 2 :=
  squareSimplexChain (polarSource.comp squareLowerTriangle) -
    squareSimplexChain (polarSource.comp squareUpperTriangle) +
      squareSimplexChain (ContinuousMap.const _ sourceCentre)

private theorem boundary_pathChain :
    pathChain ℤ sourceBoundaryLoop.toContinuousMap =
      squareSimplexChain (sourceBoundaryLoop.toContinuousMap.comp (simplexWeight 1)) := by
  change ((TopCat.toSSet.obj (TopCat.diskBoundary.{0} 2)).ιChainComplex
    (R := Zₘ) (TauCeti.TopCat.simplex₁ sourceBoundaryLoop.toContinuousMap)).hom 1 = _
  rw [squareSimplexChain_eq]
  congr 2
  congr 1
  apply ((TopCat.diskBoundary.{0} 2).toSSetObjEquiv _).injective
  rw [TauCeti.TopCat.toSSetObjEquiv_simplex₁, Equiv.apply_symm_apply]
  congr 1
  ext x
  exact StdSimplex.homeomorphI_apply_coe x

/-- The boundary of the completed polar chain is precisely the forward boundary circuit. -/
theorem d_sourceChain :
    (Cₛ (TopCat.disk.{0} 2)).d 2 1 sourceChain =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.diskBoundaryInclusion 2)) Zₘ).f 1
        (pathChain ℤ sourceBoundaryLoop.toContinuousMap) := by
  let g : TopCat.of (I × I) ⟶ TopCat.disk.{0} 2 := TopCat.ofHom polarSource
  have hmap : sourceChain = (SSet.chainComplexMap (TopCat.toSSet.map g) Zₘ).f 2
      (squareSimplexChain squareLowerTriangle - squareSimplexChain squareUpperTriangle) +
        squareSimplexChain (n := 2) (ContinuousMap.const _ sourceCentre) := by
    rw [map_sub, chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain]
    rfl
  have hr : polarSource.comp (squareHorizontalEdge 0) =
      polarSource.comp (squareHorizontalEdge 1) := by
    ext x
    apply diskComplexParameter_injective
    simp only [ContinuousMap.comp_apply, diskComplexParameter_polarSource]
    change polarParam (_, 0) = polarParam (_, 1)
    exact polarParam_radial _
  have hc : polarSource.comp (squareVerticalEdge 0) =
      ContinuousMap.const _ sourceCentre := by
    ext x
    apply diskComplexParameter_injective
    rw [ContinuousMap.comp_apply, diskComplexParameter_polarSource]
    change polarParam (0, _) = diskComplexParameter sourceCentre
    exact (polarParam_zero _).trans (diskComplexParameter_diskPoint _ _).symm
  have hb : polarSource.comp (squareVerticalEdge 1) =
      (TopCat.diskBoundaryInclusion 2).hom.comp
        (sourceBoundaryLoop.toContinuousMap.comp (simplexWeight 1)) := by
    ext x
    exact polarSource_outer _
  erw [hmap, map_add, Hom.comm_apply, d_squareTriangles, map_add, map_sub, map_sub,
    chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain,
    hr, sub_self, zero_add, hc, hb, d_constantTriangle, sub_add_cancel,
    boundary_pathChain, chainComplexMap_squareSimplexChain]

/-- The completed polar chain lifts a cycle representing the complex-oriented disc class. -/
theorem sourceChain_represents :
    ∃ z : ((diskBoundaryPair.{0} 2).singularChainComplex Zₘ).cycles 2,
      ((diskBoundaryPair.{0} 2).singularChainComplex Zₘ).iCycles 2 z =
        ((diskBoundaryPair.{0} 2).singularChainComplexπ Zₘ).f 2 sourceChain ∧
      ((diskBoundaryPair.{0} 2).singularChainComplex Zₘ).homologyπ 2 z =
        complexOrientedDiskClass := by
  let Q := TopPair.toSSetPair.obj (diskBoundaryPair.{0} 2)
  let q := Q.chainComplexπ Zₘ
  have hq : (Q.chainComplex Zₘ).d 2 1 (q.f 2 sourceChain) = 0 := by
    erw [Hom.comm_apply, d_sourceChain]
    change (q.f 1) (((SSet.chainComplexMap Q.hom Zₘ).f 1)
      (pathChain ℤ sourceBoundaryLoop.toContinuousMap)) = 0
    erw [← ModuleCat.comp_apply, SSetPair.chainComplex_condition_f]
    rfl
  let z := (Q.chainComplex Zₘ).moduleCatCyclesMk (q.f 2 sourceChain) 1 (by simp) hq
  have hz : (Q.chainComplex Zₘ).iCycles 2 z = q.f 2 sourceChain :=
    iCycles_moduleCatCyclesMk ..
  have hl : (Cₛ (TopCat.diskBoundary.{0} 2)).d 1 0
      (pathChain ℤ sourceBoundaryLoop.toContinuousMap) = 0 := by
    erw [singularChains_d_pathChain]
    change pointChain ℤ (sourceBoundaryLoop 1) - pointChain ℤ (sourceBoundaryLoop 0) = 0
    rw [Path.target, Path.source, sub_self]
  let l := (Cₛ (TopCat.diskBoundary.{0} 2)).moduleCatCyclesMk
    (pathChain ℤ sourceBoundaryLoop.toContinuousMap) 0 (by simp) hl
  have hδ := (Q.shortExact_chainComplexShortComplex Zₘ).moduleCat_δ_homologyπ
    2 1 rfl z sourceChain hz.symm l (by
      erw [iCycles_moduleCatCyclesMk]
      exact d_sourceChain.symm)
  refine ⟨z, hz, ?_⟩
  let := isIso_diskBoundaryConnectingTwo
  apply (ModuleCat.mono_iff_injective
    ((diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1)).mp inferInstance
  rw [singularHomologyδ_complexOrientedDiskClass]
  refine hδ.trans ?_
  rw [diskBoundaryCircuit_def, map_loopSingularHomologyClass]
  exact (H₁AddEquivHomology_loopClass sourceBoundaryLoop l (iCycles_moduleCatCyclesMk ..)).symm

end JainFirst.DiscAreaComparison
