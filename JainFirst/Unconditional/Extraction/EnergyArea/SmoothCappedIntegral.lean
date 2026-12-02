module

public import JainFirst.Unconditional.Extraction.EnergyArea.SmoothCappedAngular
public import JainFirst.DiscAreaClass
public import JainFirst.Native.CompactnessEnergy
import all JainFirst.DiscAreaClass
import all JainFirst.DiscAreaClassSource
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.StripClassCore
import all JainFirst.Native.CompactnessEnergy
import all JainFirst.RelativeArea
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.StripRelativeClassSmooth
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth chains for the coned class of a disc

A completed polar square supplies the oriented integral. Its boundary is a single
circle edge. The difference between that edge and the given alternating arcs lifts
to a smooth cycle on the angle line, where it bounds. Its image integrates to zero.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Filter HomologicalComplex Manifold MeasureTheory
  Metric Set TauCeti TauCeti.HurewiczOne
open scoped BigOperators ContDiff Manifold Simplicial Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer
open DiscAreaComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ
local notation "Cmap" f => SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ
local notation "Iℝ" => 𝓘(ℝ, ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

private theorem Cmap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (q : ℕ) (c : (Cₛ X).X q) :
    (Cmap g).f q ((Cmap f).f q c) = (Cmap (g.comp f)).f q c := by
  rw [← ModuleCat.comp_apply, ← comp_f, ← Functor.map_comp, ← Functor.map_comp]
  rfl

private def linearAngle (a b : ℝ) : C(ChordInterval, ℝ) :=
  ⟨fun t ↦ a + (b - a) * (t : ℝ), continuous_const.add (continuous_const.mul
    continuous_subtype_val)⟩

private theorem linearAngle_zero (a b : ℝ) : linearAngle a b 0 = a := by
  simp [linearAngle]

private theorem linearAngle_one (a b : ℝ) : linearAngle a b 1 = b := by
  simp [linearAngle]

private def smoothRealEdge (a b : ℝ) : (Cₘ Iℝ ℝ).X 1 :=
  ((smoothSingularSubcomplex Iℝ ℝ : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge (γ := fun t : ℝ ↦ a + (b - a) * t) isOpen_univ (subset_univ _)
      (show ContDiff ℝ ∞ (fun t : ℝ ↦ a + (b - a) * t) by fun_prop).contMDiff.contMDiffOn)).hom 1

private theorem inclusion_smoothRealEdge (a b : ℝ) :
    (PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 1 (smoothRealEdge a b) =
      simplexChain ((linearAngle a b).comp orientedEdge) :=
  smoothChainInclusion_intervalEdge _ _ _ _ (by intro z; rfl)

private theorem circle_mem_closedDisc (a : ℝ) : circleMap 0 1 a ∈ closedDisc := by simp

private def angularCircle : C(ℝ, closedDisc) :=
  ⟨fun t ↦ ⟨circleMap 0 1 t, circle_mem_closedDisc t⟩,
    (show ContDiff ℝ ∞ (circleMap 0 1) from contDiff_circleMap 0 1).continuous.subtype_mk _⟩

private theorem angularCircle_comp_linearAngle (a b : ℝ) :
    angularCircle.comp (linearAngle a b) = boundaryInclusion.comp (boundaryArc a b) := by
  ext t
  change circleMap 0 1 (a + (b - a) * (t : ℝ)) =
    Complex.exp (((a + (b - a) * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  simp [circleMap]

private def circleAngleEdge (a b : ℝ) : (Cₛ closedDisc).X 1 :=
  simplexChain ((angularCircle.comp (linearAngle a b)).comp orientedEdge)

private theorem map_angleEdge (a b : ℝ) :
    (Cmap angularCircle).f 1 (simplexChain ((linearAngle a b).comp orientedEdge)) =
      circleAngleEdge a b := by
  change (Cmap angularCircle).f 1 (squareSimplexChain _) = squareSimplexChain _
  rw [chainComplexMap_squareSimplexChain, ContinuousMap.comp_assoc]
  rfl

private theorem circleAngleEdge_shift (b : ℝ) :
    circleAngleEdge (2 * Real.pi) b = circleAngleEdge 0 (b - 2 * Real.pi) := by
  unfold circleAngleEdge
  congr 1
  ext t
  change circleMap 0 1 (2 * Real.pi + (b - 2 * Real.pi) * t.weights 1) =
    circleMap 0 1 (0 + (b - 2 * Real.pi - 0) * t.weights 1)
  simp only [zero_add, sub_zero]
  rw [add_comm (2 * Real.pi)]
  exact periodic_circleMap 0 1 _

variable {n : ℕ} (beginAngle endAngle : Fin (n + 1) → ℝ)

private def realAngularCycle : (Cₘ Iℝ ℝ).X 1 :=
  (∑ i, (smoothRealEdge (angularSideInitialAngle endAngle i) (beginAngle i) +
    smoothRealEdge (beginAngle i) (endAngle i))) +
    smoothRealEdge 0 (angularSideInitialAngle endAngle 0) -
    smoothRealEdge (2 * Real.pi) (endAngle (Fin.last n)) - smoothRealEdge 0 (2 * Real.pi)

private theorem d_realAngularCycle :
    (Cₘ Iℝ ℝ).d 1 0 (realAngularCycle beginAngle endAngle) = 0 := by
  let k := PolygonClass.smoothChainInclusion (N := ℝ) Iℝ
  apply (ModuleCat.mono_iff_injective (k.f 0)).mp inferInstance
  erw [← Hom.comm_apply, map_zero]
  let v (a : ℝ) : (Cₛ ℝ).X 0 := simplexChain (ContinuousMap.const _ a)
  change (Cₛ ℝ).d 1 0 ((PolygonClass.smoothChainInclusion Iℝ).f 1
    (realAngularCycle beginAngle endAngle)) = 0
  simp only [realAngularCycle, map_sum, map_add, map_sub, inclusion_smoothRealEdge,
    d_simplexChain_path, linearAngle_zero, linearAngle_one]
  change (∑ i, (v (beginAngle i) - v (angularSideInitialAngle endAngle i) +
    (v (endAngle i) - v (beginAngle i)))) + (v (angularSideInitialAngle endAngle 0) - v 0) -
    (v (endAngle (Fin.last n)) - v (2 * Real.pi)) - (v (2 * Real.pi) - v 0) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Fin.sum_univ_succ (fun i ↦ v (angularSideInitialAngle endAngle i)),
    Fin.sum_univ_castSucc (fun i ↦ v (endAngle i)), angularSideInitialAngle_succ]
  abel

private theorem circle_map_realAngularCycle :
    (Cmap angularCircle).f 1 ((PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 1
      (realAngularCycle beginAngle endAngle)) =
        angularBoundaryChain beginAngle endAngle - circleAngleEdge 0 (2 * Real.pi) := by
  simp only [realAngularCycle, map_sum, map_add, map_sub, inclusion_smoothRealEdge,
    map_angleEdge, circleAngleEdge_shift, angularSideInitialAngle_zero, add_sub_cancel_right]
  simp only [angularBoundaryChain, circleAngleEdge, angularCircle_comp_linearAngle,
    angularSideArc, angularEndArc]

private theorem exists_realAngularFilling :
    ∃ b : (Cₘ Iℝ ℝ).X 2, (Cₘ Iℝ ℝ).d 2 1 b = realAngularCycle beginAngle endAngle := by
  have hExact : (Cₘ Iℝ ℝ).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (isZero_singularHomologyFunctor_of_contractibleSpace Zₘ (TopCat.of ℝ)
      (by decide : 1 ≠ 0)).of_iso (smoothSingularHomologyIso Iℝ ℝ Zₘ 1)
  rw [(Cₘ Iℝ ℝ).exactAt_iff_range_eq_ker (i := 2) (j := 1) (k := 0)
    (ComplexShape.prev_eq' (ComplexShape.down ℕ)
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    (ComplexShape.next_eq' (ComplexShape.down ℕ)
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl))] at hExact
  have hc : realAngularCycle beginAngle endAngle ∈ LinearMap.ker ((Cₘ Iℝ ℝ).d 1 0).hom :=
    d_realAngularCycle beginAngle endAngle
  rw [← hExact] at hc
  exact hc

private theorem diskComplexParameter_mem_closedDisc (x : TopCat.disk.{0} 2) :
    diskComplexParameter x ∈ closedDisc := by
  rw [closedDisc, mem_closedBall_zero_iff, diskComplexParameter, ContinuousMap.coe_mk,
    LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
  exact x.down.property

private def standardToClosedDisc : C(TopCat.disk.{0} 2, closedDisc) :=
  ⟨fun x ↦ ⟨diskComplexParameter x, diskComplexParameter_mem_closedDisc x⟩,
    diskComplexParameter.continuous.subtype_mk diskComplexParameter_mem_closedDisc⟩

private def closedPolarChain : (Cₛ closedDisc).X 2 :=
  (Cmap standardToClosedDisc).f 2 sourceChain

private theorem d_closedPolarChain :
    (Cₛ closedDisc).d 2 1 closedPolarChain = circleAngleEdge 0 (2 * Real.pi) := by
  unfold closedPolarChain
  erw [Hom.comm_apply, d_sourceChain, boundary_pathChain,
    chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain]
  change squareSimplexChain _ = squareSimplexChain _
  congr 1
  ext z
  change diskComplexParameter (TopCat.diskBoundaryInclusion 2
    (sourceBoundaryLoop (simplexWeight 1 z))) =
      circleMap 0 1 (0 + (2 * Real.pi - 0) * z.weights 1)
  rw [diskComplexParameter_boundary_eq_circle]
  change (sphereOneIsoCircleUnlifted.hom
    (sphereOneIsoCircleUnlifted.inv (Circle.expLoop (simplexWeight 1 z))) : ℂ) = _
  rw [Iso.inv_hom_id_apply, Circle.expLoop_apply]
  simp [circleMap, Circle.coe_exp, coe_simplexWeight]

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [SigmaCompactSpace M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
private theorem pullback_realTwoForm_zero (g : ℝ → M) (form : SmoothTwoForm I M) :
    mpullback Iℝ I g form.val = 0 := by
  funext t
  apply ContinuousAlternatingMap.ext
  intro v
  change Fin 2 → ℝ at v
  let α : ℝ [⋀^Fin 2]→L[ℝ] ℝ := mpullback Iℝ I g form.val t
  change α.toAlternatingMap v = 0
  have hv : v = fun j ↦ v j • (1 : ℝ) := by ext j; simp
  rw [show α.toAlternatingMap v = α.toAlternatingMap (fun j ↦ v j • (1 : ℝ)) from
    congrArg α.toAlternatingMap hv, AlternatingMap.map_smul_univ]
  rw [α.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide), smul_zero]

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
private theorem disc_area_eq_integral_openDisc (form : SmoothTwoForm I M)
    (u : Disc I (univ : Set M)) :
    u.area form = ∫ z in openDisc, NativeCompactness.areaDensity form u z := by
  rw [Disc.area, setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball (0 : ℂ) 1)]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro z hz
  have hball : openDisc ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hnhds : closedDisc ∈ 𝓝 z := Filter.mem_of_superset hball ball_subset_closedBall
  have hd : mfderivWithin Iℂ I u.toFun closedDisc z = mfderiv Iℂ I u.toFun z :=
    mfderivWithin_of_mem_nhds hnhds
  exact congrArg (fun df ↦ form.eval₂ (u z) (df (1 : ℂ)) (df Complex.I)) hd

/-- A smooth representative of the oriented source chain with the exact given
boundary edges. The boundary correction factors through the real angle line. -/
theorem exists_smoothAngularRepresentative (form : SmoothTwoForm I M)
    (F : C(closedDisc, M)) (U : ℂ → M) (hF : ∀ z : closedDisc, F z = U z)
    (hU : ContMDiffOn Iℂ I ∞ U closedDisc) :
    ∃ (c : (Cₛ closedDisc).X 2) (cₛ : (Cₘ I M).X 2),
      (Cₛ closedDisc).d 2 1 c = angularBoundaryChain beginAngle endAngle ∧
      (PolygonClass.smoothChainInclusion (N := M) I).f 2 cₛ = (Cmap F).f 2 c ∧
      (integrationIntCochain form.val).hom cₛ =
        ∫ z in openDisc, NativeCompactness.areaDensity form U z := by
  let u : Disc I (univ : Set M) := ⟨U, hU, fun _ _ ↦ mem_univ _⟩
  let g : ℝ → M := fun t ↦ U (circleMap 0 1 t)
  have hg : ContMDiff Iℝ I ∞ g :=
    hU.comp_contMDiff (contDiff_circleMap 0 1).contMDiff circle_mem_closedDisc
  obtain ⟨b, hb⟩ := exists_realAngularFilling beginAngle endAngle
  let b₀ := (PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2 b
  let bₛ := (SSet.chainComplexMap (smoothSingularSubcomplexMap g hg) Zₘ).f 2 b
  refine ⟨closedPolarChain + (Cmap angularCircle).f 2 b₀, discChain u + bₛ, ?_, ?_, ?_⟩
  · rw [map_add, d_closedPolarChain, Hom.comm_apply]
    change circleAngleEdge 0 (2 * Real.pi) + (Cmap angularCircle).f 1
      ((Cₛ ℝ).d 2 1 ((PolygonClass.smoothChainInclusion Iℝ).f 2 b)) = _
    rw [Hom.comm_apply, hb, circle_map_realAngularCycle]
    abel
  · have hpol : (TopPair.Hom.fst u.pairMap).hom = F.comp standardToClosedDisc := by
      ext z
      exact (hF (standardToClosedDisc z)).symm
    have hg' : (⟨g, hg.continuous⟩ : C(ℝ, M)) = F.comp angularCircle := by
      ext t
      exact (hF (angularCircle t)).symm
    have hn := smoothSingularChainHomotopyEquiv_hom_naturality Zₘ hg
    rw [smoothSingularChainHomotopyEquiv_hom, smoothSingularChainHomotopyEquiv_hom] at hn
    have hbIncl : (PolygonClass.smoothChainInclusion (N := M) I).f 2 bₛ =
        (Cmap (F.comp angularCircle)).f 2 b₀ := by
      have hh := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f 2) hn) b
      simpa only [comp_f, ModuleCat.comp_apply, bₛ, b₀, hg'] using hh.symm
    have hpolIncl : (PolygonClass.smoothChainInclusion (N := M) I).f 2 (discChain u) =
        (Cmap F).f 2 closedPolarChain := by
      calc
        _ = (Cmap (TopPair.Hom.fst u.pairMap).hom).f 2 sourceChain := inclusion_discChain u
        _ = _ := by
          rw [hpol, closedPolarChain, Cmap_comp_apply]
          rfl
    rw [map_add ((PolygonClass.smoothChainInclusion (N := M) I).f 2).hom (discChain u) bₛ,
      map_add ((Cmap F).f 2).hom closedPolarChain ((Cmap angularCircle).f 2 b₀),
      hpolIncl, hbIncl, Cmap_comp_apply]
  · have hbInt : integrationIntCochain form.val bₛ = 0 := by
      change integrationIntCochain form.val
        ((SSet.chainComplexMap (smoothSingularSubcomplexMap g hg) Zₘ).f 2 b) = 0
      rw [← ModuleCat.comp_apply, integrationIntCochain_naturality hg,
        pullback_realTwoForm_zero, integrationIntCochain_zero]
      rfl
    change integrationIntCochain form.val (discChain u + bₛ) = _
    rw [map_add, hbInt, add_zero, discChain, map_add, integrationIntCochain_squareSmoothChain,
      integration_constantChain, add_zero, integral_planeAreaDensity_disc_polar,
      disc_area_eq_integral_openDisc]

end JainFirst.Unconditional.Extraction.EnergyArea
