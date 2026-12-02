module

public import JainFirst.Floer.Cards.ClassInvariant2Chains
public import JainFirst.Floer.ChordReversalChains
public import JainFirst.DiscAreaClassSource
import all JainFirst.DiscAreaClassSource
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.PolygonFilling
import all JainFirst.StripRelativeClassSquareCore
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Complex orientation of the coned polygon class

The angular boundary of the coned chain differs from one forward circuit by
a boundary. In standard disc coordinates the coned chain and the polar chain
therefore represent the same complex-oriented relative homology class.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Metric Set TauCeti
  TauCeti.HurewiczOne
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "Cmap" f => SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ

variable {E M B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [MetricSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}
  (P : PolygonExpansion D)

private def linearAngle (a b : ℝ) : C(ChordInterval, ℝ) :=
  ⟨fun t ↦ a + (b - a) * (t : ℝ), continuous_const.add (continuous_const.mul continuous_subtype_val)⟩

private theorem linearAngle_zero (a b : ℝ) : linearAngle a b 0 = a := by
  simp [linearAngle]

private theorem linearAngle_one (a b : ℝ) : linearAngle a b 1 = b := by
  simp [linearAngle]

private def initialAngle : ℝ := P.endAngle (Fin.last n) - 2 * Real.pi

private def sideInitialAngle (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then initialAngle P else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem sideInitialAngle_zero : sideInitialAngle P 0 = initialAngle P := rfl

private theorem sideInitialAngle_succ (i : Fin n) : sideInitialAngle P i.succ = P.endAngle i.castSucc := by
  simp [sideInitialAngle]
  rfl

private def liftedBoundaryChain : (Cₛ ℝ).X 1 :=
  ∑ i, (simplexChain ((linearAngle (sideInitialAngle P i) (P.beginAngle i)).comp orientedEdge) +
    simplexChain ((linearAngle (P.beginAngle i) (P.endAngle i)).comp orientedEdge))

private theorem d_liftedBoundaryChain :
    (Cₛ ℝ).d 1 0 (liftedBoundaryChain P) =
      (Cₛ ℝ).d 1 0 (simplexChain ((linearAngle (initialAngle P) (P.endAngle (Fin.last n))).comp orientedEdge)) := by
  let c (a : ℝ) : (Cₛ ℝ).X 0 := simplexChain (ContinuousMap.const _ a)
  simp only [liftedBoundaryChain, map_sum, map_add, d_simplexChain_path, linearAngle_zero, linearAngle_one]
  change (∑ i, (c (P.beginAngle i) - c (sideInitialAngle P i) +
      (c (P.endAngle i) - c (P.beginAngle i)))) = c (P.endAngle (Fin.last n)) - c (initialAngle P)
  have he (i : Fin (n + 1)) :
      c (P.beginAngle i) - c (sideInitialAngle P i) + (c (P.endAngle i) - c (P.beginAngle i)) =
        c (P.endAngle i) - c (sideInitialAngle P i) := by abel
  simp only [he, Finset.sum_sub_distrib, Fin.sum_univ_succ (fun i ↦ c (sideInitialAngle P i)),
    Fin.sum_univ_castSucc (fun i ↦ c (P.endAngle i)), sideInitialAngle_zero, sideInitialAngle_succ]
  abel

private def angleToCircle : C(ℝ, discBoundary) :=
  ⟨fun t ↦ ⟨(Circle.exp t : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩,
    (show Continuous (fun t : ℝ ↦ (Circle.exp t : ℂ)) by
      simp only [Circle.coe_exp]
      fun_prop).subtype_mk _⟩

private theorem angleToCircle_comp_linearAngle (a b : ℝ) :
    angleToCircle.comp (linearAngle a b) = boundaryArc a b := by
  ext t
  exact Circle.coe_exp _

private theorem exists_boundary_of_lifted_difference :
    ∃ B₂ : (Cₛ ℝ).X 2,
      (Cₛ ℝ).d 2 1 B₂ = liftedBoundaryChain P +
        simplexChain ((linearAngle 0 (initialAngle P)).comp orientedEdge) +
        simplexChain ((linearAngle (P.endAngle (Fin.last n)) (2 * Real.pi)).comp orientedEdge) -
        simplexChain ((linearAngle 0 (2 * Real.pi)).comp orientedEdge) := by
  let difference : (Cₛ ℝ).X 1 := liftedBoundaryChain P +
    simplexChain ((linearAngle 0 (initialAngle P)).comp orientedEdge) +
    simplexChain ((linearAngle (P.endAngle (Fin.last n)) (2 * Real.pi)).comp orientedEdge) -
    simplexChain ((linearAngle 0 (2 * Real.pi)).comp orientedEdge)
  have hex : (Cₛ ℝ).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace Zₘ (TopCat.of ℝ) (by decide : 1 ≠ 0)
  rw [(Cₛ ℝ).exactAt_iff_range_eq_ker (i := 2) (j := 1) (k := 0)
    (ComplexShape.prev_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    (ComplexShape.next_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 from rfl))] at hex
  have hk : difference ∈ LinearMap.ker ((Cₛ ℝ).d 1 0).hom := by
    change (Cₛ ℝ).d 1 0 difference = 0
    simp only [difference, map_sub, map_add, d_liftedBoundaryChain, d_simplexChain_path,
      linearAngle_zero, linearAngle_one]
    abel
  rw [← hex] at hk
  exact hk

private theorem terminalArc_eq_reverse_initial :
    boundaryArc (P.endAngle (Fin.last n)) (2 * Real.pi) =
      reverseChord (boundaryArc 0 (initialAngle P)) := by
  ext t
  rw [reverseChord_apply]
  change Complex.exp (((P.endAngle (Fin.last n) +
      (2 * Real.pi - P.endAngle (Fin.last n)) * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((0 + (initialAngle P - 0) * (unitInterval.symm t : ℝ) : ℝ) : ℂ) * Complex.I)
  simp only [zero_add, sub_zero, unitInterval.coe_symm_eq]
  have he : P.endAngle (Fin.last n) + (2 * Real.pi - P.endAngle (Fin.last n)) * (t : ℝ) =
      initialAngle P * (1 - (t : ℝ)) + 2 * Real.pi := by
    unfold initialAngle
    ring
  rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hperiod : ((↑(2 * Real.pi) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by push_cast; rfl
  rw [hperiod, Complex.exp_two_pi_mul_I, mul_one]

/-- The oriented boundary of the coned chain represents one counterclockwise circuit. -/
theorem PolygonExpansion.boundaryChain_sub_circuit_isBoundary :
    ∃ B₂ : (Cₛ discBoundary).X 2,
      (Cₛ discBoundary).d 2 1 B₂ =
        (∑ i, (simplexChain ((P.sideArc i).comp orientedEdge) +
          simplexChain ((boundaryArc (P.beginAngle i) (P.endAngle i)).comp orientedEdge))) -
        simplexChain ((boundaryArc 0 (2 * Real.pi)).comp orientedEdge) := by
  obtain ⟨B₂, hB₂⟩ := exists_boundary_of_lifted_difference P
  refine ⟨(Cmap angleToCircle).f 2 B₂ -
    outputReversalChain (boundaryArc 0 (initialAngle P)), ?_⟩
  have hmap (a b : ℝ) :
      (Cmap angleToCircle).f 1 (simplexChain ((linearAngle a b).comp orientedEdge)) =
        simplexChain ((boundaryArc a b).comp orientedEdge) := by
    change (Cmap angleToCircle).f 1 (squareSimplexChain ((linearAngle a b).comp orientedEdge)) =
      squareSimplexChain ((boundaryArc a b).comp orientedEdge)
    rw [← angleToCircle_comp_linearAngle a b, ContinuousMap.comp_assoc]
    exact chainComplexMap_squareSimplexChain (TopCat.ofHom angleToCircle)
      ((linearAngle a b).comp orientedEdge)
  rw [map_sub, Hom.comm_apply, hB₂, map_sub, map_add, map_add, liftedBoundaryChain, map_sum,
    outputReversalChain_boundary]
  simp only [map_add, hmap, terminalArc_eq_reverse_initial]
  change ((∑ i, (simplexChain ((P.sideArc i).comp orientedEdge) +
    simplexChain ((boundaryArc (P.beginAngle i) (P.endAngle i)).comp orientedEdge))) +
      simplexChain ((boundaryArc 0 (initialAngle P)).comp orientedEdge) +
      simplexChain ((reverseChord (boundaryArc 0 (initialAngle P))).comp orientedEdge) -
      simplexChain ((boundaryArc 0 (2 * Real.pi)).comp orientedEdge)) -
    (simplexChain ((reverseChord (boundaryArc 0 (initialAngle P))).comp orientedEdge) +
      simplexChain ((boundaryArc 0 (initialAngle P)).comp orientedEdge)) = _
  abel

open DiscAreaComparison

local notation "D₂" => TopCat.disk 2
local notation "B₁" => TopCat.diskBoundary 2
local notation "DiskPair" => diskBoundaryPair 2
local notation "C" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

/-- Identify the complex unit disc with the standard two-disc in the ordered
real coordinates `1, I`. -/
def complexToStandardDisc : C(closedDisc, D₂) :=
  ⟨fun z ↦ diskPoint z z.property, by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    exact Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val⟩

private def complexToStandardBoundary : C(discBoundary, B₁) :=
  sphereOneIsoCircleUnlifted.inv.hom

private theorem complexToStandardBoundary_inclusion :
    (TopCat.diskBoundaryInclusion 2).hom.comp complexToStandardBoundary =
      complexToStandardDisc.comp boundaryInclusion := by
  ext z
  apply diskComplexParameter_injective
  change diskComplexParameter (TopCat.diskBoundaryInclusion 2 (complexToStandardBoundary z)) =
    diskComplexParameter (diskPoint z (boundaryInclusion z).property)
  rw [diskComplexParameter_boundary_eq_circle, diskComplexParameter_diskPoint]
  exact congrArg (fun w : Circle ↦ (w : ℂ))
    (sphereOneIsoCircleUnlifted.inv_hom_id_apply z)

private theorem push_standard_circuit :
    (Cmap complexToStandardBoundary).f 1
        (simplexChain ((boundaryArc 0 (2 * Real.pi)).comp orientedEdge)) =
      pathChain ℤ sourceBoundaryLoop.toContinuousMap := by
  change (Cmap complexToStandardBoundary).f 1
    (squareSimplexChain ((boundaryArc 0 (2 * Real.pi)).comp orientedEdge)) = _
  rw [chainComplexMap_squareSimplexChain, boundary_pathChain]
  apply congrArg (squareSimplexChain (X := B₁) (n := 1))
  apply ContinuousMap.ext
  intro x
  change sphereOneIsoCircleUnlifted.inv (boundaryArc 0 (2 * Real.pi) (orientedEdge x)) =
    sphereOneIsoCircleUnlifted.inv (Circle.expLoop (simplexWeight 1 x))
  apply congrArg (fun z : Circle ↦ sphereOneIsoCircleUnlifted.inv z)
  apply Circle.ext
  rw [Circle.expLoop_apply, Circle.coe_exp]
  change Complex.exp (((0 + (2 * Real.pi - 0) * x.weights 1 : ℝ) : ℂ) * Complex.I) = _
  simp
  rfl

/-- The expanded polygon's coned chain in standard disc coordinates. -/
@[expose] def PolygonExpansion.standardFundamentalChain : (C D₂).X 2 :=
  (Cmap complexToStandardDisc).f 2 P.fundamentalChain

theorem PolygonExpansion.standardFundamentalChain_eq :
    P.standardFundamentalChain = (Cmap complexToStandardDisc).f 2 P.fundamentalChain :=
  rfl

private theorem d_standardFundamentalChain :
    (C D₂).d 2 1 P.standardFundamentalChain =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.diskBoundaryInclusion 2)) Zₘ).f 1
        ((Cmap complexToStandardBoundary).f 1
          (∑ i, (simplexChain ((P.sideArc i).comp orientedEdge) +
            simplexChain ((boundaryArc (P.beginAngle i) (P.endAngle i)).comp orientedEdge)))) := by
  let g := TopCat.diskBoundaryInclusion 2
  have hmap (p : C(Convexity.StdSimplex ℝ (Fin 2), discBoundary)) :
      (Cmap complexToStandardDisc).f 1 (simplexChain (boundaryInclusion.comp p)) =
        (SSet.chainComplexMap (TopCat.toSSet.map g) Zₘ).f 1
          ((Cmap complexToStandardBoundary).f 1 (simplexChain p)) := by
    change (Cmap complexToStandardDisc).f 1 (squareSimplexChain (boundaryInclusion.comp p)) =
      (SSet.chainComplexMap (TopCat.toSSet.map g) Zₘ).f 1
        ((Cmap complexToStandardBoundary).f 1 (squareSimplexChain p))
    rw [chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain,
      chainComplexMap_squareSimplexChain, ← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc]
    change squareSimplexChain ((complexToStandardDisc.comp boundaryInclusion).comp p) =
      squareSimplexChain (((TopCat.diskBoundaryInclusion 2).hom.comp complexToStandardBoundary).comp p)
    rw [complexToStandardBoundary_inclusion]
  unfold PolygonExpansion.standardFundamentalChain
  erw [Hom.comm_apply, P.d_fundamentalChain]
  simp only [map_sum, map_add, hmap]
  rfl

/-- The coned fundamental chain represents the complex-oriented disc class. -/
theorem PolygonExpansion.standardFundamentalChain_represents :
    ∃ z : ((DiskPair).singularChainComplex Zₘ).cycles 2,
      ((DiskPair).singularChainComplex Zₘ).iCycles 2 z =
        ((DiskPair).singularChainComplexπ Zₘ).f 2 P.standardFundamentalChain ∧
      ((DiskPair).singularChainComplex Zₘ).homologyπ 2 z = complexOrientedDiskClass := by
  let Q := TopPair.toSSetPair.obj DiskPair
  let j : (C B₁) ⟶ C D₂ :=
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.diskBoundaryInclusion 2)) Zₘ
  let π := (DiskPair).singularChainComplexπ Zₘ
  obtain ⟨b, hb⟩ := P.boundaryChain_sub_circuit_isBoundary
  let b' := (Cmap complexToStandardBoundary).f 2 b
  let dif : (C D₂).X 2 := P.standardFundamentalChain - sourceChain - j.f 2 b'
  have hdif : (C D₂).d 2 1 dif = 0 := by
    have hj : (C D₂).d 2 1 (j.f 2 b') =
        j.f 1 ((Cmap complexToStandardBoundary).f 1 ((Cₛ discBoundary).d 2 1 b)) := by
      change ((C D₂).d 2 1) (j.f 2 ((Cmap complexToStandardBoundary).f 2 b)) = _
      erw [Hom.comm_apply, Hom.comm_apply]
    simp only [dif, map_sub, d_standardFundamentalChain, d_sourceChain, hj, hb, push_standard_circuit]
    exact sub_self _
  have hExact : (C D₂).ExactAt 2 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace Zₘ D₂ (by decide : 2 ≠ 0)
  rw [(C D₂).exactAt_iff_range_eq_ker (i := 3) (j := 2) (k := 1)
    (ComplexShape.prev_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
    (ComplexShape.next_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 2 1 from rfl))] at hExact
  have hdif' : dif ∈ LinearMap.ker ((C D₂).d 2 1).hom := hdif
  rw [← hExact] at hdif'
  obtain ⟨c, hc⟩ := hdif'
  have hπ : π.f 2 (P.standardFundamentalChain - sourceChain) =
      (Q.chainComplex Zₘ).d 3 2 (π.f 3 c) := by
    have hz : π.f 2 (j.f 2 b') = 0 := by
      change π.f 2 ((SSet.chainComplexMap Q.hom Zₘ).f 2 b') = 0
      erw [← ModuleCat.comp_apply, SSetPair.chainComplex_condition_f]
      rfl
    have h := congrArg (π.f 2) hc
    change π.f 2 ((C D₂).d 3 2 c) = π.f 2 dif at h
    erw [← Hom.comm_apply, show π.f 2 dif = π.f 2
      (P.standardFundamentalChain - sourceChain) by simp only [dif, map_sub, hz, sub_zero]] at h
    exact h.symm
  obtain ⟨y, hy, hyClass⟩ := sourceChain_represents
  have hcyc : (Q.chainComplex Zₘ).d 2 1 (π.f 2 P.standardFundamentalChain) = 0 := by
    have h := congrArg ((Q.chainComplex Zₘ).d 2 1) hπ
    erw [map_sub, map_sub, d_comp_d_apply, ← hy, iCycles_d_apply, sub_zero] at h
    exact h
  let z := (Q.chainComplex Zₘ).moduleCatCyclesMk
    (π.f 2 P.standardFundamentalChain) 1 (by simp) hcyc
  have hz : (Q.chainComplex Zₘ).iCycles 2 z = π.f 2 P.standardFundamentalChain :=
    iCycles_moduleCatCyclesMk ..
  refine ⟨z, hz, ?_⟩
  rw [← hyClass]
  apply ((Q.chainComplex Zₘ).moduleCat_homologyπ_eq_iff (n := 2) (m := 3) (by simp) z y).mpr
  refine ⟨π.f 3 c, ?_⟩
  rw [hz, hy, ← map_sub]
  exact hπ.symm

end JainFirst.Floer
