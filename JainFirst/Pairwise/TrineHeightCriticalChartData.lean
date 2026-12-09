module

public import JainFirst.StripChartUniformCoercivity
public import JainFirst.Floer.ScaledStripData
public import JainFirst.CompactnessG3cBoundaryChartRemoval
import all JainFirst.CompactnessG3cBoundaryChartRemoval
import all JainFirst.Floer.V4.PairExistence.ChordEndCoordinates
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Adapted charts for the actual time-dependent boundary equation

The chart is constructed from the labelled Lagrangian and the actual frozen
boundary structure. Both source and target radii, fixed taming form and
coercivity for the original coordinate area are conclusions.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

local notation "V" => BoundaryCoordinates (finrank ℝ F)
local notation "Chart" => PartialDiffeomorph I 𝓘(ℝ, V) M V ∞

/-- The upper-side convention is complex-linear and reverses the real axis. -/
@[expose] def actualBoundaryChartCoefficient (D : StripData form) (upper : Bool)
    (ψ : Chart) (q : ℂ × V) : V →L[ℝ] V :=
  chordEndChartStructure D.complexStructure ψ
    ((if upper then 1 - q.1.im else q.1.im), q.2)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- The coefficient is exactly the chart of the original frozen structure. -/
theorem actualBoundaryChartCoefficient_eq_frozen (D : StripData form)
    (upper : Bool) (ψ : Chart) (q : ℂ × V) :
    actualBoundaryChartCoefficient D upper ψ q =
      (D.complexStructure.freezeSmooth (if upper then 1 - q.1.im else q.1.im)).chartPushforward
        ψ.toOpenPartialHomeomorph q.2 := by
  unfold actualBoundaryChartCoefficient chordEndChartStructure SmoothAlmostComplexStructure.chartPushforward
  rw [D.freezeSmooth_endomorphism]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- Joint smoothness includes the physical time dependence. -/
theorem contDiffOn_actualBoundaryChartCoefficient (D : StripData form)
    (upper : Bool) (ψ : Chart) :
    ContDiffOn ℝ ∞ (actualBoundaryChartCoefficient D upper ψ) (univ ×ˢ ψ.target) := by
  have ht : ContDiff ℝ ∞ (fun q : ℂ × V ↦
      ((if upper then 1 - q.1.im else q.1.im), q.2)) := by
    cases upper
    · exact (Complex.imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd
    · exact (contDiff_const.sub (Complex.imCLM.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  exact (contDiffOn_chordEndChartStructure D.complexStructure ψ).comp ht.contDiffOn
    (fun q hq ↦ ⟨mem_univ _, hq.2⟩)

/-- All analytic chart data are produced from the actual boundary geometry. -/
structure ActualBoundaryNeckChart (D : StripData form) (upper : Bool)
    (i : N → M) (p : N) where
  chart : Chart
  center_mem : i p ∈ chart.source
  centered : chart (i p) = 0
  labelled : ∀ ⦃x : M⦄, x ∈ chart.source →
    (chart x ∈ boundaryPlane (finrank ℝ F) ↔ x ∈ range i)
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  ball_target : closedBall 0 radius ⊆ chart.target
  standard_boundary : ∀ q ∈ (univ : Set ℂ) ×ˢ chart.target,
    q.1.im = 0 → q.2 ∈ boundaryPlane (finrank ℝ F) →
      actualBoundaryChartCoefficient D upper chart q = boundaryStandardComplex (finrank ℝ F)
  flat_form : SymplecticForm V
  flat_isotropic : ∀ v ∈ boundaryPlane (finrank ℝ F),
    ∀ w ∈ boundaryPlane (finrank ℝ F), flat_form v w = 0
  flat_tame : ∀ q ∈ closedBall (0 : ℂ) radius ×ˢ closedBall (0 : V) radius,
    ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ flat_form v (actualBoundaryChartCoefficient D upper chart q v)
  bound : ℝ
  one_le_bound : 1 ≤ bound
  coefficient_bound : ∀ q ∈ closedBall (0 : ℂ) radius ×ˢ closedBall (0 : V) radius,
    ‖actualBoundaryChartCoefficient D upper chart q‖ ≤ bound
  coercivity : ℝ
  coercivity_pos : 0 < coercivity
  actual_coercive : ∀ q ∈ closedBall (0 : ℂ) radius ×ˢ closedBall (0 : V) radius,
    0 ≤ q.1.im → ∀ v,
      coercivity * ‖v‖ ^ 2 ≤ boundaryChartForm form chart q.2
        ![v, actualBoundaryChartCoefficient D upper chart q v]

/-- An adapted chart with all uniform constants exists for every actual
boundary point. No confinement, coefficient or area estimate is supplied. -/
theorem exists_actualBoundaryNeckChart (D : StripData form) (upper : Bool)
    (hω : form.IsNondegenerate) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) (p : N) :
    Nonempty (ActualBoundaryNeckChart (F := F) D upper i p) := by
  obtain ⟨ψ, hp, hzero, hlabel, _, hstd⟩ :=
    exists_lagrangianBoundaryChart hω (D.freezeSmooth_tames (if upper then 1 else 0)) hL p
  let A := actualBoundaryChartCoefficient D upper ψ
  let L := boundaryPlane (finrank ℝ F)
  have htarget : (0 : V) ∈ ψ.target := hzero ▸ ψ.map_source hp
  have hs := contDiffOn_actualBoundaryChartCoefficient D upper ψ
  have hstd' (q : ℂ × V) (hq : q ∈ (univ : Set ℂ) ×ˢ ψ.target)
      (him : q.1.im = 0) (hLq : q.2 ∈ L) :
      A q = boundaryStandardComplex (finrank ℝ F) := by
    change actualBoundaryChartCoefficient D upper ψ q = _
    rw [actualBoundaryChartCoefficient_eq_frozen, him]
    simpa only [sub_zero] using hstd q.2 ⟨hq.2, hLq⟩
  have hA0 : A (0, 0) = boundaryStandardComplex (finrank ℝ F) :=
    hstd' (0, 0) ⟨mem_univ _, htarget⟩ rfl L.zero_mem
  have hW : IsOpen ((univ : Set ℂ) ×ˢ ψ.target) := isOpen_univ.prod ψ.open_target
  have hcont : ContinuousAt (fun q : ℂ × V ↦ ‖A q - boundaryStandardComplex (finrank ℝ F)‖) (0, 0) :=
    ((hs.continuousOn.continuousAt (hW.mem_nhds ⟨mem_univ _, htarget⟩)).sub continuousAt_const).norm
  have hnear : (univ : Set ℂ) ×ˢ ψ.target ∩
      {q : ℂ × V | ‖A q - boundaryStandardComplex (finrank ℝ F)‖ < (1 / 2 : ℝ)} ∈ 𝓝 (0, 0) :=
    inter_mem (hW.mem_nhds ⟨mem_univ _, htarget⟩)
      (hcont.tendsto.eventually (gt_mem_nhds (by simp [hA0])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let ρ := min r 1 / 2
  have hρ : 0 < ρ := half_pos (lt_min hr zero_lt_one)
  have hρr : ρ < r := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_left _ _)
  have hρ1 : ρ < 1 := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_right _ _)
  have hprod (q : ℂ × V) (hq : q ∈ closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : V) ρ) :
      q ∈ (univ : Set ℂ) ×ˢ ψ.target ∧ ‖A q - boundaryStandardComplex (finrank ℝ F)‖ < (1 / 2 : ℝ) := by
    apply hball
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt hq.1 hρr) (lt_of_le_of_lt hq.2 hρr)
  have hKψ : closedBall (0 : V) ρ ⊆ ψ.target := fun y hy ↦
    (hprod (0, y) ⟨mem_closedBall_self hρ.le, hy⟩).1.2
  obtain ⟨Ω, hΩ⟩ := exists_boundaryCoordinateForm (finrank ℝ F)
  have hΩL (v : V) (hv : v ∈ L) (w : V) (hw : w ∈ L) : Ω v w = 0 := by
    rw [hΩ, real_inner_comm]
    exact inner_boundaryStandardComplex hw hv
  have hcompact : IsCompact (closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : V) ρ) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn
    (hs.continuousOn.mono (fun q hq ↦ (hprod q hq).1))
  obtain ⟨c, hc, hcoerce⟩ := exists_stripChart_uniform_taming D ψ
    (isCompact_closedBall (0 : V) ρ) hKψ
  refine ⟨{
    chart := ψ
    center_mem := hp
    centered := hzero
    labelled := fun {_} hx ↦ hlabel hx
    radius := ρ
    radius_pos := hρ
    radius_lt_one := hρ1
    ball_target := hKψ
    standard_boundary := hstd'
    flat_form := Ω
    flat_isotropic := hΩL
    flat_tame := fun q hq v ↦ boundaryCoordinate_uniform_tame hΩ (hprod q hq).2.le v
    bound := max 1 B
    one_le_bound := le_max_left _ _
    coefficient_bound := fun q hq ↦ (hB q hq).trans (le_max_right _ _)
    coercivity := c
    coercivity_pos := hc
    actual_coercive := ?_ }⟩
  intro q hq him v
  have hi : q.1.im ≤ 1 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      ((mem_closedBall_zero_iff.mp hq.1).trans hρ1.le)
  apply hcoerce (if upper then 1 - q.1.im else q.1.im) _ q.2 hq.2 v
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨him, hi⟩
  · exact ⟨by linarith, by linarith⟩

end JainFirst.StripCompactness
