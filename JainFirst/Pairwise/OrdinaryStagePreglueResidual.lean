module

public import JainFirst.Pairwise.OrdinaryStagePreglueTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.Floer.Strip

/-!
# Original-weight physical error of the ordinary-stage preglue

For every retained ordinary-stage datum and matching native pair this
constructs the literal compactified preglue and its actual residual in the
original positive growing weight. The rate is strictly greater than that
same weight. The common middle-chord chart and its round coordinate ball
are fixed before the strips, and every estimate is fixed before neck length.

The error is measured in the actual stationary tube frame on the neck and
is zero outside the neck. The theorem does not identify a separately defined
restored-offset completed section or supply the full splice right inverse.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "M" => (D → UnitSphere)
local notation "W" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "J₀" => potentialProductStructure D
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL)

/-- The literal native preglue, its entire exterior data, its actual neck
equation and an exponentially small weighted physical residual, for every
matching pair at the unchanged positive selected weight. -/
theorem exists_weightedPhysicalPreglue {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : HeightStage G s)
    (input middle output : mixedStageChord G (P.data s) s)
    (c : ChartAt G φ P s middle) :
    ∃ κ > (0 : ℝ), δ < κ ∧ ∃ r > (0 : ℝ),
      closedBall (0 : W) r ⊆ c.chart.target ∧
      ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ C > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ (m : C(Square, M)) (e : StripLp (E := W) 4),
        let η := chordFlowChartPreglueCoordinate (P.data s) hσ u v c.chart R
        let J := (J₀).chartPushforward c.chart.toOpenPartialHomeomorph
        PhysicalPreglue G φ P c u v R m ∧
        ContDiffOn ℝ ∞ η chordPreglueBuffer ∧
        MapsTo η chordPreglueBuffer (ball 0 r) ∧
        (∀ z ∈ chordPreglueBuffer,
          stripMap m z = chordFlowChartTube (P.data s) c.chart (z.2, η z)) ∧
        (∀ z ∈ chordPreglueWindow,
          ‖η z‖ + ‖fderiv ℝ η z‖ ≤ C * Real.exp (-(κ * R))) ∧
        (∀ z ∈ chordPreglueWindow,
          ‖fderiv ℝ (chartPreglueJetMap J) (η z, fderiv ℝ η z (1, 0),
              fderiv ℝ η z (0, 1)) -
            fderiv ℝ (chartPreglueJetMap J) (0, 0, 0)‖ ≤ C * Real.exp (-(κ * R))) ∧
        ‖e‖ ≤ C * Real.exp (-(κ * R)) ∧
        ∃ hTarget : MapsTo η chordPreglueWindow c.chart.target,
          (e : Point → W) =ᵐ[μ] fun z ↦
            if hz : z ∈ chordPreglueWindow then
              Real.exp (δ * |z.1|) •
                chordFlowChartTubeFrame (P.data s) (hσ).isNondegenerate c.chart z.2 (η z)
                  (hTarget hz) (stripResidual (P.data s) m z)
            else 0 := by
  obtain ⟨κ, hκ, hδκ, hTails⟩ := exists_matchingTailC1 G φ P hw hs input middle output c
  obtain ⟨r, hr, hBall, hRoundBall⟩ := exists_round_ball G φ P hs middle c
  refine ⟨κ, hκ, hδκ, r, hr, hBall, fun u v ↦ ?_⟩
  obtain ⟨K, hK, hU, hV⟩ := hTails u v
  obtain ⟨B, hB, hSize⟩ := eventually_chordFlowPreglue_coordinate_neck_C1_le_exp
    (I := Iₛ) (P.data s) hσ u v c.chart hκ hK hU hV
  let J := (J₀).chartPushforward c.chart.toOpenPartialHomeomorph
  let η := chordFlowChartPreglueCoordinate (P.data s) hσ u v c.chart
  have hJ : ContDiffOn ℝ ∞ J c.chart.target := contDiffOn_partialChartStructure J₀ c.chart
  have hZero : (0 : W) ∈ c.chart.target := c.center_zero ▸ c.chart.map_source c.center_mem
  have hJ0 : ContDiffAt ℝ 1 J 0 :=
    (hJ.of_le (by simp)).contDiffAt (c.chart.open_target.mem_nhds hZero)
  obtain ⟨D₁, hD₁, hLin⟩ := Native.BlockG2.neckCoefficient_of_C1_size J hJ0 η hB hκ hSize
  obtain ⟨N, hN⟩ :=
    (isCompact_closedBall (0 : W) r).exists_bound_of_continuousOn (hJ.continuousOn.mono hBall)
  let K₀ := max N 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  let D₀ := Real.exp δ * ((1 + K₀) * B) * (2 : ℝ) ^ (1 / 4 : ℝ)
  let C := max B (max D₁ D₀)
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_physicalPreglue G φ P c u v,
    eventually_chordFlowPreglue_coordinate_buffer (P.data s) hσ u v c.chart
      c.center_mem c.center_zero hr, hSize, hLin] with R hm hBuffer hSizeR hLinR
  obtain ⟨m, hm⟩ := hm
  have hMap := hm.1
  have hSub : chordPreglueWindow ⊆ chordPreglueBuffer := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, Ioo_subset_Icc_self hz.2⟩
  have hT : MapsTo (η R) chordPreglueWindow c.chart.target :=
    fun z hz ↦ hBall (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)
  have hEta := chordFlowPreglue_coordinate_smoothOn_buffer (P.data s) hσ u v c.chart R
    (fun z hz ↦ ⟨(hBuffer z hz).1, (hBuffer z hz).2.1⟩)
  obtain ⟨e, he, heNorm⟩ := exists_weightedChartPreglueResidual_L4 J (η R) δ hw.1.le
    hJ.continuousOn hT hEta hK₀ hB.le
    (fun z hz ↦ (hN _ (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)).trans (le_max_left _ _))
    hSizeR
  have hPhys (z : Point) (hz : z ∈ chordPreglueBuffer) :
      stripMap m z = chordFlowChartTube (P.data s) c.chart (z.2, η R z) :=
    (hMap (show z ∈ Floer.closedStrip from hz.2)).trans
      (chordFlowPreglue_eq_tube_of_buffer (P.data s) hσ u v c.chart R
        (hBuffer z hz).1 (hBuffer z hz).2.1)
  have hR (z : Point) (hz : z ∈ chordPreglueWindow) :
      chordFlowChartTubeFrame (P.data s) (hσ).isNondegenerate c.chart z.2 (η R z) (hT hz)
        (stripResidual (P.data s) m z) =
          chartPreglueJetMap J (η R z, fderiv ℝ (η R) z (1, 0), fderiv ℝ (η R) z (0, 1)) :=
    chordFlowPreglue_neckResidual (P.data s) hσ u v c.chart R m hMap
      (fun w hw ↦ ⟨(hBuffer w hw).1, (hBuffer w hw).2.1,
        hBall (ball_subset_closedBall (hBuffer w hw).2.2)⟩)
      hz (hT hz) J₀
      (hRoundBall z.2 (Ioo_subset_Icc_self hz.2) (η R z)
        (ball_subset_closedBall (hBuffer z (hSub hz)).2.2))
  refine ⟨m, e, hm, hEta, fun z hz ↦ (hBuffer z hz).2.2, hPhys, ?_, ?_, ?_, hT, ?_⟩
  · intro z hz
    exact (hSizeR z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · intro z hz
    have hD : DifferentiableAt ℝ J (η R z) :=
      (hJ.contDiffAt (c.chart.open_target.mem_nhds (hT hz))).differentiableAt (by simp)
    rw [(hasFDerivAt_chartPreglueJetMap J (w := (η R z, fderiv ℝ (η R) z (1, 0),
      fderiv ℝ (η R) z (0, 1))) hD).fderiv,
      (hasFDerivAt_chartPreglueJetMap J (w := (0, 0, 0)) hJ0.differentiableAt_one).fderiv]
    have hZ : StripGluing.quasilinearJetCoefficient (J 0) (fderiv ℝ J 0) 0 0 =
        StripGluing.quasilinearJetCoefficient (J 0) 0 0 0 := by
      apply ContinuousLinearMap.ext
      intro w
      simp only [StripGluing.quasilinearJetCoefficient_apply, map_zero, zero_apply, add_zero]
    change ‖StripGluing.quasilinearJetCoefficient (J (η R z)) (fderiv ℝ J (η R z)) 0
      (fderiv ℝ (η R) z (0, 1)) - StripGluing.quasilinearJetCoefficient (J 0) (fderiv ℝ J 0) 0 0‖ ≤ _
    rw [hZ]
    exact (hLinR z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_left D₁ D₀).trans (le_max_right B (max D₁ D₀))) (Real.exp_nonneg _))
  · exact heNorm.trans (mul_le_mul_of_nonneg_right
      ((le_max_right D₁ D₀).trans (le_max_right B (max D₁ D₀))) (Real.exp_nonneg _))
  filter_upwards [he] with z hz
  rw [hz, weightedChartPreglueResidual]
  by_cases h : z ∈ chordPreglueWindow
  · rw [indicator_of_mem h, dite_eq_left h, hR z h]
  · rw [indicator_of_notMem h, dite_eq_right h]

end JainFirst.Pairwise.OrdinaryStagePreglue
