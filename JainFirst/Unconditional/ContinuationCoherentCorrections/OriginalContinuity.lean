module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity
public import JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity

/-!
# Neck continuity for the newly constructed original continuation zeros

This consumer joins the two original geometric inputs: the retained
equation-continuity certificate and the exact physical one-phase slices.
It applies to the actual `FramedSectionAt` family for either breaking sign,
including the compact and moving target models of the paper.  The zeros
and inverse maps remain those selected by the preceding Newton construction.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {Aidx E H M Amb F : Type} [TopologicalSpace Aidx]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : Aidx → C(Square, M)}
  (W : ∀ q : Aidx,
    FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))
  {a : Aidx} (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) a)

/-- Continuity of the same original slice zeros on a later-neck and
phase-continuity neighbourhood.  Its hypotheses contain no zero-family
continuity or inverse-family continuity assumption. -/
theorem continuousAt_original_correction (hδ : 0 ≤ δ)
    (hOriginal : HasLocalGaugeNativeC1 W G hδ)
    {P : Type*} [TopologicalSpace P] {p₀ : P}
    (j : P → G.neighborhood) (hj : Continuous j)
    (Q : ∀ p : P, StripLp (E := E) 4 →L[ℝ] StripW1p δ (W (j p).val).planes 4)
    (phase : ∀ p : P, StripW1p δ (W (j p).val).planes 4 →L[ℝ] ℝ)
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDQ : ∀ p, (fderiv ℝ (W (j p).val).sectionMap 0).comp (Q p) =
      ContinuousLinearMap.id ℝ _)
    (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p,
      ∀ u ∈ closedBall (0 : StripW1p δ (W (j p).val).planes 4) r,
      ∀ v ∈ closedBall (0 : StripW1p δ (W (j p).val).planes 4) r,
      ‖remainder (W (j p).val).sectionMap (fderiv ℝ (W (j p).val).sectionMap 0) u -
          remainder (W (j p).val).sectionMap (fderiv ℝ (W (j p).val).sectionMap 0) v‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    (hsmall : 4 * B * C * r ≤ 1)
    (hRange : ∀ p, (Q p).range = (phase p).ker)
    (hPhase : ContinuousAt (fun p ↦ (phase p).comp
      ((G.gauge (j p)).sourceEquiv δ hδ 4).toContinuousLinearMap) p₀)
    (hPhase_ne : phase p₀ ≠ 0)
    (x : ∀ p : P, StripW1p δ (W (j p).val).planes 4)
    (hx : ∀ p, x p ∈ closedBall (0 : StripW1p δ (W (j p).val).planes 4) r ∧
      phase p (x p) = 0 ∧ (W (j p).val).sectionMap (x p) = 0)
    (hregional : ∀ p, x p ∈ (W (j p).val).tube.region)
    (hx₀ : ‖x p₀‖ < r) :
    ContinuousAt
      (fun p ↦ ((G.gauge (j p)).sourceEquiv δ hδ 4).symm (x p)) p₀ := by
  apply continuousAt_sourceGauge_zero G hδ j hj
    (fun p ↦ (W (j p).val).sectionMap)
    (fun p ↦ fderiv ℝ (W (j p).val).sectionMap 0)
    Q phase hB hC hDQ hQ hquadratic hsmall hRange hPhase hPhase_ne x hx hx₀
  let x₀ := ((G.gauge (j p₀)).sourceEquiv δ hδ 4).symm (x p₀)
  have hxRegion : (G.gauge (j p₀)).sourceEquiv δ hδ 4 x₀ ∈
      (W (j p₀).val).tube.region := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hregional p₀
  have hEquation := continuousAt_gaugePulledSection_of_original_contract W G hδ
    hOriginal (j p₀) x₀ hxRegion
  have hParameter : Continuous
      (fun q : P × StripW1p δ (W a).planes 4 ↦ (j q.1, q.2)) :=
    (hj.comp continuous_fst).prodMk continuous_snd
  exact ContinuousAt.comp
    (f := fun q : P × StripW1p δ (W a).planes 4 ↦ (j q.1, q.2))
    (x := (p₀, x₀)) hEquation hParameter.continuousAt

/-- Restriction to the original open phase-continuity neighbourhood gives
continuity of the carried corrections throughout that neighbourhood.  In
particular this is the local neck-continuity clause of the coherent family. -/
theorem continuous_original_corrections (hδ : 0 ≤ δ)
    (hOriginal : HasLocalGaugeNativeC1 W G hδ)
    {P : Type*} [TopologicalSpace P]
    (j : P → G.neighborhood) (hj : Continuous j)
    (Q : ∀ p : P, StripLp (E := E) 4 →L[ℝ] StripW1p δ (W (j p).val).planes 4)
    (phase : ∀ p : P, StripW1p δ (W (j p).val).planes 4 →L[ℝ] ℝ)
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDQ : ∀ p, (fderiv ℝ (W (j p).val).sectionMap 0).comp (Q p) =
      ContinuousLinearMap.id ℝ _)
    (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p,
      ∀ u ∈ closedBall (0 : StripW1p δ (W (j p).val).planes 4) r,
      ∀ v ∈ closedBall (0 : StripW1p δ (W (j p).val).planes 4) r,
      ‖remainder (W (j p).val).sectionMap (fderiv ℝ (W (j p).val).sectionMap 0) u -
          remainder (W (j p).val).sectionMap (fderiv ℝ (W (j p).val).sectionMap 0) v‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    (hsmall : 4 * B * C * r ≤ 1)
    (hRange : ∀ p, (Q p).range = (phase p).ker)
    (hPhase : Continuous (fun p ↦ (phase p).comp
      ((G.gauge (j p)).sourceEquiv δ hδ 4).toContinuousLinearMap))
    (hPhase_ne : ∀ p, phase p ≠ 0)
    (x : ∀ p : P, StripW1p δ (W (j p).val).planes 4)
    (hx : ∀ p, x p ∈ closedBall (0 : StripW1p δ (W (j p).val).planes 4) r ∧
      phase p (x p) = 0 ∧ (W (j p).val).sectionMap (x p) = 0)
    (hregional : ∀ p, x p ∈ (W (j p).val).tube.region)
    (hInterior : ∀ p, ‖x p‖ < r) :
    Continuous (fun p ↦ ((G.gauge (j p)).sourceEquiv δ hδ 4).symm (x p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact continuousAt_original_correction W G hδ hOriginal j hj Q phase
    hB hC hDQ hQ hquadratic hsmall hRange hPhase.continuousAt (hPhase_ne p)
    x hx hregional (hInterior p)

end JainFirst.Unconditional.ContinuationCoherentCorrections
