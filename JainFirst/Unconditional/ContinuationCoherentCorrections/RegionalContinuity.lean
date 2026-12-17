module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationNativeContinuity

/-!
# Continuation equation continuity at the actual correction

This adapter consumes the original equation-continuity predecessor, retaining
its physical background, original offset, source gauge, and nonlinear section.
It proves joint continuity at every state of the original coordinate region.
In particular, a constructed small correction need not fit an unrelated
origin-centred ball whose radius could depend on the base neck.

The upstream dependency is the exact `ce64be11f681e2d7f4a14d503af8c8fc723df174`
equation-continuity source package (PR 134).  This adapter neither reconstructs
that package nor assumes continuity of an independently extended background.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {Q E H M Amb F : Type} [TopologicalSpace Q]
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
  {A : FixedCoefficients incl F} {centre : Q → C(Square, M)}
  (W : ∀ q : Q, FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))

section Model

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  (g : ∀ q : Q, B →L[ℝ] StripW1p δ (W q).planes 4)

local notation "Jet" => F × (Point →L[ℝ] F)

/-- Faithful physical representatives and the original readers give joint
continuity at every original regional state, without a new small-ball input. -/
theorem continuousAt_pulledSection_withBackground
    (background : Q → Point →ᵇ Jet)
    (hDomain : ∀ q, background q ∈ boundedCompositionDomain A.domain)
    (hExact : ∀ q z, z ∈ Floer.openStrip → background q z = (W q).background z)
    (hBackground : Continuous background)
    (hValue : Continuous (equationValueReader W g))
    (hRaw : Continuous (equationRawReader W g))
    (hOffset : Continuous (fun q ↦ (W q).offset))
    (q₀ : Q) (x₀ : B) (hx₀ : g q₀ x₀ ∈ (W q₀).tube.region) :
    ContinuousAt (fun q : Q × B ↦ pulledSection W g q.1 q.2) (q₀, x₀) := by
  let p := equationParameterWithBackground W g background
  have hp : Continuous p := continuousOn_univ.mp
    (continuousOn_equationParameterWithBackground W g background univ
      hBackground.continuousOn hValue.continuousOn hRaw.continuousOn hOffset.continuousOn)
  let hH := contDiffOn_fiberHadamardFactor A.domain_open isOpen_ball
    (convex_ball (0 : E) A.radius) (mem_ball_self A.radius_pos) A.zeroth_smooth
  have hDomain₀ : (p q₀, x₀) ∈ restoredParameterDomain A.domain A.radius :=
    equationParameterWithBackground_mem_domain W g background hDomain q₀ hx₀
  have hModel := (contDiffOn_restoredBanachEquation (X := B)
    A.domain_open A.principal_smooth hH).continuousOn.continuousAt
      ((isOpen_restoredParameterDomain A.domain_open A.radius).mem_nhds hDomain₀)
  have hParam : Continuous (fun q : Q × B ↦ (p q.1, q.2)) :=
    (hp.comp continuous_fst).prodMk continuous_snd
  have hComposite := ContinuousAt.comp
    (f := fun q : Q × B ↦ (p q.1, q.2)) (x := (q₀, x₀))
    hModel hParam.continuousAt
  have hValues : Continuous (fun q : Q × B ↦ equationValueReader W g q.1 q.2) :=
    (hValue.comp continuous_fst).clm_apply continuous_snd
  have hValue₀ : ‖equationValueReader W g q₀ x₀‖ < A.radius := by
    rw [(W q₀).tube.region_eq_fullBoundedValue_preimage, mem_preimage,
      mem_ball_zero_iff, (W q₀).tube_radius] at hx₀
    exact hx₀
  have hRegional : ∀ᶠ q : Q × B in 𝓝 (q₀, x₀),
      g q.1 q.2 ∈ (W q.1).tube.region := by
    filter_upwards [hValues.norm.continuousAt.eventually (gt_mem_nhds hValue₀)] with q hq
    rw [(W q.1).tube.region_eq_fullBoundedValue_preimage, mem_preimage,
      mem_ball_zero_iff, (W q.1).tube_radius]
    exact hq
  exact hComposite.congr (hRegional.mono fun q hq ↦
    (pulledSection_eq_banach_withBackground W g background hDomain hExact q.1 q.2 hq).symm)

end Model

section Gauge

variable {q₀ : Q}
  (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) q₀)

/-- Original source gauges and the retained physical background/offset
certificates give joint continuity at any of their regional points. -/
theorem continuousAt_gaugePulledSection_regional (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground W))
    (hOffset : Continuous (fun q ↦ (W q).offset))
    (q : G.neighborhood) (x : StripW1p δ (W q₀).planes 4)
    (hx : (G.gauge q).sourceEquiv δ hδ 4 x ∈ (W q.val).tube.region) :
    ContinuousAt (fun z : G.neighborhood × StripW1p δ (W q₀).planes 4 ↦
      gaugePulledSection W G hδ z.1 z.2) (q, x) := by
  let W' := fun r : G.neighborhood ↦ W r.val
  let g := fun r : G.neighborhood ↦ ((G.gauge r).sourceEquiv δ hδ 4).toContinuousLinearMap
  have hValue : Continuous (equationValueReader W' g) :=
    continuous_actualSourceGaugeValues G (W q₀).tube hδ (fun r ↦ (W r.val).tube)
  have hRaw : Continuous (equationRawReader W' g) :=
    continuous_actualSourceGaugeRaw G hδ
  have hBg : Continuous (equationJetBackground W') := hBackground.comp continuous_subtype_val
  have hOff : Continuous (fun r : G.neighborhood ↦ (W' r).offset) :=
    hOffset.comp continuous_subtype_val
  exact continuousAt_pulledSection_withBackground W' g (equationJetBackground W')
    (equationJetBackground_mem_domain W')
    (fun r _ hz ↦ equationJetBackground_closedStrip W' r (Ioo_subset_Icc_self hz))
    hBg hValue hRaw hOff q x hx

/-- The original equation-continuity predecessor already retains the two
certificates needed at the actual correction.  Its auxiliary radius is not
used to replace the radius of the Newton family. -/
theorem continuousAt_gaugePulledSection_of_original_contract (hδ : 0 ≤ δ)
    (hOriginal : HasLocalGaugeNativeC1 W G hδ)
    (q : G.neighborhood) (x : StripW1p δ (W q₀).planes 4)
    (hx : (G.gauge q).sourceEquiv δ hδ 4 x ∈ (W q.val).tube.region) :
    ContinuousAt (fun z : G.neighborhood × StripW1p δ (W q₀).planes 4 ↦
      gaugePulledSection W G hδ z.1 z.2) (q, x) :=
  continuousAt_gaugePulledSection_regional W G hδ hOriginal.1 hOriginal.2.1 q x hx

/-- At the base neck the original source gauge is the identity, so the
only state condition is membership in the original retained tube region. -/
theorem continuousAt_gaugePulledSection_at_base (hδ : 0 ≤ δ)
    (hOriginal : HasLocalGaugeNativeC1 W G hδ)
    (x : StripW1p δ (W q₀).planes 4) (hx : x ∈ (W q₀).tube.region) :
    ContinuousAt (fun z : G.neighborhood × StripW1p δ (W q₀).planes 4 ↦
      gaugePulledSection W G hδ z.1 z.2) (⟨q₀, G.base_mem⟩, x) := by
  apply continuousAt_gaugePulledSection_of_original_contract W G hδ hOriginal
  rwa [G.sourceEquiv_base δ hδ 4]

end Gauge

end JainFirst.Unconditional.ContinuationCoherentCorrections
