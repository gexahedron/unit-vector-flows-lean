module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationContinuity
public import JainFirst.Unconditional.DiscEquationContinuity.Generic

/-!
# Faithful background representatives without changing the retained section

A retained framed section specifies its jet background on the closed physical
strip, but its bounded extension outside that strip may have been chosen
independently at each neck. Such extensions need not form a norm-continuous
family. A canonical clamped extension can instead represent the same original
section: equality of the coefficient backgrounds on the open strip gives exact
equality in the original L4 target. This changes neither the chosen tube nor
the section, source, weight, frame or offset.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource ContinuationBreakingFrames

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Q B E H M Amb F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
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
  (g : ∀ q : Q, B →L[ℝ] StripW1p δ (W q).planes 4)

local notation "Jet" => F × (Point →L[ℝ] F)
local notation "Y" => StripLp (E := E) 4

/-- Replace only the bounded representative of the geometric background
in the Banach model. All original readers and the actual offset remain literal. -/
def equationParameterWithBackground (background : Q → Point →ᵇ Jet) (q : Q) :
    RestoredBanachParameter B Jet E :=
  (background q, (equationParameter W g q).2)

theorem equationParameterWithBackground_mem_domain
    (background : Q → Point →ᵇ Jet)
    (hBackground : ∀ q, background q ∈ boundedCompositionDomain A.domain)
    (q : Q) {x : B} (hx : g q x ∈ (W q).tube.region) :
    (equationParameterWithBackground W g background q, x) ∈
      restoredParameterDomain A.domain A.radius := by
  change spatialGluingParameterPair (background q)
    ((W q).tube.fullBoundedValue (g q x)) ∈
      boundedCompositionDomain (A.domain ×ˢ ball (0 : E) A.radius)
  apply spatialGluingParameterPair_mem_domain (hBackground q)
  rw [← (W q).tube_radius]
  rwa [(W q).tube.region_eq_fullBoundedValue_preimage] at hx

/-- Faithful physical representatives give exactly the same nonlinear
section in the full original target. Their values outside the open strip
need not agree. -/
theorem pulledSection_eq_banach_withBackground
    (background : Q → Point →ᵇ Jet)
    (hDomain : ∀ q, background q ∈ boundedCompositionDomain A.domain)
    (hExact : ∀ q z, z ∈ Floer.openStrip → background q z = (W q).background z)
    (q : Q) (x : B) (hx : g q x ∈ (W q).tube.region) :
    let hH := contDiffOn_fiberHadamardFactor A.domain_open isOpen_ball
      (convex_ball (0 : E) A.radius) (mem_ball_self A.radius_pos) A.zeroth_smooth
    pulledSection W g q x =
      restoredBanachEquation A.principal (fiberHadamardFactor A.zeroth)
        A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
        (equationParameterWithBackground W g background q, x) := by
  dsimp only
  let hH := contDiffOn_fiberHadamardFactor A.domain_open isOpen_ball
    (convex_ball (0 : E) A.radius) (mem_ball_self A.radius_pos) A.zeroth_smooth
  have hOriginal := JainFirst.Pairwise.NativeTrineRestoredEquation.equation_ae
    (fun p : RestoredBanachParameter B Jet E ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ p.2.2.1.1) (fun p ↦ p.2.2.1.2.1) (fun p ↦ p.2.2.1.2.2)
    (fun p ↦ p.2.2.2) A.principal (fiberHadamardFactor A.zeroth)
    A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
    (equationParameter W g q) x (equationParameter_mem_domain W g q hx)
  have hRepresentative := JainFirst.Pairwise.NativeTrineRestoredEquation.equation_ae
    (fun p : RestoredBanachParameter B Jet E ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ p.2.2.1.1) (fun p ↦ p.2.2.1.2.1) (fun p ↦ p.2.2.1.2.2)
    (fun p ↦ p.2.2.2) A.principal (fiberHadamardFactor A.zeroth)
    A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
    (equationParameterWithBackground W g background q) x
    (equationParameterWithBackground_mem_domain W g background hDomain q hx)
  rw [pulledSection_eq_banach W g q x hx]
  apply Lp.ext
  filter_upwards [hOriginal, hRepresentative, Floer.openStrip_ae] with z ho hr hz
  change restoredBanachEquation A.principal (fiberHadamardFactor A.zeroth)
      A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
      (equationParameter W g q, x) z =
    (W q).offset z + equationDsReader W g q x z +
    A.principal ((W q).background z, equationValueReader W g q x z)
      (equationDtReader W g q x z) +
    fiberHadamardFactor A.zeroth ((W q).background z, equationValueReader W g q x z)
      (equationD0Reader W g q x z) at ho
  change restoredBanachEquation A.principal (fiberHadamardFactor A.zeroth)
      A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
      (equationParameterWithBackground W g background q, x) z =
    (W q).offset z + equationDsReader W g q x z +
    A.principal (background q z, equationValueReader W g q x z)
      (equationDtReader W g q x z) +
    fiberHadamardFactor A.zeroth (background q z, equationValueReader W g q x z)
      (equationD0Reader W g q x z) at hr
  rw [ho, hr, hExact q z hz]

theorem continuousOn_equationParameterWithBackground [TopologicalSpace Q]
    (background : Q → Point →ᵇ Jet) (N : Set Q)
    (hBackground : ContinuousOn background N)
    (hValue : ContinuousOn (equationValueReader W g) N)
    (hRaw : ContinuousOn (equationRawReader W g) N)
    (hOffset : ContinuousOn (fun q ↦ (W q).offset) N) :
    ContinuousOn (equationParameterWithBackground W g background) N := by
  have hs : ContinuousOn (equationDsReader W g) N := continuousOn_const.clm_comp hRaw
  have ht : ContinuousOn (equationDtReader W g) N := continuousOn_const.clm_comp hRaw
  have h0 : ContinuousOn (equationD0Reader W g) N := continuousOn_const.clm_comp hRaw
  exact hBackground.prodMk (hValue.prodMk ((hs.prodMk (ht.prodMk h0)).prodMk hOffset))

/-- The same retained equation is uniformly C1 on a fixed closed ball
using any norm-continuous faithful background representative. No continuity
of independently chosen values outside the physical strip is assumed. -/
theorem exists_uniformC1_pulledSection_withBackground [TopologicalSpace Q]
    (background : Q → Point →ᵇ Jet)
    (hDomain : ∀ q, background q ∈ boundedCompositionDomain A.domain)
    (hExact : ∀ q z, z ∈ Floer.openStrip → background q z = (W q).background z)
    (hBackground : Continuous background)
    (hValue : Continuous (equationValueReader W g))
    (hRaw : Continuous (equationRawReader W g))
    (hOffset : Continuous (fun q ↦ (W q).offset)) (q₀ : Q) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set Q), IsOpen N ∧ q₀ ∈ N ∧
      (∀ q ∈ N, MapsTo (g q) (closedBall (0 : B) ρ) (W q).tube.region) ∧
      (∀ q ∈ N, ∀ x ∈ closedBall (0 : B) ρ,
        ContDiffAt ℝ ∞ (pulledSection W g q) x) ∧
      UniformStateC1OnClosedBall (pulledSection W g) N ρ := by
  let p := equationParameterWithBackground W g background
  have hp : Continuous p := continuousOn_univ.mp
    (continuousOn_equationParameterWithBackground W g background univ
      hBackground.continuousOn hValue.continuousOn hRaw.continuousOn hOffset.continuousOn)
  let hH := contDiffOn_fiberHadamardFactor A.domain_open isOpen_ball
    (convex_ball (0 : E) A.radius) (mem_ball_self A.radius_pos) A.zeroth_smooth
  have hp₀ : (p q₀, 0) ∈ restoredParameterDomain A.domain A.radius := by
    apply equationParameterWithBackground_mem_domain W g background hDomain q₀
    simpa only [map_zero] using (W q₀).tube.zero_mem_region
  obtain ⟨ρ₀, hρ₀, N₀, hN₀, hq₀, hRegion⟩ := exists_local_region_ball W g hValue q₀
  have hEq : ∀ q ∈ N₀, ∀ x ∈ ball (0 : B) ρ₀,
      (p q, x) ∈ restoredParameterDomain A.domain A.radius →
      pulledSection W g q x =
        restoredBanachEquation A.principal (fiberHadamardFactor A.zeroth)
          A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn (p q, x) := by
    intro q hq x hx _
    exact pulledSection_eq_banach_withBackground W g background hDomain hExact q x
      (hRegion q hq (ball_subset_closedBall hx))
  obtain ⟨r, hr, N, hN, hqN, hNN₀, hrρ₀, hSmooth, hC1⟩ :=
    DiscEquationContinuity.exists_uniformC1_of_restoredModel A.domain_open
      A.principal_smooth hH p q₀ N₀ ρ₀ hρ₀ hN₀ hq₀ hp.continuousOn hp₀
      (pulledSection W g) hEq
  have hHalf : closedBall (0 : B) (r / 2) ⊆ ball (0 : B) r :=
    closedBall_subset_ball (half_lt_self hr)
  refine ⟨r / 2, half_pos hr, N, hN, hqN, ?_, ?_, ?_⟩
  · intro q hq x hx
    exact hRegion q (hNN₀ hq)
      (ball_subset_closedBall (ball_subset_ball hrρ₀ (hHalf hx)))
  · exact fun q hq x hx ↦ hSmooth q hq x (hHalf hx)
  · intro q hq e he
    exact (hC1 q hq e he).mono fun q' hq' x hx ↦ hq' x (hHalf hx)

end JainFirst.Unconditional.ContinuationEquationContinuity
