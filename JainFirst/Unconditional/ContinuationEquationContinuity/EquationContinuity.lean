module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationModel

/-!
# Uniform C1 continuity of the same retained continuation section

This reduction uses norm continuity of the actual background, pulled weighted
raw-jet and value readers, and original offset. It constructs one fixed closed
source ball and proves continuity of the entire literal nonlinear equation and
its actual Frechet derivative, uniformly on that ball. The geometric frame and
offset producers must establish these concrete input continuities for the
original retained family; they are not replaced by a section-continuity axiom.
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

section Uniform

variable {Q B Y : Type} [TopologicalSpace Q]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform parameter convergence of values and full state derivatives
on one fixed closed source ball, including its boundary. -/
def UniformStateC1OnClosedBall (F : Q → B → Y) (N : Set Q) (ρ : ℝ) : Prop :=
  ∀ q₀ ∈ N, ∀ e > (0 : ℝ), ∀ᶠ q in 𝓝[N] q₀,
    ∀ x ∈ closedBall (0 : B) ρ,
      dist (F q x) (F q₀ x) < e ∧
        dist (fderiv ℝ (F q) x) (fderiv ℝ (F q₀) x) < e

theorem UniformStateC1OnClosedBall.continuousOn_zero
    {F : Q → B → Y} {N : Set Q} {ρ : ℝ}
    (h : UniformStateC1OnClosedBall F N ρ) (hρ : 0 ≤ ρ) :
    ContinuousOn (fun q ↦ F q 0) N := by
  intro q₀ hq₀
  apply Metric.tendsto_nhds.2
  intro e he
  exact (h q₀ hq₀ e he).mono fun _ he' ↦ (he' 0 (mem_closedBall_self hρ)).1

theorem UniformStateC1OnClosedBall.continuousOn_fderiv_zero
    {F : Q → B → Y} {N : Set Q} {ρ : ℝ}
    (h : UniformStateC1OnClosedBall F N ρ) (hρ : 0 ≤ ρ) :
    ContinuousOn (fun q ↦ fderiv ℝ (F q) (0 : B)) N := by
  intro q₀ hq₀
  apply Metric.tendsto_nhds.2
  intro e he
  exact (h q₀ hq₀ e he).mono fun _ he' ↦ (he' 0 (mem_closedBall_self hρ)).2

end Uniform

section Framed

variable {Q B E H M Amb F : Type} [TopologicalSpace Q]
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

/-- The operator-norm continuity of the actual value reader gives one
fixed closed ball in every nearby original coordinate region. -/
theorem exists_local_region_ball
    (hValue : Continuous (equationValueReader W g)) (q₀ : Q) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set Q), IsOpen N ∧ q₀ ∈ N ∧
      ∀ q ∈ N, MapsTo (g q) (closedBall (0 : B) ρ) (W q).tube.region := by
  obtain ⟨N, hN, hq₀, ρ, hρ, hBall⟩ :=
    JainFirst.Pairwise.NativeTrineRestoredEquation.exists_local_common_ball
      (equationValueReader W g) (equationValueReader W g)
      hValue hValue q₀ A.radius_pos A.radius_pos
  refine ⟨ρ, hρ, N, hN, hq₀, ?_⟩
  intro q hq x hx
  rw [(W q).tube.region_eq_fullBoundedValue_preimage]
  change (W q).tube.fullBoundedValue (g q x) ∈ ball (0 : Point →ᵇ E) (W q).tube.radius
  rw [mem_ball, dist_zero_right, (W q).tube_radius]
  exact (hBall q hq x hx).1

/-- The original nonlinear section is continuously C1 in the parameter,
uniformly on one closed ball of the fixed source. All geometric input is
expressed through the original readers, background and offset. In particular
the full derivative is derived from the exact nonlinear model identity. -/
theorem exists_uniformC1_pulledSection
    (hBackground : Continuous (fun q ↦ (W q).background))
    (hValue : Continuous (equationValueReader W g))
    (hRaw : Continuous (equationRawReader W g))
    (hOffset : Continuous (fun q ↦ (W q).offset)) (q₀ : Q) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set Q), IsOpen N ∧ q₀ ∈ N ∧
      (∀ q ∈ N, MapsTo (g q) (closedBall (0 : B) ρ) (W q).tube.region) ∧
      (∀ q ∈ N, ∀ x ∈ closedBall (0 : B) ρ,
        ContDiffAt ℝ ∞ (pulledSection W g q) x) ∧
      UniformStateC1OnClosedBall (pulledSection W g) N ρ := by
  let p := equationParameter W g
  have hp : Continuous p := continuousOn_univ.mp
    (continuousOn_equationParameter W g univ hBackground.continuousOn
      hValue.continuousOn hRaw.continuousOn hOffset.continuousOn)
  let hH := contDiffOn_fiberHadamardFactor A.domain_open isOpen_ball
    (convex_ball (0 : E) A.radius) (mem_ball_self A.radius_pos) A.zeroth_smooth
  let L : RestoredBanachParameter B Jet E × B → Y :=
    restoredBanachEquation A.principal (fiberHadamardFactor A.zeroth)
      A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
  have hp₀ : (p q₀, 0) ∈ restoredParameterDomain A.domain A.radius := by
    apply equationParameter_mem_domain W g q₀
    simpa only [map_zero] using (W q₀).tube.zero_mem_region
  obtain ⟨η, hη, hProd, hMod⟩ :=
    exists_uniform_restoredBanachEquation A.domain_open A.principal_smooth hH (p q₀) hp₀
  obtain ⟨ρ₀, hρ₀, N₀, hN₀, hq₀, hRegion⟩ := exists_local_region_ball W g hValue q₀
  let N := N₀ ∩ p ⁻¹' ball (p q₀) η
  have hN : IsOpen N := hN₀.inter (isOpen_ball.preimage hp)
  have hBase : q₀ ∈ N := ⟨hq₀, mem_ball_self hη⟩
  let β := min ρ₀ η
  have hβ : 0 < β := lt_min hρ₀ hη
  let ρ := β / 2
  have hρ : 0 < ρ := half_pos hβ
  have hClosed : closedBall (0 : B) ρ ⊆ ball (0 : B) β :=
    closedBall_subset_ball (half_lt_self hβ)
  have hSmall {x : B} (hx : x ∈ ball (0 : B) β) : x ∈ ball (0 : B) η :=
    ball_subset_ball (min_le_right ρ₀ η) hx
  have hActual {q : Q} (hq : q ∈ N) {x : B} (hx : x ∈ ball (0 : B) β) :
      g q x ∈ (W q).tube.region :=
    hRegion q hq.1 (ball_subset_closedBall (ball_subset_ball (min_le_left ρ₀ η) hx))
  have hEq {q : Q} (hq : q ∈ N) :
      EqOn (pulledSection W g q) (fun x ↦ L (p q, x)) (ball (0 : B) β) :=
    fun x hx ↦ pulledSection_eq_banach W g q x (hActual hq hx)
  have hDerivative {q : Q} (hq : q ∈ N) {x : B} (hx : x ∈ ball (0 : B) β) :
      fderiv ℝ (pulledSection W g q) x = fderiv ℝ (fun x ↦ L (p q, x)) x :=
    ((hEq hq).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq
  have hSmooth {q : Q} (hq : q ∈ N) {x : B} (hx : x ∈ ball (0 : B) β) :
      ContDiffAt ℝ ∞ (pulledSection W g q) x := by
    have hpt : (p q, x) ∈ restoredParameterDomain A.domain A.radius :=
      hProd ⟨hq.2, hSmall hx⟩
    have hJoint :=
      (contDiffOn_restoredBanachEquation (X := B)
        A.domain_open A.principal_smooth hH).contDiffAt
        ((isOpen_restoredParameterDomain (X := B) (V := E)
          A.domain_open A.radius).mem_nhds hpt)
    have hState : ContDiffAt ℝ ∞ (fun x ↦ L (p q, x)) x :=
      hJoint.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact hState.congr_of_eventuallyEq
      ((hEq hq).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  refine ⟨ρ, hρ, N, hN, hBase,
    fun _ hq _ hx ↦ hActual hq (hClosed hx),
    fun _ hq _ hx ↦ hSmooth hq (hClosed hx), ?_⟩
  intro q₁ hq₁ e he
  obtain ⟨k, hk, hClose⟩ := hMod e he
  have hpk := Metric.tendsto_nhds.1 (hp.continuousWithinAt : ContinuousWithinAt p N q₁) k hk
  filter_upwards [hpk, self_mem_nhdsWithin] with q hqclose hq x hx
  have hxβ := hClosed hx
  rw [hEq hq hxβ, hEq hq₁ hxβ, hDerivative hq hxβ, hDerivative hq₁ hxβ]
  exact hClose (p q) hq.2 (p q₁) hq₁.2 hqclose x (hSmall hxβ)

end Framed

end JainFirst.Unconditional.ContinuationEquationContinuity
