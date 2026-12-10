module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback
public import JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity

/-!
# A fixed normalized physical phase of the original component

The data retain one actual reference tube and its full-radius inverse,
one smooth compact covector along the original autonomous strip, and
its exact normalization. All later necks use this single physical phase.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}
  {δ : ℝ} {planes₀ : Bool → ℝ → Submodule ℝ E}

/-- Physical reference data, fixed before every later neck. The
covector is the original tube-frame covector along the actual end strip,
not a covector on an abstract substitute model. -/
structure OriginalReferencePhase
    (u : Strip P input output) (S : SpatialStripTube I (M := M) δ planes₀)
    (a₀ : ℝ) where
  width : ℝ
  width_pos : 0 < width
  anchor : Point
  anchor_mem : anchor ∈ componentPhaseWindow width
  test : InteriorPhaseTest E
  test_support : tsupport test.cutoff ⊆ componentPhaseWindow width
  chart : PartialDiffeomorph ((IP).prod 𝓘(ℝ, E)) ((IP).prod I)
    (Point × E) (Point × M) ∞
  chart_source : chart.source = openStrip ×ˢ ball (0 : E) S.radius
  chart_graph : (chart : Point × E → Point × M) = augmentedTube S
  centre : ∀ z ∈ componentPhaseWindow width,
    stripMap (S.map 0) (z - (a₀, 0)) = stripMap u.map z
  normalized : (∫ z, test.cutoff z * test.covector
    (S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1
  physical_covector_smooth : ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun z ↦ (⟨stripMap u.map z,
      referencePhaseCovector (E := E) S (fun w ↦ w - (a₀, 0)) test z⟩ :
        CotangentBundle I M)) openStrip

namespace OriginalReferencePhase

variable {u : Strip P input output}
  {S : SpatialStripTube I (M := M) δ planes₀} {a₀ : ℝ}
  (D : OriginalReferencePhase u S a₀)

/-- The domain uses the same fixed physical inverse on the compact
support of the chosen covector. -/
def domain : Set C(Point, M) := physicalPhaseDomain D.test D.chart a₀

/-- This is one physical function of the actual component map, before
any later neck or source gauge is used. -/
def phase : C(Point, M) → ℝ :=
  physicalPhase D.test D.chart a₀ (ContinuousLinearEquiv.refl ℝ E)

theorem domain_open : IsOpen D.domain :=
  isOpen_physicalPhaseDomain D.test D.chart a₀

theorem phase_continuous : ContinuousOn D.phase D.domain :=
  continuousOn_physicalPhase D.test D.chart a₀ (ContinuousLinearEquiv.refl ℝ E)

/-- On the fixed window, the reference fibre zero is exactly the
original physical strip. -/
theorem centre_tube {z : Point} (hz : z ∈ componentPhaseWindow D.width) :
    S.tube (z - (a₀, 0), 0) = stripMap u.map z := by
  have hc : stripMap (S.map 0) (z - (a₀, 0)) = S.tube (z - (a₀, 0), 0) := by
    change (S.map 0) (stripParameter ((z - (a₀, 0)).1),
      chordParameter ((z - (a₀, 0)).2)) = S.tube (z - (a₀, 0), 0)
    exact (S.map_zero (stripParameter ((z - (a₀, 0)).1),
      chordParameter ((z - (a₀, 0)).2))).trans (S.compactTube_pullback (z - (a₀, 0)) 0)
  exact hc.symm.trans (D.centre z hz)

theorem centre_mem : shiftedPhysicalMap 0 u.map ∈ D.domain := by
  apply reference_centre_in_phaseDomain D.test S D.chart
    D.chart_source D.chart_graph a₀
  intro z hz
  simpa only [shiftedPhysicalMap, ContinuousMap.coe_mk, sub_zero,
    show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl]
    using D.centre_tube (D.test_support hz)

theorem phase_zero : D.phase (shiftedPhysicalMap 0 u.map) = 0 := by
  apply reference_physicalPhase_at_centre D.test S D.chart
    D.chart_source D.chart_graph a₀
  intro z hz
  simpa only [shiftedPhysicalMap, ContinuousMap.coe_mk, sub_zero,
    show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl]
    using D.centre_tube (D.test_support hz)

/-- The actual smooth covector has compact support in the open strip. -/
theorem covector_compact_interior :
    HasCompactSupport (referencePhaseCovector S (fun z ↦ z - (a₀, 0)) D.test) ∧
      tsupport (referencePhaseCovector S (fun z ↦ z - (a₀, 0)) D.test) ⊆ openStrip :=
  ⟨hasCompactSupport_referencePhaseCovector S _ _,
    (tsupport_referencePhaseCovector_subset S _ _).trans D.test.interior⟩

theorem covector_normalized :
    (∫ z, referencePhaseCovector S (fun w ↦ w - (a₀, 0)) D.test z
      (mfderiv IP I (stripMap u.map) z (1, 0))) = 1 := by
  simpa only [referencePhaseCovector_apply] using D.normalized

/-- The nonzero covector on the exact current weighted source. -/
def functional {planes : Bool → ℝ → Submodule ℝ E}
    (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    StripW1p δ planes 4 →L[ℝ] ℝ :=
  D.test.sourceFunctional hδ a e.toContinuousLinearEquiv

theorem functional_nonzero {planes : Bool → ℝ → Submodule ℝ E}
    (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    D.functional (planes := planes) hδ a e ≠ 0 :=
  sourceFunctional_ne_zero D.test hδ a e.toContinuousLinearEquiv D.normalized

theorem functional_surjective {planes : Bool → ℝ → Submodule ℝ E}
    (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    Surjective (D.functional (planes := planes) hδ a e) :=
  sourceFunctional_surjective D.test hδ a e.toContinuousLinearEquiv D.normalized

theorem kernel_closed_codim_one {planes : Bool → ℝ → Submodule ℝ E}
    (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    IsClosed ((D.functional (planes := planes) hδ a e).ker : Set (StripW1p δ planes 4)) ∧
      Module.finrank ℝ (StripW1p δ planes 4 ⧸ (D.functional hδ a e).ker) = 1 :=
  sourceFunctional_closed_codim_one D.test hδ a e.toContinuousLinearEquiv D.normalized

/-- Exact pullback on every state in the original current tube region.
Only an exact whole-ball physical comparison is used. -/
theorem pullback {planes : Bool → ℝ → Submodule ℝ E}
    (hδ : 0 ≤ δ) (T : SpatialStripTube I (M := M) δ planes) (a : ℝ)
    (e : E ≃ₗᵢ[ℝ] E) (hradius : T.radius = S.radius)
    (hplateau : ∀ z ∈ componentPhaseWindow D.width, ∀ v ∈ ball (0 : E) T.radius,
      S.tube (z - (a₀, 0), e v) = T.tube (z - (a, 0), v))
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) :
    shiftedPhysicalMap a (T.map x) ∈ D.domain ∧
      D.phase (shiftedPhysicalMap a (T.map x)) = D.functional hδ a e x :=
  physicalPhase_pullback_of_reference_tube D.test S D.chart D.chart_source D.chart_graph a₀
    hδ T a e hradius (fun z hz ↦ hplateau z (D.test_support hz)) x hx

/-- Any given original continuous weighted source gauge may be used.
In particular the equation's own gauges are retained literally. -/
theorem continuous_pulled_functional
    {Q : Type} [TopologicalSpace Q]
    {planes : Q → Bool → ℝ → Submodule ℝ E} {q₀ : Q}
    (G : ContinuousWeightedSourceGaugeFamily planes q₀)
    (hδ : 0 ≤ δ) (a : G.neighborhood → ℝ) (ha : Continuous a)
    (e : G.neighborhood → E ≃ₗᵢ[ℝ] E)
    (he : Continuous (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap)) :
    Continuous (fun q : G.neighborhood ↦
      (D.functional (planes := planes q.val) hδ (a q) (e q)).comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) :=
  continuous_pulled_sourceFunctional_variableFrame G D.test δ hδ a ha
    (fun q ↦ (e q).toContinuousLinearEquiv) he

end OriginalReferencePhase

end JainFirst.Unconditional.ContinuationPhysicalPhase

