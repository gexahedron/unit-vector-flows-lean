module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity

/-!
# Complete physical phase slices for the original paper families

The output retains one fixed normalized smooth compact physical
covector, its fixed physical phase, the literal nonzero source
functional and whole-region pullback, a closed codimension-one kernel,
and local dual-norm continuity through the same original equation
gauges. All families, endpoint paths, weights and trace spaces are
supplied original data. Only the neck threshold is raised.

The predecessor interface contains only full-fibre readout naturality
and availability of the original local native C0 contract. No phase
conclusion or feature-continuity hypothesis is an input. The original
equation's C1 contract implies that C0 interface by retaining its
existing radius, neighborhood, source gauge and native-map clauses.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Generic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ}

/-- The exact native C0 projection of the equation predecessor at
every original parameter. It is a property of the supplied tube family. -/
def HasOriginalNativeGauges
    {Q : Type} [TopologicalSpace Q]
    {planes : Q → Bool → ℝ → Submodule ℝ E}
    (T : ∀ q : Q, SpatialStripTube I (M := M) δ (planes q))
    (hδ : 0 ≤ δ) : Prop :=
  ∀ a : Q, ∃ G : ContinuousWeightedSourceGaugeFamily planes a,
    HasLocalGaugeNativeC0 T G hδ

/-- Continuity of a constructed phase covector through every original
gauge having the native C0 contract. The conclusion preserves that
gauge under the canonical later-ray inclusion and retains the common
source ball and native C0 clauses alongside dual continuity. -/
def SameOriginalGaugePhaseContinuity
    {start : ℝ} {planes : Ici start → Bool → ℝ → Submodule ℝ E}
    (T : ∀ R : Ici start, SpatialStripTube I (M := M) δ (planes R))
    (hδ : 0 ≤ δ) (neck : ℝ) (start_le : start ≤ neck)
    (functional : ∀ R : Ici neck,
      StripW1p δ (planes (neckRayInclusion start_le R)) 4 →L[ℝ] ℝ) : Prop :=
  ∀ {R₀ : Ici neck}
    (G : ContinuousWeightedSourceGaugeFamily planes (neckRayInclusion start_le R₀)),
    HasLocalGaugeNativeC0 T G hδ →
    let G' := G.pullbackParameters (neckRayInclusion start_le)
      (continuous_neckRayInclusion start_le) R₀
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G'.neighborhood), IsOpen N ∧
      (⟨R₀, G'.base_mem⟩ : G'.neighborhood) ∈ N ∧
      (∀ q ∈ N, MapsTo ((G'.gauge q).sourceEquiv δ hδ 4)
        (closedBall
          (0 : StripW1p δ (planes (neckRayInclusion start_le R₀)) 4) ρ)
        (T (neckRayInclusion start_le q.val)).region) ∧
      ContinuousOn
        (fun p : G'.neighborhood ×
            StripW1p δ (planes (neckRayInclusion start_le R₀)) 4 ↦
          (T (neckRayInclusion start_le p.1.val)).map
            ((G'.gauge p.1).sourceEquiv δ hδ 4 p.2))
        (N ×ˢ closedBall
          (0 : StripW1p δ (planes (neckRayInclusion start_le R₀)) 4) ρ) ∧
      ContinuousOn (fun q : G'.neighborhood ↦
        (functional q.val).comp
          ((G'.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N

variable {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The complete phase-slice output for a supplied original family.
The reference is one of that family's actual tubes with its original
full radius. Its physical covector and phase are fixed before all later
necks, and every source below is the original weighted trace space. -/
structure OriginalPhysicalPhaseSlice
    (u : Strip P input output)
    {start : ℝ} {planes : Ici start → Bool → ℝ → Submodule ℝ E}
    (T : ∀ R : Ici start, SpatialStripTube I (M := M) δ (planes R))
    (shift : ℝ → ℝ) (hδ : 0 ≤ δ) where
  neck : ℝ
  start_le : start ≤ neck
  reference : OriginalReferencePhase u (T ⟨neck, start_le⟩) (shift neck)
  covector_smooth : ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun z ↦ (⟨stripMap u.map z,
      referencePhaseCovector (T ⟨neck, start_le⟩)
        (fun w ↦ w - (shift neck, 0)) reference.test z⟩ : CotangentBundle I M)) openStrip
  covector_compact :
    HasCompactSupport (referencePhaseCovector (T ⟨neck, start_le⟩)
      (fun z ↦ z - (shift neck, 0)) reference.test) ∧
    tsupport (referencePhaseCovector (T ⟨neck, start_le⟩)
      (fun z ↦ z - (shift neck, 0)) reference.test) ⊆ openStrip
  covector_normalized :
    (∫ z, referencePhaseCovector (T ⟨neck, start_le⟩)
      (fun w ↦ w - (shift neck, 0)) reference.test z
        (mfderiv IP I (stripMap u.map) z (1, 0))) = 1
  domain_open : IsOpen reference.domain
  phase_continuous : ContinuousOn reference.phase reference.domain
  component_mem : shiftedPhysicalMap 0 u.map ∈ reference.domain
  component_zero : reference.phase (shiftedPhysicalMap 0 u.map) = 0
  functional : ∀ R : Ici neck,
    StripW1p δ (planes (neckRayInclusion start_le R)) 4 →L[ℝ] ℝ
  functional_nonzero : ∀ R, functional R ≠ 0
  functional_surjective : ∀ R, Surjective (functional R)
  kernel_closed_codim_one : ∀ R,
    IsClosed ((functional R).ker :
      Set (StripW1p δ (planes (neckRayInclusion start_le R)) 4)) ∧
    Module.finrank ℝ
      (StripW1p δ (planes (neckRayInclusion start_le R)) 4 ⧸ (functional R).ker) = 1
  whole_region_pullback : ∀ (R : Ici neck)
    (x : StripW1p δ (planes (neckRayInclusion start_le R)) 4),
    x ∈ (T (neckRayInclusion start_le R)).region →
      shiftedPhysicalMap (shift R) ((T (neckRayInclusion start_le R)).map x) ∈
          reference.domain ∧
      reference.phase
          (shiftedPhysicalMap (shift R) ((T (neckRayInclusion start_le R)).map x)) =
        functional R x
  native_gauges : HasOriginalNativeGauges T hδ
  same_gauge_continuity :
    SameOriginalGaugePhaseContinuity T hδ neck start_le functional

end Generic

end JainFirst.Unconditional.ContinuationPhysicalPhase
