module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsAnchoredLongitudinal
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingFreeze
import all JainFirst.Native.BlockF2TraceBound

/-!
# Longitudinal L² control of the actual relatively gauged centre

Research draft, outside the active contribution manifest. Fresh strict
compilation and exhaustive audit are pending. The original native strip
remains the only solution record. The moved centre is used only as its
literal gauge-transformed map.

The difference of the two closed-strip longitudinal derivatives is
continuous and exactly zero outside a finite longitudinal rectangle.
The existing compact-middle strip estimate supplies L² membership.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Analysis

open JainFirst.Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)

/-- Closed-strip smooth maps with identical source germs on both tails
have longitudinal L² derivatives together. The compact middle estimate
uses continuity of the actual within-strip derivatives. -/
theorem memLp_longitudinal_two_of_eventuallyEq_tails
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f g : Point → A)
    (hf : ContDiffOn ℝ ∞ f Floer.closedStrip)
    (hg : ContDiffOn ℝ ∞ g Floer.closedStrip)
    (R : ℝ)
    (hTail : ∀ z ∈ Floer.closedStrip, R ≤ |z.1| → g =ᶠ[𝓝 z] f)
    (hL : MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ g z ds) 2 ν := by
  have hfc : ContinuousOn (stripLongitudinal f) Floer.closedStrip :=
    (hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
      continuousOn_const
  have hgc : ContinuousOn (stripLongitudinal g) Floer.closedStrip :=
    (hg.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
      continuousOn_const
  have hDifference : MemLp (fun z ↦ stripLongitudinal g z - stripLongitudinal f z) 2 ν := by
    apply memLp_strip_of_exp_decay (hgc.sub hfc)
      (a := 1) (C := 0) (R := R) zero_lt_one ?_ 2
    intro z hz hfar
    have hD := (hTail z hz hfar).fderivWithin_eq_of_nhds
      (𝕜 := ℝ) (s := Floer.closedStrip)
    simp only [stripLongitudinal, hD, sub_self, norm_zero, zero_mul, le_refl]
  have hFWithin : MemLp (stripLongitudinal f) 2 ν := by
    apply MemLp.ae_eq ?_ hL
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz
    exact DFunLike.congr_fun
      (fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)).symm ds
  have hGWithin : MemLp (stripLongitudinal g) 2 ν := by
    simpa only [sub_add_cancel] using hDifference.add hFWithin
  apply MemLp.ae_eq ?_ hGWithin
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz
  exact DFunLike.congr_fun
    (fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)) ds

end JainFirst.Analysis

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Index : Type} [Fintype Index]
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))

/-- The literal gauge-transformed map has the same ambient source germ as
the original map on both enlarged common tails. No equation is required. -/
theorem sectionGaugePhysicalMap_ambient_eventually_eq
    {A : Type} (i : Target → A)
    (T₀ : ℝ) {T : ℝ} (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (q : C(Square, Target)) (z : Point) (hfar : |T₀| + 3 ≤ |z.1|) :
    (i ∘ stripMap (sectionGaugePhysicalMap W forward T₀ T q)) =ᶠ[𝓝 z]
      (i ∘ stripMap q) := by
  filter_upwards [relativeContinuationTubeGauge_eventually_identity W forward T₀ hT z hfar]
    with w hw
  exact congrArg i (hw (stripMap q w))

/-- Equality of source germs gives equality of the actual ambient
longitudinal derivatives on the same common tails. -/
theorem sectionGaugePhysicalMap_longitudinal_eq_on_common_tails
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (i : Target → A)
    (T₀ : ℝ) {T : ℝ} (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (q : C(Square, Target)) (z : Point) (hfar : |T₀| + 3 ≤ |z.1|) :
    fderiv ℝ (i ∘ stripMap (sectionGaugePhysicalMap W forward T₀ T q)) z ds =
      fderiv ℝ (i ∘ stripMap q) z ds :=
  DFunLike.congr_fun
    (sectionGaugePhysicalMap_ambient_eventually_eq W forward i T₀ hT q z hfar).fderiv_eq ds

/-- The actual relative physical gauge preserves longitudinal L²
membership for every nearby real neck. Only the original map is assumed
smooth; the moved map's smoothness follows from the exact gauge. -/
theorem sectionGaugePhysicalMap_memLp_longitudinal_two
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (i : Target → A) (hi : ContMDiff Model 𝓘(ℝ, A) ∞ i)
    (T₀ : ℝ) {T : ℝ} (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (q : C(Square, Target))
    (hq : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap q) Floer.closedStrip)
    (hL : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ
      (i ∘ stripMap (sectionGaugePhysicalMap W forward T₀ T q)) z ds) 2 ν := by
  have hclock : ContDiffOn ℝ ∞ (fun z : Point ↦ sectionGaugeClock forward T₀ T
      (stripParameter z.1, chordParameter z.2)) Floer.closedStrip :=
    (contDiffOn_sectionGaugeClock_spatial forward T₀).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  have hG : ContMDiffOn 𝓘(ℝ, Point) Model ∞
      (stripMap (sectionGaugePhysicalMap W forward T₀ T q)) Floer.closedStrip :=
    (contMDiff_planarGaugeMotion W).comp_contMDiffOn (hclock.contMDiffOn.prodMk hq)
  exact memLp_longitudinal_two_of_eventuallyEq_tails
    (i ∘ stripMap q) (i ∘ stripMap (sectionGaugePhysicalMap W forward T₀ T q))
    (hi.comp_contMDiffOn hq).contDiffOn (hi.comp_contMDiffOn hG).contDiffOn
    (|T₀| + 3)
    (fun z _ hfar ↦ sectionGaugePhysicalMap_ambient_eventually_eq W forward i T₀ hT q z hfar)
    hL

/-- The original native strip supplies the longitudinal L² estimate from
its full end jets at the same original weight. Its relatively gauged centre
inherits that estimate as a map; no new solution record is constructed. -/
theorem sectionGaugePhysicalMap_centre_memLp_longitudinal_two
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {form : SmoothTwoForm Model Target} {K : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip K lower upper input output) {δ : ℝ}
    (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ)
    (i : Target → A) (hi : ContMDiff Model 𝓘(ℝ, A) ∞ i)
    (hInput : ContMDiffOn 𝓘(ℝ) Model ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) Model ∞ (output ∘ chordParameter) (Icc 0 1))
    (T₀ : ℝ) {T : ℝ} (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) :
    MemLp (fun z ↦ fderiv ℝ
      (i ∘ stripMap (sectionGaugePhysicalMap W forward T₀ T u.map)) z ds) 2 ν := by
  have hL := SpatialStripTube.continuation_centre_memLp_longitudinal_two
    u hδ hEnd i hi hInput hOutput
  exact sectionGaugePhysicalMap_memLp_longitudinal_two W forward i hi T₀ hT u.map u.smooth hL

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The same retained tube, whose original zero map is u.map, has an L²
ambient longitudinal derivative at its moved zero. The state space,
planes, weight and original tube are all retained literally. -/
theorem relativeMovingTube_centre_memLp_longitudinal_two
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes)
    {form : SmoothTwoForm Model Target} {K : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip K lower upper input output)
    (hMap : S.map 0 = u.map) (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ)
    (i : Target → A) (hi : ContMDiff Model 𝓘(ℝ, A) ∞ i)
    (hInput : ContMDiffOn 𝓘(ℝ) Model ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) Model ∞ (output ∘ chordParameter) (Icc 0 1))
    (T₀ : ℝ) {T : ℝ} (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) :
    MemLp (fun z ↦ fderiv ℝ
      (i ∘ stripMap ((relativeMovingTube W forward S T₀ T).map 0)) z ds) 2 ν := by
  rw [relativeMovingTube_map, hMap]
  exact sectionGaugePhysicalMap_centre_memLp_longitudinal_two W forward
    u hδ hEnd i hi hInput hOutput T₀ hT

end JainFirst.Pairwise.NativeRelativeContinuationMoving
