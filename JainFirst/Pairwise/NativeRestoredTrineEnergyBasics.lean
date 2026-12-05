module

public import JainFirst.NativePairedCompletedZeroEnergyReadout
public import JainFirst.Floer.V4.PairExistence.SphereProductStripLongitudinalL2
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Pairwise.TrineGlobalCoefficients
public import JainFirst.Pairwise.TrineSpatialZeroEnergy
public import JainFirst.Floer.StripLongitudinalShift
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.StripGluingWeak
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.StripCore

/-!
# Original L² estimates needed by restored trine correction energy

Positive original weight unweights the actual completed coordinate jet.
Only interior coordinate regularity is needed for these L² assertions.
Native reference strips retain their actual longitudinal L² under the
canonical three-sphere regrouping. Finally two true exterior comparisons
and a compact neck bound give L² for a closed-strip smooth physical map.
This is the manuscript's local gluing energy argument (§3); no unknown-map
energy, smaller radius or later-neck conclusion is assumed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRestoredEnergy

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section CompletedCoordinates

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

/-- The actual weighted raw slots give L² coordinates and true longitudinal
velocity; smoothness is required only on the open strip of integration. -/
theorem completed_open_value_and_velocity_memLp_two
    (S : SpatialStripTube I (M := M) δ planes) (hδ : 0 < δ)
    (b : StripW1p δ planes 4)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) openStrip) :
    MemLp (S.fullBoundedValue b : Point → E) 2 ν ∧
      MemLp (fun z ↦ fderiv ℝ (S.fullBoundedValue b : Point → E) z ds) 2 ν := by
  have hraw := memLp_unweightedStripJet_two hδ planes b
  have hv : MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) • (b.val z).1) 2 ν := by
    have h := (ContinuousLinearMap.fst ℝ E (E × E)).comp_memLp' hraw
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun z ↦
      (ContinuousLinearMap.fst ℝ E (E × E)).map_smul (Real.exp (-δ * |z.1|)) (b.val z)) h
  have hξL2 := MemLp.ae_eq (S.fullBoundedValue_ae b).symm hv
  have hd : MemLp (fderiv ℝ (S.fullBoundedValue b : Point → E)) 2 ν := by
    apply MemLp.ae_eq (S.coordinateWeakDerivative_ae_fderiv hδ.le b (hξ.of_le (by simp)))
    change MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) •
      JainFirst.StripGluing.Sobolev.jetDerivativeL (b.val z)) 2 ν
    exact memLp_unweightedStripDerivative_two hδ planes b
  refine ⟨hξL2, ?_⟩
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ E ds).comp_memLp' hd

end CompletedCoordinates

section NativeTrineReference

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (D : StripData trineProductForm)
  {input output : HamiltonianChord D globalTrine globalEquators}

private def retagChord (c : HamiltonianChord D globalTrine globalEquators) :
    HamiltonianChord D (NativeTorusWeights.nativeLabels false)
      (NativeTorusWeights.nativeLabels true) :=
  ⟨c.val, by rw [← globalTrine_eq_nativeLabels]; exact c.property.1,
    by rw [← globalEquators_eq_nativeLabels]; exact c.property.2.1, c.property.2.2⟩

private def indexedNativeStrip (u : Strip D input output) :
    Strip (TrineReindex.piData D) (TrineReindex.piChord D (retagChord D input))
      (TrineReindex.piChord D (retagChord D output)) where
  map := TrineReindex.piMap u.map
  atOutput t := by
    change TrineReindex.toPi (u.map (chordStart, t)) = TrineReindex.toPi (output.val t)
    rw [u.atOutput]
  atInput t := by
    change TrineReindex.toPi (u.map (chordFinish, t)) = TrineReindex.toPi (input.val t)
    rw [u.atInput]
  atLower s := (TrineReindex.toPi_mem_piLabels false _).mpr (by
    rw [← globalTrine_eq_nativeLabels]
    exact u.atLower s)
  atUpper s := (TrineReindex.toPi_mem_piLabels true _).mpr (by
    rw [← globalEquators_eq_nativeLabels]
    exact u.atUpper s)
  smooth := TrineReindex.piMap_smooth u.smooth
  equation z hz := by
    apply (TrineReindex.tupleMap_equation_iff D (TrineReindex.piMap_smooth u.smooth) hz).1
    rw [TrineReindex.tupleMap_piMap]
    exact u.equation z hz
  finiteEnergy := by
    refine u.finiteEnergy.congr_fun (fun z hz ↦ ?_)
      (isOpen_Ioo.preimage continuous_snd).measurableSet
    have h := TrineReindex.tupleMap_density D (TrineReindex.piMap_smooth u.smooth) hz
    rwa [TrineReindex.tupleMap_piMap] at h

/-- The actual native reference's original energy controls its literal
ambient longitudinal derivative in the original tuple coordinates. -/
theorem trine_native_longitudinal_memLp_two (u : Strip D input output) :
    MemLp (fun z ↦ fderiv ℝ (trineSpatialInclusion ∘ stripMap u.map) z ds) 2 ν := by
  exact sphereProduct_strip_longitudinal_memLp_two (Fin 3) (TrineReindex.piData D)
    (indexedNativeStrip D u)

end NativeTrineReference

section ExteriorComparison

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Two original L² exterior comparisons suffice for a physical map smooth
on the closed strip; only the compact neck is estimated by a constant. -/
theorem memLp_longitudinal_of_exterior_comparison
    (γ f g : Point → W) (hγ : ContDiffOn ℝ ∞ γ closedStrip)
    (hf : MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν)
    (hg : MemLp (fun z ↦ fderiv ℝ g z ds) 2 ν)
    (hleft : ∀ z ∈ closedStrip, z.1 ≤ -1 → γ z = f z)
    (hright : ∀ z ∈ closedStrip, 1 ≤ z.1 → γ z = g z) :
    MemLp (fun z ↦ fderiv ℝ γ z ds) 2 ν := by
  let K : Set Point := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hds : ContinuousOn (fun z : Point ↦ fderivWithin ℝ γ closedStrip z ds) closedStrip :=
    (hγ.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hds.mono (fun _ hz ↦ hz.2))
  let B : ℝ := |M|
  have hμ : ν K < (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ _) : ν K ≤ volume K).trans_lt hK.measure_lt_top
  have hB := memLp_indicator_const (μ := ν) 2
    hK.isClosed.measurableSet.nullMeasurableSet B (Or.inr hμ.ne)
  have ho : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hreg : ContDiffOn ℝ 1 γ openStrip :=
    (hγ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hme : AEStronglyMeasurable (fun z : Point ↦ fderiv ℝ γ z ds) ν :=
    ((hreg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      continuousOn_const).aestronglyMeasurable (μ := (volume : Measure Point)) ho.measurableSet
  apply ((hf.norm.add hg.norm).add hB).of_le hme
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  have hc := stripClosed_mem_nhds hz
  have hi : 0 ≤ K.indicator (fun _ ↦ B) z := by
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      exact abs_nonneg _
    · rw [indicator_of_notMem h]
  have hN := add_nonneg (add_nonneg (norm_nonneg (fderiv ℝ f z ds))
    (norm_nonneg (fderiv ℝ g z ds))) hi
  change ‖fderiv ℝ γ z ds‖ ≤
    ‖‖fderiv ℝ f z ds‖ + ‖fderiv ℝ g z ds‖ + K.indicator (fun _ ↦ B) z‖
  rw [Real.norm_of_nonneg hN]
  by_cases hl : z.1 < -1
  · have he : γ =ᶠ[𝓝 z] f := by
      filter_upwards [hc, (isOpen_Iio.preimage continuous_fst).mem_nhds hl] with w hw hwl
      exact hleft w hw hwl.le
    rw [he.fderiv_eq]
    linarith only [norm_nonneg (fderiv ℝ g z ds), hi]
  · by_cases hr : 1 < z.1
    · have he : γ =ᶠ[𝓝 z] g := by
        filter_upwards [hc, (isOpen_Ioi.preimage continuous_fst).mem_nhds hr] with w hw hwr
        exact hright w hw hwr.le
      rw [he.fderiv_eq]
      linarith only [norm_nonneg (fderiv ℝ f z ds), hi]
    · have hzK : z ∈ K := by
        refine ⟨⟨?_, ?_⟩, Ioo_subset_Icc_self hz⟩
        · linarith [le_of_not_gt hl]
        · linarith [le_of_not_gt hr]
      rw [indicator_of_mem hzK, ← fderivWithin_of_mem_nhds hc]
      have hb : ‖fderivWithin ℝ γ closedStrip z ds‖ ≤ B :=
        (hM z hzK).trans (le_abs_self _)
      linarith only [hb, norm_nonneg (fderiv ℝ f z ds), norm_nonneg (fderiv ℝ g z ds)]

end ExteriorComparison

end JainFirst.Pairwise.NativeRestoredEnergy
