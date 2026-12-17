module

public import JainFirst.NativePairedCompletedZeroEnergyReadout
public import JainFirst.Analysis.StripExponentialLp
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-! The exact physical longitudinal velocity is L² relative to the original centre.
Only bounded feature derivatives are needed: the feature-dependent term is
multiplied by the original small Sobolev displacement. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationEndJets JainFirst.NativePairedCompletedZero
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)

variable {E H M Z A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

section Difference

omit [ProperSpace E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
/-- At the unchanged tube radius, the longitudinal velocity of the actual
map is L² relative to the known L² velocity of the original centre. No decay
of the tubular frame derivative is required. -/
theorem continuation_memLp_physicalLongitudinal_anchored_two
    (S : SpatialStripTube I (M := M) δ planes) (hδ : 0 < δ)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) Floer.closedStrip)
    (feature : C(Square, Z)) (hFeature : ContDiffOn ℝ ∞ (stripMap feature) Floer.closedStrip)
    (readout : Z × E → A) (hReadout : ContDiff ℝ ∞ readout) (i : M → A)
    (hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      readout (stripMap feature z, x) = i (S.tube (z, x)))
    (B : ℝ) (hB : 0 ≤ B)
    (hBχ : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap feature) Floer.closedStrip z‖ ≤ B)
    (hCentre : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (S.map 0)) z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (S.map b)) z ds) 2 ν := by
  let χ := stripMap feature
  let ξ : Point → E := S.fullBoundedValue b
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hχ : ContDiffOn ℝ 1 χ Floer.openStrip := (hFeature.of_le (by simp)).mono
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hξi : ContDiffOn ℝ 1 ξ Floer.openStrip := (hξ.of_le (by simp)).mono
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hDA : ∀ w ∈ Floer.openStrip, ‖fderiv ℝ χ w ds‖ ≤ B := by
    intro w hw
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw)]
    have hd : ‖fderivWithin ℝ χ Floer.closedStrip w ds‖ ≤ ‖fderivWithin ℝ χ Floer.closedStrip w‖ := by
      simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
        using (fderivWithin ℝ χ Floer.closedStrip w).le_opNorm ds
    exact hd.trans (hBχ w (Ioo_subset_Icc_self hw))
  have hχK : MapsTo χ Floer.openStrip (range feature) := fun w _ ↦
    mem_range_self (stripParameter w.1, chordParameter w.2)
  obtain ⟨hξL, hξs⟩ := completed_value_and_velocity_memLp_two S hδ b hξ
  have hCur : EqOn (fun w ↦ readout (χ w, ξ w)) (i ∘ stripMap (S.map b)) Floer.closedStrip := by
    intro w hw
    have hwVal : S.fullBoundedValue b w ∈ ball 0 S.radius :=
      S.value_ball hb (closedStripValuePoint w)
    exact (hPhysical w hw _ hwVal).trans
      (congrArg i (S.stripMap_eq_tube_fullBoundedValue hb hw)).symm
  have hCtr : EqOn (fun w ↦ readout (χ w, 0)) (i ∘ stripMap (S.map 0)) Floer.closedStrip := by
    intro w hw
    change readout (χ w, 0) = i (stripMap (S.map 0) w)
    rw [hPhysical w hw _ (mem_ball_self S.radius_pos)]
    exact congrArg i ((S.map_zero (stripParameter w.1, chordParameter w.2)).trans
      (S.compactTube_pullback w 0)).symm
  have hCentre' : MemLp (fun z ↦ fderiv ℝ (fun w ↦ readout (χ w, 0)) z ds) 2 ν := by
    refine MemLp.ae_eq ?_ hCentre
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    have he : (fun z ↦ readout (χ z, 0)) =ᶠ[𝓝 w] (i ∘ stripMap (S.map 0)) := by
      filter_upwards [stripClosed_mem_nhds hw] with z hz
      exact hCtr hz
    exact DFunLike.congr_fun he.fderiv_eq.symm ds
  have hRead := memLp_reference_subtracted_velocity_two readout hReadout χ ξ ho hχ hξi
    (isCompact_range feature.continuous) hχK S.radius_pos.le hB
    (fun w _ ↦ (mem_ball_zero_iff.mp (S.value_ball hb (closedStripValuePoint w))).le) hDA
    hCentre' hξL hξs
  apply MemLp.ae_eq ?_ hRead
  filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
  have he : (fun z ↦ readout (χ z, ξ z)) =ᶠ[𝓝 w] (i ∘ stripMap (S.map b)) := by
    filter_upwards [stripClosed_mem_nhds hw] with z hz
    exact hCur hz
  exact DFunLike.congr_fun he.fderiv_eq ds

end Difference

section Centre

omit [ProperSpace E] in
/-- The original reference strip has L² ambient longitudinal velocity by its
own full chord jets. Entire time-dependent chords are subtracted; their
longitudinal derivatives vanish even when their time derivatives do not. -/
theorem continuation_centre_memLp_longitudinal_two
    {form : SmoothTwoForm I M} {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output) (hδ : 0 ≤ δ)
    (hEnd : ContinuationStripFullEndJets u δ) (i : M → A)
    (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hInput : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1)) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z ds) 2 ν := by
  let f : Point → A := i ∘ stripMap u.map
  let gp : ℝ → A := fun t ↦ i (input (chordParameter t))
  let gn : ℝ → A := fun t ↦ i (output (chordParameter t))
  have hfs : ContDiffOn ℝ ∞ f Floer.closedStrip := (hi.comp_contMDiffOn u.smooth).contDiffOn
  have hgp : DifferentiableOn ℝ gp (Icc 0 1) := by
    exact (hi.comp_contMDiffOn hInput).contDiffOn.differentiableOn (by simp)
  have hgn : DifferentiableOn ℝ gn (Icc 0 1) := by
    exact (hi.comp_contMDiffOn hOutput).contDiffOn.differentiableOn (by simp)
  obtain ⟨η, hη, C, R, _, _, hpos, hneg⟩ :=
    weighted_tail_decay_of_continuationStripFullEndJets hEnd i hi 1
  have hs : ContinuousOn (stripLongitudinal f) Floer.closedStrip :=
    (hfs.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  have hfd : DifferentiableOn ℝ f Floer.closedStrip := hfs.differentiableOn (by simp)
  have hL : MemLp (stripLongitudinal f) 2 ν := by
    apply memLp_strip_of_exp_decay hs hη (C := C) (R := R) ?_ 2
    intro z hz hfar
    have hu : 1 ≤ Real.exp (δ * |z.1|) := Real.one_le_exp_iff.2 (by positivity)
    have hbd (g : ℝ → A) (hg : DifferentiableOn ℝ g (Icc 0 1))
        (hb : Real.exp (δ * |z.1|) *
          ‖iteratedFDerivWithin ℝ 1 (fun w ↦ f w - g w.2) Floer.closedStrip z‖ ≤
            C * Real.exp (-(η * |z.1|))) :
          ‖stripLongitudinal f z‖ ≤ C * Real.exp (-(η * |z.1|)) := by
      rw [← stripLongitudinal_sub_snd_eq f g hfd hg hz]
      exact (norm_stripLongitudinal_le_firstJet _ hz).trans
        ((le_mul_of_one_le_left (norm_nonneg _) hu).trans hb)
    rcases (le_abs.1 hfar) with hp | hn
    · exact hbd gp hgp (by simpa only [f, gp, Function.comp_def, neg_mul] using hpos z.1 z.2 hz hp)
    · have hnegBound : z.1 ≤ -R := by linarith
      exact hbd gn hgn (by simpa only [f, gn, Function.comp_def, neg_mul]
        using (hneg z.1 z.2 hz hnegBound))
  apply MemLp.ae_eq ?_ hL
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  exact DFunLike.congr_fun (fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)) ds

end Centre
end JainFirst.NativeInterface.V2.SpatialStripTube
