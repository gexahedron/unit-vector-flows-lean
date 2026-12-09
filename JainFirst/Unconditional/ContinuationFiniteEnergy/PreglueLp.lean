module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-!
# Longitudinal L² of the literal continuation preglues

The middle of a fixed preglue is compact.  On the two exterior regions it
is literally one of the original component maps, with the original
longitudinal translation on the autonomous component.  Thus square
integrability of the component longitudinal derivatives gives square
integrability of the off-shell preglue.  No equation or finite-energy
certificate for the preglue is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open JainFirst.Floer JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)

section Lp

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [NormedSpace ℝ A] in
/-- A continuous closed-strip field that agrees with L² fields outside a
finite middle window is itself L² on the original open-strip measure. -/
theorem memLp_two_of_exterior_agreement
    {f left right : Point → A} (hf : ContinuousOn f Floer.closedStrip)
    (hleft : MemLp left 2 ν) (hright : MemLp right 2 ν)
    (a b : ℝ)
    (hL : ∀ z ∈ Floer.openStrip, z.1 < a → f z = left z)
    (hR : ∀ z ∈ Floer.openStrip, b < z.1 → f z = right z) :
    MemLp f 2 ν := by
  let K : Set Point := Icc a b ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKS : K ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  have hmid : MemLp (K.indicator f) 2 ν := by
    apply (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
    exact (hf.mono hKS).memLp_restrict_of_subset_isCompact
      hK hK.measurableSet Subset.rfl 2
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hm := (hf.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)).aestronglyMeasurable
    (μ := volume) ho.measurableSet
  apply ((hleft.norm.add hright.norm).add hmid.norm).of_le hm
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  change ‖f z‖ ≤ ‖‖left z‖ + ‖right z‖ + ‖K.indicator f z‖‖
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hza : z.1 < a
  · rw [hL z hz hza]
    exact (le_add_of_nonneg_right (norm_nonneg (right z))).trans
      (le_add_of_nonneg_right (norm_nonneg (K.indicator f z)))
  · by_cases hzb : b < z.1
    · rw [hR z hz hzb]
      exact (le_add_of_nonneg_left (norm_nonneg (left z))).trans
        (le_add_of_nonneg_right (norm_nonneg (K.indicator f z)))
    · have hzK : z ∈ K := ⟨⟨le_of_not_gt hza, le_of_not_gt hzb⟩,
        Ioo_subset_Icc_self hz⟩
      rw [indicator_of_mem hzK]
      exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The literal longitudinal shift preserves the L² derivative norm on
the original infinite strip. -/
theorem memLp_two_longitudinal_translate {f : Point → A}
    (hf : MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν) (a : ℝ) :
    MemLp (fun z ↦ fderiv ℝ (fun w : Point ↦ f (w + (a, 0))) z ds) 2 ν := by
  simpa only [Function.comp_def, fderiv_comp_add_right] using
    hf.comp_measurePreserving (measurePreserving_nativeStripShift a)

/-- Smoothness supplies the compact middle and exact exterior map
identities supply the derivative identities at every interior point. -/
theorem memLp_two_longitudinal_of_exterior
    {f left right : Point → A} (hf : ContDiffOn ℝ ∞ f Floer.closedStrip)
    (hleft : MemLp (fun z ↦ fderiv ℝ left z ds) 2 ν)
    (hright : MemLp (fun z ↦ fderiv ℝ right z ds) 2 ν)
    (a b : ℝ)
    (hL : ∀ z ∈ Floer.closedStrip, z.1 ≤ a → f z = left z)
    (hR : ∀ z ∈ Floer.closedStrip, b ≤ z.1 → f z = right z) :
    MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν := by
  have hcont : ContinuousOn (stripLongitudinal f) Floer.closedStrip :=
    (hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  have hlong : MemLp (stripLongitudinal f) 2 ν := by
    apply memLp_two_of_exterior_agreement hcont hleft hright a b
    · intro z hz hza
      have he : f =ᶠ[𝓝 z] left := by
        filter_upwards [stripClosed_mem_nhds hz,
          (isOpen_lt continuous_fst continuous_const).mem_nhds hza] with w hw hwa
        exact hL w hw hwa.le
      rw [stripLongitudinal, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz), he.fderiv_eq]
    · intro z hz hzb
      have he : f =ᶠ[𝓝 z] right := by
        filter_upwards [stripClosed_mem_nhds hz,
          (isOpen_lt continuous_const continuous_fst).mem_nhds hzb] with w hw hbw
        exact hR w hw hbw.le
      rw [stripLongitudinal, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz), he.fderiv_eq]
  apply MemLp.ae_eq ?_ hlong
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  exact DFunLike.congr_fun (fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)) ds

end Lp

section Preglues

variable {E H M V A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {K : ContinuationData form}
  {P : StripData form} {L₀ L₁ : Set M} {lower upper : ChordInterval → Set M}

/-- The negative preglue has L² longitudinal velocity from its two
original pieces.  The centre remains the generally nonsolution preglue. -/
theorem negativePreglue_longitudinal_memLp_two
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    {R : ℝ} (hR : NegativeBreakingPreglueAtLength C w u R)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hw : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap w.map) z ds) 2 ν)
    (hu : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (negativeBreakingPreglue C w u R)) z ds) 2 ν := by
  apply memLp_two_longitudinal_of_exterior
    (hi.comp_contMDiffOn hR.smooth).contDiffOn
    (memLp_two_longitudinal_translate hu R) hw (-(R / 2) - 1) (-(R / 2) + 1)
  · intro z hz hzs
    exact congrArg i (hR.beyond z hz hzs)
  · intro z hz hzs
    exact congrArg i (hR.central z hz hzs)

/-- The positive preglue has L² longitudinal velocity; the endpoint
piece uses its literal shift by `-R`. -/
theorem positivePreglue_longitudinal_memLp_two
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    {R : ℝ} (hR : PositiveBreakingPreglueAtLength C w u R)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hw : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap w.map) z ds) 2 ν)
    (hu : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (positiveBreakingPreglue C w u R)) z ds) 2 ν := by
  apply memLp_two_longitudinal_of_exterior
    (hi.comp_contMDiffOn hR.smooth).contDiffOn
    hw (memLp_two_longitudinal_translate hu (-R)) (R / 2 - 1) (R / 2 + 1)
  · intro z hz hzs
    exact congrArg i (hR.central z hz hzs)
  · intro z hz hzs
    simpa only [Function.comp_def, sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      congrArg i (hR.beyond z hz hzs)

end Preglues

end JainFirst.Unconditional.ContinuationFiniteEnergy
