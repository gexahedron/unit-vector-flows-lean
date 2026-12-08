module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored

/-!
# The offset of a centre whose residual is supported in a window

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
generic layer.

The restored section needs its offset `exp(δ|s|) · F(bg z, 0)` in `L⁴` of the open strip. For a
breaking preglue the zeroth coefficient at the centre is the framed residual, which vanishes off the
splice window (`NegativeBreakingPreglueAtLength.off_splice`). `exists_offset_of_window`: a continuous
background with values in a compact set on which `F(·, 0)` is continuous, and vanishing of
`F(bg z, 0)` on the open strip off a bounded window `a ≤ s ≤ b`, give the offset. `offset_vanish_of_window`
reads the vanishing from the framed residual through the native identification of the zeroth
coefficient. No bound uniform in the neck length is claimed for the offset (its smallness is the
separate action `continuation-maps--breaking-preglue-error`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The offset exists** for a background with values in a compact set on which `F(·, 0)` is
continuous, when `F(bg z, 0)` vanishes on the open strip off the window `a ≤ s ≤ b`. -/
theorem exists_offset_of_window (δ : ℝ) (bg : Point →ᵇ Z) {B : Set Z} (hB : IsCompact B)
    (hbg : ∀ z, bg z ∈ B) (F : Z × X → X) (hF : ContinuousOn (fun y ↦ F (y, 0)) B) (a b : ℝ)
    (hvanish : ∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b → F (bg z, 0) = 0) :
    ∃ offset : StripLp (E := X) 4, (offset : Point → X) =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (δ * |z.1|) • F (bg z, 0) := by
  let g : Point → X := fun z ↦ Real.exp (δ * |z.1|) • F (bg z, 0)
  have hFc : Continuous (fun z ↦ F (bg z, 0)) :=
    hF.comp_continuous bg.continuous hbg
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_fst))).smul hFc
  obtain ⟨C, hC⟩ := (hB.image_of_continuousOn hF).isBounded.exists_norm_le
  let S : Set Point := Floer.openStrip
  let Wn : Set Point := {z | z.1 ∈ Icc a b}
  have hS : MeasurableSet S := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hW : MeasurableSet Wn := measurableSet_Icc.preimage measurable_fst
  have hsub : Wn ∩ S ⊆ Icc a b ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz ↦ ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hmeas : volume (Wn ∩ S) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfinite : IsFiniteMeasure (volume.restrict (Wn ∩ S)) :=
    isFiniteMeasure_restrict.mpr hmeas
  let M := max |a| |b|
  have hbound : ∀ z ∈ Wn, ‖g z‖ ≤ Real.exp (abs δ * M) * C := by
    intro z hz
    have hz1 : abs z.1 ≤ M := abs_le_max_abs_abs hz.1 hz.2
    have he : Real.exp (δ * abs z.1) ≤ Real.exp (abs δ * M) := by
      apply Real.exp_le_exp.mpr
      calc δ * abs z.1 ≤ abs (δ * abs z.1) := le_abs_self _
        _ = abs δ * abs z.1 := by rw [abs_mul, abs_abs]
        _ ≤ abs δ * M := mul_le_mul_of_nonneg_left hz1 (abs_nonneg δ)
    calc ‖g z‖ = Real.exp (δ * |z.1|) * ‖F (bg z, 0)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (abs δ * M) * C :=
          mul_le_mul he (hC _ ⟨bg z, hbg z, rfl⟩) (norm_nonneg _) (Real.exp_pos _).le
  have hLpW : MemLp g 4 (volume.restrict (Wn ∩ S)) := by
    refine MemLp.of_bound hg.aestronglyMeasurable (Real.exp (abs δ * M) * C) ?_
    filter_upwards [ae_restrict_mem (hW.inter hS)] with z hz
    exact hbound z hz.1
  have hLpInd : MemLp (Wn.indicator g) 4 (volume.restrict S) := by
    rw [memLp_indicator_iff_restrict hW.nullMeasurableSet, Measure.restrict_restrict hW]
    exact hLpW
  have hEq : Wn.indicator g =ᵐ[volume.restrict S] g := by
    filter_upwards [ae_restrict_mem hS] with z hz
    by_cases hzW : z ∈ Wn
    · exact indicator_of_mem hzW g
    · rw [indicator_of_notMem hzW]
      change 0 = Real.exp (δ * |z.1|) • F (bg z, 0)
      rw [hvanish z hz hzW, smul_zero]
  have hLp : MemLp g 4 (volume.restrict S) := hLpInd.ae_eq hEq
  exact ⟨hLp.toLp g, hLp.coeFn_toLp⟩

/-- The vanishing hypothesis of `exists_offset_of_window` for a coefficient reading the zeroth
residual of `K` in the tube frame: the centre coefficient is the framed residual of the centre map,
so it vanishes wherever that residual does. -/
theorem offset_vanish_of_window {H M : Type} [ProperSpace X] [TopologicalSpace H]
    {I : ModelWithCorners ℝ X H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ X}
    (S : SpatialStripTube I (M := M) δ planes) (K : ContinuationData form) (bg : Point →ᵇ Z)
    (F : Z × X → X)
    (hFK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) S.radius,
      F (bg z, x) = S.continuationZerothResidualInFrame K z x)
    (a b : ℝ)
    (hres : ∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b → continuationNativeResidual K (S.map 0) z = 0) :
    ∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b → F (bg z, 0) = 0 := by
  intro z hz hzW
  rw [hFK z hz 0 (mem_ball_self S.radius_pos),
    S.continuationZerothResidualInFrame_eq_framed_origin K hz, hres z hz hzW, map_zero]

end JainFirst.Unconditional.ContinuationBreakingFrames
