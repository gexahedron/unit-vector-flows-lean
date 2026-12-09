module

public import JainFirst.Floer.V4.PinnedEnds
import all JainFirst.Floer.V4.PinnedEnds
import all JainFirst.Floer.GeometricCounts
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Small signed shifts of the actual chord asymptotic variation

The growing weight `exp (δ |s|)` has logarithmic derivative `δ` on the positive end
and `-δ` on the negative end. A certified absolute gap `γ` gives the lower bound
`γ - |a|` after either scalar shift by `a`. This applies directly to the actual
stationary-equation first variation in `ChordSpectralGap`, not a separately assigned
linear operator. The theorem is a coercive estimate on smooth variations; it does not
construct the closed asymptotic operator, its spectral resolution, or a strip parametrix.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

section NormEstimate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A scalar shift smaller than an absolute gap retains the difference of the bounds. -/
theorem norm_shift_ge_gap {v w : V} {γ a : ℝ} (hgap : γ * ‖v‖ ≤ ‖w‖) :
    (γ - |a|) * ‖v‖ ≤ ‖w - a • v‖ := by
  have htriangle : ‖w‖ ≤ ‖w - a • v‖ + |a| * ‖v‖ := by
    simpa only [sub_add_cancel, norm_smul, Real.norm_eq_abs] using
      norm_add_le (w - a • v) (a • v)
  nlinarith

/-- In the open gap interval no nonzero vector can solve the shifted equation. -/
theorem shift_ne_zero_of_gap {v w : V} {γ a : ℝ}
    (hgap : γ * ‖v‖ ≤ ‖w‖) (ha : |a| < γ) (hv : v ≠ 0) : w - a • v ≠ 0 := by
  have hpos : 0 < (γ - |a|) * ‖v‖ := mul_pos (sub_pos.mpr ha) (norm_pos_iff.mpr hv)
  exact norm_pos_iff.mp (hpos.trans_le (norm_shift_ge_gap hgap))

/-- The same quantitative shift estimate for actual finite `L²` fields. -/
theorem memLp_shift_ge_gap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v w : α → V} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) {γ a : ℝ}
    (hγ : 0 ≤ γ) (hgap : ENNReal.ofReal γ * eLpNorm v 2 μ ≤ eLpNorm w 2 μ) :
    MemLp (w - a • v) 2 μ ∧
      (γ - |a|) * (eLpNorm v 2 μ).toReal ≤ (eLpNorm (w - a • v) 2 μ).toReal := by
  have hreal := ENNReal.toReal_mono hw.eLpNorm_ne_top hgap
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ] at hreal
  have hnorm : γ * ‖hv.toLp v‖ ≤ ‖hw.toLp w‖ := by
    simpa only [Lp.norm_toLp] using hreal
  have hs := norm_shift_ge_gap (a := a) hnorm
  have hmem := hw.sub (hv.const_smul a)
  refine ⟨hmem, ?_⟩
  rw [← Lp.norm_toLp _ hv, ← Lp.norm_toLp _ hmem,
    MemLp.toLp_sub hw (hv.const_smul a), MemLp.toLp_const_smul a hv]
  exact hs

end NormEstimate

/-- Logarithmic derivative of the pinned growing multiplier on the positive end. -/
theorem hasDerivAt_sobolevEndMultiplier_pos (δ t : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ sobolevEndMultiplier δ (r, t))
      (δ * sobolevEndMultiplier δ (s, t)) s := by
  simpa [sobolevEndMultiplier, mul_comm] using ((hasDerivAt_abs_pos hs).const_mul δ).exp

/-- Logarithmic derivative of the same growing multiplier on the negative end. -/
theorem hasDerivAt_sobolevEndMultiplier_neg (δ t : ℝ) {s : ℝ} (hs : s < 0) :
    HasDerivAt (fun r ↦ sobolevEndMultiplier δ (r, t))
      (-δ * sobolevEndMultiplier δ (s, t)) s := by
  simpa [sobolevEndMultiplier, mul_comm] using ((hasDerivAt_abs_neg hs).const_mul δ).exp

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {D : FloerGeometry (form := form) L}

/-- The certified chord gap controls both signed weight shifts of the actual first
variation, for every smooth admissible variation in the definition of that gap. -/
theorem ChordSpectralGap.shifted_estimate {X Y : O} {g : D.Generators X Y} {c : M}
    {γ : ℝ} (hgap : ChordSpectralGap D g c γ) (a : ℝ) (f : ℝ → ℝ → M)
    (hf : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (Ioo (-1) 1 ×ˢ Icc 0 1))
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, f 0 t = g.val (chordParameter t))
    (hboundary : ∀ r ∈ Ioo (-1 : ℝ) 1, f r 0 ∈ L X ∧ f r 1 ∈ L Y)
    (hchart : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      f r t ∈ (trivializationAt E (TangentSpace I) c).baseSet) :
    MemLp (chordAsymptoticVariation D (X := X) (Y := Y) c f -
      a • chordVariation (I := I) c f) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    (γ - |a|) * (eLpNorm (chordVariation (I := I) c f) 2
      (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤
      (eLpNorm (chordAsymptoticVariation D (X := X) (Y := Y) c f -
        a • chordVariation (I := I) c f) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal := by
  obtain ⟨hv, hA, hbound⟩ := hgap.2.2 f hf hzero hboundary hchart
  exact memLp_shift_ge_gap hv hA hgap.1.le hbound

/-- Actual certified chord gaps allow one simultaneous chordwise choice of weights.
Only the choice is proved here; existence of the actual gaps is the explicit premise. -/
theorem exists_admissibleEndWeights_of_chordGaps
    (hgap : ∀ X Y (g : D.Generators X Y), ∃ c γ, ChordSpectralGap D g c γ) :
    ∃ P : EndWeightData D, AdmissibleEndWeights D P := by
  choose c γ hγ using hgap
  refine ⟨⟨c, fun X Y g ↦ γ X Y g / 2, γ⟩, fun X Y g ↦ ?_⟩
  have hpos := (hγ X Y g).1
  exact ⟨by dsimp; positivity, by dsimp; linarith, hγ X Y g⟩

end JainFirst.Floer.V4
