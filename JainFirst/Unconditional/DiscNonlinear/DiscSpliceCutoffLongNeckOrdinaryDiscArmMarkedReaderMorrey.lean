module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreOnSlice

import JainFirst.NativeInterface.UnitDiscMarkedMorrey
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Marked displacement for the actual old real (W^{1,4}) value reader.
Use the original raw first-jet slots and full traced completion. The
restriction to the old marked normalization kernel is by inclusion only;
no density on that kernel, no bound on the chosen reader, and no new
cutoff, seam, or inverse statement is made. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DiscRightInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jD" => surfaceJet compactDiscNorm Floer.closedDisc
set_option quotPrecheck false in
local notation "markOne" => (⟨1, by simp [Floer.closedDisc]⟩ : Floer.closedDisc)

private theorem oldDiscReader_measure :
    μD = (volume : Measure ℂ).restrict Floer.openDisc := by
  change ((volume : Measure ℂ).withDensity 1).restrict Floer.openDisc = _
  rw [MeasureTheory.withDensity_one]

/-- The old raw first jet records exactly the real directions `1, I`. -/
private theorem oldDiscReader_derivativeWithin_le_jet
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ξ : ℂ → Y) (z : ℂ) :
    ‖fderivWithin ℝ ξ Floer.closedDisc z‖ ≤ 2 * ‖jD ξ z‖ := by
  let D := fderivWithin ℝ ξ Floer.closedDisc z
  have hJ : jD ξ z = (ξ z, D 1, D Complex.I) := by simp [surfaceJet, compactDiscNorm, D]
  have h₁ : ‖D 1‖ ≤ ‖jD ξ z‖ := by
    rw [hJ]
    exact (norm_fst_le (D 1,D Complex.I)).trans (norm_snd_le (ξ z,D 1,D Complex.I))
  have hI : ‖D Complex.I‖ ≤ ‖jD ξ z‖ := by
    rw [hJ]
    exact (norm_snd_le (D 1,D Complex.I)).trans (norm_snd_le (ξ z,D 1,D Complex.I))
  apply D.opNorm_le_bound (by positivity)
  intro w
  have hsplit : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im w
  calc
    ‖D w‖ = ‖w.re • D 1 + w.im • D Complex.I‖ := by
      rw [← map_smul, ← map_smul, ← map_add, hsplit]
    _ ≤ ‖w.re • D 1‖ + ‖w.im • D Complex.I‖ := norm_add_le _ _
    _ ≤ ‖w‖ * ‖jD ξ z‖ + ‖w‖ * ‖jD ξ z‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul (Complex.abs_re_le_norm w) h₁ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm w) hI (norm_nonneg _) (norm_nonneg _))
    _ = (2 * ‖jD ξ z‖) * ‖w‖ := by ring

/-- The genuine open-disc derivative is bounded in the old raw (L^4) norm:
only interior points are used when replacing the within derivative. -/
private theorem oldDiscReader_eLpNorm_fderiv_le
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ξ : ℂ → Y} (hξ : ContDiffOn ℝ 1 ξ Floer.openDisc)
    (b : Lp (Y × Y × Y) 4 μD) (hb : (b : ℂ → Y × Y × Y) =ᵐ[μD] jD ξ) :
    eLpNorm (fderiv ℝ ξ) 4 ((volume : Measure ℂ).restrict Floer.openDisc) ≤
      ENNReal.ofReal (2 * ‖b‖) := by
  rw [← oldDiscReader_measure]
  have hO : IsOpen Floer.openDisc := isOpen_ball
  have ha : ∀ᵐ z ∂μD, z ∈ Floer.openDisc := by
    rw [oldDiscReader_measure]
    exact ae_restrict_mem hO.measurableSet
  have hm : AEStronglyMeasurable (fderiv ℝ ξ) μD := by
    rw [oldDiscReader_measure]
    exact (hξ.continuousOn_fderiv_of_isOpen hO le_rfl).aestronglyMeasurable hO.measurableSet
  calc
    _ ≤ eLpNorm ((2 : ℝ) • (fun z : ℂ ↦ ‖b z‖)) 4 μD := by
      apply eLpNorm_mono_ae_real hm
      filter_upwards [ha,hb] with z hz hjet
      have hnhds : Floer.closedDisc ∈ 𝓝 z :=
        mem_of_superset (hO.mem_nhds hz) ball_subset_closedBall
      change ‖fderiv ℝ ξ z‖ ≤ 2 * ‖b z‖
      rw [← fderivWithin_of_mem_nhds hnhds, hjet]
      exact oldDiscReader_derivativeWithin_le_jet ξ z
    _ = _ := by
      rw [eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable b),
        ← ofReal_norm, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top b)]

/-- The exact old value reader has a gradient-controlled square-root modulus
from its mark at `1`. The constant is chosen before the reader, source
vector, and observation point, without estimating the reader op norm. -/
theorem exists_ordinaryMarkedDiscArmReader_marked_displacement
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (planes : ℂ → Submodule ℝ Y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R : RealCompactDiscW1p (p := 4) planes →L[ℝ] C(Floer.closedDisc,Y)),
        ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := planes) R →
        ∀ (v : RealCompactDiscW1p (p := 4) planes) (q : Floer.closedDisc),
          ‖R v q - R v markOne‖ ≤ C * Real.sqrt ‖(q : ℂ) - 1‖ * ‖v‖ := by
  obtain ⟨C,hC,hMorrey⟩ :=
    JainFirst.NativeInterface.exists_enorm_sub_one_le_unitDisc_sqrt_eLpNorm (V := Y)
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro R hR v q
  let X := RealCompactDiscW1p (p := 4) planes
  let A : ℝ := Real.sqrt ‖(q : ℂ) - 1‖
  let Good : Set X := {w | ‖R w q - R w markOne‖ ≤ (2*C) * A * ‖w‖}
  have hEval (y : Floer.closedDisc) : Continuous (fun w : X ↦ R w y) :=
    (continuous_eval_const y).comp R.continuous
  have hGood : IsClosed Good :=
    isClosed_le ((hEval q).sub (hEval markOne)).norm (continuous_const.mul continuous_norm)
  have hDense : DenseRange (ordinaryDiscArmSmoothGenerators planes).subtype :=
    ordinaryDiscArmSmoothGenerators_denseRange planes
  have hCore : Set.range (ordinaryDiscArmSmoothGenerators planes).subtype ⊆ Good := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨ξ,hξ,_,_,hjet⟩ := w.property
    have hξo : ContDiffOn ℝ 1 ξ Floer.openDisc :=
      (hξ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono ball_subset_closedBall
    have hV := hR ξ w.val hξ hjet
    have hLp := oldDiscReader_eLpNorm_fderiv_le hξo w.val.val hjet
    have hA : 0 ≤ C * A := mul_nonneg hC (Real.sqrt_nonneg _)
    have hw : ‖w.val.val‖ = ‖w.val‖ := rfl
    have hBound : ‖ξ q - ξ markOne‖ₑ ≤
        ENNReal.ofReal ((2*C) * A * ‖w.val‖) := calc
      _ ≤ ENNReal.ofReal (C * A) *
          eLpNorm (fderiv ℝ ξ) 4 ((volume : Measure ℂ).restrict Floer.openDisc) :=
        hMorrey hξo hξ.continuousOn (q : ℂ) q.property
      _ ≤ ENNReal.ofReal (C * A) * ENNReal.ofReal (2 * ‖w.val.val‖) :=
        mul_le_mul_right hLp _
      _ = ENNReal.ofReal ((2*C) * A * ‖w.val‖) := by
        rw [← ENNReal.ofReal_mul hA, hw]
        exact congrArg ENNReal.ofReal (by ring)
    change ‖R w.val q - R w.val markOne‖ ≤ (2*C) * A * ‖w.val‖
    rw [hV q, hV markOne]
    rw [← ofReal_norm] at hBound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hBound
  exact (closure_minimal hCore hGood) (hDense v)

section LiteralMarkedKernel

variable {Y H M : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [TopologicalSpace H] {I : ModelWithCorners ℝ Y H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B : BraneData I M} {J : SmoothAlmostComplexStructure I M}
  {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} {a : MaslovTwoEvaluationFiber J μL p₀}

/-- The same estimate on the actual old marked normalization kernel. For the
original V6 chart caller, insert its same selected (q(z)) with the supplied
`MapsTo` proof, without changing (f), `R` or either completion. -/
theorem exists_ordinaryMarkedDiscArmReader_marked_displacement_on_old_slice
    (d : DiscFaceChart (L := L) (μL := μL) (p₀ := p₀) B J a 4) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R : RealCompactDiscW1p (p := 4) d.planes →L[ℝ] C(Floer.closedDisc,Y)),
        ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) R →
        ∀ (v : d.source) (q : Floer.closedDisc),
          ‖R v.val q - R v.val markOne‖ ≤ C * Real.sqrt ‖(q : ℂ) - 1‖ * ‖v‖ := by
  obtain ⟨C,hC,h⟩ := exists_ordinaryMarkedDiscArmReader_marked_displacement d.planes
  refine ⟨C,hC,?_⟩
  intro R hR v q
  change ‖R v.val q - R v.val markOne‖ ≤ C * Real.sqrt ‖(q : ℂ) - 1‖ * ‖v.val‖
  exact h R hR v.val q

end LiteralMarkedKernel

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_marked_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_marked_displacement

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_marked_displacement_on_old_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_marked_displacement_on_old_slice
