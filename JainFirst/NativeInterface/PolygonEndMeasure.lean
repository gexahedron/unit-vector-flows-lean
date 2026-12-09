module

public import JainFirst.NativeInterface.Sobolev
public import JainFirst.Floer.Cards.ClassInvariantEnds
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-!
# The literal cylindrical measure in an actual polygon end

A holomorphic end has Jacobian equal to the squared norm of its longitudinal
derivative. The density specified by CylindricalOnEnds cancels this Jacobian
exactly, for the original polygon norm's area measure.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}

/-- The interior of the actual end in complex coordinates. -/
def coordinateInterior (i : Fin (n + 1)) : Set ℂ :=
  interior (complexEndHalfStrip (decide (i = 0)))

theorem mem_coordinateInterior_iff (z : ℂ) :
    z ∈ coordinateInterior i ↔
      (z.re, z.im) ∈ interior (endHalfStrip (decide (i = 0))) := by
  change z ∈ interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹' _) ↔ _
  rw [← Complex.equivRealProdCLM.toHomeomorph.preimage_interior]
  rfl

theorem fderiv_longitudinal_eq_deriv (a : StripLikeEnd d i) {z : ℂ}
    (hz : z ∈ coordinateInterior i) :
    fderiv ℝ a.toFun (z.re, z.im) (1, 0) = deriv a.complexFun z := by
  have hU := (mem_coordinateInterior_iff z).1 hz
  have hr := (a.smooth.differentiableOn (by simp)).differentiableAt
    (mem_interior_iff_mem_nhds.1 hU)
  have hc := a.differentiableOn_complexFun.differentiableAt (isOpen_interior.mem_nhds hz)
  have h₁ := (hr.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt).fderiv
  have h₂ := (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have heq := DFunLike.congr_fun (h₁.symm.trans h₂) (1 : ℂ)
  simpa using heq

/-- The interior image of a strip-like end is an actual open set of the disc. -/
theorem isOpen_coordinateImage (a : StripLikeEnd d i) :
    IsOpen (a.complexFun '' coordinateInterior i) :=
  isOpen_image_of_differentiableOn_of_injOn isOpen_interior
    a.differentiableOn_complexFun (a.injOn_complexFun.mono interior_subset)

/-- Measurable extension of the chart outside its coordinate interior. -/
def measurableEndMap (a : StripLikeEnd d i) : ℂ → ℂ :=
  (coordinateInterior i).indicator a.complexFun

theorem measurable_measurableEndMap (a : StripLikeEnd d i) : Measurable a.measurableEndMap := by
  classical
  exact a.differentiableOn_complexFun.continuousOn.measurable_piecewise continuousOn_const
    isOpen_interior.measurableSet

theorem measurableEndMap_eq (a : StripLikeEnd d i) {z : ℂ} (hz : z ∈ coordinateInterior i) :
    a.measurableEndMap z = a.complexFun z :=
  indicator_of_mem hz _

theorem hasDerivAt_measurableEndMap (a : StripLikeEnd d i) {z : ℂ}
    (hz : z ∈ coordinateInterior i) :
    HasDerivAt a.measurableEndMap (deriv a.complexFun z) z := by
  apply (a.differentiableOn_complexFun.differentiableAt
    (isOpen_interior.mem_nhds hz)).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hz] with q hq
  exact a.measurableEndMap_eq hq

end JainFirst.Floer.StripLikeEnd

namespace JainFirst.NativeInterface

open Floer.StripLikeEnd

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {i : Fin (n + 1)}

private theorem map_end_withDensity {a : Floer.StripLikeEnd d i}
    {μ ν : Measure ℂ} {J g : ℂ → ℝ≥0∞} (hJ : Measurable J) (hg : Measurable g)
    (hmap : MeasurePreserving a.measurableEndMap (μ.withDensity J) ν)
    (hcancel : ∀ᵐ z ∂μ, J z * g (a.measurableEndMap z) = 1) :
    Measure.map a.measurableEndMap μ = ν.withDensity g := by
  have hweight : (μ.withDensity J).withDensity (g ∘ a.measurableEndMap) = μ := by
    calc
      _ = μ.withDensity (fun z ↦ J z * g (a.measurableEndMap z)) :=
        (withDensity_mul μ hJ (hg.comp hmap.measurable)).symm
      _ = μ.withDensity 1 := withDensity_congr_ae hcancel
      _ = μ := withDensity_one
  have hmapmeas := hmap.measurable
  rw [← hweight]
  ext A hA
  rw [Measure.map_apply hmapmeas hA, withDensity_apply _ (hmapmeas hA),
    withDensity_apply _ hA, ← lintegral_indicator (hmapmeas hA), ← lintegral_indicator hA,
    ← hmap.lintegral_comp (hg.indicator hA)]
  apply lintegral_congr
  intro z
  by_cases hz : a.measurableEndMap z ∈ A
  · rw [indicator_of_mem (mem_preimage.mpr hz), indicator_of_mem hz]
    rfl
  · rw [indicator_of_notMem (mem_preimage.not.mpr hz), indicator_of_notMem hz]

/-- The original polygon area measure becomes flat Lebesgue measure in actual end coordinates. -/
theorem measurePreserving_polygonEnd (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hC : CylindricalOnEnds D S δ)
    (i : Fin (n + 1)) :
    MeasurePreserving (D.endChart i).measurableEndMap
      ((volume : Measure ℂ).restrict (coordinateInterior i))
      (S.measure.restrict ((D.endChart i).complexFun '' coordinateInterior i)) := by
  let a := D.endChart i
  let U := coordinateInterior i
  let W := a.complexFun '' U
  let f := a.measurableEndMap
  let J : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2)
  have hUm : MeasurableSet U := isOpen_interior.measurableSet
  have hWm : MeasurableSet W := a.isOpen_coordinateImage.measurableSet
  have hf : Measurable f := a.measurable_measurableEndMap
  have hinj : InjOn f U := by
    intro z hz q hq h
    apply a.injOn_complexFun (interior_subset hz) (interior_subset hq)
    exact (a.measurableEndMap_eq hz).symm.trans (h.trans (a.measurableEndMap_eq hq))
  have hImage : f '' U = W :=
    (show EqOn f a.complexFun U from fun _ hz ↦ a.measurableEndMap_eq hz).image_eq
  have hJ : Measurable J := ((measurable_deriv f).norm.pow_const 2).ennreal_ofReal
  have hder (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ f z :=
    (a.hasDerivAt_measurableEndMap hz).differentiableAt
  let A (z : ℂ) := ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ)
  have hA (z : ℂ) : ENNReal.ofReal |(A z).det| = J z := by
    dsimp only [A, J]
    rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, abs_of_nonneg (by positivity)]
  have hJac : MeasurePreserving f (((volume : Measure ℂ).restrict U).withDensity J)
      ((volume : Measure ℂ).restrict W) := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℂ))
      (f' := A) hUm.nullMeasurableSet
      (fun z hz ↦ ((hder z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj
    exact ⟨hf, by simpa only [hA, hImage] using h⟩
  have hWDisc : W ⊆ Floer.openDisc := a.mapsTo_complexFun_interior.image_subset
  refine ⟨hf, ?_⟩
  have hcancel : ∀ᵐ z ∂(volume : Measure ℂ).restrict U, J z * S.density (f z) = 1 := by
    filter_upwards [ae_restrict_mem hUm] with z hz
    have hp := (mem_coordinateInterior_iff z).1 hz
    have h := (hC i (z.re, z.im) hp).2.2.1
    rw [a.fderiv_longitudinal_eq_deriv hz] at h
    change S.density (a.complexFun z) * ENNReal.ofReal (‖deriv a.complexFun z‖ ^ 2) = 1 at h
    change ENNReal.ofReal (‖deriv f z‖ ^ 2) * S.density (f z) = 1
    rw [show f z = a.complexFun z from a.measurableEndMap_eq hz,
      show deriv f z = deriv a.complexFun z from (a.hasDerivAt_measurableEndMap hz).deriv, mul_comm]
    exact h
  change Measure.map f ((volume : Measure ℂ).restrict U) = S.measure.restrict W
  rw [map_end_withDensity hJ hS.2.2.2.2.1 hJac hcancel, SobolevData.measure,
    Measure.restrict_restrict_of_subset hWDisc, restrict_withDensity hWm]

end JainFirst.NativeInterface
