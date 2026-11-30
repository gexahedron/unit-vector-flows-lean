module

public import JainFirst.NativeInterface.PolygonEndMeasure
public import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! The original weighted polygon jet becomes the ordinary weighted strip jet
under each actual holomorphic end chart, with exactly the original norm. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}

theorem fderiv_complexFun_apply (a : StripLikeEnd d i) {z : ℂ}
    (hz : z ∈ coordinateInterior i) (v : ℂ) :
    fderiv ℝ a.complexFun z v = fderiv ℝ a.toFun (z.re, z.im) (v.re, v.im) := by
  have hU := (mem_coordinateInterior_iff z).1 hz
  have hr := (a.smooth.differentiableOn (by simp)).differentiableAt
    (mem_interior_iff_mem_nhds.1 hU)
  exact DFunLike.congr_fun (hr.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt).fderiv v

end JainFirst.Floer.StripLikeEnd

namespace JainFirst.NativeInterface

open Floer.StripLikeEnd

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The half-strip coordinates of the original weighted raw jet. -/
def polygonEndJet (δ : ℝ) (ξ : ℂ → V) (z : ℂ) : V × V × V :=
  Real.exp (δ * |z.re|) • (ξ z, fderiv ℝ ξ z 1, fderiv ℝ ξ z Complex.I)

/-- Neither derivative slot acquires an extra scale on the end. -/
theorem weightedJet_eq_polygonEndJet (D : Perturbation (form := form) d)
    {S : SobolevData} {δ : ℝ} (hC : CylindricalOnEnds D S δ)
    (i : Fin (n + 1)) {ξ : ℂ → V} (hξ : DifferentiableOn ℝ ξ d.surface)
    {z : ℂ} (hz : z ∈ coordinateInterior i) :
    weightedJet S d ξ ((D.endChart i).complexFun z) =
      polygonEndJet δ (ξ ∘ (D.endChart i).complexFun) z := by
  let a := D.endChart i
  have hp := (mem_coordinateInterior_iff z).1 hz
  have hop := a.mapsTo_complexFun_interior hz
  have hmem : d.surface ∈ 𝓝 (a.complexFun z) :=
    mem_of_superset (isOpen_ball.mem_nhds hop) (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hξa : DifferentiableAt ℝ ξ (a.complexFun z) := hξ.differentiableAt hmem
  have ha := a.differentiableOn_complexFun.differentiableAt (isOpen_interior.mem_nhds hz)
  have hcomp := (hξa.hasFDerivAt.comp z (ha.hasFDerivAt.restrictScalars ℝ)).fderiv
  obtain ⟨h₁, h₂, _, hweight⟩ := hC i (z.re, z.im) hp
  change S.first (a.complexFun z) = _ at h₁
  change S.second (a.complexFun z) = _ at h₂
  change S.weight (a.complexFun z) = _ at hweight
  change weightedJet S d ξ (a.complexFun z) = polygonEndJet δ (ξ ∘ a.complexFun) z
  have hA : fderiv ℝ a.complexFun z = (fderiv ℂ a.complexFun z).restrictScalars ℝ :=
    (ha.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [← hA] at hcomp
  rw [weightedJet, polygonEndJet, h₁, h₂, hweight, fderivWithin_of_mem_nhds hmem, hcomp]
  simp only [ContinuousLinearMap.comp_apply, a.fderiv_complexFun_apply hz,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  rfl

/-- The actual local cylinder restriction is isometric on each smooth raw jet. -/
theorem eLpNorm_weightedJet_end_eq (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hC : CylindricalOnEnds D S δ)
    (i : Fin (n + 1)) {ξ : ℂ → V} (hξ : DifferentiableOn ℝ ξ d.surface)
    (p : ℝ≥0∞)
    (hMeas : AEStronglyMeasurable (weightedJet S d ξ)
      (S.measure.restrict ((D.endChart i).complexFun '' coordinateInterior i))) :
    eLpNorm (weightedJet S d ξ) p
      (S.measure.restrict ((D.endChart i).complexFun '' coordinateInterior i)) =
    eLpNorm (polygonEndJet δ (ξ ∘ (D.endChart i).complexFun)) p
      ((volume : Measure ℂ).restrict (coordinateInterior i)) := by
  rw [← eLpNorm_comp_measurePreserving hMeas (measurePreserving_polygonEnd D hS hC i)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  rw [Function.comp_apply, (D.endChart i).measurableEndMap_eq hz]
  exact weightedJet_eq_polygonEndJet D hC i hξ hz

end JainFirst.NativeInterface
