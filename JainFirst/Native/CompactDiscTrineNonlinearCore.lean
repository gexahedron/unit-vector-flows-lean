module

public import JainFirst.Native.CompactDiscTrineRegularity
public import JainFirst.Native.BlockG2SmoothDiscCharts
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Native.CompactDiscTrineSlice
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.DiscSobolev

/-!
# Smooth nonlinear triangle-disc charts in the native completion

The original raw Cartesian jet completion is continuously linearly equivalent
to the weak boundary model. Transporting the existing smooth nonlinear boundary
chart through this equivalence supplies a smooth chart with the literal native
source. Its Cartesian Cauchy--Riemann section has the original native residual
as derivative, and its marked evaluation has the already computed derivative.

The source is the actual native completion, while the nonlinear target maps are
written in the fixed holomorphic product coordinates. The moving physical frame,
the common pointwise tubular realization and its compatibility with the native
conformal quotient are separate from this chart construction.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Module Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (i : Fin 3)
  (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf (triangleFactorRotation i) w)

include hplanes in
/-- A smooth nonlinear boundary chart whose source is the original completed
raw Cartesian jet space, with the original inherited norm. -/
theorem exists_compactTrineSmoothBoundaryChart :
    ∃ e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
        (boundaryMapSet hq (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧
      ContDiffOn ℝ ∞ (fun x ↦ (e x).val) e.source ∧
      HasFDerivAt (fun x ↦ (e x).val) (compactDiscWeakL planes) 0 := by
  obtain ⟨e, h0, hb, hC, hD⟩ := exists_smooth_triangleDisc_boundaryChart hq i
  let C : CompactDiscW1p (p := (q : ℝ≥0∞)) planes ≃L[ℝ]
      boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i)) :=
    compactTrineWeakEquiv hq (triangleFactorRotation i) planes hplanes
  let eN := C.toHomeomorph.transOpenPartialHomeomorph e
  have hN0 : (0 : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) ∈ eN.source := by
    change C 0 ∈ e.source
    simpa only [map_zero] using h0
  refine ⟨eN, hN0, ?_, ?_, ?_⟩
  · change e (C 0) = _
    simpa only [map_zero] using hb
  · exact hC.comp C.contDiff.contDiffOn (fun _ hx ↦ hx)
  · have hD₀ : HasFDerivAt (fun x ↦ (e x).val)
        (boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i))).subtypeL
        (C 0) := by simpa only [map_zero] using hD
    exact hD₀.comp 0 C.hasFDerivAt

private theorem compactDiscLpRead_write (u : DiscLp TrineComplexCoordinates q) :
    compactDiscLpRead (compactDiscLpWrite u) = u := by
  apply Lp.ext
  have hw := (Measure.absolutelyContinuous_of_le
    (le_of_eq compactDiscNorm_measure.symm)).ae_eq (compactDiscLpWrite_ae u)
  exact (compactDiscLpRead_ae (compactDiscLpWrite u)).trans hw

/-- The Cartesian section of the actual nonlinear maps in the fixed
holomorphic product chart, with the native area-measure target. -/
def compactTrineNonlinearResidual
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc) :=
  compactDiscLpWrite ((-2 * I : ℂ) • dbarL (e x).val)

/-- The nonlinear residual reads precisely `-2i` times the weak
Cauchy--Riemann derivative of the represented nonlinear map. -/
theorem compactTrineNonlinearResidual_read
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactDiscLpRead (compactTrineNonlinearResidual hq i planes e x) =
      (-2 * I : ℂ) • dbarL (e x).val :=
  compactDiscLpRead_write _

/-- At every chart coordinate, the section represents the actual weak
Cartesian expression `∂y u - i ∂x u` of the nonlinear boundary map. -/
theorem compactTrineNonlinearResidual_ae
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactTrineNonlinearResidual hq i planes e x =ᵐ[
      surfaceMeasure compactDiscNorm Floer.openDisc] fun z ↦
        derivativeL (e x).val z I - I • derivativeL (e x).val z 1 := by
  have h := (compactDiscLpWrite_ae ((-2 * I : ℂ) • dbarL (e x).val))
  apply h.trans
  apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
  filter_upwards [Lp.coeFn_smul (-2 * I : ℂ) (dbarL (e x).val),
    (conjWirtingerPartL (E := TrineComplexCoordinates)).coeFn_compLpL
      (derivativeL (e x).val)] with z hz hd
  rw [hz, Pi.smul_apply]
  change (-2 * I : ℂ) •
    ((conjWirtingerPartL.compLpL q discMeasure) (derivativeL (e x).val) z) = _
  rw [hd]
  change (-2 * I : ℂ) • ((2 : ℂ)⁻¹ •
    (derivativeL (e x).val z 1 + I • derivativeL (e x).val z I)) = _
  rw [smul_smul]
  have he : (-2 * I : ℂ) * (2 : ℂ)⁻¹ = -I := by ring
  rw [he, smul_add, smul_smul]
  simp only [neg_mul, I_mul_I, neg_neg, one_smul, neg_smul]
  abel

/-- In the native target norm the nonlinear Cartesian equation is smooth
on the same chart source. -/
theorem contDiffOn_compactTrineNonlinearResidual
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (hC : ContDiffOn ℝ ∞ (fun x ↦ (e x).val) e.source) :
    ContDiffOn ℝ ∞ (compactTrineNonlinearResidual hq i planes e) e.source := by
  let W := compactDiscLpWrite (F := TrineComplexCoordinates) (p := (q : ℝ≥0∞))
  exact W.contDiff.comp_contDiffOn
    ((dbarL.contDiff.comp_contDiffOn hC).const_smul (-2 * I : ℂ))

/-- The derivative of the nonlinear native equation is the original
Cartesian residual, not an independently chosen operator. -/
theorem hasFDerivAt_compactTrineNonlinearResidual
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (hD : HasFDerivAt (fun x ↦ (e x).val) (compactDiscWeakL planes) 0) :
    HasFDerivAt (compactTrineNonlinearResidual hq i planes e)
      (compactDiscResidualL planes) 0 := by
  let W := compactDiscLpWrite (F := TrineComplexCoordinates) (p := (q : ℝ≥0∞))
  have hd := W.hasFDerivAt.comp 0
    ((dbarL.hasFDerivAt.comp 0 hD).const_smul (-2 * I : ℂ))
  have he : W.comp
      ((-2 * I : ℂ) • (dbarL.comp (compactDiscWeakL planes))) =
        compactDiscResidualL planes := by
    apply ContinuousLinearMap.ext
    intro x
    apply compactDiscLpRead_injective
    rw [ContinuousLinearMap.comp_apply, compactDiscLpRead_write,
      compactDiscResidualL_eq_dbarL]
    rfl
  rwa [he] at hd

/-- The exact nonlinear equation vanishes if and only if its represented
boundary map is weakly holomorphic. -/
theorem compactTrineNonlinearResidual_eq_zero_iff
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactTrineNonlinearResidual hq i planes e x = 0 ↔ dbarL (e x).val = 0 := by
  have hc : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  constructor
  · intro hx
    have h := compactTrineNonlinearResidual_read hq i planes e x
    rw [hx, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hc
  · intro hx
    apply compactDiscLpRead_injective
    rw [map_zero, compactTrineNonlinearResidual_read, hx, smul_zero]

/-- The marked value of the actual nonlinear map, in the explicit local
trine boundary coordinates at the normalized mark `1`. -/
def compactTrineNonlinearEvaluation
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) : TrineSplitPlane :=
  markedBoundaryReadout i
    (representativeL hq (e x).val (circleInclusion 1) -
      representativeL hq (e 0).val (circleInclusion 1))

/-- Evaluation in the actual nonlinear boundary coordinates is smooth
on the same native chart. -/
theorem contDiffOn_compactTrineNonlinearEvaluation
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (hC : ContDiffOn ℝ ∞ (fun x ↦ (e x).val) e.source) :
    ContDiffOn ℝ ∞ (compactTrineNonlinearEvaluation hq i planes e) e.source := by
  let R := (ContinuousMap.evalCLM ℝ (circleInclusion 1)).comp (representativeL (E := TrineComplexCoordinates) hq)
  exact (markedBoundaryReadout i).contDiff.comp_contDiffOn
    ((R.contDiff.comp_contDiffOn hC).sub contDiffOn_const)

/-- The nonlinear marked value has exactly the native tangent readout
as its derivative at the reference disc. -/
theorem hasFDerivAt_compactTrineNonlinearEvaluation
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (hD : HasFDerivAt (fun x ↦ (e x).val) (compactDiscWeakL planes) 0) :
    HasFDerivAt (compactTrineNonlinearEvaluation hq i planes e)
      (compactTrineEvaluation (triangleFactorRotation i) hq planes hplanes) 0 := by
  let R := (ContinuousMap.evalCLM ℝ (circleInclusion 1)).comp (representativeL (E := TrineComplexCoordinates) hq)
  have hd := (markedBoundaryReadout i).hasFDerivAt.comp 0
    ((R.hasFDerivAt.comp 0 hD).sub_const (R (e 0).val))
  have he : (markedBoundaryReadout i).comp (R.comp (compactDiscWeakL planes)) =
      compactTrineEvaluation (triangleFactorRotation i) hq planes hplanes := by
    apply ContinuousLinearMap.ext
    intro x
    change splitPlaneProjection (markedBoundaryShear i
      (representativeL hq (compactDiscWeakL planes x) (circleInclusion 1))) = _
    rw [markedBoundaryShear_apply,
      ← compactTrineEvaluation_value (triangleFactorRotation i) hq planes hplanes x,
      splitPlaneProjection_subtype]
  rwa [he] at hd

private theorem exists_smooth_zeroChart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (A : E ≃L[ℝ] F) (hD : HasFDerivAt f A.toContinuousLinearMap 0)
    (U₀ : Set E) (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    (hC : ContDiffOn ℝ ∞ f U₀) (hf0 : f 0 = 0) :
    ∃ chart : OpenPartialHomeomorph E F,
      0 ∈ chart.source ∧ chart 0 = 0 ∧ 0 ∈ chart.target ∧
      (chart : E → F) = f ∧ chart.source ⊆ U₀ ∧
      ContDiffOn ℝ ∞ chart chart.source ∧
      ContDiffOn ℝ ∞ chart.symm chart.target ∧
      ContDiffAt ℝ ∞ chart 0 ∧ ContDiffAt ℝ ∞ chart.symm 0 := by
  have hC₀ : ContDiffAt ℝ ∞ f 0 := hC.contDiffAt (hU₀.mem_nhds h0)
  let eF := hC₀.toOpenPartialHomeomorph f hD (by simp)
  have hCd : ContinuousOn (fderiv ℝ f) U₀ :=
    (hC.fderiv_of_isOpen (m := 0) hU₀ (by simp)).continuousOn
  let U : Set E := U₀ ∩ {x | (fderiv ℝ f x).IsInvertible}
  have hU : IsOpen U := hCd.isOpen_inter_preimage hU₀
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let chart := eF.restrOpen U hU
  have hc0 : (0 : E) ∈ chart.source :=
    ⟨hC₀.mem_toOpenPartialHomeomorph_source hD (by simp), h0, A, hD.fderiv.symm⟩
  have hcF : (chart : E → F) = f := rfl
  have hct0 : (0 : F) ∈ chart.target := by
    have h := chart.map_source hc0
    rwa [hcF, hf0] at h
  have hInv : ContDiffAt ℝ ∞ chart.symm 0 := by
    have h := hC₀.to_localInverse hD (by simp)
    rw [hf0] at h
    exact h
  have hInvOn : ContDiffOn ℝ ∞ chart.symm chart.target := by
    intro y hy
    have hx : chart.symm y ∈ U := (chart.map_target hy).2
    obtain ⟨B, hB⟩ := hx.2
    have hc : ContDiffAt ℝ ∞ f (chart.symm y) :=
      (hC _ hx.1).contDiffAt (hU₀.mem_nhds hx.1)
    apply ContDiffAt.contDiffWithinAt
    apply chart.contDiffAt_symm (f₀' := B) hy
    · rw [hcF, hB]
      exact (hc.differentiableAt (by simp)).hasFDerivAt
    · rw [hcF]
      exact hc
  exact ⟨chart, hc0, hf0, hct0, hcF, fun _ hx ↦ hx.2.1,
    hC.mono (fun _ hx ↦ hx.2.1), hInvOn, hC₀, hInv⟩


end JainFirst.NativeInterface.V2
