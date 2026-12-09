module

public import JainFirst.Native.CompactDiscTrineNonlinearCore
import all JainFirst.Native.CompactDiscTrineNonlinearCore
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
# Smooth equation and marked-value coordinates for native triangle discs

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

set_option backward.isDefEq.respectTransparency true in
/-- After the two actual source directions are removed, the nonlinear
Cartesian equation together with one marked boundary evaluation is a local
smooth coordinate system in the original native norms. -/
theorem exists_compactTrineEquationEvaluationChart :
    ∃ e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
        (boundaryMapSet hq (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧
      ContDiffOn ℝ ∞ (fun x ↦ (e x).val) e.source ∧
      HasFDerivAt (fun x ↦ (e x).val) (compactDiscWeakL planes) 0 ∧
      ∃ chart : OpenPartialHomeomorph
        (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker
        (Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc) ×
          TrineSplitPlane),
        0 ∈ chart.source ∧ chart 0 = 0 ∧ 0 ∈ chart.target ∧
        (∀ x, chart x = (compactTrineNonlinearResidual hq i planes e x.val,
          compactTrineNonlinearEvaluation hq i planes e x.val)) ∧
        (∀ x ∈ chart.source, x.val ∈ e.source) ∧
        ContDiffOn ℝ ∞ chart chart.source ∧
        ContDiffOn ℝ ∞ chart.symm chart.target ∧
        ContDiffAt ℝ ∞ chart 0 ∧ ContDiffAt ℝ ∞ chart.symm 0 := by
  obtain ⟨e, h0, hb, hC, hD⟩ :=
    exists_compactTrineSmoothBoundaryChart hq i planes hplanes
  let slice := compactTrineSlice (triangleFactorRotation i) hq planes hplanes
  let N := CompactDiscW1p (p := (q : ℝ≥0∞)) planes
  let T := Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc)
  have hclosed : IsClosed (N : Set (Lp
      (TrineComplexCoordinates × TrineComplexCoordinates × TrineComplexCoordinates)
        q (surfaceMeasure compactDiscNorm Floer.openDisc))) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace N := hclosed.completeSpace_coe
  let : CompleteSpace slice.ker := slice.isClosed_ker.completeSpace_coe
  let inc : slice.ker →L[ℝ] N := slice.ker.subtypeL
  have hinc : HasFDerivAt inc inc (0 : slice.ker) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := slice.ker) (F := N) inc
  have hincC : ContDiff ℝ ∞ inc :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := slice.ker) (F := N) (n := ∞) inc
  let f := compactTrineNonlinearResidual hq i planes e
  let ev := compactTrineNonlinearEvaluation hq i planes e
  let F : slice.ker → T × TrineSplitPlane :=
    fun x ↦ (f x.val, ev x.val)
  let D := (compactTrineSlicedResidualL hq (triangleFactorRotation i) planes hplanes).prod
    (compactTrineSlicedEvaluation hq (triangleFactorRotation i) planes hplanes)
  obtain ⟨Q, hQR, hQL⟩ := compactTrineSliced_inverse hq (triangleFactorRotation i) planes hplanes
  let C := ContinuousLinearEquiv.equivOfInverse' D Q hQR hQL
  have hFD : HasFDerivAt F D 0 := by
    have h₁ : HasFDerivAt (fun x : slice.ker ↦ f x.val)
        ((compactDiscResidualL planes).comp inc) 0 :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := slice.ker) (F := N)
        (G := Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc))
        (f := inc) (g := f) 0
        (by simpa only [map_zero] using
          hasFDerivAt_compactTrineNonlinearResidual hq i planes e hD) hinc
    have h₂ : HasFDerivAt (fun x : slice.ker ↦ ev x.val)
        ((compactTrineEvaluation (triangleFactorRotation i) hq planes hplanes).comp inc) 0 :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := slice.ker) (F := N) (G := TrineSplitPlane)
        (f := inc) (g := ev) 0
        (by simpa only [map_zero] using
          hasFDerivAt_compactTrineNonlinearEvaluation hq i planes hplanes e hD) hinc
    change HasFDerivAt F
      (((compactDiscResidualL planes).comp inc).prod
        ((compactTrineEvaluation (triangleFactorRotation i) hq planes hplanes).comp inc)) 0
    exact HasFDerivAt.prodMk (𝕜 := ℝ) (E := slice.ker)
      (F := Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc))
      (G := TrineSplitPlane) h₁ h₂
  have hCE : C.toContinuousLinearMap = D :=
    ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse' D Q hQR hQL
  have hFDC : HasFDerivAt F C.toContinuousLinearMap 0 := hCE.symm ▸ hFD
  have hF0 : F 0 = 0 := by
    apply Prod.ext
    · apply (compactTrineNonlinearResidual_eq_zero_iff hq i planes e 0).2
      rw [hb]
      exact dbarL_triangleDiscSobolev i
    · change markedBoundaryReadout i (_ - _) = 0
      simp only [ZeroMemClass.coe_zero, sub_self, map_zero]
  let U₀ : Set slice.ker := Subtype.val ⁻¹' e.source
  have hU₀ : IsOpen U₀ := e.open_source.preimage continuous_subtype_val
  have hU₀0 : (0 : slice.ker) ∈ U₀ := by
    change (↑(0 : slice.ker) : N) ∈ e.source
    simpa only [ZeroMemClass.coe_zero] using h0
  have hincOn : ContDiffOn ℝ ∞ inc U₀ :=
    ContDiff.contDiffOn (𝕜 := ℝ) (E := slice.ker) (F := N) (n := ∞) hincC
  have hFOn : ContDiffOn ℝ ∞ F U₀ := by
    have h₁ : ContDiffOn ℝ ∞ (fun x : slice.ker ↦ f x.val) U₀ :=
      ContDiffOn.comp (𝕜 := ℝ) (E := slice.ker) (F := N) (G := T)
        (g := f) (f := inc) (s := U₀) (t := e.source)
        (contDiffOn_compactTrineNonlinearResidual hq i planes e hC) hincOn (fun _ hx ↦ hx)
    have h₂ : ContDiffOn ℝ ∞ (fun x : slice.ker ↦ ev x.val) U₀ :=
      ContDiffOn.comp (𝕜 := ℝ) (E := slice.ker) (F := N) (G := TrineSplitPlane)
        (g := ev) (f := inc) (s := U₀) (t := e.source)
        (contDiffOn_compactTrineNonlinearEvaluation hq i planes e hC) hincOn (fun _ hx ↦ hx)
    exact ContDiffOn.prodMk (𝕜 := ℝ) (E := slice.ker) (F := T) (G := TrineSplitPlane) h₁ h₂
  obtain ⟨chart, hc0, hc00, ht0, heq, hsrc, hFC, hIC, hFC₀, hIC₀⟩ :=
    exists_smooth_zeroChart (E := slice.ker) (F := T × TrineSplitPlane)
      F C hFDC U₀ hU₀ hU₀0 hFOn hF0
  exact ⟨e, h0, hb, hC, hD, chart, hc0, hc00, ht0, fun x ↦ congrFun heq x,
    fun _ hx ↦ hsrc hx, hFC, hIC, hFC₀, hIC₀⟩

/-- The native marked solution branch is smooth in its three boundary
coordinates. It solves the exact nonlinear equation and is unique in one
open neighbourhood of the reference disc. -/
theorem exists_compactTrineMarkedBranch :
    ∃ (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
        (boundaryMapSet hq (triangleChartLagrangian i)))
      (U : Set (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker)
      (V : Set TrineSplitPlane)
      (branch : TrineSplitPlane →
        (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker),
      e 0 = triangleBoundaryDisc hq i ∧ IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
      branch 0 = 0 ∧ ContDiffOn ℝ ∞ branch V ∧ ContDiffAt ℝ ∞ branch 0 ∧
      (∀ x ∈ U, x.val ∈ e.source) ∧
      (∀ a ∈ V, branch a ∈ U ∧ (branch a).val ∈ e.source ∧
        dbarL (e (branch a).val).val = 0 ∧
        compactTrineNonlinearEvaluation hq i planes e (branch a).val = a) ∧
      (∀ a ∈ V, ∀ x ∈ U,
        (dbarL (e x.val).val = 0 ∧ compactTrineNonlinearEvaluation hq i planes e x.val = a) ↔
          x = branch a) := by
  obtain ⟨e, _, hb, _, _, chart, hc0, hc00, ht0, heq, hsrc, _, hInvOn, _, hInv⟩ :=
    exists_compactTrineEquationEvaluationChart hq i planes hplanes
  let T := Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc)
  let inc : TrineSplitPlane →L[ℝ] T × TrineSplitPlane := ContinuousLinearMap.inr ℝ T _
  let V := inc ⁻¹' chart.target
  let branch := fun a : TrineSplitPlane ↦ chart.symm (inc a)
  have hb0 : branch 0 = 0 := by
    change chart.symm (inc 0) = 0
    rw [map_zero, ← hc00]
    exact chart.left_inv hc0
  have htarget (a : TrineSplitPlane) (ha : a ∈ V) : inc a ∈ chart.target := ha
  have hbranch (a : TrineSplitPlane) (ha : a ∈ V) : branch a ∈ chart.source :=
    chart.map_target (htarget a ha)
  have hvalues (a : TrineSplitPlane) (ha : a ∈ V) :
      compactTrineNonlinearResidual hq i planes e (branch a).val = 0 ∧
      compactTrineNonlinearEvaluation hq i planes e (branch a).val = a := by
    have h := chart.right_inv (htarget a ha)
    rw [heq] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨e, chart.source, V, branch, hb, chart.open_source, hc0,
    chart.open_target.preimage inc.continuous, ?_, hb0,
    hInvOn.comp inc.contDiff.contDiffOn (fun _ hx ↦ hx), ?_, hsrc, ?_, ?_⟩
  · change inc 0 ∈ chart.target
    simpa only [map_zero] using ht0
  · have hI : ContDiffAt ℝ ∞ chart.symm (inc 0) := by
      simpa only [map_zero] using hInv
    exact hI.comp 0 inc.contDiff.contDiffAt
  · intro a ha
    exact ⟨hbranch a ha, hsrc _ (hbranch a ha),
      (compactTrineNonlinearResidual_eq_zero_iff hq i planes e _).1 (hvalues a ha).1,
      (hvalues a ha).2⟩
  · intro a ha x hx
    constructor
    · rintro ⟨hzero, heval⟩
      apply chart.injOn hx (hbranch a ha)
      rw [heq, heq, (hvalues a ha).1, (hvalues a ha).2, heval,
        (compactTrineNonlinearResidual_eq_zero_iff hq i planes e x.val).2 hzero]
    · rintro rfl
      exact ⟨(compactTrineNonlinearResidual_eq_zero_iff hq i planes e _).1 (hvalues a ha).1,
        (hvalues a ha).2⟩

end JainFirst.NativeInterface.V2
