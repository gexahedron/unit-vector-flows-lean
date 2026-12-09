module

public import JainFirst.Unconditional.Extraction.EnergyArea.EndCutoff
public import JainFirst.Unconditional.Extraction.EnergyArea.EndFluxAverage
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonAreaLimit
import all JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonIntegration
import all JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonAreaLimit

/-! The cutoff derivative in an actual conformal end chart, including its sign. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer
open NativeInterface.PolygonEndLocalization (signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "OneForm" => (ℂ [⋀^Fin 1]→L[ℝ] ℝ)

/-- Inputs have positive flux and the output has negative flux. -/
@[expose] def endOrientation {n : ℕ} (i : Fin (n + 1)) : ℝ := if i = 0 then -1 else 1

theorem endOrientation_ne_zero {n : ℕ} (i : Fin (n + 1)) : endOrientation i ≠ 0 := by
  by_cases hi : i = 0 <;> simp [endOrientation, hi]

theorem abs_endOrientation {n : ℕ} (i : Fin (n + 1)) : |endOrientation i| = 1 := by
  by_cases hi : i = 0 <;> simp [endOrientation, hi]

theorem signedEndLength_eq_orientation {n : ℕ} (i : Fin (n + 1)) (q : ℝ × ℝ) :
    signedEndLength i q = endOrientation i * q.1 := by
  by_cases hi : i = 0 <;> simp [signedEndLength, endOrientation, hi]

private theorem complexLinear_apply (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L w = w.re * L 1 + w.im * L Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  calc
    _ = L (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg L hw
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- The exact conformal Jacobian for the wedge of two real covectors. -/
theorem complexWedge_mul_normSq (L K : ℂ →L[ℝ] ℝ) (a : ℂ) :
    Complex.normSq a * (L 1 * K Complex.I - L Complex.I * K 1) =
      L a * K (Complex.I * a) - L (Complex.I * a) * K a := by
  rw [complexLinear_apply L a, complexLinear_apply K (Complex.I * a),
    complexLinear_apply L (Complex.I * a), complexLinear_apply K a]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, Complex.normSq_apply]
  ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))

/-- The two-form coefficient contributed by one transition band. -/
@[expose] def endMaskFlux (α : ℂ → OneForm) (R : ℝ) (i : Fin (n + 1)) (w : ℂ) : ℝ :=
  deriv Real.smoothTransition (endDepth D coord i w - R) *
    (fderiv ℝ (endDepth D coord i) w 1 * α w (fun _ ↦ Complex.I) -
      fderiv ℝ (endDepth D coord i) w Complex.I * α w (fun _ ↦ 1))

theorem endDepth_fderiv_chart (i : Fin (n + 1)) {q : ℝ × ℝ}
    (hq : q ∈ interior (endHalfStrip (decide (i = 0)))) :
    let e := (D.endChart i).toFun
    fderiv ℝ (endDepth D coord i) (e q) (fderiv ℝ e q (1, 0)) = endOrientation i ∧
    fderiv ℝ (endDepth D coord i) (e q) (fderiv ℝ e q (0, 1)) = 0 := by
  let e := (D.endChart i).toFun
  have he : DifferentiableAt ℝ e q :=
    ((D.endChart i).smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hq)).differentiableAt (by simp)
  have hd := (contDiffAt_endDepth D coord i ((D.endChart i).mapsTo_surface (interior_subset hq))).differentiableAt
    (by simp)
  have hcomp : (endDepth D coord i ∘ e) =ᶠ[𝓝 q] signedEndLength i := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hq] with p hp
    exact endDepth_chart D coord i hp
  have hs : HasFDerivAt (signedEndLength i)
      (endOrientation i • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    rw [show signedEndLength i = (fun p : ℝ × ℝ ↦ endOrientation i * p.1) from
      funext (signedEndLength_eq_orientation i)]
    exact (hasFDerivAt_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) q).const_mul (endOrientation i)
  have h := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q hd he, hs.fderiv] at h
  exact ⟨by simpa only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.coe_fst', Prod.fst, smul_eq_mul, mul_one] using DFunLike.congr_fun h (1, 0),
    by simpa only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.coe_fst', Prod.fst, smul_eq_mul, mul_zero] using DFunLike.congr_fun h (0, 1)⟩

/-- Pulling a transition-band term back by the actual conformal chart gives
the signed one-dimensional transition weight times the Hamiltonian value. -/
theorem endMaskFlux_pullback (α : ℂ → OneForm) (R : ℝ) (i : Fin (n + 1))
    (h : ℝ × ℝ → ℝ)
    (hmatch : ∀ q ∈ interior (endHalfStrip (decide (i = 0))), ∀ v : ℝ × ℝ,
      α ((D.endChart i).toFun q) (fun _ ↦ fderiv ℝ (D.endChart i).toFun q v) = v.2 * h q)
    {q : ℝ × ℝ} (hq : q ∈ interior (endHalfStrip (decide (i = 0)))) :
    Complex.normSq (fderiv ℝ (D.endChart i).toFun q (1, 0)) *
        endMaskFlux D coord α R i ((D.endChart i).toFun q) =
      endOrientation i * deriv Real.smoothTransition (signedEndLength i q - R) * h q := by
  let e := (D.endChart i).toFun
  let a := fderiv ℝ e q (1, 0)
  let K := (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (α (e q))
  have hK (v : ℂ) : K v = α (e q) (fun _ ↦ v) := by
    simp only [K, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
  have hs := endDepth_fderiv_chart D coord i hq
  have hconf := (D.endChart i).conformal q hq
  have h₀ : K a = 0 := by simpa only [hK, zero_mul] using hmatch q hq (1, 0)
  have h₁ : K (Complex.I * a) = h q := by
    rw [← hconf]
    simpa only [hK, one_mul] using hmatch q hq (0, 1)
  have hd₁ : fderiv ℝ (endDepth D coord i) (e q) (Complex.I * a) = 0 := by
    rw [← hconf]
    exact hs.2
  have hw := complexWedge_mul_normSq (fderiv ℝ (endDepth D coord i) (e q)) K a
  rw [h₀, h₁, hs.1, hd₁, mul_zero, sub_zero, hK, hK] at hw
  unfold endMaskFlux
  rw [endDepth_chart D coord i (interior_subset hq)]
  change Complex.normSq a * (deriv Real.smoothTransition (signedEndLength i q - R) * _) = _
  rw [mul_left_comm, hw]
  ring

private theorem endMaskFlux_zero_off_tail (α : ℂ → OneForm) {R : ℝ} (hR : 0 < R)
    (i : Fin (n + 1)) {w : ℂ} (hw : w ∈ openDisc)
    (hnot : w ∉ endTailImage D i 0) : endMaskFlux D coord α R i w = 0 := by
  have hd : endDepth D coord i w ≤ 0 := by
    by_contra! h
    apply hnot
    rw [endTailImage_eq D coord le_rfl]
    exact ⟨hw, DiscBoundaryExpansion.openDisc_subset_surface d hw, h⟩
  rw [endMaskFlux, Real.smoothTransition.deriv_of_neg (by linarith), zero_mul]

private theorem endFluxWeight_zero_off_tail (h : ℝ × ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (i : Fin (n + 1)) {q : ℝ × ℝ} (hq : q ∈ openStrip \ openEndTail i 0) :
    endOrientation i * deriv Real.smoothTransition (signedEndLength i q - R) * h q = 0 := by
  have hd : signedEndLength i q ≤ 0 := le_of_not_gt fun hd ↦ hq.2 ⟨hq.1, hd⟩
  rw [Real.smoothTransition.deriv_of_neg (by linarith), mul_zero, zero_mul]

variable (α : ℂ → OneForm) (i : Fin (n + 1)) (h : ℝ × ℝ → ℝ)
  (hh : Continuous h) {B : ℝ} (hB : ∀ q, ‖h q‖ ≤ B)
  (hmatch : ∀ q ∈ interior (endHalfStrip (decide (i = 0))), ∀ v : ℝ × ℝ,
    α ((D.endChart i).toFun q) (fun _ ↦ fderiv ℝ (D.endChart i).toFun q v) = v.2 * h q)

include hh hB in
private theorem integrableOn_endFluxWeight (R : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ ↦
      endOrientation i * deriv Real.smoothTransition (signedEndLength i q - R) * h q) openStrip := by
  have hi := (integrable_endFluxWeight hh hB (endOrientation_ne_zero i) R).const_mul (endOrientation i)
  have hs : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext q
    simp only [openStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [IntegrableOn, hs, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  simpa only [signedEndLength_eq_orientation, mul_assoc] using hi

include hh hB hmatch in
/-- Every transition-band term is integrable on the original open disc. -/
theorem integrableOn_endMaskFlux {R : ℝ} (hR : 0 < R) :
    IntegrableOn (endMaskFlux D coord α R i) openDisc := by
  let e := (D.endChart i).toFun
  let U := openEndTail i 0
  have hU : IsOpen U := openEndTail_isOpen i 0
  have hsub : U ⊆ interior (endHalfStrip (decide (i = 0))) := openEndTail_subset_interior i le_rfl
  have he : ∀ q ∈ U, DifferentiableAt ℝ e q := fun q hq ↦
    ((D.endChart i).smooth.contDiffAt (mem_interior_iff_mem_nhds.mp (hsub hq))).differentiableAt (by simp)
  have hUstrip : U ⊆ openStrip := fun _ hq ↦ hq.1
  have hf : IntegrableOn (fun q ↦ Complex.normSq (fderiv ℝ e q (1, 0)) *
      endMaskFlux D coord α R i (e q)) U := by
    refine ((integrableOn_endFluxWeight i h hh hB R).mono_set hUstrip).congr_fun
      (fun q hq ↦ (endMaskFlux_pullback D coord α R i h hmatch (hsub hq)).symm) hU.measurableSet
  have hi : IntegrableOn (endMaskFlux D coord α R i) (endTailImage D i 0) :=
    (integrableOn_stripConformal_iff hU he (fun q hq ↦ (D.endChart i).conformal q (hsub hq))
      ((D.endChart i).inj.mono (hsub.trans interior_subset)) _).2 hf
  exact hi.of_forall_sdiff_eq_zero isOpen_ball.measurableSet fun w hw ↦
    endMaskFlux_zero_off_tail D coord α hR i hw.1 hw.2

include hmatch in
/-- The integrated source transition is exactly the signed flux in the end's
physical strip coordinates. -/
theorem integral_endMaskFlux {R : ℝ} (hR : 0 < R) :
    (∫ w in openDisc, endMaskFlux D coord α R i w) =
      ∫ q in openStrip, endOrientation i *
        deriv Real.smoothTransition (endOrientation i * q.1 - R) * h q := by
  let e := (D.endChart i).toFun
  let U := openEndTail i 0
  have hU : IsOpen U := openEndTail_isOpen i 0
  have hsub : U ⊆ interior (endHalfStrip (decide (i = 0))) := openEndTail_subset_interior i le_rfl
  have he : ∀ q ∈ U, DifferentiableAt ℝ e q := fun q hq ↦
    ((D.endChart i).smooth.contDiffAt (mem_interior_iff_mem_nhds.mp (hsub hq))).differentiableAt (by simp)
  have himage : endTailImage D i 0 ⊆ openDisc := by
    rw [endTailImage_eq D coord le_rfl]
    exact inter_subset_left
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet himage
      (fun w hw ↦ endMaskFlux_zero_off_tail D coord α hR i hw.1 hw.2)]
  change (∫ w in e '' U, endMaskFlux D coord α R i w) = _
  rw [integral_stripConformal_pullback hU he (fun q hq ↦ (D.endChart i).conformal q (hsub hq))
    ((D.endChart i).inj.mono (hsub.trans interior_subset))]
  rw [setIntegral_congr_fun hU.measurableSet
    (fun q hq ↦ endMaskFlux_pullback D coord α R i h hmatch (hsub hq))]
  simp_rw [← signedEndLength_eq_orientation]
  symm
  have hUstrip : U ⊆ openStrip := fun _ hq ↦ hq.1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_Ioo.preimage continuous_snd).measurableSet hUstrip
  exact fun q hq ↦ endFluxWeight_zero_off_tail h hR i hq

include hh hB hmatch in
/-- Each original transition-band integral converges to the appropriate signed
Hamiltonian action, with no error term left at the puncture. -/
theorem tendsto_integral_endMaskFlux {b : ℝ → ℝ}
    (hlim : ∀ t ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun s : ℝ ↦ h ((endOrientation i)⁻¹ * s, t)) atTop (𝓝 (b t))) :
    Tendsto (fun R : ℝ ↦ ∫ w in openDisc, endMaskFlux D coord α R i w) atTop
      (𝓝 (endOrientation i * ∫ t in Ioo (0 : ℝ) 1, b t)) := by
  have hl := tendsto_integral_endFlux hh hB (endOrientation_ne_zero i) hlim
  rw [abs_endOrientation, inv_one, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (integral_endMaskFlux D coord α i h hmatch hR).symm

end JainFirst.Unconditional.Extraction.EnergyArea
