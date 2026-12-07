module

public import JainFirst.Pairwise.NativeContinuationEndpointCapsShear
public import JainFirst.Pairwise.NativeContinuationEndpointAreaBound
import all JainFirst.StripRelativeClassSmooth

/-!
# Area density of the actual full-product endpoint cap

The endpoint shear only changes the complex planar coordinate. The sphere
coordinates, their derivatives, and their contributions to the original
product symplectic form are identical before and after the shear. Thus the
complete native area correction is the explicit planar correction.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeCylindricalEdgeFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Point" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Point)

/-- The literal planar real coordinates of a cap in the full native target. -/
def endpointCapPlane (cap : Point → M) (z : Point) : Point :=
  ((cap z).1.1.re, (cap z).1.1.im)

omit W in
theorem contDiff_endpointCapPlane {cap : Point → M}
    (hcap : ContMDiff P I ∞ cap) : ContDiff ℝ ∞ (endpointCapPlane cap) := by
  have h : ContDiff ℝ ∞ (fun z : Point ↦ (cap z).1.1) :=
    (contMDiff_iff_contDiff.mp hcap.fst.fst)
  exact (Complex.reCLM.contDiff.comp h).prodMk (Complex.imCLM.contDiff.comp h)

omit W in
theorem differentiable_endpointCapPlane {cap : Point → M}
    (hcap : ContMDiff P I ∞ cap) : Differentiable ℝ (endpointCapPlane cap) :=
  (contDiff_endpointCapPlane hcap).differentiable (by simp)

omit [Fintype D] in
/-- Reassociation of the native target does not alter the planar shear. -/
theorem endpointCapPlane_endpointShearedCap (r : ℝ) (cap : Point → M) :
    endpointCapPlane (endpointShearedCap W r cap) =
      PlanarGraphContinuation.endpointCapShear
        W.outgoingProfile W.incomingProfile Real.smoothTransition r (endpointCapPlane cap) := by
  funext z
  apply Prod.ext
  · rfl
  · change (cap z).1.1.im + (-((1 - Real.smoothTransition z.2) * r)) *
        (W.incomingProfile (cap z).1.1.re - W.outgoingProfile (cap z).1.1.re) =
      (cap z).1.1.im + (-(1 - Real.smoothTransition z.2) * r) *
        (W.incomingProfile (cap z).1.1.re - W.outgoingProfile (cap z).1.1.re)
    ring

omit W in
private theorem complex_planeAreaDensity {f : Point → ℂ}
    (hf : Differentiable ℝ f) (z : Point) :
    planeAreaDensity stdComplexSymplecticForm.constSmooth.val f z =
      PlanarGraphContinuation.areaDensity (fun q ↦ ((f q).re, (f q).im)) z := by
  have hr : HasFDerivAt (fun q ↦ (f q).re)
      (Complex.reCLM.comp (fderiv ℝ f z)) z :=
    Complex.reCLM.hasFDerivAt.comp z (hf z).hasFDerivAt
  have hi : HasFDerivAt (fun q ↦ (f q).im)
      (Complex.imCLM.comp (fderiv ℝ f z)) z :=
    Complex.imCLM.hasFDerivAt.comp z (hf z).hasFDerivAt
  rw [PlanarGraphContinuation.areaDensity, (hr.prodMk hi).fderiv]
  rw [planeAreaDensity, ← SmoothBundleForm.eval₂_apply]
  change stdComplexSymplecticForm.constSmooth.eval₂ (f z)
      (mfderiv P 𝓘(ℝ, ℂ) f z (1, 0))
      (mfderiv P 𝓘(ℝ, ℂ) f z (0, 1)) = _
  rw [mfderiv_eq_fderiv, SymplecticForm.constSmooth_apply]
  simp only [stdComplexSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_symm_apply]

omit W in
private theorem planeAreaDensity_edgeForm {cap : Point → M}
    (hcap : ContMDiff P I ∞ cap) (z : Point) :
    planeAreaDensity (edgeForm D).val cap z =
      PlanarGraphContinuation.areaDensity (endpointCapPlane cap) z +
        planeAreaDensity (sphereAreaForm.prod sphereAreaForm).val (fun q ↦ (cap q).1.2) z +
        planeAreaDensity (sphereProductForm D).val (fun q ↦ (cap q).2) z := by
  have hc := (hcap.mdifferentiable (by simp)) z
  have hp := ((hcap.fst.fst).mdifferentiable (by simp)) z
  have hs := ((hcap.fst.snd).mdifferentiable (by simp)) z
  have ht := ((hcap.snd).mdifferentiable (by simp)) z
  have hplan : Differentiable ℝ (fun q ↦ (cap q).1.1) :=
    (contMDiff_iff_contDiff.mp hcap.fst.fst).differentiable (by simp)
  rw [planeAreaDensity, ← SmoothBundleForm.eval₂_apply]
  change (edgeForm D).eval₂ (cap z)
      (mfderiv P I (fun q ↦ (((cap q).1.1, (cap q).1.2), (cap q).2)) z (1, 0))
      (mfderiv P I (fun q ↦ (((cap q).1.1, (cap q).1.2), (cap q).2)) z (0, 1)) = _
  rw [mfderiv_prodMk hc.fst ht]
  unfold edgeForm
  rw [SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  rw [SmoothBundleForm.eval₂_apply (sphereProductForm D)]
  change nativeLiftedCollarForm.eval₂ (cap z).1
      (mfderiv P (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (fun q ↦ ((cap q).1.1, (cap q).1.2)) z (1, 0))
      (mfderiv P (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (fun q ↦ ((cap q).1.1, (cap q).1.2)) z (0, 1)) +
      planeAreaDensity (sphereProductForm D).val (fun q ↦ (cap q).2) z = _
  rw [mfderiv_prodMk hp hs]
  unfold nativeLiftedCollarForm
  rw [SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  rw [SmoothBundleForm.eval₂_apply stdComplexSymplecticForm.constSmooth,
    SmoothBundleForm.eval₂_apply (sphereAreaForm.prod sphereAreaForm)]
  change planeAreaDensity stdComplexSymplecticForm.constSmooth.val
      (fun q ↦ (cap q).1.1) z +
      planeAreaDensity (sphereAreaForm.prod sphereAreaForm).val (fun q ↦ (cap q).1.2) z +
      planeAreaDensity (sphereProductForm D).val (fun q ↦ (cap q).2) z = _
  exact congrArg (fun a : ℝ ↦ a +
    planeAreaDensity (sphereAreaForm.prod sphereAreaForm).val (fun q ↦ (cap q).1.2) z +
    planeAreaDensity (sphereProductForm D).val (fun q ↦ (cap q).2) z)
    (complex_planeAreaDensity hplan z)

/-- The original product form changes by exactly the planar cap correction;
all compact sphere contributions cancel literally. -/
theorem planeAreaDensity_endpointShearedCap (r : ℝ) {cap : Point → M}
    (hcap : ContMDiff P I ∞ cap) (z : Point) :
    planeAreaDensity (edgeForm D).val (endpointShearedCap W r cap) z =
      planeAreaDensity (edgeForm D).val cap z +
        PlanarGraphContinuation.areaDensity
          (PlanarGraphContinuation.endpointCapShear
            W.outgoingProfile W.incomingProfile Real.smoothTransition r
              (endpointCapPlane cap)) z -
        PlanarGraphContinuation.areaDensity (endpointCapPlane cap) z := by
  rw [planeAreaDensity_edgeForm (contMDiff_endpointShearedCap W r hcap),
    planeAreaDensity_edgeForm hcap, endpointCapPlane_endpointShearedCap]
  change _ + planeAreaDensity (sphereAreaForm.prod sphereAreaForm).val
      (fun q ↦ (cap q).1.2) z +
      planeAreaDensity (sphereProductForm D).val (fun q ↦ (cap q).2) z = _
  ring

/-- The complete native endpoint area has exactly the same endpoint primitive
correction as the planar coordinate. The native integral retains all compact
sphere contributions. -/
theorem integral_planeAreaDensity_endpointShearedCap (r : ℝ) {cap : Point → M}
    (hcap : ContMDiff P I ∞ cap) :
    (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      planeAreaDensity (edgeForm D).val (endpointShearedCap W r cap) z) =
      (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        planeAreaDensity (edgeForm D).val cap z) +
      PlanarGraphContinuation.endpointCapAreaCorrection W.outgoingProfile W.incomingProfile
        r (endpointCapPlane cap) := by
  let f := endpointCapPlane cap
  let g := PlanarGraphContinuation.endpointCapShear
    W.outgoingProfile W.incomingProfile Real.smoothTransition r f
  have hf : ContDiff ℝ 1 f := (contDiff_endpointCapPlane hcap).of_le (by simp)
  have hg : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 (PlanarGraphContinuation.endpointCapShear
      W.outgoingProfile W.incomingProfile Real.smoothTransition r (endpointCapPlane cap))
    rw [← endpointCapPlane_endpointShearedCap]
    exact (contDiff_endpointCapPlane (contMDiff_endpointShearedCap W r hcap)).of_le (by simp)
  have hco (form : SmoothTwoForm I M) :
      ContinuousOn (planeAreaDensity form.val cap) univ :=
    (form.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv isOpen_univ
      ((hcap.of_le (by simp)).contMDiffOn) (1, 0) (0, 1)
  have hc : Continuous (planeAreaDensity (edgeForm D).val cap) :=
    continuousOn_univ.mp (hco (edgeForm D))
  have hn : IntegrableOn (planeAreaDensity (edgeForm D).val cap)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfi : IntegrableOn (PlanarGraphContinuation.areaDensity f)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (PlanarGraphContinuation.continuous_areaDensity hf).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hgi : IntegrableOn (PlanarGraphContinuation.areaDensity g)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (PlanarGraphContinuation.continuous_areaDensity hg).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have heq : planeAreaDensity (edgeForm D).val (endpointShearedCap W r cap) =
      fun z ↦ planeAreaDensity (edgeForm D).val cap z +
        PlanarGraphContinuation.areaDensity g z - PlanarGraphContinuation.areaDensity f z := by
    funext z
    exact planeAreaDensity_endpointShearedCap W r hcap z
  have h₀ : ContDiff ℝ 1 W.outgoingProfile :=
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).of_le (by simp)
  have h₁ : ContDiff ℝ 1 W.incomingProfile :=
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).of_le (by simp)
  rw [heq]
  have hsub := integral_sub (hn.add hgi) hfi
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hn hgi]
  have harea := PlanarGraphContinuation.integral_areaDensity_endpointCapShear
    (e := r) h₀ h₁ (Real.smoothTransition.contDiff (n := 1)) hf
  change (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      planeAreaDensity (edgeForm D).val cap z) +
      (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        PlanarGraphContinuation.areaDensity g z) -
      (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        PlanarGraphContinuation.areaDensity f z) = _
  rw [harea]
  dsimp only [PlanarGraphContinuation.endpointCapAreaCorrection, f]
  ring

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
