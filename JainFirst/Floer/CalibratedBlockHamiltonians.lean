module

public import JainFirst.Floer.ConsecutiveBlockHamiltonians
public import JainFirst.Floer.AffineHarmonicComponentLimits
public import JainFirst.Floer.PolygonFamilyDifferentials
public import JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.Floer.AffineHarmonicComponentLimits
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.CenteredCayleyTime
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripBoundaryLabels
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.SingleComponentCalibration

/-! Exact block Hamiltonian readback in a calibrated reference component. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace MarkedAffineSplice

variable {n m : ℕ}

/-- Keep the actual output frame of the reference component and let the
finite center vary independently in its real affine coordinate. -/
def centeredReferenceTime (d : PolygonDomain m) (c : ℝ) (z : ℂ) : ℝ :=
  centeredTime c ((outputFrame d).toFun z)

theorem centeredReferenceTime_coordinate (d : PolygonDomain m) (c : ℝ) (z : ℂ) :
    centeredReferenceTime d c z = (stripLog (outputHalfPlaneCoordinate d z - (c : ℂ))).im := by
  unfold centeredReferenceTime centeredTime outputHalfPlaneCoordinate
  rfl

theorem centeredReferenceTime_joint_contDiffAt (d : PolygonDomain m) (c : ℝ) {z : ℂ}
    (hz : z ∈ d.surface) (hc : outputHalfPlaneCoordinate d z ≠ (c : ℂ)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ centeredReferenceTime d p.1 p.2) (c,z) := by
  let F (p : ℝ × ℂ) : ℝ × ℂ := (p.1,(outputFrame d).toFun p.2)
  have hF : ContDiff ℝ ∞ F := by
    simp only [F,DomainTree.outputFrame_toFun_eq]
    exact contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  obtain ⟨hDisc,hOne⟩ := DomainTree.outputFrame_on_surface hz
  have h := centeredTime_joint_contDiffAt c hDisc hOne (sub_ne_zero.mpr hc)
  exact h.comp (c,z) (f := F) (g := fun p : ℝ × ℂ ↦ centeredTime p.1 p.2) hF.contDiffAt

/-- The actual within-source derivative has a smooth ambient model as the center varies. -/
theorem centeredReferenceTime_sourceDiff_contDiffAt (d : PolygonDomain m) (c : ℝ) {z : ℂ}
    (hz : z ∈ d.surface) (hc : outputHalfPlaneCoordinate d z ≠ (c : ℂ)) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ fderiv ℝ (centeredReferenceTime d p.1) p.2 v) (c,z) :=
  sourcePartialDerivative_contDiffAt (centeredReferenceTime_joint_contDiffAt d c hz hc) v

def centeredReferenceCovector {M : Type} (H : ℝ × M → ℝ)
    (d : PolygonDomain m) (c : ℝ) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  H (centeredReferenceTime d c z,x) • fderiv ℝ (centeredReferenceTime d c) z

private theorem stripLog_im_pos_mul (u : ℂ) {a : ℝ} (ha : 0 < a) :
    (stripLog ((a : ℂ) * u)).im = (stripLog u).im := by
  rw [UnaryStrip.stripLog_im_argument,UnaryStrip.stripLog_im_argument,
    show -Complex.I * ((a : ℂ) * u) = (a : ℂ) * (-Complex.I * u) by ring,Complex.arg_real_mul _ ha]

/-- The transverse time agrees on the actual closed punctured surface. -/
theorem affineNeckTime_pullback_centeredReference (d : PolygonDomain m) (p : PolygonDomain n)
    (i : Fin n) (g : DiscAutomorphism) {a b c : ℝ} (ha : 0 < a)
    (hF : ∀ z ∈ d.surface, outputHalfPlaneCoordinate p (g.toFun z) =
      (a : ℂ) * outputHalfPlaneCoordinate d z + (b : ℂ))
    (hCenter : finiteCoordinate p i = a*c+b) :
    EqOn (affineNeckTime p i ∘ g.toFun) (centeredReferenceTime d c) d.surface := by
  intro w hw
  rw [Function.comp_apply,affineNeckTime_coordinate,centeredReferenceTime_coordinate,hF w hw,hCenter]
  have he : (a : ℂ) * outputHalfPlaneCoordinate d w + (b : ℂ) - ((a*c+b : ℝ) : ℂ) =
      (a : ℂ)*(outputHalfPlaneCoordinate d w - (c : ℂ)) := by push_cast; ring
  rw [he,stripLog_im_pos_mul _ ha]

/-- An actual affine marked gauge pulls back a parent neck into the reference
output frame, including the real boundary tangent and transverse derivatives. -/
theorem affineNeckCovector_pullback_centeredReference {M : Type} (H : ℝ × M → ℝ)
    (d : PolygonDomain m) (p : PolygonDomain n) (i : Fin n) (g : DiscAutomorphism)
    {a b c : ℝ} (ha : 0 < a)
    (hF : ∀ z ∈ d.surface, outputHalfPlaneCoordinate p (g.toFun z) =
      (a : ℂ) * outputHalfPlaneCoordinate d z + (b : ℂ))
    (hCenter : finiteCoordinate p i = a*c+b)
    {z : ℂ} (hz : z ∈ d.surface) (hp : g.toFun z ∈ p.surface) (x : M) :
    (affineNeckCovector H p i (g.toFun z) x).comp (fderivWithin ℝ g.toFun closedDisc z) =
      centeredReferenceCovector H d c z x := by
  have hTime := affineNeckTime_pullback_centeredReference d p i g ha hF hCenter
  have hc : outputHalfPlaneCoordinate d z ≠ (c : ℂ) := by
    intro h
    apply outputHalfPlaneCoordinate_ne_mark p hp i
    rw [hF z hz,h,hCenter]
    push_cast
    rfl
  have hOld : ContDiffAt ℝ ∞ (affineNeckTime p i) (g.toFun z) :=
    affineNeckTime_contDiffAt_comp (d := fun _ : ℂ ↦ p) (z := id) contDiffAt_const contDiffAt_id hp i
  have hNew : ContDiffAt ℝ ∞ (centeredReferenceTime d c) z :=
    (centeredReferenceTime_joint_contDiffAt d c hz hc).comp z
      ((contDiffAt_const (c := c)).prodMk contDiffAt_id)
  have hg := (g.differentiableWithinAt_closedDisc hz.1).hasFDerivWithinAt.mono
    (show d.surface ⊆ closedDisc from fun _ w ↦ w.1)
  have hComp := (hOld.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z hg
  have hf := fderivWithin_congr' (𝕜 := ℝ) hTime hz
  rw [hComp.fderivWithin (d.uniqueDiffOn_surface z hz),
    (hNew.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.fderivWithin (d.uniqueDiffOn_surface z hz)] at hf
  ext v
  have hD := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hf
  change fderiv ℝ (affineNeckTime p i) (g.toFun z) (fderivWithin ℝ g.toFun closedDisc z v) =
    fderiv ℝ (centeredReferenceTime d c) z v at hD
  have hT : affineNeckTime p i (g.toFun z) = centeredReferenceTime d c z := hTime hz
  simp only [ContinuousLinearMap.comp_apply,affineNeckCovector,centeredReferenceCovector,smul_apply,hT,hD]

end MarkedAffineSplice

namespace ComponentCalibration

variable {n m : ℕ} (hm : 1 ≤ m) (d : PolygonDomain (m + 1)) (p : PolygonDomain (n + 1))
  (i j : Fin (n + 1)) (hij : i < j)

theorem gauge_outputHalfPlaneCoordinate {z : ℂ} (hz : z ∈ d.surface) :
    let f := ComponentCalibration.affine hm d p i j hij
    outputHalfPlaneCoordinate p ((ComponentCalibration.gauge hm d p i j hij).toFun z) =
      (f.scale : ℂ) * outputHalfPlaneCoordinate d z + (f.offset : ℂ) := by
  intro f
  let w := outputHalfPlaneCoordinate d z
  have hw : 0 ≤ w.im := outputHalfPlaneCoordinate_im_nonneg d hz
  have hRound : (outputFrame d).invFun ((w-Complex.I)/(w+Complex.I)) = z := by
    rw [show (w-Complex.I)/(w+Complex.I) = (outputFrame d).toFun z from
      cayley_inverseCayley (DomainTree.outputFrame_on_surface hz).2]
    exact (outputFrame d).inverse.1 hz.1
  have hA := ComponentCalibration.gauge_framedCayley hm d p i j hij hw
  rw [hRound] at hA
  change inverseCayley ((outputFrame p).toFun ((ComponentCalibration.gauge hm d p i j hij).toFun z)) =
    (f.scale : ℂ) * w + (f.offset : ℂ)
  rw [hA]
  exact inverseCayley_cayley (DomainTree.upperAffine_im_nonneg f.scale_pos.le hw)

end ComponentCalibration

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n m : ℕ}

set_option maxHeartbeats 650000 in
/-- Every actual term of the parent covector has its literal calibrated
reference expression before taking any degeneration limit. -/
theorem blockHamiltonianForm_calibrated_pullback (P : O → O → StripData form)
    (X : Fin (n + 2) → O) (hm : 1 ≤ m) (d : PolygonDomain (m + 1)) (p : PolygonDomain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) {z : ℂ} (hz : z ∈ d.surface)
    (hp : (ComponentCalibration.gauge hm d p i j hij).toFun z ∈ p.surface) (x : M) :
    let g := ComponentCalibration.gauge hm d p i j hij
    let y := ComponentCalibration.coordinate d p i j
    (blockHamiltonianForm P X p (g.toFun z) x).comp (fderivWithin ℝ g.toFun closedDisc z) =
      ∑ B : ConsecutiveMarkBlock (n + 1), blockMask y B (outputHalfPlaneCoordinate d z) •
        centeredReferenceCovector (blockPairData P X B).hamiltonian d (y B.first) z x := by
  intro g y
  let A := ComponentCalibration.affine hm d p i j hij
  have hy (k : Fin (n + 1)) : finiteCoordinate p k = A.scale * y k + A.offset :=
    by simpa only [BoundaryAffine.apply,A,y] using (ComponentCalibration.affine_coordinate hm d p i j hij k).symm
  have hW (z : ℂ) (hz : z ∈ d.surface) : outputHalfPlaneCoordinate p (g.toFun z) =
      (A.scale : ℂ) * outputHalfPlaneCoordinate d z + (A.offset : ℂ) :=
    ComponentCalibration.gauge_outputHalfPlaneCoordinate hm d p i j hij hz
  have hMask (B : ConsecutiveMarkBlock (n + 1)) :
      blockMask (finiteCoordinate p) B (outputHalfPlaneCoordinate p (g.toFun z)) =
        blockMask y B (outputHalfPlaneCoordinate d z) := by
    rw [show finiteCoordinate p = fun k ↦ A.scale * y k + A.offset from funext hy,hW z hz]
    exact blockMask_affine _ _ _ A.scale_pos _
  ext v
  have hCov (B : ConsecutiveMarkBlock (n + 1)) : affineNeckCovector (blockPairData P X B).hamiltonian p B.first
      (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z v) =
        centeredReferenceCovector (blockPairData P X B).hamiltonian d (y B.first) z x v :=
    congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
      (affineNeckCovector_pullback_centeredReference _ d p B.first g A.scale_pos hW (hy B.first) hz hp x)
  simp only [ContinuousLinearMap.comp_apply,blockHamiltonianForm,sum_apply,smul_apply,hMask,hCov]

end JainFirst.NativeInterface.V2
