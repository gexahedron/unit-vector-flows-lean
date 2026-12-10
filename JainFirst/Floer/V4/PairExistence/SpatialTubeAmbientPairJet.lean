module

public import JainFirst.Analysis.TubeHamiltonianResidualCovariance
public import JainFirst.Analysis.SpatialCoefficientFirstJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The literal native pair jet through a translated physical ambient tube

UNCOMPILED RESEARCH SOURCE. Translation is only an affine source map.
The full original tube radius and the actual nonzero zeroth residual are
retained. No completed translation operator or isometry is constructed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

variable (T : SpatialStripTube I (M := M) δ planes) (i : M → W)

/-- The actual physical tube at a translated source, in the original
ambient embedding. All fibre coordinates and the tube itself are fixed. -/
def ambientShift (shift : ℝ) (p : Point × E) : W :=
  i (T.tube (p.1 + (shift, 0), p.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem contDiffAt_ambientShift
    (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) {x : E}
    (hx : x ∈ ball (0 : E) T.radius) :
    ContDiffAt ℝ ∞ (T.ambientShift i shift) (z, x) := by
  have hz' : z + (shift, 0) ∈ Floer.openStrip := by
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hArg : ContMDiffAt 𝓘(ℝ, Point × E) 𝓘(ℝ, Point × E) ∞
      (fun p : Point × E ↦ (p.1 + (shift, 0), p.2)) (z, x) :=
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffAt
  exact (hi.contMDiffAt.comp (z, x)
    ((T.tube_contMDiffAt_of_interior hz' hx).comp (z, x) hArg)).contDiffAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem vertical_ambientShift
    (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) {x : E}
    (hx : x ∈ ball (0 : E) T.radius) (v : E) :
    vertical (T.ambientShift i shift) z x v =
      mfderiv I 𝓘(ℝ, W) i (T.tube (z + (shift, 0), x))
        ((T.tube_frame (z + (shift, 0)) x hx).symm v) := by
  have hz' : z + (shift, 0) ∈ Floer.openStrip := by
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hArgSmooth : ContDiff ℝ ∞ (fun y : E ↦ (z + (shift, 0), y)) :=
    contDiff_const.prodMk contDiff_id
  have hArg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Point × E)
      (fun y : E ↦ (z + (shift, 0), y)) x :=
    hArgSmooth.contMDiff.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, E) I
      (fun y : E ↦ T.tube (z + (shift, 0), y)) x :=
    ((T.tube_contMDiffAt_of_interior hz' hx).mdifferentiableAt (by simp)).comp x hArg
  have h := mfderiv_comp_apply x (hi.mdifferentiableAt (by simp)) hF v
  rw [mfderiv_eq_fderiv, ← T.tube_frame_symm (z + (shift, 0)) x hx v] at h
  exact h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem horizontal_ambientShift
    (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) {x : E}
    (hx : x ∈ ball (0 : E) T.radius) (v : Point) :
    horizontal (T.ambientShift i shift) z x v =
      mfderiv I 𝓘(ℝ, W) i (T.tube (z + (shift, 0), x))
        (mfderiv 𝓘(ℝ, Point) I (fun q : Point ↦ T.tube (q, x))
          (z + (shift, 0)) v) := by
  have hz' : z + (shift, 0) ∈ Floer.openStrip := by
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hArgSmooth : ContDiff ℝ ∞ (fun q : Point ↦ (q, x)) :=
    contDiff_id.prodMk contDiff_const
  have hArg : MDifferentiableAt 𝓘(ℝ, Point) 𝓘(ℝ, Point × E)
      (fun q : Point ↦ (q, x)) (z + (shift, 0)) :=
    hArgSmooth.contMDiff.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, Point) I
      (fun q : Point ↦ T.tube (q, x)) (z + (shift, 0)) :=
    ((T.tube_contMDiffAt_of_interior hz' hx).mdifferentiableAt (by simp)).comp
      (z + (shift, 0)) hArg
  have h := mfderiv_comp_apply (z + (shift, 0)) (hi.mdifferentiableAt (by simp)) hF v
  rw [mfderiv_eq_fderiv] at h
  have hShift : fderiv ℝ (fun q : Point ↦ i (T.tube (q + (shift, 0), x))) z =
      fderiv ℝ (fun q : Point ↦ i (T.tube (q, x))) (z + (shift, 0)) :=
    fderiv_comp_add_right (𝕜 := ℝ)
      (f := fun q : Point ↦ i (T.tube (q, x))) (x := z) ((shift, 0) : Point)
  change fderiv ℝ (fun q : Point ↦ i (T.tube (q + (shift, 0), x))) z v = _
  rw [hShift]
  exact h

/-- The common-metric Gram reader returns the literal native frame on
physical tangent vectors. The statement only uses the actual embedding
differential and original tube frame. -/
omit [IsManifold I ∞ M] in
theorem ambientShift_reader_frame
    (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hiInj : ∀ y, Injective (mfderiv I 𝓘(ℝ, W) i y))
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) {x : E}
    (hx : x ∈ ball (0 : E) T.radius) (v : E) :
    cobordismFixedBoundary_smoothLeftInverse (vertical (T.ambientShift i shift) z x)
        (mfderiv I 𝓘(ℝ, W) i (T.tube (z + (shift, 0), x)) v) =
      T.tube_frame (z + (shift, 0)) x hx v := by
  have hinj : Injective (vertical (T.ambientShift i shift) z x) := by
    intro a b hab
    rw [T.vertical_ambientShift i hi shift hz hx,
      T.vertical_ambientShift i hi shift hz hx] at hab
    exact (T.tube_frame (z + (shift, 0)) x hx).symm.injective (hiInj _ hab)
  have h := T.vertical_ambientShift i hi shift hz hx
    (T.tube_frame (z + (shift, 0)) x hx v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact cobordismFixedBoundary_smoothLeftInverse_left _ hinj _

/-- The entire nonlinear jet residual, on the whole original fibre ball.
The two ambient compatibility hypotheses retain the original pair datum;
concrete sphere-product applications derive them from the original hH. -/
theorem tubeResidualH_ambientShift_eq_pair
    (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hiInj : ∀ y, Injective (mfderiv I 𝓘(ℝ, W) i y))
    (A : StripData σ) (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W)
    (hJ : ∀ t y v, Jt (t, i y) (mfderiv I 𝓘(ℝ, W) i y v) =
      mfderiv I 𝓘(ℝ, W) i y (A.complexStructure.tangentEndomorphism (t, y) v))
    (hX : ∀ t y, X (t, i y) =
      mfderiv I 𝓘(ℝ, W) i y (chordVectorField A t y))
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) (x xs xt : E)
    (hx : x ∈ ball (0 : E) T.radius) :
    tubeResidualH Jt X (T.ambientShift i shift) z (x, xs, xt) =
      xs + T.pairPrincipalInFrame A (z + (shift, 0)) x xt +
        T.pairZerothResidualInFrame A (z + (shift, 0)) x := by
  let w := z + (shift, 0)
  let y := T.tube (w, x)
  let B : E ≃L[ℝ] E := T.tube_frame w x hx
  let L : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i y
  let a : E := mfderiv 𝓘(ℝ, Point) I (fun q : Point ↦ T.tube (q, x)) w (1, 0)
  let b : E := mfderiv 𝓘(ℝ, Point) I (fun q : Point ↦ T.tube (q, x)) w (0, 1)
  let H₀ : E := chordVectorField A z.2 y
  let J : E →L[ℝ] E :=
    A.complexStructure.tangentEndomorphism ((z + (shift, 0)).2, y)
  have hRead (v : E) :
      cobordismFixedBoundary_smoothLeftInverse (vertical (T.ambientShift i shift) z x)
        (L v) = B v := T.ambientShift_reader_frame i hi hiInj shift hz hx v
  have hAmbient :
      tubeAmbientResidualH Jt X (T.ambientShift i shift) z (x, xs, xt) =
        L (a + B.symm xs + J (b + B.symm xt - H₀)) := by
    unfold tubeAmbientResidualH
    rw [T.horizontal_ambientShift i hi shift hz hx,
      T.horizontal_ambientShift i hi shift hz hx,
      T.vertical_ambientShift i hi shift hz hx,
      T.vertical_ambientShift i hi shift hz hx]
    change L a + L (B.symm xs) +
      Jt (z.2, i y) (L b + L (B.symm xt) - X (z.2, i y)) = _
    have hTime : (z + ((shift, 0) : Point)).2 = z.2 := by
      simp only [Prod.snd_add, add_zero]
    have hCompat (v : E) : Jt (z.2, i y) (L v) = L (J v) := by
      change Jt (z.2, i y) (L v) =
        L (A.complexStructure.tangentEndomorphism ((z + (shift, 0)).2, y) v)
      rw [hTime]
      exact hJ z.2 y v
    have hXat : X (z.2, i y) = L H₀ := hX z.2 y
    rw [hXat, ← map_add L b (B.symm xt), ← map_sub L (b + B.symm xt) H₀,
      hCompat, ← map_add L a (B.symm xs),
      ← map_add L (a + B.symm xs) (J (b + B.symm xt - H₀))]
  rw [tubeResidualH, hAmbient, hRead]
  simp only [pairPrincipalInFrame, pairZerothResidualInFrame, dite_eq_left hx,
    ContinuousLinearMap.comp_apply, Prod.snd_add, add_zero]
  change B (a + B.symm xs + J (b + B.symm xt - H₀)) =
    xs + B (J (B.symm xt)) + B (a + J (b - H₀))
  simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  abel

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full nonlinear finite-dimensional residual in its three
independent value, longitudinal and transverse jet slots. -/
def coefficientJetResidual (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (q : Z) (j : E × E × E) : E := j.2.1 + G (q, j.1) j.2.2 + F (q, j.1)

/-- Its actual derivative is the original four-term symbol, with the
mixed principal derivative and transverse state retained. -/
theorem fderiv_coefficientJetResidual
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E) (q : Z) (x xs xt : E)
    (hG : DifferentiableAt ℝ G (q, x))
    (hF : DifferentiableAt ℝ (fun y : E ↦ F (q, y)) x)
    (j : E × E × E) :
    fderiv ℝ (coefficientJetResidual G F q) (x, xs, xt) j =
      spatialCoefficientFirstJet G F q x xt j := by
  let p : E × E × E := (x, xs, xt)
  have hFirst : HasFDerivAt (fun q : E × E × E ↦ q.1)
      (ContinuousLinearMap.fst ℝ E (E × E)) p := hasFDerivAt_fst
  have hSecond : HasFDerivAt (fun q : E × E × E ↦ q.2)
      (ContinuousLinearMap.snd ℝ E (E × E)) p := hasFDerivAt_snd
  have hG' := hG.hasFDerivAt.comp p ((hasFDerivAt_const q p).prodMk hFirst)
  have hF' := hF.hasFDerivAt.comp p hFirst
  have hD := (hSecond.fst.add
    (hG'.clm_apply hSecond.snd)).add hF'
  change HasFDerivAt (coefficientJetResidual G F q) _ p at hD
  rw [hD.fderiv]
  change j.2.1 + (G (q, x) j.2.2 + (fderiv ℝ G (q, x) (0, j.1)) xt) +
      fderiv ℝ (fun y : E ↦ F (q, y)) x j.1 = _
  simp only [spatialCoefficientFirstJet]
  abel

end JainFirst.Analysis
