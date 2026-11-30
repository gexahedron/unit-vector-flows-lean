module

public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
public import JainFirst.Floer.V4.PairExistence.StripHamiltonianResidualCovariance
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.StripHamiltonianResidualCovariance
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Actual strip tube frame comparison across the Hamiltonian flow

The two genuine tube frames are related by the actual derivative of the
forward flow. On a region where the pulled structure agrees with the
autonomous structure, the displaced residual and its fibre derivative agree
in these frames.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripChartZerothOrder)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Is" => 𝓘(ℝ, Point)

variable (T : SpatialStripTube I (M := M) δ P) (T₀ : SpatialStripTube I (M := M) δ Q)
  (A : PairData (form := form)) (hform : form.IsNondegenerate)

/-- The true fibre derivative of a forward-transformed tube is the
composition of the first fibre frame and the actual flow derivative. -/
theorem tube_frame_forward_flow_symm {z : Point} (hz : z ∈ Floer.openStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) (hx₀ : x ∈ ball 0 T₀.radius)
    (hTube : T.tube =ᶠ[𝓝 (z, x)] fun p ↦ chordFlow A 0 p.1.2 (T₀.tube p)) :
    let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform (T₀.tube (z, x)) z.2
    ((T.tube_frame z x hx).symm : E ≃L[ℝ] E) =
      ((T₀.tube_frame z x hx₀).symm : E ≃L[ℝ] E).trans e := by
  let f := fun q : E ↦ T₀.tube (z, q)
  let i := fun q : E ↦ (z, q)
  let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform (T₀.tube (z, x)) z.2
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f x :=
    ((T₀.tube_contMDiffAt_of_interior hz hx₀).comp x hi.contDiffAt.contMDiffAt).mdifferentiableAt
      (by simp)
  have hflow : ContMDiff I I ∞ (chordFlow A 0 z.2) :=
    (chordFlow_contMDiff A hform).comp
      ((contMDiff_const (c := ((0 : ℝ), z.2))).prodMk contMDiff_id)
  have he : T.tube ∘ i =ᶠ[𝓝 x] chordFlow A 0 z.2 ∘ f :=
    hTube.comp_tendsto hi.continuous.continuousAt.tendsto
  have hd := he.mfderiv_eq.trans
    (mfderiv_comp x (hflow.mdifferentiableAt (by simp)) hf)
  apply ContinuousLinearEquiv.ext
  funext q
  have hq : (T.tube_frame z x hx).symm q = mfderiv 𝓘(ℝ, E) I (T.tube ∘ i) x q :=
    T.tube_frame_symm z x hx q
  have hq₀ : (T₀.tube_frame z x hx₀).symm q = mfderiv 𝓘(ℝ, E) I f x q :=
    T₀.tube_frame_symm z x hx₀ q
  change (T.tube_frame z x hx).symm q = e ((T₀.tube_frame z x hx₀).symm q)
  calc
    _ = mfderiv 𝓘(ℝ, E) I (T.tube ∘ i) x q := hq
    _ = mfderiv I I (chordFlow A 0 z.2) (f x) (mfderiv 𝓘(ℝ, E) I f x q) :=
      DFunLike.congr_fun hd q
    _ = _ := (congrArg (fun v : E ↦ mfderiv I I (chordFlow A 0 z.2) (f x) v) hq₀).symm.trans
      (chordFlowTangentTransport_apply A hform (f x) z.2 _).symm

/-- Exact covariance of the actual displaced spatial residual in the fibre
frames on a region where the pulled structure is autonomous. -/
theorem pairZerothResidualInFrame_eq_of_forward_flow (J : SmoothAlmostComplexStructure I M)
    {z : Point} (hz : z ∈ Floer.openStrip) {x : E}
    (hx : x ∈ ball 0 T.radius) (hx₀ : x ∈ ball 0 T₀.radius)
    (hTube : T.tube =ᶠ[𝓝 (z, x)] fun p ↦ chordFlow A 0 p.1.2 (T₀.tube p))
    (hJ : ∀ v : E, chordFlowPulledStructure A hform (T₀.tube (z, x)) z.2 v =
      J.toEndomorphism (T₀.tube (z, x)) v) :
    T.pairZerothResidualInFrame A z x = T₀.geometricResidualInFrame J z x := by
  let v := fun w : Point ↦ T₀.tube (w, x)
  let u := fun w : Point ↦ chordFlow A 0 w.2 (v w)
  let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform (v z) z.2
  let F : E ≃L[ℝ] E := T.tube_frame z x hx
  let F₀ : E ≃L[ℝ] E := T₀.tube_frame z x hx₀
  have hf : F.symm = F₀.symm.trans e :=
    T.tube_frame_forward_flow_symm T₀ A hform hz hx hx₀ hTube
  have hFe (v : E) : F (e v) = F₀ v := by
    apply F.symm.injective
    rw [F.symm_apply_apply, hf]
    change e v = e (F₀.symm (F₀ v))
    rw [F₀.symm_apply_apply]
  have hv : MDifferentiableAt Is I v z :=
    ((T₀.tube_contMDiffAt_of_interior hz hx₀).comp z
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)
  let Jₐ (y : M) : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, y)
  let J₀ : E →L[ℝ] E := J.toEndomorphism (v z)
  let X (y : M) : E := chordVectorField A z.2 y
  let vs : E := mfderiv Is I v z (1, 0)
  let vt : E := mfderiv Is I v z (0, 1)
  let us : E := mfderiv Is I u z (1, 0)
  let ut : E := mfderiv Is I u z (0, 1)
  have hR : e (vs + J₀ vt) = us + Jₐ (u z) (ut - X (u z)) := by
    have he := chordFlow_forward_residual_of_germ A hform hv
    change e (vs + chordFlowPulledStructure A hform (v z) z.2 vt) =
      us + Jₐ (u z) (ut - X (u z)) at he
    have hJ' : chordFlowPulledStructure A hform (v z) z.2 vt = J₀ vt := hJ vt
    simpa only [hJ'] using he
  have he : (fun w : Point ↦ T.tube (w, x)) =ᶠ[𝓝 z] u :=
    hTube.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hp : T.tube (z, x) = u z := he.self_of_nhds
  have hDs : (mfderiv Is I (fun w ↦ T.tube (w, x)) z (1, 0) : E) = us :=
    DFunLike.congr_fun he.mfderiv_eq (1, 0)
  have hDt : (mfderiv Is I (fun w ↦ T.tube (w, x)) z (0, 1) : E) = ut :=
    DFunLike.congr_fun he.mfderiv_eq (0, 1)
  simp only [pairZerothResidualInFrame, geometricResidualInFrame, dite_eq_left hx, dite_eq_left hx₀]
  change F (Add.add (α := E) _ (Jₐ (T.tube (z, x))
    (Sub.sub (α := E) _ (X (T.tube (z, x)))))) = F₀ (vs + J₀ vt)
  rw [hDs, hDt, congrArg Jₐ hp, congrArg X hp]
  change F (us + Jₐ (u z) (ut - X (u z))) = F₀ (vs + J₀ vt)
  exact (congrArg F hR.symm).trans (hFe _)

variable [I.Boundaryless]

/-- At a zero, the actual perturbed spatial lower-order coefficient equals
the autonomous chart coefficient and both transition derivative terms. -/
theorem fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow
    (J : SmoothAlmostComplexStructure I M) (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {z : Point} (hz : z ∈ Floer.openStrip) (hy : T₀.tube (z, 0) ∈ ψ.source)
    (hTube : T.tube =ᶠ[𝓝 (z, (0 : E))] fun p ↦ chordFlow A 0 p.1.2 (T₀.tube p))
    (hJ : ∀ᶠ x : E in 𝓝 0, ∀ v : E, chordFlowPulledStructure A hform (T₀.tube (z, x)) z.2 v =
      J.toEndomorphism (T₀.tube (z, x)) v)
    (hzero : T.pairZerothResidualInFrame A z 0 = 0) :
    let Φ := T₀.coordinateTube ψ
    let Jψ := J.chartPushforward ψ.toOpenPartialHomeomorph
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let u := fun w : Point ↦ Φ (w, 0)
    let S := stripChartZerothOrder Jψ u
    fderiv ℝ (T.pairZerothResidualInFrame A z) 0 =
      stripPullbackZerothOrder G H (Jψ ∘ u) S z := by
  have hnear : ∀ᶠ x : E in 𝓝 0,
      T.tube =ᶠ[𝓝 (z, x)] fun p ↦ chordFlow A 0 p.1.2 (T₀.tube p) :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := (0 : E))).eventually
      (eventually_eventually_nhds.2 hTube)
  have hEq : T.pairZerothResidualInFrame A z =ᶠ[𝓝 (0 : E)] T₀.geometricResidualInFrame J z := by
    filter_upwards [hnear, hJ, ball_mem_nhds (0 : E) T.radius_pos,
      ball_mem_nhds (0 : E) T₀.radius_pos] with x hx hJ hx₁ hx₀
    exact T.pairZerothResidualInFrame_eq_of_forward_flow T₀ A hform J hz hx₁ hx₀ hx hJ
  have hzero₀ : T₀.geometricResidualInFrame J z 0 = 0 := hEq.self_of_nhds ▸ hzero
  dsimp only
  rw [hEq.fderiv_eq]
  exact T₀.fderiv_geometricResidualInFrame_eq_pullback ψ J hz hy hzero₀

end JainFirst.NativeInterface.V2.SpatialStripTube
