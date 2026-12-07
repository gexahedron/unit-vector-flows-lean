module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Local identity of an actual source-dependent tube gauge

On an open source collar where the physical gauge is the identity, its
vertical frame and both horizontal derivatives are those of the original
tube. Consequently the literal zeroth continuation coefficient is unchanged.
This verifies the derivative-level implication needed for a common tail;
pointwise identity at a single source point would not suffice.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Point" => ℝ × ℝ

variable (S : SpatialStripTube I (M := M) δ planes)
  (g : ContinuationTubeGauge I (M := M))

omit [IsManifold I ∞ M] in
/-- Identity of the full fibre map at one source point also identifies
its inverse vertical differential, in the original tangent coordinates. -/
theorem postcomposeContinuationGauge_frame_eq_of_identity
    (z : Point) (hidentity : ∀ y : M,
      g.action (stripParameter z.1, chordParameter z.2) y = y)
    (x : E) (hx : x ∈ ball 0 S.radius) :
    (S.postcomposeContinuationGauge g).tube_frame z x hx = S.tube_frame z x hx := by
  have hfibre : (fun y : E ↦ (S.postcomposeContinuationGauge g).tube (z, y)) =
      (fun y : E ↦ S.tube (z, y)) := by
    funext y
    exact hidentity (S.tube (z, y))
  have hfibreDeriv :
      (mfderiv 𝓘(ℝ, E) I (fun y : E ↦ (S.postcomposeContinuationGauge g).tube (z, y)) x :
        E →L[ℝ] E) =
      mfderiv 𝓘(ℝ, E) I (fun y : E ↦ S.tube (z, y)) x :=
    mfderiv_congr hfibre
  have hsymm : ((S.postcomposeContinuationGauge g).tube_frame z x hx).symm =
      (S.tube_frame z x hx).symm := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact ((S.postcomposeContinuationGauge g).tube_frame_symm z x hx v).trans
      ((DFunLike.congr_fun hfibreDeriv v).trans (S.tube_frame_symm z x hx v).symm)
  simpa only [ContinuousLinearEquiv.symm_symm] using
    congrArg (fun e : E ≃L[ℝ] E ↦ e.symm) hsymm

/-- A source-neighbourhood identity fixes the complete physical zeroth
coefficient, including both source derivatives of the tubular map. -/
theorem postcomposeContinuationGauge_zeroth_eq_of_eventually_identity
    (D : ContinuationData form) (z : Point)
    (hidentity : ∀ᶠ w : Point in 𝓝 z, ∀ y : M,
      g.action (stripParameter w.1, chordParameter w.2) y = y)
    (x : E) :
    (S.postcomposeContinuationGauge g).continuationZerothResidualInFrame D z x =
      S.continuationZerothResidualInFrame D z x := by
  classical
  have hradius : (S.postcomposeContinuationGauge g).radius = S.radius := rfl
  by_cases hx : x ∈ ball 0 S.radius
  · have hframe := S.postcomposeContinuationGauge_frame_eq_of_identity g z
      hidentity.self_of_nhds x hx
    have hheld : (fun w : Point ↦ (S.postcomposeContinuationGauge g).tube (w, x)) =ᶠ[𝓝 z]
        (fun w : Point ↦ S.tube (w, x)) := by
      filter_upwards [hidentity] with w hw
      exact hw (S.tube (w, x))
    have hpoint : (S.postcomposeContinuationGauge g).tube (z, x) = S.tube (z, x) :=
      hheld.self_of_nhds
    have hderiv :
        (mfderiv 𝓘(ℝ, Point) I
          (fun w : Point ↦ (S.postcomposeContinuationGauge g).tube (w, x)) z :
          Point →L[ℝ] E) =
        mfderiv 𝓘(ℝ, Point) I (fun w : Point ↦ S.tube (w, x)) z := by
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun
        (hheld.mfderiv_eq (I := 𝓘(ℝ, Point)) (I' := I)) v
    let J (y : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (z, y)
    let X (y : M) : E := form.hamiltonianVectorField (fun p ↦ D.hamiltonian (z, p)) y
    let Q (d : Point →L[ℝ] E) (y : M) : E :=
      d (1, 0) + J y (d (0, 1) - X y)
    have hQ :
        Q (mfderiv 𝓘(ℝ, Point) I
          (fun w : Point ↦ (S.postcomposeContinuationGauge g).tube (w, x)) z)
          ((S.postcomposeContinuationGauge g).tube (z, x)) =
        Q (mfderiv 𝓘(ℝ, Point) I (fun w : Point ↦ S.tube (w, x)) z) (S.tube (z, x)) :=
      congrArg₂ Q hderiv hpoint
    simp only [continuationZerothResidualInFrame, hradius, dite_eq_left hx]
    exact congrArg₂ (fun (frame : E ≃L[ℝ] E) (v : E) ↦ frame v) hframe hQ
  · simp only [continuationZerothResidualInFrame, hradius, dite_eq_right hx]

end JainFirst.NativeInterface.V2.SpatialStripTube
