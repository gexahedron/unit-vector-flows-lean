module

public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual continuation coefficients in the recentered original tube

The principal coefficient is evaluated at the original corrected displacement.
The zeroth coefficient includes both derivatives of that displacement, by the
chain rule for the original physical tube.  These are identities for the actual
continuation datum at the actual source pair; no derivative-conjugacy or
bounded-first-jet hypothesis is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open Floer NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "State" => StripW1p δ planes 4

variable (T : SpatialStripTube I (M := M) δ planes) (D : ContinuationData form)

/-- The principal of the actual recentered tube is the principal of the original
tube at the same physical displacement, in the same frame. -/
theorem recenteredTube_continuationPrincipal (b : State) (hb : b ∈ T.core)
    (z : Point) {x : E} (hx : x ∈ ball 0 (recenteredTube T b hb).radius) :
    (recenteredTube T b hb).continuationPrincipalInFrame D z x =
      T.continuationPrincipalInFrame D z (T.fullBoundedValue b z + x) := by
  have hmem := recenter_value_add_mem T (T.core_subset_region hb) z hx
  simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hx,
    dite_eq_left hmem]
  rfl

omit [IsManifold I ∞ M] in
/-- The physical source derivative of the recentered tube contains the derivative
of the original correction.  This is the exact moving-centre chain rule. -/
theorem recenteredTube_horizontalDerivative (b : State) (hb : b ∈ T.core)
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : x ∈ ball 0 (recenteredTube T b hb).radius) (a : Point) :
    (mfderiv 𝓘(ℝ, Point) I (fun w ↦ (recenteredTube T b hb).tube (w, x)) z a : E) =
      mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, T.fullBoundedValue b z + x)) z a +
        (T.tube_frame z (T.fullBoundedValue b z + x)
          (recenter_value_add_mem T (T.core_subset_region hb) z hx)).symm
            (fderivWithin ℝ (fun w : Point ↦ T.fullBoundedValue b w) closedStrip z a) := by
  have hn := stripClosed_mem_nhds hz
  have hξd : DifferentiableAt ℝ (fun w : Point ↦ T.fullBoundedValue b w) z :=
    (((fullBoundedValue_smooth_of_core T hb) z (Ioo_subset_Icc_self hz)).contDiffAt hn).differentiableAt
      (by simp)
  rw [fderivWithin_of_mem_nhds hn]
  exact (T.mfderiv_tube_composed_section hz (hξd.add_const x)
    (recenter_value_add_mem T (T.core_subset_region hb) z hx) a).trans
      (by rw [fderiv_add_const])

/-- The exact new zeroth coefficient is the original zeroth coefficient plus
the two correction-jet terms.  In particular the derivative of the correction
is retained even though the new fibre displacement is held fixed. -/
theorem recenteredTube_continuationZeroth (b : State) (hb : b ∈ T.core)
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : x ∈ ball 0 (recenteredTube T b hb).radius) :
    (recenteredTube T b hb).continuationZerothResidualInFrame D z x =
      fderivWithin ℝ (fun w : Point ↦ T.fullBoundedValue b w) closedStrip z (1, 0) +
        T.continuationPrincipalInFrame D z (T.fullBoundedValue b z + x)
          (fderivWithin ℝ (fun w : Point ↦ T.fullBoundedValue b w) closedStrip z (0, 1)) +
        T.continuationZerothResidualInFrame D z (T.fullBoundedValue b z + x) := by
  have hmem := recenter_value_add_mem T (T.core_subset_region hb) z hx
  let F : E ≃L[ℝ] E := T.tube_frame z (T.fullBoundedValue b z + x) hmem
  let J : E →L[ℝ] E := D.complexStructure.tangentEndomorphism
    (z, T.tube (z, T.fullBoundedValue b z + x))
  let X : E := form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y))
    (T.tube (z, T.fullBoundedValue b z + x))
  let dₛ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, T.fullBoundedValue b z + x)) z (1, 0)
  let dₜ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, T.fullBoundedValue b z + x)) z (0, 1)
  let ξₛ := fderivWithin ℝ (fun w : Point ↦ T.fullBoundedValue b w) closedStrip z (1, 0)
  let ξₜ := fderivWithin ℝ (fun w : Point ↦ T.fullBoundedValue b w) closedStrip z (0, 1)
  let uₛ : E := mfderiv 𝓘(ℝ, Point) I
    (fun w ↦ (recenteredTube T b hb).tube (w, x)) z (1, 0)
  let uₜ : E := mfderiv 𝓘(ℝ, Point) I
    (fun w ↦ (recenteredTube T b hb).tube (w, x)) z (0, 1)
  have hms : uₛ = dₛ + F.symm ξₛ := recenteredTube_horizontalDerivative T b hb hz hx (1, 0)
  have hmt : uₜ = dₜ + F.symm ξₜ := recenteredTube_horizontalDerivative T b hb hz hx (0, 1)
  rw [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hx]
  change F (uₛ + J (uₜ - X)) = _
  rw [hms, hmt]
  simp only [SpatialStripTube.continuationPrincipalInFrame,
    SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hmem,
    ContinuousLinearMap.comp_apply]
  change F (dₛ + F.symm ξₛ + J (dₜ + F.symm ξₜ - X)) =
    ξₛ + F (J (F.symm ξₜ)) + F (dₛ + J (dₜ - X))
  simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  abel

end JainFirst.Unconditional.ContinuationBreakingIndex
