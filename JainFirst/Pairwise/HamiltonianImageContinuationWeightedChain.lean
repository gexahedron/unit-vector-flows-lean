module

public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Exact weighted-frame coefficients for a native continuation strip

Only the differential of the spatial tubular map is reused. Both smooth
coefficients of the independent continuation datum are evaluated at the full
actual source pair `(s,t)`; the equation holds on the native smooth core
and no ordinary strip or length-independent coefficient is substituted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Domain" => (StripW1p δ P 4)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ P)
variable (D : ContinuationData form)

/-- The exact principal part at a displaced point in the actual tube. -/
def continuationPrincipalInFrame (z : Point) (x : E) : E →L[ℝ] E := by
  classical
  exact if hx : x ∈ ball 0 T.radius then
    (T.tube_frame z x hx).toContinuousLinearMap.comp
      ((D.complexStructure.tangentEndomorphism (z, T.tube (z, x))).comp
        (T.tube_frame z x hx).symm.toContinuousLinearMap)
    else 0

/-- The exact perturbed geometric residual of a displacement held fixed. -/
def continuationZerothResidualInFrame (z : Point) (x : E) : E := by
  classical
  exact if hx : x ∈ ball 0 T.radius then
    T.tube_frame z x hx
      (mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (1, 0) +
        D.complexStructure.tangentEndomorphism (z, T.tube (z, x))
          (mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (0, 1) -
            form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y)) (T.tube (z, x))))
    else 0

/-- On the actual smooth core, the framed continuation residual has
the exact first chain rule with the true derivative and displacement fields. -/
theorem frame_continuationResidual_eq_coefficients {b : Domain} (hb : b ∈ T.core)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μStrip] stripJet δ ξ)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    T.frame b z (continuationNativeResidual D (T.map b) z) =
      fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
        T.continuationPrincipalInFrame D z (ξ z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
        T.continuationZerothResidualInFrame D z (ξ z) := by
  classical
  have hclosed : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hn := stripClosed_mem_nhds hz
  have hb' := T.core_subset_region hb
  let u := Floer.stripMap (T.map b)
  let x := ξ z
  have hval : T.value b ⟨z, hclosed⟩ = x := T.value_smooth ξ b hξ hjet _
  have hx : x ∈ ball 0 T.radius := hval ▸ T.value_ball hb' ⟨z, hclosed⟩
  have hf : (T.frame b z : E ≃L[ℝ] E) = T.tube_frame z x hx := by
    let fr (q : E) : E ≃L[ℝ] E :=
      if h : q ∈ ball 0 T.radius then T.tube_frame z q h else ContinuousLinearEquiv.refl ℝ E
    have hfr (q : E) (hq : q ∈ ball 0 T.radius) : fr q = T.tube_frame z q hq := by
      simp only [fr, dite_eq_left hq]
    rw [T.frame_eq_tubeFrame hb' hclosed, ← hfr _ (T.value_ball hb' ⟨z, hclosed⟩), hval, hfr x hx]
  have hmap : u =ᶠ[𝓝 z] fun w ↦ T.tube (w, ξ w) := by
    filter_upwards [hn] with w hw
    exact (T.stripMap_eq_tube hb' hw).trans
      (congrArg (fun a ↦ T.tube (w, a)) (T.value_smooth ξ b hξ hjet _))
  have hξd := ((hξ z hclosed).contDiffAt hn).differentiableAt (by simp)
  have hm (a : Point) : (mfderiv 𝓘(ℝ, Point) I u z a : E) =
      mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z a +
        (T.tube_frame z x hx).symm (fderiv ℝ ξ z a) := by
    rw [hmap.mfderiv_eq]
    exact T.mfderiv_tube_composed_section hz hξd hx a
  have hu : u z = T.tube (z, x) := hmap.self_of_nhds
  let J (m : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (z, m)
  let X (m : M) : E := form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y)) m
  let F : E ≃L[ℝ] E := T.tube_frame z x hx
  let dₛ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (1, 0)
  let dₜ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (0, 1)
  let ξₛ := fderiv ℝ ξ z (1, 0)
  let ξₜ := fderiv ℝ ξ z (0, 1)
  let uₛ : E := mfderiv 𝓘(ℝ, Point) I u z (1, 0)
  let uₜ : E := mfderiv 𝓘(ℝ, Point) I u z (0, 1)
  have hms : uₛ = dₛ + F.symm ξₛ := hm (1, 0)
  have hmt : uₜ = dₜ + F.symm ξₜ := hm (0, 1)
  rw [fderivWithin_of_mem_nhds hn]
  change (T.frame b z : E ≃L[ℝ] E) (uₛ + J (u z) (uₜ - X (u z))) = _
  rw [hf, hms, hmt, congrArg J hu, congrArg X hu]
  change _ = ξₛ + T.continuationPrincipalInFrame D z x ξₜ + T.continuationZerothResidualInFrame D z x
  simp only [continuationPrincipalInFrame, continuationZerothResidualInFrame, dite_eq_left hx,
    ContinuousLinearMap.comp_apply]
  change F (dₛ + F.symm ξₛ + J (T.tube (z, x)) (dₜ + F.symm ξₜ - X (T.tube (z, x)))) =
    ξₛ + F (J (T.tube (z, x)) (F.symm ξₜ)) + F (dₛ + J (T.tube (z, x)) (dₜ - X (T.tube (z, x))))
  simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  abel


/-- The actual independent continuation equation makes the zeroth coefficient
vanish at the central solution. This is not a vanishing assumption elsewhere. -/
theorem continuationZerothResidualInFrame_eq_zero_of_strip
    {L₀ L₁ : Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hmap : T.map 0 = u.map) {z : Point} (hz : z ∈ Floer.openStrip) :
    T.continuationZerothResidualInFrame D z 0 = 0 := by
  have hjet : ((0 : Domain).val : Point → E × E × E) =ᵐ[μStrip] stripJet δ (fun _ : Point ↦ (0 : E)) := by
    exact (Lp.coeFn_zero (E × E × E) 4 μStrip).trans
      (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
  have h := T.frame_continuationResidual_eq_coefficients D T.zero_mem_core (fun _ ↦ 0)
    contDiffOn_const hjet hz
  have hzero : continuationNativeResidual D (T.map 0) z = 0 := by
    rw [hmap]
    exact u.equation z hz
  simpa only [hzero, _root_.map_zero, fderivWithin_const_apply, zero_apply, zero_add] using h.symm

end JainFirst.NativeInterface.V2.SpatialStripTube
