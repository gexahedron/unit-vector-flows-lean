module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.StripCore
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Translation derivative of the original reference coordinate

The inverse of the supplied augmented tube differentiates to that same
tube's physical frame.  Applying it to the original autonomous strip's
longitudinal derivative gives the derivative of the literal fixed phase
coordinate.  No reference tube, chart, frame or representative is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.ContinuationPhaseNormalization

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "IE" => 𝓘(ℝ, E)
local notation "I₀" => ModelWithCorners.prod IP IE
local notation "I₁" => ModelWithCorners.prod IP I

/-- At the original zero state, the retained frame is the actual
vertical inverse frame of the same physical tube. -/
theorem reference_frame_zero
    (S : SpatialStripTube I (M := M) δ planes) {z : Point}
    (hz : z ∈ closedStrip) :
    (S.frame 0 z : E ≃L[ℝ] E) =
      S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  have h := S.frame_eq_tubeFrame S.zero_mem_region hz
  have hv : S.value 0 ⟨z, hz⟩ = (0 : E) :=
    congrArg (fun f : C₀(ClosedStripDomain, E) ↦ f ⟨z, hz⟩) S.value.map_zero
  let F (a : E) : E ≃L[ℝ] E :=
    if ha : a ∈ ball 0 S.radius then S.tube_frame z a ha
    else ContinuousLinearEquiv.refl ℝ E
  have hF (a : E) (ha : a ∈ ball 0 S.radius) :
      F a = (S.tube_frame z a ha : E ≃L[ℝ] E) := by
    simp only [F, dite_eq_left ha]
  calc
    (S.frame 0 z : E ≃L[ℝ] E) =
        F (S.value 0 ⟨z, hz⟩) :=
      h.trans (hF _ (S.value_ball S.zero_mem_region _)).symm
    _ = F 0 := congrArg F hv
    _ = S.tube_frame z 0 (mem_ball_self S.radius_pos) :=
      hF 0 (mem_ball_self S.radius_pos)

/-- The derivative of the original fixed inverse coordinate in the physical
target direction is exactly the original tube frame. -/
theorem reference_inverse_fibre_hasMFDerivAt
    (S : SpatialStripTube I (M := M) δ planes)
    (C : PartialDiffeomorph I₀ I₁ (Point × E) (Point × M) ∞)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    {z : Point} (hz : z ∈ openStrip) :
    HasMFDerivAt I IE (fun y : M ↦ (C.symm (z, y)).2)
      (S.tube (z, 0)) (S.frame 0 z).toContinuousLinearMap := by
  letI : T2Space E := inferInstance
  let τ : E → M := fun x ↦ S.tube (z, x)
  let Q : M → E := fun y ↦ (C.symm (z, y)).2
  have hball : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  have hsrc : (z, (0 : E)) ∈ C.source := by
    rw [hSource]
    exact ⟨hz, hball⟩
  have hchart (x : E) : C (z, x) = (z, τ x) := by
    rw [hGraph]
  have htgt : (z, τ 0) ∈ C.target :=
    hchart 0 ▸ C.map_source hsrc
  have hQ : MDifferentiableAt I IE Q (τ 0) :=
    mdifferentiableAt_snd.comp _
      ((C.symm.mdifferentiableAt (by simp) htgt).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  have hτ : MDifferentiableAt IE I τ 0 := by
    have hs : ContMDiffOn IE I ∞ τ (ball 0 S.radius) :=
      S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun _ hx ↦ ⟨Ioo_subset_Icc_self hz, hx⟩)
    exact (hs.contMDiffAt (isOpen_ball.mem_nhds hball)).mdifferentiableAt (by simp)
  have hInv : Q ∘ τ =ᶠ[𝓝 (0 : E)] (id : E → E) := by
    filter_upwards [isOpen_ball.mem_nhds hball] with x hx
    have hxsrc : (z, x) ∈ C.source := by
      rw [hSource]
      exact ⟨hz, hx⟩
    exact congrArg Prod.snd
      ((congrArg (fun y : Point × M ↦ C.symm y) (hchart x)).symm.trans
        (C.left_inv hxsrc))
  have hComp : HasFDerivAt (Q ∘ τ)
      ((mfderiv I IE Q (τ 0)).comp (mfderiv IE I τ 0)) (0 : E) :=
    (hQ.hasMFDerivAt.comp (0 : E) hτ.hasMFDerivAt).hasFDerivAt
  have hIdentity : HasFDerivAt (Q ∘ τ) (ContinuousLinearMap.id ℝ E) (0 : E) :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq hInv
  have hDerivatives :
      (mfderiv I IE Q (τ 0)).comp (mfderiv IE I τ 0) = ContinuousLinearMap.id ℝ E :=
    hComp.unique hIdentity
  have hFrame : (S.frame 0 z : E ≃L[ℝ] E) = S.tube_frame z 0 hball :=
    reference_frame_zero S (Ioo_subset_Icc_self hz)
  apply hQ.hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro v
  have hd := congrArg (fun L : E →L[ℝ] E ↦ L (S.frame 0 z v)) hDerivatives
  change mfderiv I IE Q (τ 0)
      (mfderiv IE I τ 0 (S.frame 0 z v)) = S.frame 0 z v at hd
  have hvertical : mfderiv IE I τ 0 (S.frame 0 z v) = v := by
    rw [← S.tube_frame_symm z 0 hball (S.frame 0 z v), ← hFrame]
    exact (S.frame 0 z).symm_apply_apply v
  exact (congrArg (mfderiv I IE Q (τ 0)) hvertical).symm.trans hd

variable {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Positive translation of the original autonomous representative has the
original framed longitudinal derivative in the fixed inverse coordinate.
The chart's physical source coordinate remains `z - (a₀,0)`. -/
theorem reference_inverse_shift_hasDerivAt
    (S : SpatialStripTube I (M := M) δ planes)
    (C : PartialDiffeomorph I₀ I₁ (Point × E) (Point × M) ∞)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ) (z : Point) (hz : z ∈ openStrip)
    (hCentre : S.tube (z - (a₀, 0), 0) = stripMap u.map z) :
    HasDerivAt
      (fun t : ℝ ↦ (C.symm (z - (a₀, 0), stripMap u.map (z + (t, 0)))).2)
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0))) 0 := by
  have hz' : z - (a₀, 0) ∈ openStrip := by
    simpa only [openStrip, Set.mem_ofPred_eq, Prod.snd_sub, sub_zero] using hz
  have hQ := reference_inverse_fibre_hasMFDerivAt S C hSource hGraph hz'
  rw [hCentre] at hQ
  have hn : closedStrip ∈ 𝓝 z := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hu : MDifferentiableAt IP I (stripMap u.map) z :=
    (u.smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have hc : HasFDerivAt (fun t : ℝ ↦ z + (t, 0))
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : Point)) 0 := by
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] using
      (((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : Point)).hasFDerivAt.const_add z)
  have hc0 : z + ((0 : ℝ), 0) = z :=
    Prod.ext (add_zero z.1) (add_zero z.2)
  have hu' : HasMFDerivAt IP I (stripMap u.map) (z + ((0 : ℝ), 0))
      (mfderiv IP I (stripMap u.map) z) := by
    exact Eq.mpr (congrArg (fun y : Point ↦ HasMFDerivAt IP I (stripMap u.map) y
      (mfderiv IP I (stripMap u.map) z)) hc0) hu.hasMFDerivAt
  have hpath := hu'.comp (f := fun t : ℝ ↦ z + (t, 0)) 0 hc.hasMFDerivAt
  have hQ' : HasMFDerivAt I IE
      (fun y : M ↦ (C.symm (z - (a₀, 0), y)).2)
      (stripMap u.map (z + ((0 : ℝ), 0)))
      (S.frame 0 (z - (a₀, 0))).toContinuousLinearMap := by
    exact Eq.mpr (congrArg (fun y : Point ↦ HasMFDerivAt I IE
      (fun p : M ↦ (C.symm (z - (a₀, 0), p)).2) (stripMap u.map y)
      (S.frame 0 (z - (a₀, 0))).toContinuousLinearMap) hc0) hQ
  have h := (hQ'.comp (f := fun t : ℝ ↦ stripMap u.map (z + (t, 0)))
    0 hpath).hasFDerivAt.hasDerivAt
  change HasDerivAt _
    (S.frame 0 (z - (a₀, 0))
      (mfderiv IP I (stripMap u.map) z
        (((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : Point)) 1))) 0 at h
  have hdir : ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : Point)) 1 = ((1, 0) : Point) := by
    change (1 : ℝ) • ((1, 0) : Point) = ((1, 0) : Point)
    exact one_smul ℝ _
  exact h.congr_deriv (congrArg (fun v : Point ↦ S.frame 0 (z - (a₀, 0))
    (mfderiv IP I (stripMap u.map) z v)) hdir)

/-- The original model covector reads the same derivative, with its fixed
cutoff factor. This is the pointwise integrand used in the normalized phase. -/
theorem reference_phase_integrand_hasDerivAt
    (S : SpatialStripTube I (M := M) δ planes)
    (C : PartialDiffeomorph I₀ I₁ (Point × E) (Point × M) ∞)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ) (z : Point) (hz : z ∈ openStrip)
    (hCentre : S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (cutoff : ℝ) (covector : E →L[ℝ] ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ cutoff * covector
        (C.symm (z - (a₀, 0), stripMap u.map (z + (t, 0)))).2)
      (cutoff * covector (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) 0 :=
  (covector.hasFDerivAt.comp_hasDerivAt 0
    (reference_inverse_shift_hasDerivAt S C hSource hGraph u a₀ z hz hCentre)).const_mul cutoff

end JainFirst.Unconditional.ContinuationPhaseNormalization
