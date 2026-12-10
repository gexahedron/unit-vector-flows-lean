module

public import JainFirst.Unconditional.ContinuationInjectivity.PhaseKernel
public import JainFirst.Unconditional.ContinuationInjectivity.ManifoldShiftIntegral
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# The derivative of the original reference phase

The inverse of the actual augmented tube reads the same fibre frame.
Its derivative on the original longitudinal tangent is therefore the
original normalized test. A scalar chain rule along the zero diagonal
turns this into the derivative on the fixed kernel's strip variable.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [IsManifold I ∞ M] in
/-- At zero the original completed frame is the original tube frame. -/
theorem reference_frame_zero
    (S : SpatialStripTube I (M := M) δ planes)
    {z : Point} (hz : z ∈ closedStrip) :
    (S.frame 0 z : E ≃L[ℝ] E) =
      S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  have h := S.frame_eq_tubeFrame S.zero_mem_region hz
  let F (a : E) : E ≃L[ℝ] E :=
    if ha : a ∈ ball 0 S.radius then S.tube_frame z a ha
    else ContinuousLinearEquiv.refl ℝ E
  have hF (a : E) (ha : a ∈ ball 0 S.radius) : F a = S.tube_frame z a ha := by
    simp only [F, dite_eq_left ha]
  have hzero : S.value 0 (⟨z, hz⟩ : ClosedStripDomain) = 0 := by simp
  rw [h, ← hF _ (S.value_ball S.zero_mem_region ⟨z, hz⟩), hzero,
    hF 0 (mem_ball_self S.radius_pos)]

omit [IsManifold I ∞ M] in
/-- The derivative of the supplied chart's fibre inverse, on the
actual component tangent, is exactly the same retained tube frame. -/
theorem original_reference_point_derivative
    (S : SpatialStripTube I (M := M) δ planes)
    (chart : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
      (Point × E) (Point × M) ∞)
    (hSource : chart.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (chart : Point × E → Point × M) = augmentedTube S)
    (a₀ : ℝ) (u : Point → M) {z : Point} (hz : z ∈ openStrip)
    (hu : ContMDiffAt IP I ∞ u z)
    (hCentre : S.tube (z - (a₀, 0), 0) = u z) (ℓ : E →L[ℝ] ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ ℓ (chart.symm (z - (a₀, 0), u (z + r • (1, 0)))).2)
      (ℓ (S.frame 0 (z - (a₀, 0)) (mfderiv IP I u z (1, 0)))) 0 := by
  let w : Point := z - (a₀, 0)
  let τ : E → M := fun v ↦ S.tube (w, v)
  let q : M → E := fun m ↦ (chart.symm (w, m)).2
  have hw : w ∈ openStrip := by
    change (z - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using
      (show z.2 ∈ Ioo (0 : ℝ) 1 from hz)
  have hwClosed : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hzero : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  have hChart (v : E) : chart (w, v) = (w, τ v) := by
    rw [hGraph]
    rfl
  have hSrc : (w, (0 : E)) ∈ chart.source := by rw [hSource]; exact ⟨hw, hzero⟩
  have hTarget : (w, τ 0) ∈ chart.target := (hChart 0) ▸ chart.map_source hSrc
  have hInvSmooth : ContMDiffAt (ModelWithCorners.prod IP I) (ModelWithCorners.prod IP 𝓘(ℝ, E)) ∞
      chart.symm (w, τ 0) :=
    chart.symm.contMDiffOn.contMDiffAt (chart.open_target.mem_nhds hTarget)
  have hqSmooth : ContMDiffAt I 𝓘(ℝ, E) ∞ q (τ 0) :=
    contMDiffAt_snd.comp (τ 0)
      (hInvSmooth.comp (τ 0) (contMDiffAt_const.prodMk contMDiffAt_id))
  have hq : MDifferentiableAt I 𝓘(ℝ, E) q (τ 0) :=
    hqSmooth.mdifferentiableAt (by simp)
  have hτ : MDifferentiableAt 𝓘(ℝ, E) I τ (0 : E) := by
    have hs : ContMDiffOn 𝓘(ℝ, E) I ∞ τ (ball 0 S.radius) :=
      S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun _ hv ↦ ⟨hwClosed, hv⟩)
    exact (hs.contMDiffAt (isOpen_ball.mem_nhds hzero)).mdifferentiableAt (by simp)
  have hLeft : q ∘ τ =ᶠ[𝓝 (0 : E)] (id : E → E) := by
    filter_upwards [isOpen_ball.mem_nhds hzero] with v hv
    have hs : (w, v) ∈ chart.source := by rw [hSource]; exact ⟨hw, hv⟩
    have hi := chart.left_inv hs
    rw [hChart v] at hi
    exact congrArg (Prod.snd : Point × E → E) hi
  let dq := mfderiv I 𝓘(ℝ, E) q (τ 0)
  let dτ := mfderiv 𝓘(ℝ, E) I τ 0
  have hCompDeriv : HasFDerivAt (q ∘ τ) (dq.comp dτ) (0 : E) :=
    (hq.hasMFDerivAt.comp 0 hτ.hasMFDerivAt).hasFDerivAt
  have hIdDeriv : HasFDerivAt (q ∘ τ) (ContinuousLinearMap.id ℝ E) (0 : E) :=
    (hasFDerivAt_id (0 : E)).congr_of_eventuallyEq hLeft
  let : T2Space E := inferInstance
  have hComp : dq.comp dτ = ContinuousLinearMap.id ℝ E := hCompDeriv.unique hIdDeriv
  have hRead (v : E) : dq v = S.frame 0 w v := by
    have hf := reference_frame_zero S hwClosed
    let ξ := S.frame 0 w v
    have hτξ : dτ ξ = v := by
      change mfderiv 𝓘(ℝ, E) I (fun b ↦ S.tube (w, b)) 0 ξ = v
      rw [← S.tube_frame_symm w 0 hzero ξ]
      change (S.tube_frame w 0 hzero).symm (S.frame 0 w v) = v
      rw [hf]
      exact (S.tube_frame w 0 hzero).symm_apply_apply v
    have hv := congrArg (fun L : E →L[ℝ] E ↦ L ξ) hComp
    change dq (dτ ξ) = ξ at hv
    rwa [hτξ] at hv
  have hCentre' : τ 0 = u z := hCentre
  have hq' : MDifferentiableAt I 𝓘(ℝ, E) q (u z) := hCentre' ▸ hq
  have hqu := (hq'.hasMFDerivAt.comp z
    (hu.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  let p (r : ℝ) : Point := z + r • (1, 0)
  have hp0 : p 0 = z := by simp [p]
  have hp : HasDerivAt p (1, 0) 0 := by
    simpa [p] using (((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : Point)).const_add z)
  have hqp := hqu.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hFinal := ℓ.hasFDerivAt.comp_hasDerivAt 0 hqp
  change HasDerivAt
    (fun r : ℝ ↦ ℓ (chart.symm (w, u (p r))).2)
    (ℓ (mfderiv I 𝓘(ℝ, E) q (u z) (mfderiv IP I u z (1, 0)))) 0 at hFinal
  rw [← hCentre'] at hFinal
  change HasDerivAt _ (ℓ (dq (mfderiv IP I u z (1, 0)))) 0 at hFinal
  rw [hRead] at hFinal
  exact hFinal

omit [IsManifold I ∞ M] in
/-- A zero diagonal converts the physical tangent derivative to the
negative strip derivative of the same scalar kernel. -/
theorem partial_strip_derivative_of_zero_diagonal
    (K : Point × M → ℝ) (hK : ContMDiff (ModelWithCorners.prod IP I) 𝓘(ℝ) ∞ K)
    (u : Point → M) {z : Point} (hu : ContMDiffAt IP I ∞ u z)
    (hDiag : ∀ w, K (w, u w) = 0) {a : ℝ}
    (hVert : HasDerivAt (fun r : ℝ ↦ K (z, u (z + r • (1, 0)))) a 0) :
    fderiv ℝ (fun w ↦ K (w, u z)) z ((-1 : ℝ), 0) = a := by
  let H : Point × Point → ℝ := fun p ↦ K (p.1, u p.2)
  have hHM : ContMDiffAt (ModelWithCorners.prod IP IP) 𝓘(ℝ) ∞ H (z, z) :=
    hK.contMDiffAt.comp (z, z)
      (contMDiffAt_fst.prodMk (hu.comp (z, z) contMDiffAt_snd))
  have hH : ContDiffAt ℝ ∞ H (z, z) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hHM
    exact hHM.contDiffAt
  let L := fderiv ℝ H (z, z)
  have hD : HasFDerivAt H L (z, z) := (hH.differentiableAt (by simp)).hasFDerivAt
  let e : Point := (1, 0)
  let p (r : ℝ) : Point := z + r • e
  have hp0 : p 0 = z := by simp [p]
  have hp : HasDerivAt p e 0 := by
    simpa [p] using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
  have hRight := hD.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) z).prodMk hp) (Prod.ext rfl hp0.symm)
  have hRa : L (0, e) = a := hRight.unique hVert
  have hDiagD := hD.comp_hasDerivAt_of_eq 0 (hp.prodMk hp)
    (Prod.ext hp0.symm hp0.symm)
  have hZero : HasDerivAt (fun r : ℝ ↦ H (p r, p r)) 0 0 := by
    have he : (fun r : ℝ ↦ H (p r, p r)) = fun _ ↦ 0 :=
      funext fun r ↦ hDiag (p r)
    rw [he]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hLzero : L (e, e) = 0 := hDiagD.unique hZero
  have hLeft := hD.comp (f := fun w : Point ↦ (w, z)) z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const z z))
  have hRead := congrArg (fun F : Point →L[ℝ] ℝ ↦ F (-e)) hLeft.fderiv
  change fderiv ℝ (fun w ↦ K (w, u z)) z (-e) = L (-e, 0) at hRead
  have hAdd : (e, e) + (-e, (0 : Point)) = ((0 : Point), e) := by simp
  have hLeq : L (-e, 0) = L (0, e) := by
    rw [← hAdd, map_add, hLzero, zero_add]
  simpa [e] using hRead.trans (hLeq.trans hRa)

end JainFirst.Unconditional.ContinuationInjectivity
