module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
import all JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The local first jet identity with an arbitrary longitudinal displacement of
the source member. Only interior germs of the physical maps are compared. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripFibreJetField_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

variable (T : SpatialStripTube I (M := M) δ P)
  (T' : SpatialStripTube I (M := M) δ Q)
  (A : StripData σ) (ξ η : ℝ × ℝ → E)

/-- At a local physical zero, the actual frame germ carries the complete
Hamiltonian first jet. All source derivatives come from the unchanged
coordinate and frame fields; no global map equality is needed. -/
theorem translated_first_jet (a : ℝ)
    (hσ : σ.IsNondegenerate)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) (hη : ContDiffOn ℝ ∞ η closedStrip)
    (hx : ∀ w ∈ closedStrip, ξ w ∈ ball 0 T.radius)
    (hx' : ∀ w ∈ closedStrip, η w ∈ ball 0 T'.radius)
    (F : Point → E →L[ℝ] E)
    {z : Point} (hz : z ∈ openStrip) (hFD : DifferentiableAt ℝ F z)
    (hMap : (fun w ↦ T.tube (w+(a,0), ξ (w+(a,0)))) =ᶠ[𝓝 z] fun w ↦ T'.tube (w, η w))
    (hFrame : ∀ᶠ w in 𝓝 z, ∀ (hw : w ∈ closedStrip),
      F w = ((T'.tube_frame w (η w) (hx' w hw) : E ≃L[ℝ] E).toContinuousLinearMap).comp
        (T.tube_frame (w+(a,0)) (ξ (w+(a,0))) (hx (w+(a,0)) (by
          change (w+(a,0)).2 ∈ Icc (0:ℝ) 1
          rwa [Prod.snd_add,add_zero])) : E ≃L[ℝ] E).symm.toContinuousLinearMap)
    (hZero : T.shiftedPairResidual ξ A (z+(a,0)) 0 = 0)
    (hZero' : T'.shiftedPairResidual η A z 0 = 0)
    (j : E × E × E) :
    T'.shiftedPairFirstJet A η z (stripFibreJetField F z j) =
      F z (T.shiftedPairFirstJet A ξ (z+(a,0)) j) := by
  have hzA : z + (a,0) ∈ openStrip := by
    change (z + (a,0)).2 ∈ Ioo (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hzB : z + (a,0) ∈ closedStrip := Ioo_subset_Icc_self hzA
  let p := T.tube (z+(a,0), ξ (z+(a,0)))
  let ψ := extChartPartialDiffeomorph I ∞ p
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hp : p ∈ ψ.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ p).2 BoundarylessManifold.isInteriorPoint
  have hp' : T'.tube (z, η z) ∈ ψ.source := by
    have hPoint : T.tube (z+(a,0), ξ (z+(a,0))) = T'.tube (z, η z) := hMap.self_of_nhds
    rw [← hPoint]
    exact hp
  let Φ := T.shiftedCoordinateTube ψ ξ
  let Φ' := T'.shiftedCoordinateTube ψ η
  let U := fun w ↦ chartFibreFDeriv Φ w 0
  let U' := fun w ↦ chartFibreFDeriv Φ' w 0
  let R := fun w ↦ (U w).inverse
  let R' := fun w ↦ (U' w).inverse
  have hAt := T.tube_contMDiffAt_of_interior hzA (hx _ hzB)
  have hξAt := (hξ _ hzB).contDiffAt (stripClosed_mem_nhds hzA)
  have hArg : ContDiffAt ℝ ∞ (fun w : Point ↦ (w, ξ w)) (z+(a,0)) := contDiffAt_id.prodMk hξAt
  have hPN : ∀ᶠ w in 𝓝 (z+(a,0)), T.tube (w, ξ w) ∈ ψ.source :=
    (ContinuousAt.comp (f := fun w : Point ↦ (w, ξ w)) hAt.continuousAt
      hArg.continuousAt).preimage_mem_nhds (ψ.open_source.mem_nhds hp)
  have ha : Tendsto (fun w : Point ↦ w+(a,0)) (𝓝 z) (𝓝 (z+(a,0))) :=
    (continuous_id.add continuous_const).continuousAt
  have hFrames (w v : Point) (hv : v ∈ openStrip) (hw : w ∈ openStrip) (hy : T.tube (v, ξ v) ∈ ψ.source)
      (hPoint : T.tube (v, ξ v) = T'.tube (w, η w))
      (hFrameAt : F w =
        (T'.tube_frame w (η w) (hx' w (Ioo_subset_Icc_self hw)) : E ≃L[ℝ] E).toContinuousLinearMap.comp
          (T.tube_frame v (ξ v) (hx v (Ioo_subset_Icc_self hv)) : E ≃L[ℝ] E).symm.toContinuousLinearMap) :
      (U' w).comp (F w) = U v ∧ R' w = (F w).comp (R v) := by
    have hwC : w ∈ closedStrip := Ioo_subset_Icc_self hw
    have hy' : T'.tube (w, η w) ∈ ψ.source := hPoint ▸ hy
    let B : E ≃L[ℝ] E := T.tube_frame v (ξ v) (hx v (Ioo_subset_Icc_self hv))
    let B' : E ≃L[ℝ] E := T'.tube_frame w (η w) (hx' w hwC)
    let C : E ≃L[ℝ] E := partialChartFrame ψ (T.tube (v, ξ v)) hy
    let C' : E ≃L[ℝ] E := partialChartFrame ψ (T'.tube (w, η w)) hy'
    have hC : C = C' := partialChartFrame_eq_of_point_eq ψ hy hy' hPoint
    have hU : U v = (B.symm.trans C).toContinuousLinearMap :=
      shiftedCoordinateTube_zero_fderiv T ξ ψ hv (hx v (Ioo_subset_Icc_self hv)) hy
    have hU' : U' w = (B'.symm.trans C').toContinuousLinearMap :=
      shiftedCoordinateTube_zero_fderiv T' η ψ hw (hx' w hwC) hy'
    have hF : F w = B'.toContinuousLinearMap.comp B.symm.toContinuousLinearMap := hFrameAt
    constructor
    · rw [hU', hU, hF]
      apply ContinuousLinearMap.ext
      intro v
      change C' (B'.symm (B' (B.symm v))) = C (B.symm v)
      rw [B'.symm_apply_apply, hC]
    · change (U' w).inverse = (F w).comp (U v).inverse
      rw [hU', hU, hF, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
      apply ContinuousLinearMap.ext
      intro v
      change B' (C'.symm v) = B' (B.symm (B (C.symm v)))
      rw [B.symm_apply_apply, hC]
  have hFrameU : (fun w ↦ (U' w).comp (F w)) =ᶠ[𝓝 z] fun w ↦ U (w+(a,0)) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz,ha.eventually hPN,
      hMap,hFrame,ha.eventually ((isOpen_Ioo.preimage continuous_snd).mem_nhds hzA)]
      with w hw hy hPoint hFw hv
    exact (hFrames w _ hv hw hy hPoint (hFw (Ioo_subset_Icc_self hw))).1
  have hFrameR : R' z = (F z).comp (R (z+(a,0))) :=
    (hFrames z _ hzA hz hp hMap.self_of_nhds (hFrame.self_of_nhds hzC)).2
  have hΦ' : ContDiffAt ℝ 2 Φ' (z, 0) :=
    (T'.contDiffAt_shiftedCoordinateTube ψ η hη hz
      (show η z + (0 : E) ∈ ball 0 T'.radius by simpa using hx' z hzC)
      (show T'.tube (z, η z + (0 : E)) ∈ ψ.source by simpa using hp')).of_le (by simp)
  have hUD' : DifferentiableAt ℝ U' z :=
    (hasFDerivAt_chartFibreFDeriv_base hΦ').differentiableAt
  let w := fun q ↦ Φ (q, 0)
  have hw' : (fun q ↦ Φ' (q, 0)) =ᶠ[𝓝 z] fun q ↦ w (q+(a,0)) := by
    filter_upwards [hMap] with q hq
    change ψ (T'.tube (q, η q + 0)) = ψ (T.tube (q+(a,0), ξ (q+(a,0)) + 0))
    rw [add_zero, add_zero, hq]
  let J := partialChartPairStructure A ψ z.2
  let X := partialChartHamiltonianVectorField A ψ z.2
  let y := w (z+(a,0))
  let C := (fderiv ℝ J y).flip (fderiv ℝ w (z+(a,0)) dt - X y) - (J y).comp (fderiv ℝ X y)
  have hSelf : (fun q ↦ Φ (q, 0)) =ᶠ[𝓝 (z+(a,0))] w := Filter.EventuallyEq.rfl
  rw [T'.shiftedPairFirstJet_eq_framedFirstJet A η ψ hσ hη hz (hx' z hzC) hp' hZero' _ hw',
    T.shiftedPairFirstJet_eq_framedFirstJet A ξ ψ hσ hξ hzA (hx _ hzB) hp hZero w hSelf,
    stripFibreJetField_apply]
  simp only [Prod.snd_add,add_zero,fderiv_comp_add_right]
  change framedFirstJet U' R' (J y) C ds dt z (F z j.1)
    (F z j.2.1 + fderiv ℝ F z ds j.1) (F z j.2.2 + fderiv ℝ F z dt j.1) =
      F z (framedFirstJet U R (J y) C ds dt (z+(a,0)) j.1 j.2.1 j.2.2)
  rw [add_comm (F z j.2.1), add_comm (F z j.2.2)]
  have he := framedFirstJet_change (R := fun q ↦ R (q+(a,0))) hUD' hFD hFrameU hFrameR
    (J y) C ds dt j.1 j.2.1 j.2.2
  simpa only [framedFirstJet,fderiv_comp_add_right] using he

end JainFirst.NativeInterface.V2.SpatialStripTube
