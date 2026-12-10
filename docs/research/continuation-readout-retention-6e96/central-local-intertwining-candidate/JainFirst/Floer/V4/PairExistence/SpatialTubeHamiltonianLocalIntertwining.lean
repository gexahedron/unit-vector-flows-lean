module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianFirstJet
public import JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Local Hamiltonian first-jet covariance on an actual physical germ

UNCOMPILED RESEARCH CANDIDATE. This localizes the existing geometric
first-jet proof: physical coincidence and the exact frame composition
are needed only in a neighborhood of the source point. Both actual
residuals must vanish there at that point. No global preglue equation,
new chart or constant-frame approximation is assumed.
-/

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem localShiftedCoordinateTube_zero_fderiv
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {w : Point} (hw : w ∈ Floer.openStrip)
    (hx : ξ w ∈ ball 0 T.radius) (hy : T.tube (w, ξ w) ∈ ψ.source) :
    chartFibreFDeriv (T.shiftedCoordinateTube ψ ξ) w 0 =
      (T.coordinateTubeFibreEquiv ψ w (ξ w) hx hy).toContinuousLinearMap := by
  rw [T.chartFibreFDeriv_shiftedCoordinateTube ψ ξ, add_zero]
  exact T.chartFibreFDeriv_coordinateTube_eq ψ hw hx hy

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem localPartialChartFrame_eq_of_point_eq
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {x y : M} (hx : x ∈ ψ.source) (hy : y ∈ ψ.source) (h : x = y) :
    (partialChartFrame ψ x hx : E ≃L[ℝ] E) = partialChartFrame ψ y hy := by
  subst y
  rfl

/-- An actual local physical germ and its local geometric frame carry the
complete Hamiltonian first jet at a common zero. The full derivative of
the frame is retained. Global equality of the represented maps is not required. -/
theorem shiftedPairFirstJet_intertwines_of_eventuallyEq
    (hσ : σ.IsNondegenerate)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (hx : ∀ w ∈ Floer.closedStrip, ξ w ∈ ball 0 T.radius)
    (hx' : ∀ w ∈ Floer.closedStrip, η w ∈ ball 0 T'.radius)
    (F : Point → E →L[ℝ] E)
    {z : Point} (hz : z ∈ Floer.openStrip) (hFD : DifferentiableAt ℝ F z)
    (hMap : (fun w ↦ T.tube (w, ξ w)) =ᶠ[𝓝 z] fun w ↦ T'.tube (w, η w))
    (hFrame : ∀ᶠ w in 𝓝 z, ∀ hw : w ∈ Floer.closedStrip,
      F w = ((T'.tube_frame w (η w) (hx' w hw) : E ≃L[ℝ] E).toContinuousLinearMap).comp
        (T.tube_frame w (ξ w) (hx w hw) : E ≃L[ℝ] E).symm.toContinuousLinearMap)
    (hZero : T.shiftedPairResidual ξ A z 0 = 0)
    (hZero' : T'.shiftedPairResidual η A z 0 = 0)
    (j : E × E × E) :
    T'.shiftedPairFirstJet A η z (stripFibreJetField F z j) =
      F z (T.shiftedPairFirstJet A ξ z j) := by
  let p := T.tube (z, ξ z)
  let ψ := extChartPartialDiffeomorph I ∞ p
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hp : p ∈ ψ.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ p).2 BoundarylessManifold.isInteriorPoint
  have hp' : T'.tube (z, η z) ∈ ψ.source := hMap.self_of_nhds ▸ hp
  let Φ := T.shiftedCoordinateTube ψ ξ
  let Φ' := T'.shiftedCoordinateTube ψ η
  let U := fun w ↦ chartFibreFDeriv Φ w 0
  let U' := fun w ↦ chartFibreFDeriv Φ' w 0
  let R := fun w ↦ (U w).inverse
  let R' := fun w ↦ (U' w).inverse
  have hAt := T.tube_contMDiffAt_of_interior hz (hx z hzC)
  have hξAt := (hξ z hzC).contDiffAt (stripClosed_mem_nhds hz)
  have hArg : ContDiffAt ℝ ∞ (fun w : Point ↦ (w, ξ w)) z := contDiffAt_id.prodMk hξAt
  have hPN : ∀ᶠ w in 𝓝 z, T.tube (w, ξ w) ∈ ψ.source :=
    (ContinuousAt.comp (f := fun w : Point ↦ (w, ξ w)) hAt.continuousAt
      hArg.continuousAt).preimage_mem_nhds (ψ.open_source.mem_nhds hp)
  have hFrames (w : Point) (hw : w ∈ Floer.openStrip) (hy : T.tube (w, ξ w) ∈ ψ.source)
      (hEq : T.tube (w, ξ w) = T'.tube (w, η w))
      (hFw : ∀ hwC : w ∈ Floer.closedStrip,
        F w = (T'.tube_frame w (η w) (hx' w hwC) : E ≃L[ℝ] E).toContinuousLinearMap.comp
          (T.tube_frame w (ξ w) (hx w hwC) : E ≃L[ℝ] E).symm.toContinuousLinearMap) :
      (U' w).comp (F w) = U w ∧ R' w = (F w).comp (R w) := by
    have hwC : w ∈ Floer.closedStrip := Ioo_subset_Icc_self hw
    have hy' : T'.tube (w, η w) ∈ ψ.source := hEq ▸ hy
    let B : E ≃L[ℝ] E := T.tube_frame w (ξ w) (hx w hwC)
    let B' : E ≃L[ℝ] E := T'.tube_frame w (η w) (hx' w hwC)
    let C : E ≃L[ℝ] E := partialChartFrame ψ (T.tube (w, ξ w)) hy
    let C' : E ≃L[ℝ] E := partialChartFrame ψ (T'.tube (w, η w)) hy'
    have hC : C = C' := localPartialChartFrame_eq_of_point_eq ψ hy hy' hEq
    have hU : U w = (B.symm.trans C).toContinuousLinearMap :=
      localShiftedCoordinateTube_zero_fderiv T ξ ψ hw (hx w hwC) hy
    have hU' : U' w = (B'.symm.trans C').toContinuousLinearMap :=
      localShiftedCoordinateTube_zero_fderiv T' η ψ hw (hx' w hwC) hy'
    have hF : F w = B'.toContinuousLinearMap.comp B.symm.toContinuousLinearMap := hFw hwC
    constructor
    · rw [hU', hU, hF]
      apply ContinuousLinearMap.ext
      intro v
      change C' (B'.symm (B' (B.symm v))) = C (B.symm v)
      rw [B'.symm_apply_apply, hC]
    · change (U' w).inverse = (F w).comp (U w).inverse
      rw [hU', hU, hF, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
      apply ContinuousLinearMap.ext
      intro v
      change B' (C'.symm v) = B' (B.symm (B (C.symm v)))
      rw [B.symm_apply_apply, hC]
  have hFrameU : (fun w ↦ (U' w).comp (F w)) =ᶠ[𝓝 z] U := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz, hPN, hMap, hFrame]
      with w hw hy hEq hFw
    exact (hFrames w hw hy hEq hFw).1
  have hFrameR : R' z = (F z).comp (R z) :=
    (hFrames z hz hp hMap.self_of_nhds hFrame.self_of_nhds).2
  have hΦ' : ContDiffAt ℝ 2 Φ' (z, 0) :=
    (T'.contDiffAt_shiftedCoordinateTube ψ η hη hz
      (show η z + (0 : E) ∈ ball 0 T'.radius by simpa using hx' z hzC)
      (show T'.tube (z, η z + (0 : E)) ∈ ψ.source by simpa using hp')).of_le (by simp)
  have hUD' : DifferentiableAt ℝ U' z :=
    (hasFDerivAt_chartFibreFDeriv_base hΦ').differentiableAt
  let w := fun q ↦ Φ (q, 0)
  have hw' : (fun q ↦ Φ' (q, 0)) =ᶠ[𝓝 z] w := by
    filter_upwards [hMap] with q hq
    change ψ (T'.tube (q, η q + 0)) = ψ (T.tube (q, ξ q + 0))
    rw [add_zero, add_zero, hq]
  let J := partialChartPairStructure A ψ z.2
  let X := partialChartHamiltonianVectorField A ψ z.2
  let y := w z
  let C := (fderiv ℝ J y).flip (fderiv ℝ w z dt - X y) - (J y).comp (fderiv ℝ X y)
  have hSelf : (fun q ↦ Φ (q, 0)) =ᶠ[𝓝 z] w := Filter.EventuallyEq.rfl
  rw [T'.shiftedPairFirstJet_eq_framedFirstJet A η ψ hσ hη hz (hx' z hzC) hp' hZero' w hw',
    T.shiftedPairFirstJet_eq_framedFirstJet A ξ ψ hσ hξ hz (hx z hzC) hp hZero w hSelf,
    stripFibreJetField_apply]
  change framedFirstJet U' R' (J y) C ds dt z (F z j.1)
    (F z j.2.1 + fderiv ℝ F z ds j.1) (F z j.2.2 + fderiv ℝ F z dt j.1) =
      F z (framedFirstJet U R (J y) C ds dt z j.1 j.2.1 j.2.2)
  rw [add_comm (F z j.2.1), add_comm (F z j.2.2)]
  exact framedFirstJet_change hUD' hFD hFrameU hFrameR (J y) C ds dt j.1 j.2.1 j.2.2

end JainFirst.NativeInterface.V2.SpatialStripTube
