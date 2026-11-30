module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeShiftedHamiltonian
public import JainFirst.Analysis.FrameLinearization
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Native.BlockF2ClosedCore
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! The exact first jet of the shifted Hamiltonian residual in a common chart. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

variable (T : SpatialStripTube I (M := M) δ P)
  (A : StripData σ) (ξ : ℝ × ℝ → E)

/-- The actual unfactored linearized residual at the represented
displacement, evaluated on three independent raw variation slots. -/
@[expose] def shiftedPairFirstJet (z : Point) (j : E × E × E) : E :=
  j.2.1 + T.pairPrincipalInFrame A z (ξ z) j.2.2 +
    fderiv ℝ (T.shiftedPairResidual ξ A z) (0 : E) j.1

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)

/-- At a physical zero the inverse-frame derivative makes no contribution.
The common coordinate expression includes both mixed tube derivatives,
the derivative of the structure, and the derivative of the Hamiltonian field. -/
theorem shiftedPairFirstJet_eq_framedFirstJet (hσ : σ.IsNondegenerate)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) {z : Point} (hz : z ∈ openStrip)
    (hx : ξ z ∈ ball 0 T.radius) (hy : T.tube (z, ξ z) ∈ ψ.source)
    (hzero : T.shiftedPairResidual ξ A z 0 = 0)
    (w : Point → E) (hw : (fun q ↦ T.shiftedCoordinateTube ψ ξ (q, 0)) =ᶠ[𝓝 z] w)
    (j : E × E × E) :
    let Φ := T.shiftedCoordinateTube ψ ξ
    let U := fun q ↦ chartFibreFDeriv Φ q 0
    let R := fun q ↦ (U q).inverse
    let J := partialChartPairStructure A ψ z.2
    let X := partialChartHamiltonianVectorField A ψ z.2
    let y := w z
    let C := (fderiv ℝ J y).flip (fderiv ℝ w z dt - X y) - (J y).comp (fderiv ℝ X y)
    T.shiftedPairFirstJet A ξ z j = framedFirstJet U R (J y) C ds dt z j.1 j.2.1 j.2.2 := by
  dsimp only
  let Φ := T.shiftedCoordinateTube ψ ξ
  let U := fun q ↦ chartFibreFDeriv Φ q 0
  let R := fun q ↦ (U q).inverse
  let J := partialChartPairStructure A ψ z.2
  let X := partialChartHamiltonianVectorField A ψ z.2
  let L := fun q : Point × E ↦ (chartFibreFDeriv Φ q.1 q.2).inverse
  let y := w z
  let C := (fderiv ℝ J y).flip (fderiv ℝ w z dt - X y) - (J y).comp (fderiv ℝ X y)
  change T.shiftedPairFirstJet A ξ z j = framedFirstJet U R (J y) C ds dt z j.1 j.2.1 j.2.2
  have hΦsmooth := T.contDiffAt_shiftedCoordinateTube ψ ξ hξ hz
    (show ξ z + (0 : E) ∈ ball 0 T.radius by simpa using hx)
    (show T.tube (z, ξ z + (0 : E)) ∈ ψ.source by simpa using hy)
  have hΦ : ContDiffAt ℝ 2 Φ (z, 0) := hΦsmooth.of_le (by simp)
  have hBase : Φ (z, 0) = y := hw.self_of_nhds
  have hdBase : chartBaseFDeriv Φ z 0 = fderiv ℝ w z := hw.fderiv_eq
  have hPoint : Φ (z, 0) = ψ (T.tube (z, ξ z)) := by
    change ψ (T.tube (z, ξ z + 0)) = _
    rw [add_zero]
  have hTarget : Φ (z, 0) ∈ ψ.target := by
    rw [hPoint]
    exact ψ.map_source hy
  have hJ := (((contDiffOn_partialChartPairStructure A ψ z.2) _ hTarget).contDiffAt
    (ψ.open_target.mem_nhds hTarget)).differentiableAt (by simp)
  have hX := (((contDiffOn_partialChartHamiltonianVectorField A ψ hσ z.2) _ hTarget).contDiffAt
    (ψ.open_target.mem_nhds hTarget)).differentiableAt (by simp)
  let K := T.coordinateTubeFibreEquiv ψ z (ξ z) hx hy
  have hU : U z = K.toContinuousLinearMap := by
    change chartFibreFDeriv Φ z 0 = _
    rw [T.chartFibreFDeriv_shiftedCoordinateTube ψ ξ, add_zero]
    exact T.chartFibreFDeriv_coordinateTube_eq ψ hz hx hy
  have hInv : (U z).IsInvertible := ⟨K, hU.symm⟩
  have hRead : R z = K.symm.toContinuousLinearMap := by
    change (U z).inverse = _
    rw [hU, ContinuousLinearMap.inverse_equiv]
  have hRValue (v : E) : R z (U z v) = v := by
    rw [hRead, hU]
    exact K.symm_apply_apply v
  have hR : DifferentiableAt ℝ (fun x : E ↦ L (z, x)) 0 := by
    have hf : ContDiffAt ℝ 2 (fun q : E ↦ Φ (z, q)) 0 :=
      hΦ.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have hd : DifferentiableAt ℝ (fun q : E ↦ chartFibreFDeriv Φ z q) 0 :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact hd.clm_inverse_of_completeSpace hInv
  have hArg : ContinuousAt (fun x : E ↦ (z, ξ z + x)) 0 :=
    continuous_const.continuousAt.prodMk (continuous_const.add continuous_id).continuousAt
  have hArgN : ∀ᶠ x : E in 𝓝 0, ξ z + x ∈ ball 0 T.radius :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show ξ z + (0 : E) ∈ ball 0 T.radius by simpa using hx))
  have hSourceN : ∀ᶠ x : E in 𝓝 0, T.tube (z, ξ z + x) ∈ ψ.source := by
    have hT := (T.tube_contMDiffAt_of_interior hz hx).continuousAt
    have hC : ContinuousAt T.tube (z, ξ z + (0 : E)) := by simpa using hT
    exact (ContinuousAt.comp (f := fun x : E ↦ (z, ξ z + x)) hC hArg).preimage_mem_nhds
      (ψ.open_source.mem_nhds (show T.tube (z, ξ z + (0 : E)) ∈ ψ.source by simpa using hy))
  let RΦ := spatialChartPerturbedCRResidual Φ (fun q ↦ partialChartPairStructure A ψ q.2)
    (fun q ↦ partialChartHamiltonianVectorField A ψ q.2) ds dt z
  have hEq : T.shiftedPairResidual ξ A z =ᶠ[𝓝 (0 : E)] fun x ↦ L (z, x) (RΦ x) := by
    filter_upwards [hArgN, hSourceN] with x hx' hy'
    exact T.shiftedPairResidual_eq_coordinateTube ψ ξ A hξ hz hx' hy'
  have hZeroΦ : RΦ 0 = 0 := by
    have h := hEq.self_of_nhds
    change T.shiftedPairResidual ξ A z 0 = R z (RΦ 0) at h
    rw [hzero, hRead] at h
    exact K.symm.injective (h.symm.trans K.symm.map_zero.symm)
  have hPrincipal (v : E) : T.pairPrincipalInFrame A z (ξ z) v =
      R z (J y (U z v)) := by
    rw [hRead, hU, ← hBase, hPoint]
    let B : E ≃L[ℝ] E := T.tube_frame z (ξ z) hx
    let C₀ := partialChartFrame ψ (T.tube (z, ξ z)) hy
    let J₀ := A.complexStructure.tangentEndomorphism (z.2, T.tube (z, ξ z))
    simp only [pairPrincipalInFrame, dite_eq_left hx, ContinuousLinearMap.comp_apply]
    change B (J₀ (B.symm v)) =
      B (C₀.symm (J (ψ (T.tube (z, ξ z))) (C₀ (B.symm v))))
    rw [← partialChartFrame_pairStructure A ψ z.2 hy, C₀.symm_apply_apply]
  have hDer := fderiv_spatialChartPerturbedCRResidual_in_frame
    (A := fun q : Point ↦ partialChartPairStructure A ψ q.2)
    (X := fun q : Point ↦ partialChartHamiltonianVectorField A ψ q.2)
    (H := L) hΦ hJ hX hR ds dt hZeroΦ j.1
  unfold shiftedPairFirstJet framedFirstJet
  rw [hEq.fderiv_eq, hDer, hdBase, hBase, hPrincipal]
  conv_lhs => rw [← hRValue j.2.1]
  change R z (U z j.2.1) + R z (J y (U z j.2.2)) +
      R z (fderiv ℝ J y (U z j.1) (fderiv ℝ w z dt - X y) -
        J y (fderiv ℝ X y (U z j.1)) + fderiv ℝ U z ds j.1 +
        J y (fderiv ℝ U z dt j.1)) = _
  simp only [C, sub_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub]
  abel

end JainFirst.NativeInterface.V2.SpatialStripTube
