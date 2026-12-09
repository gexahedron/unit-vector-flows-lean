module

public import JainFirst.Floer.V4.PairExistence.PartialChartPairHamiltonian
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
public import JainFirst.Analysis.SpatialChartHamiltonianDifferential
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.BlockF2ClosedCore
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! Recenter the actual geometric Hamiltonian residual at a represented displacement. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)

variable (T : SpatialStripTube I (M := M) δ P)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (ξ : ℝ × ℝ → E)

/-- Read the actual tube in one common chart, with the chosen displacement
as the zero of its fibre coordinate. -/
@[expose] def shiftedCoordinateTube (q : Point × E) : E :=
  T.coordinateTube ψ (q.1, ξ q.1 + q.2)

omit [IsManifold I ∞ M] in
theorem contDiffAt_shiftedCoordinateTube (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : ξ z + x ∈ ball 0 T.radius) (hy : T.tube (z, ξ z + x) ∈ ψ.source) :
    ContDiffAt ℝ ∞ (T.shiftedCoordinateTube ψ ξ) (z, x) := by
  have hξ' := (hξ z (Ioo_subset_Icc_self hz)).contDiffAt (stripClosed_mem_nhds hz)
  exact (T.contDiffAt_coordinateTube ψ hz hx hy).comp (z, x)
    (contDiffAt_fst.prodMk ((hξ'.comp (z, x) contDiffAt_fst).add contDiffAt_snd))

omit [IsManifold I ∞ M] in
theorem chartFibreFDeriv_shiftedCoordinateTube (z : Point) (x : E) :
    chartFibreFDeriv (T.shiftedCoordinateTube ψ ξ) z x =
      chartFibreFDeriv (T.coordinateTube ψ) z (ξ z + x) := by
  exact fderiv_comp_add_left (f := fun y : E ↦ T.coordinateTube ψ (z, y)) (ξ z)

omit [IsManifold I ∞ M] in
theorem chartBaseFDeriv_shiftedCoordinateTube (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : ξ z + x ∈ ball 0 T.radius) (hy : T.tube (z, ξ z + x) ∈ ψ.source) (a : Point) :
    chartBaseFDeriv (T.shiftedCoordinateTube ψ ξ) z x a =
      chartBaseFDeriv (T.coordinateTube ψ) z (ξ z + x) a +
        chartFibreFDeriv (T.coordinateTube ψ) z (ξ z + x)
          (fderivWithin ℝ ξ closedStrip z a) := by
  let f := T.coordinateTube ψ
  let v := fderiv ℝ ξ z a
  have h := (T.contDiffAt_coordinateTube ψ hz hx hy).differentiableAt (by simp)
  have hξ' := ((hξ z (Ioo_subset_Icc_self hz)).contDiffAt
    (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hArg : HasFDerivAt (fun w : Point ↦ (w, ξ w + x))
      ((ContinuousLinearMap.id ℝ Point).prod (fderiv ℝ ξ z)) z :=
    (hasFDerivAt_id z).prodMk (hξ'.hasFDerivAt.add_const x)
  have hD := (h.hasFDerivAt.comp z hArg).fderiv
  change fderiv ℝ (f ∘ (fun w : Point ↦ (w, ξ w + x))) z a = _
  rw [hD, chartBaseFDeriv_eq_comp_inl h, chartFibreFDeriv_eq_comp_inr h,
    fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
  change fderiv ℝ f (z, ξ z + x) (a, v) =
    fderiv ℝ f (z, ξ z + x) (a, 0) + fderiv ℝ f (z, ξ z + x) (0, v)
  rw [← map_add]
  simp

variable (A : StripData σ)

/-- The held-fixed zeroth-order residual of the recentered tube, including
the original coordinate derivatives and the actual Hamiltonian field. -/
@[expose] def shiftedPairResidual (z : Point) (x : E) : E :=
  fderivWithin ℝ ξ closedStrip z (1, 0) +
    T.pairPrincipalInFrame A z (ξ z + x) (fderivWithin ℝ ξ closedStrip z (0, 1)) +
    T.pairZerothResidualInFrame A z (ξ z + x)

/-- The recentered geometric residual is the Hamiltonian chart residual
read by the inverse of the actual vertical Jacobian. -/
theorem shiftedPairResidual_eq_coordinateTube (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : ξ z + x ∈ ball 0 T.radius) (hy : T.tube (z, ξ z + x) ∈ ψ.source) :
    T.shiftedPairResidual ξ A z x = (chartFibreFDeriv (T.shiftedCoordinateTube ψ ξ) z x).inverse
      (spatialChartPerturbedCRResidual (T.shiftedCoordinateTube ψ ξ)
        (fun w ↦ partialChartPairStructure A ψ w.2)
        (fun w ↦ partialChartHamiltonianVectorField A ψ w.2)
        (1, 0) (0, 1) z x) := by
  let y := T.tube (z, ξ z + x)
  let B : E ≃L[ℝ] E := T.tube_frame z (ξ z + x) hx
  let C := partialChartFrame ψ y hy
  let K := T.coordinateTubeFibreEquiv ψ z (ξ z + x) hx hy
  let d (v : Point) : E :=
    mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, ξ z + x)) z v
  let dx := fderivWithin ℝ ξ closedStrip z
  let J : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, y)
  let H : E := chordVectorField A z.2 y
  have hK := T.chartFibreFDeriv_coordinateTube_eq ψ hz hx hy
  have hb (v : Point) : chartBaseFDeriv (T.shiftedCoordinateTube ψ ξ) z x v =
      C (d v + B.symm (dx v)) := by
    rw [T.chartBaseFDeriv_shiftedCoordinateTube ψ ξ hξ hz hx hy, hK,
      T.chartBaseFDeriv_coordinateTube_apply ψ hz hx hy]
    exact (map_add C _ _).symm
  have hResp : spatialChartPerturbedCRResidual (T.shiftedCoordinateTube ψ ξ)
        (fun w ↦ partialChartPairStructure A ψ w.2)
        (fun w ↦ partialChartHamiltonianVectorField A ψ w.2)
        (1, 0) (0, 1) z x =
      C (d (1, 0) + B.symm (dx (1, 0)) +
          J (d (0, 1) + B.symm (dx (0, 1)) - H)) := by
    unfold spatialChartPerturbedCRResidual
    rw [hb, hb]
    change C _ + partialChartPairStructure A ψ z.2 (ψ y)
      (C _ - partialChartHamiltonianVectorField A ψ z.2 (ψ y)) = _
    rw [← partialChartFrame_chordVectorField A ψ z.2 hy, ← map_sub,
      ← partialChartFrame_pairStructure A ψ z.2 hy, ← map_add]
    rfl
  rw [T.chartFibreFDeriv_shiftedCoordinateTube ψ ξ, hK, ContinuousLinearMap.inverse_equiv, hResp]
  change _ = B (C.symm (C _))
  rw [C.symm_apply_apply]
  simp only [shiftedPairResidual, pairPrincipalInFrame, pairZerothResidualInFrame, dite_eq_left hx,
    ContinuousLinearMap.comp_apply]
  change dx (1, 0) + B (J (B.symm (dx (0, 1)))) + B (d (1, 0) + J (d (0, 1) - H)) = _
  simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  abel

end JainFirst.NativeInterface.V2.SpatialStripTube
