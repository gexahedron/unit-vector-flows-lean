module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Chart
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrozenRoundEnd
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual tube residuals off a zero (package C1, tube part)

The published identities `SpatialStripTube.fderiv_geometricResidualInFrame_eq_pullback`
(`Floer/V4/PairExistence/SpatialTubeFrameTransition.lean`),
`SpatialStripTube.fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow`
(`SpatialTubeFlowComparison.lean`) and `fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint`
(`SpatialTubeFrozenRoundEnd.lean`) assume that the residual vanishes at the point. Here the same
identities hold at every open-strip point, with the exact correction
`(fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0).flip r`, `r` the chart residual of the
coordinate tube `Φ` at `(z, 0)`.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.NativeInterface.V2
open JainFirst.Native.Slice.Block (stripChartZerothOrder)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 120000

/-- **Geometric residual off a zero.** The first fibre derivative of the actual geometric residual
of a spatial tube, in its spatial frame, is the native pulled-back chart coefficient plus the
derivative of the inverse fibre Jacobian applied to the chart residual. -/
theorem fderiv_geometricResidualInFrame_eq_pullback_add {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {δ : ℝ}
    {P : Bool → ℝ → Submodule ℝ E} (T : SpatialStripTube I (M := M) δ P)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J : SmoothAlmostComplexStructure I M)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) (hy : T.tube (z, 0) ∈ ψ.source) :
    let Φ := T.coordinateTube ψ
    let A := J.chartPushforward ψ.toOpenPartialHomeomorph
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let w := fun w : ℝ × ℝ ↦ Φ (w, 0)
    let S := stripChartZerothOrder A w
    fderiv ℝ (T.geometricResidualInFrame J z) 0 = stripPullbackZerothOrder G H (A ∘ w) S z +
      (fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0).flip
        (spatialChartCRResidual Φ A (1, 0) (0, 1) z 0) := by
  let Φ := T.coordinateTube ψ
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  let G := T.coordinateTubeFibreEquiv ψ z 0 (mem_ball_self T.radius_pos) hy
  have hball : (0 : E) ∈ ball 0 T.radius := mem_ball_self T.radius_pos
  have hΦ := (T.contDiffAt_coordinateTube ψ hz hball hy).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have htarget : Φ (z, 0) ∈ ψ.target := ψ.map_source hy
  have hA : DifferentiableAt ℝ A (Φ (z, 0)) :=
    (((contDiffOn_partialChartStructure J ψ) _ htarget).contDiffAt
      (ψ.open_target.mem_nhds htarget)).differentiableAt (by simp)
  have hG : chartFibreFDeriv Φ z 0 = G.toContinuousLinearMap :=
    T.chartFibreFDeriv_coordinateTube_eq ψ hz hball hy
  have hInv : (chartFibreFDeriv Φ z 0).IsInvertible := ⟨G, hG.symm⟩
  have hψNear : ∀ᶠ x : E in 𝓝 0, T.tube (z, x) ∈ ψ.source :=
    ((T.tube_contMDiffAt_of_interior hz hball).continuousAt.comp
      (hasFDerivAt_insertFibre z (0 : E)).continuousAt).eventually (ψ.open_source.mem_nhds hy)
  have he : T.geometricResidualInFrame J z =ᶠ[𝓝 (0 : E)] fun x ↦
      (chartFibreFDeriv Φ z x).inverse (spatialChartCRResidual Φ A (1, 0) (0, 1) z x) := by
    filter_upwards [isOpen_ball.mem_nhds hball, hψNear] with x hx hψ
    exact T.geometricResidualInFrame_eq_coordinateTube ψ J hz hx hψ
  dsimp only
  rw [he.fderiv_eq]
  exact fderiv_spatialStripCRResidual_eq_pullbackZerothOrder_add hz hΦ hA hInv

/-- **Perturbed residual across the forward flow, off a zero.** Where the pulled structure is
autonomous near the point, the fibre derivative of the actual perturbed residual is the chart
coefficient of the undone tube pulled back by its fibre Jacobian, plus the exact correction. -/
theorem fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow_add {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
    {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E} (T : SpatialStripTube I (M := M) δ P)
    (T₀ : SpatialStripTube I (M := M) δ Q)
    (A : JainFirst.NativeInterface.PairData (form := form)) (hform : form.IsNondegenerate)
    (J : SmoothAlmostComplexStructure I M) (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) (hy : T₀.tube (z, 0) ∈ ψ.source)
    (hTube : T.tube =ᶠ[𝓝 (z, (0 : E))] fun p ↦ chordFlow A 0 p.1.2 (T₀.tube p))
    (hJ : ∀ᶠ x : E in 𝓝 0, ∀ v : E, chordFlowPulledStructure A hform (T₀.tube (z, x)) z.2 v =
      J.toEndomorphism (T₀.tube (z, x)) v) :
    let Φ := T₀.coordinateTube ψ
    let Jψ := J.chartPushforward ψ.toOpenPartialHomeomorph
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let u := fun w : ℝ × ℝ ↦ Φ (w, 0)
    let S := stripChartZerothOrder Jψ u
    fderiv ℝ (T.pairZerothResidualInFrame A z) 0 =
      stripPullbackZerothOrder G H (Jψ ∘ u) S z +
        (fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0).flip
          (spatialChartCRResidual Φ Jψ (1, 0) (0, 1) z 0) := by
  have hnear : ∀ᶠ x : E in 𝓝 0,
      T.tube =ᶠ[𝓝 (z, x)] fun p ↦ chordFlow A 0 p.1.2 (T₀.tube p) :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := (0 : E))).eventually
      (eventually_eventually_nhds.2 hTube)
  have hEq : T.pairZerothResidualInFrame A z =ᶠ[𝓝 (0 : E)] T₀.geometricResidualInFrame J z := by
    filter_upwards [hnear, hJ, ball_mem_nhds (0 : E) T.radius_pos,
      ball_mem_nhds (0 : E) T₀.radius_pos] with x hx hJ hx₁ hx₀
    exact T.pairZerothResidualInFrame_eq_of_forward_flow T₀ A hform J hz hx₁ hx₀ hx hJ
  dsimp only
  rw [hEq.fderiv_eq]
  exact fderiv_geometricResidualInFrame_eq_pullback_add T₀ ψ J hz hy

/-- **Frozen round point, off a zero.** At an open-strip point where the selected structure is
round on an open neighbourhood of `(t, tube)` (height Hamiltonian), the true fibre derivative of the
perturbed residual is the autonomous chart coefficient pulled back by the true frame, plus the
exact correction `v ↦ (∂ₓ (∂ₓΦ(z,x))⁻¹ v)(r)`, `r` the chart residual of the undone coordinate tube. -/
theorem fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint_add {D : Type} [Fintype D]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
    (T : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
    (A : StripData (I := sphereProductModel D) (sphereProductForm D)) (axes : D → Vec3)
    (hHeight : chordVectorField A = fun _ ↦
      (sphereProductForm D).hamiltonianVectorField (sphereProductHeight axes))
    (ψ : PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2))
      (D → UnitSphere) (D → EuclideanSpace ℝ (Fin 2)) ∞)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) {U : Set (ℝ × (D → UnitSphere))} (hU : IsOpen U)
    (hRound : ∀ p ∈ U, A.complexStructure.tangentEndomorphism p =
      (potentialProductStructure D).toEndomorphism p.2)
    (hz₀ : (z.2, T.tube (z, 0)) ∈ U)
    (hψ : (T.undoHamiltonian A (sphereProductForm_isSymplectic D).isNondegenerate).tube (z, 0) ∈
      ψ.source) :
    let T₀ := T.undoHamiltonian A (sphereProductForm_isSymplectic D).isNondegenerate
    let Φ := T₀.coordinateTube ψ
    let A₀ := (potentialProductStructure D).chartPushforward ψ.toOpenPartialHomeomorph
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let w := fun w : ℝ × ℝ ↦ Φ (w, 0)
    let S := stripChartZerothOrder A₀ w
    fderiv ℝ (T.pairZerothResidualInFrame A z) 0 = stripPullbackZerothOrder G H (A₀ ∘ w) S z +
      (fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0).flip
        (spatialChartCRResidual Φ A₀ (1, 0) (0, 1) z 0) := by
  let T₀ := T.undoHamiltonian A (sphereProductForm_isSymplectic D).isNondegenerate
  have htube : ContinuousAt (fun x : D → EuclideanSpace ℝ (Fin 2) ↦ T.tube (z, x)) 0 :=
    (T.tube_contMDiffAt_of_interior hz (mem_ball_self T.radius_pos)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hnear : ∀ᶠ x : D → EuclideanSpace ℝ (Fin 2) in 𝓝 0, (z.2, T.tube (z, x)) ∈ U :=
    (continuousAt_const.prodMk htube).eventually (hU.mem_nhds hz₀)
  have he (x : D → EuclideanSpace ℝ (Fin 2)) : chordFlow A 0 z.2 (T₀.tube (z, x)) = T.tube (z, x) := by
    rw [T.undoHamiltonian_tube A (sphereProductForm_isSymplectic D).isNondegenerate
      (Ioo_subset_Icc_self hz) x,
      chordFlow_trans A (sphereProductForm_isSymplectic D).isNondegenerate, chordFlow_self]
  have hJ : ∀ᶠ x : D → EuclideanSpace ℝ (Fin 2) in 𝓝 0, ∀ v : D → EuclideanSpace ℝ (Fin 2),
      chordFlowPulledStructure A (sphereProductForm_isSymplectic D).isNondegenerate
          (T₀.tube (z, x)) z.2 v =
        (potentialProductStructure D).toEndomorphism (T₀.tube (z, x)) v := by
    filter_upwards [hnear] with x hx
    apply chordFlowPulledStructure_eq_round_at_height A axes hHeight
    rw [he x]
    exact hRound _ hx
  exact fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow_add T T₀ A
    (sphereProductForm_isSymplectic D).isNondegenerate (potentialProductStructure D) ψ hz hψ
    (T.forward_undoHamiltonian_tube_eventually A
      (sphereProductForm_isSymplectic D).isNondegenerate hz 0) hJ

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback
