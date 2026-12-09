module

public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
public import JainFirst.Floer.Disc
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.Disc

/-! Read the actual transported CR equation in the inverse physical target
frame. The literal residual, and hence its native state derivative, do not
change in the old source coordinates. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

variable {E H H' M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E H'}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The actual smooth-state residual is preserved under composition with the
prescribed target diffeomorphism and readout by its inverse differential. -/
theorem roundDiscHamiltonianTransport_cartesian
    (φ : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N)
    {u : ℂ → M} (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u closedDisc) {z : ℂ} (hz : z ∈ openDisc)
    (B : TangentSpace I (u z) ≃L[ℝ] E) :
    let ℓ := tangentSpaceCastModel 𝓘(ℝ, ℂ) z
    let d := mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc z
    let d' : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I' (φ (u z)) :=
      mfderivWithin 𝓘(ℝ, ℂ) I' (φ ∘ u) closedDisc z
    roundDiscHamiltonianTransport_frame φ B (d' (ℓ.symm Complex.I) - J (φ (u z)) (d' (ℓ.symm 1))) =
      B (d (ℓ.symm Complex.I) - SmoothAlmostComplexStructure.pullback φ J (u z) (d (ℓ.symm 1))) := by
  have hN : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hu' := ((hu z (ball_subset_closedBall hz)).contMDiffAt hN).mdifferentiableAt (by simp)
  have hφ := (φ.mdifferentiable (by simp)) (u z)
  let ℓ := tangentSpaceCastModel 𝓘(ℝ, ℂ) z
  let d := mfderiv 𝓘(ℝ, ℂ) I u z
  let b := mfderiv I I' φ (u z)
  dsimp only
  rw [mfderivWithin_of_mem_nhds hN, mfderivWithin_of_mem_nhds hN, mfderiv_comp z hφ hu']
  change roundDiscHamiltonianTransport_frame φ B
    (b (d (ℓ.symm Complex.I)) - J (φ (u z)) (b (d (ℓ.symm 1)))) = _
  have hJ : b (SmoothAlmostComplexStructure.pullback φ J (u z) (d (ℓ.symm 1))) =
      J (φ (u z)) (b (d (ℓ.symm 1))) :=
    SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _
  rw [← hJ, ← b.map_sub]
  exact roundDiscHamiltonianTransport_frame_read φ B _

end JainFirst.NativeInterface.V2
