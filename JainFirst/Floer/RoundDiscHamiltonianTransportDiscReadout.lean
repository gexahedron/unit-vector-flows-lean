module

public import JainFirst.Floer.RoundDiscHamiltonianTransportBrane
public import JainFirst.Floer.RoundDiscHamiltonianTransportResidual
public import JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscHamiltonianTransportResidual
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.Disc
import all JainFirst.NativeInterface.V2.DiscEndpoints

/-! The physical CR readout and raw conformal orbit jets are literally
unchanged by the prescribed target map in the transported inverse frame. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 115000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

local notation "Iℂ" => 𝓘(ℝ, ℂ)

/-- The literal Cauchy–Riemann readout agrees pointwise on the open source
for the prescribed pushforward complex structure. -/
theorem roundDiscHamiltonianTransport_physicalResidual [FiniteDimensional ℝ E] [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)
    (J : SmoothAlmostComplexStructure I M) {u : ℂ → M}
    (hu : ContMDiffOn Iℂ I ∞ u closedDisc) {z : ℂ} (hz : z ∈ openDisc)
    (b : TangentSpace I (u z) ≃L[ℝ] E) :
    roundDiscPhysicalResidual (φ ∘ u) z (roundDiscHamiltonianTransport_frame φ b)
      (roundDiscHamiltonianPushACS φ J) = roundDiscPhysicalResidual u z b J := by
  have h := roundDiscHamiltonianTransport_cartesian φ (roundDiscHamiltonianPushACS φ J) hu hz b
  rw [← roundDiscHamiltonianPushACS_pullback φ J] at h
  exact h

/-- At every closed source point, the transported frame cancels the real
target differential on the actual source tangent. -/
theorem roundDiscHamiltonianTransport_sourceDerivative (φ : M ≃ₘ⟮I, I⟯ M)
    {u : ℂ → M} (hu : ContMDiffOn Iℂ I ∞ u closedDisc)
    {z : ℂ} (hz : z ∈ closedDisc) (b : TangentSpace I (u z) ≃L[ℝ] E)
    (v : TangentSpace Iℂ z) :
    roundDiscHamiltonianTransport_frame φ b (mfderivWithin Iℂ I (φ ∘ u) closedDisc z v) =
      b (mfderivWithin Iℂ I u closedDisc z v) := by
  have hD := mfderiv_comp_mfderivWithin z (φ.mdifferentiable (by simp) (u z))
    ((hu.mdifferentiableOn (by simp)) z hz) (uniqueMDiffOn_closedDisc z hz)
  rw [hD]
  exact roundDiscHamiltonianTransport_frame_read φ b (mfderivWithin Iℂ I u closedDisc z v)

/-- Raw jets of the actual source vector fields are preserved, including
both derivative slots, not just pointwise trace. -/
theorem roundDiscHamiltonianTransport_sourceJet
    (φ : M ≃ₘ⟮I, I⟯ M) {u : ℂ → M} (hu : ContMDiffOn Iℂ I ∞ u closedDisc)
    (b : ∀ z, TangentSpace I (u z) ≃L[ℝ] E) (ξ : ∀ z : ℂ, TangentSpace Iℂ z) :
    EqOn
      (surfaceJet compactDiscNorm closedDisc (fun z ↦
        roundDiscHamiltonianTransport_frame φ (b z) (mfderivWithin Iℂ I (φ ∘ u) closedDisc z (ξ z))))
      (surfaceJet compactDiscNorm closedDisc (fun z ↦ b z (mfderivWithin Iℂ I u closedDisc z (ξ z))))
      closedDisc := by
  have hEq : EqOn (fun z ↦
      roundDiscHamiltonianTransport_frame φ (b z) (mfderivWithin Iℂ I (φ ∘ u) closedDisc z (ξ z)))
      (fun z ↦ b z (mfderivWithin Iℂ I u closedDisc z (ξ z))) closedDisc :=
    fun z hz ↦ roundDiscHamiltonianTransport_sourceDerivative φ hu hz (b z) (ξ z)
  intro z hz
  simp only [surfaceJet, hEq hz, fderivWithin_congr' (𝕜 := ℝ) hEq hz]

end JainFirst.NativeInterface.V2
