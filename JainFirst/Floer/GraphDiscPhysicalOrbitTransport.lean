module

public import JainFirst.Floer.GraphDiscPhysicalOrbit
public import JainFirst.Floer.GraphDiscRegroupSection
public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.GraphDiscPhysicalOrbit
import all JainFirst.Floer.GraphDiscRegroupSection
import all JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The genuine physical conformal source velocities commute with target
diffeomorphisms and literal raw-jet coordinate regroupings. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M]
  [MetricSpace N] [ChartedSpace K N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Regrouping the literal original completed source carries the actual
physical marked-source velocity through the inverse target differential. -/
theorem graphDiscRegroupPhysicalOrbit (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (P : ℂ → Submodule ℝ F) (u : ℂ → N)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u closedDisc)
    (b : ∀ z, TangentSpace I' (u z) ≃L[ℝ] F) (x : W(P)) (v : ℂ → ℂ)
    (hx : GraphDiscPhysicalOrbit P u b x v) :
    GraphDiscPhysicalOrbit (graphDiscRegroupPlanes R P) (φ.symm ∘ u)
      (fun z ↦ graphDiscRegroupFrame R φ (u z) (b z))
      ((graphDiscRegroupDomain R P).symm x) v := by
  obtain ⟨ξ, hξ, hraw, hphys⟩ := hx
  let L := R.toContinuousLinearEquiv
  let G := graphDiscRegroupDomain (p := p) R P
  let y := G.symm x
  refine ⟨L.symm ∘ ξ, L.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ, ?_, ?_⟩
  · have h := compactDiscRawSlotMapLp_represented L.symm.toContinuousLinearMap x.val hξ hraw
    have hv : (G y).val = compactDiscRawSlotMapLp L.toContinuousLinearMap y.val := rfl
    rw [G.apply_symm_apply] at hv
    rw [hv, compactDiscRawSlotMapLp_symm_left] at h
    exact h
  · intro z hz
    have hn : closedDisc ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have hd := (hu.contMDiffAt hn).mdifferentiableAt (by simp)
    let e := φ.symm.mfderivToContinuousLinearEquiv (by simp) (u z)
    have hD (w : TangentSpace 𝓘(ℝ, ℂ) z) :
        mfderivWithin 𝓘(ℝ, ℂ) I (φ.symm ∘ u) closedDisc z w =
          e (mfderivWithin 𝓘(ℝ, ℂ) I' u closedDisc z w) := by
      simp only [mfderivWithin_of_mem_nhds hn]
      rw [mfderiv_comp z (φ.symm.contMDiff.mdifferentiableAt (by simp)) hd]
      rfl
    rw [hD]
    change R.symm (ξ z) = R.symm (b z (e.symm (e _)))
    rw [e.symm_apply_apply, hphys z hz]

section Target

variable {H' N' : Type} [TopologicalSpace H'] {I'' : ModelWithCorners ℝ E H'}
  [MetricSpace N'] [ChartedSpace H' N']

/-- A target diffeomorphism preserves the same raw conformal orbit when
the physical frame is read by its actual inverse differential. -/
theorem graphDiscTargetPhysicalOrbit (φ : M ≃ₘ⟮I, I''⟯ N')
    (P : ℂ → Submodule ℝ E) (u : ℂ → M)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u closedDisc)
    (b : ∀ z, TangentSpace I (u z) ≃L[ℝ] E) (x : W(P)) (v : ℂ → ℂ)
    (hx : GraphDiscPhysicalOrbit P u b x v) :
    GraphDiscPhysicalOrbit P (φ ∘ u)
      (fun z ↦ roundDiscHamiltonianTransport_frame φ (b z)) x v := by
  obtain ⟨ξ, hξ, hraw, hphys⟩ := hx
  refine ⟨ξ, hξ, hraw, ?_⟩
  intro z hz
  have hn : closedDisc ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hd := (hu.contMDiffAt hn).mdifferentiableAt (by simp)
  rw [hphys z hz, mfderivWithin_of_mem_nhds hn,
    mfderivWithin_of_mem_nhds hn,
    mfderiv_comp z (φ.contMDiff.mdifferentiableAt (by simp)) hd]
  exact (roundDiscHamiltonianTransport_frame_read φ (b z) _).symm

end Target

end JainFirst.NativeInterface.V2
