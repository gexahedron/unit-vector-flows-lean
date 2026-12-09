module

public import JainFirst.NativeInterface.PolygonBoundaryBodyPatch
public import JainFirst.NativeInterface.PolygonInteriorPatch

/-! Actual physical neighborhoods with compact closure inside a prescribed
local body-frame region. -/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer

variable {n : ℕ} {d : Domain n} {i : Fin (n+1)}

private theorem exists_compactClosure_ball_of_mem_nhds {z : ℂ} {S : Set ℂ}
    (hS : S ∈ 𝓝 z) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ S := by
  obtain ⟨ε,hε,hεS⟩ := Metric.mem_nhds_iff.mp hS
  have hcl : closure (ball z (ε/2)) ⊆ closedBall z (ε/2) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  exact ⟨ball z (ε/2),isOpen_ball,mem_ball_self (half_pos hε),
    (isCompact_closedBall z (ε/2)).of_isClosed_subset isClosed_closure hcl,
    hcl.trans ((closedBall_subset_ball (half_lt_self hε)).trans hεS)⟩

/-- The actual inverse chart is continuous at every original surface
point, so a frame neighborhood gives an ambient physical chart cover. -/
theorem BoundaryPatch.exists_physical_frameWindow (P : BoundaryPatch d i)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {z : ℂ}
    (hz : z ∈ d.surface) (hzP : z ∈ P.physicalWindow) (hWz : P.inverse z ∈ W) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ IsCompact (closure U) ∧
      closure U ⊆ P.physicalWindow ∧ MapsTo P.inverse (closure U) W := by
  have hzM : P.inverse z ∈ P.modelWindow := by
    change P.halfPlaneCoord (P.inverse z) ∈ ball (P.anchor : ℂ) P.radius
    rwa [P.halfPlaneCoord_inverse]
  have hN : P.inverse ⁻¹' (W ∩ P.modelWindow) ∈ 𝓝 z :=
    (P.inverse_contDiffAt hz).continuousAt.preimage_mem_nhds
      ((hW.inter P.isOpen_modelWindow).mem_nhds ⟨hWz,hzM⟩)
  obtain ⟨U,hU,hzU,hK,hSub⟩ := exists_compactClosure_ball_of_mem_nhds hN
  refine ⟨U,hU,hzU,hK,?_,fun w hw ↦ (hSub hw).1⟩
  intro w hw
  have hm := (hSub hw).2
  change P.halfPlaneCoord (P.inverse w) ∈ ball (P.anchor : ℂ) P.radius at hm
  rwa [P.halfPlaneCoord_inverse] at hm

/-- The affine interior inverse gives physical neighborhoods whose whole
compact closure remains inside the open disc and the chosen frame. -/
theorem InteriorPatch.exists_physical_frameWindow (P : InteriorPatch)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {z : ℂ}
    (hzP : z ∈ P.physical) (hWz : P.chart.symm z ∈ W) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ IsCompact (closure U) ∧
      closure U ⊆ (P.physical : Set ℂ) ∧ MapsTo P.chart.symm (closure U) W := by
  have hN : (P.physical : Set ℂ) ∩ P.chart.symm ⁻¹' W ∈ 𝓝 z :=
    (P.physical.isOpen.inter (hW.preimage P.chart.symm.continuous)).mem_nhds ⟨hzP,hWz⟩
  obtain ⟨U,hU,hzU,hK,hSub⟩ := exists_compactClosure_ball_of_mem_nhds hN
  exact ⟨U,hU,hzU,hK,fun w hw ↦ (hSub hw).1,fun w hw ↦ (hSub hw).2⟩

end JainFirst.NativeInterface.PolygonBodyLocalization
