module

public import JainFirst.Unconditional.DiscRightInverse.SpatialTubeZeroInverseFrameTransfer
public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
public import JainFirst.Native.NativeDiscFacePreglueMap

/-! In the supplied completed physical section of a proper-stage strip,
the same compact tube bounds the inverse frame at all physical points. -/

@[expose] public noncomputable section

open Manifold Metric Set TauCeti
open scoped ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open JainFirst.NativeInterface.V2 JainFirst.NativeDiscFacePreglue
open _root_.JainFirst.Pairwise JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D

/-- The compact derivative bound at zero on exactly the supplied
reference tube, before choosing a physical longitudinal location. -/
theorem exists_properReferenceZeroInverseFrame_norm_le
    {axes : D → Vec3} {A : StripData (sphereProductForm D)} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ B > (0 : ℝ), ∀ z : ℝ × ℝ, z ∈ Floer.closedStrip →
      ‖C.tube.zeroModelInverseFrame z‖ ≤ B := by
  obtain ⟨r,B,hr,hB,_,e,he,hNorm⟩ :=
    exists_mixedStageCompatibleCoreSpatialCompactTube_radius G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame
  have h0 : (0 : Fibre) ∈ ball (0 : Fibre) r := mem_ball_self hr
  refine ⟨B,hB,fun z hz ↦
    C.tube.norm_zeroModelInverseFrame_le_of_compactTube_eq
      _ C.compactTube_eq B hB.le ?_ z hz⟩
  intro q v
  rw [← he q 0 h0]
  exact (hNorm q 0 h0 v).1

/-- In particular both actual side nodes use the same bound for the
original chart's model inverse. -/
theorem exists_properReferenceZeroInverseFrame_node_bound
    {axes : D → Vec3} {A : StripData (sphereProductForm D)} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ B > (0 : ℝ), ∀ (node : ℝ) (side : Bool),
      ‖C.tube.zeroModelInverseFrame (node,sideTime side)‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := exists_properReferenceZeroInverseFrame_norm_le G φ C
  exact ⟨B,hB,fun node side ↦
    h (node,sideTime side) (by cases side <;> simp [sideTime,Floer.closedStrip])⟩

end JainFirst.Unconditional.DiscRightInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_properReferenceZeroInverseFrame_node_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_properReferenceZeroInverseFrame_node_bound
