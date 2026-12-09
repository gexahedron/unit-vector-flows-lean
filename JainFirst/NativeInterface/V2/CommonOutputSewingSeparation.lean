module

public import JainFirst.NativeInterface.V2.CommonOutputSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification

/-! The first and repaired second charts occupy separated endpoint intervals. -/

open Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

private theorem secondTarget_angle_lower {d : NormalizedDomain 3}
    (hd : d ∈ secondInputSewingChart.target) :
    boundaryCayleyAngle (b - separation / 4) < d.val.angle 2 := by
  let u := secondInputSewingChart.symm d
  have hu : SewingPositive u := by
    have h := secondInputSewingChart.map_target hd
    rwa [secondInputSewingChart_source] at h
  rw [← secondInputSewingChart.right_inv hd, secondInputSewingChart_apply_of_positive u hu,
    secondInputParent_movingAngle]
  apply strictMono_boundaryCayleyAngle
  let r := secondInputSewingRadius u
  let hr := secondInputSewingRadius_pos u hu
  let s := secondInputDilation r hr
  have hs : s < 1 / 16 := secondInputSewingRadius_dilation u hu
  have hpos : 0 < s := secondInputDilation_pos r hr
  have hq : secondInputNormalizedScale r hr < 1 / 4 := by
    change s / (1 + s) < 1 / 4
    apply (div_lt_iff₀ (by linarith : 0 < 1 + s)).2
    linarith
  have h := mul_lt_mul_of_pos_right hq separation_pos
  change b - separation / 4 < b - secondInputNormalizedScale r hr * separation
  linarith

/-- The two genuine chart targets have disjoint closures inside the
normalized four-pointed moduli interval. -/
theorem firstSecondSewingChart_closureTargets_disjoint :
    Disjoint (closure oneNodeSewingChart.target) (closure secondInputSewingChart.target) := by
  have hleft : closure oneNodeSewingChart.target ⊆
      {d : NormalizedDomain 3 | d.val.angle 2 ≤ boundaryCayleyAngle (movingMark (1 / 4))} :=
    closure_minimal (fun d hd ↦ by
      change d.val.angle 2 ≤ boundaryCayleyAngle (movingMark (1 / 4))
      exact le_of_lt (show d.val.angle 2 < boundaryCayleyAngle (movingMark (1 / 4)) from hd))
      (isClosed_le continuous_normalized_angle_two continuous_const)
  have hright : closure secondInputSewingChart.target ⊆
      {d : NormalizedDomain 3 | boundaryCayleyAngle (b - separation / 4) ≤ d.val.angle 2} :=
    closure_minimal (fun _ hd ↦ (secondTarget_angle_lower hd).le)
      (isClosed_le continuous_const continuous_normalized_angle_two)
  have hgap : boundaryCayleyAngle (movingMark (1 / 4)) < boundaryCayleyAngle (b - separation / 4) := by
    apply strictMono_boundaryCayleyAngle
    unfold movingMark separation
    linarith [a_lt_b]
  rw [Set.disjoint_left]
  intro d hd1 hd2
  exact (not_le_of_gt hgap) ((hright hd2).trans (hleft hd1))

theorem firstSecondSewingChart_targets_disjoint :
    Disjoint oneNodeSewingChart.target secondInputSewingChart.target :=
  firstSecondSewingChart_closureTargets_disjoint.mono subset_closure subset_closure

end JainFirst.NativeInterface.V2.CommonOutputSewing
