module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

/-! The literal collision ray maps are solutions for the chosen replacement field. -/

public noncomputable section

open Filter Set TauCeti
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "Ψ" => trineShearMorseField_adapted.flow

private theorem adaptive_const_at_minimum (F : Filter ℝ) : Tendsto (fun t : ℝ ↦ Φ t p₀) F (𝓝 p₀) :=
  tendsto_const_nhds.congr (fun t ↦
    (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t).symm)

private theorem same_stationary_backward {q : TrineLevel} (hq : q = p₀)
    (a : BackwardEdge trineShearMorseField q p₀) :
    ∃ b : BackwardEdge trineAdaptiveField q p₀, b.curve = a.curve := by
  subst q
  let b : BackwardEdge trineAdaptiveField p₀ p₀ :=
    HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0) (adaptive_const_at_minimum atBot)
  refine ⟨b, funext fun t ↦ ?_⟩
  have ha := HalfTrajectory.eqOn_flow trineShearMorseField_adapted isPreconnected_Iic a t.property
  have hb := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted isPreconnected_Iic b t.property
  rw [extendCurve_apply _ _ t.property] at ha hb
  exact (hb.trans (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0) t.val)).trans
    (ha.trans (trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0) t.val)).symm

private theorem same_stationary_forward {q : TrineLevel} (hq : q = p₀)
    (a : ForwardEdge trineShearMorseField q p₀) :
    ∃ b : ForwardEdge trineAdaptiveField q p₀, b.curve = a.curve := by
  subst q
  let b : ForwardEdge trineAdaptiveField p₀ p₀ :=
    HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0) (adaptive_const_at_minimum atTop)
  refine ⟨b, funext fun t ↦ ?_⟩
  have ha := HalfTrajectory.eqOn_flow trineShearMorseField_adapted isPreconnected_Ici a t.property
  have hb := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted isPreconnected_Ici b t.property
  rw [extendCurve_apply _ _ t.property] at ha hb
  exact (hb.trans (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0) t.val)).trans
    (ha.trans (trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0) t.val)).symm

/-- Every selected nullary representative retains its whole output map. -/
theorem nullary_output_shared {B : IntegralTrineRelativeSecondHomology} (a : TriangleNullaryCarrier.Raw B) :
    ∃ b : BackwardEdge trineAdaptiveField (a.disc.map.val.eval (a.disc.mark 0)) p₀,
      b.curve = a.output.curve :=
  same_stationary_backward (a.eval_first.trans trineShearMorsePoint_zero.symm) a.output

/-- All three literal minimum Y-ray maps solve the new field at the same ordered nodes. -/
theorem minimumY_rays_shared (a : MinimumY) :
    (∃ b : BackwardEdge trineAdaptiveField a.node p₀, b.curve = a.output.curve) ∧
      ∀ j : Fin 2, ∃ b : ForwardEdge trineAdaptiveField a.node p₀, b.curve = (a.input j).curve :=
  ⟨same_stationary_backward a.node_eq_minimum a.output,
    fun j ↦ same_stationary_forward a.node_eq_minimum (a.input j)⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
