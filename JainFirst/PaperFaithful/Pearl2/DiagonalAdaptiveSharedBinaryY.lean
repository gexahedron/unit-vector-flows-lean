module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryInputRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryInputRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase

/-! Both ordered top cuts and the minimum cut solve one generator-independent binary equation. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryCarrier MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2430000
set_option maxRecDepth 1200

local notation "p" k => trineShearMorsePoint k
local notation "Φ" => trineAdaptiveField_adapted.flow

/-- The input equations are chosen by their ordered flag, before any generators. -/
@[expose] def sharedBinaryCoefficient (j : Fin 2) : ℝ := if j = 0 then 1 else -1

theorem sharedBinaryCoefficient_ne (j : Fin 2) : sharedBinaryCoefficient j ≠ 0 := by
  fin_cases j <;> norm_num [sharedBinaryCoefficient]

theorem sharedBinaryCoefficient_opposite {j k : Fin 2} (h : j ≠ k) :
    sharedBinaryCoefficient j = -sharedBinaryCoefficient k := by
  fin_cases j <;> fin_cases k <;> norm_num at h <;> norm_num [sharedBinaryCoefficient]

structure SharedBinaryY (x : Fin 2 → Fin 4) (z : Fin 4) where
  node : TrineLevel
  output : BackwardEdge trineAdaptiveField node (p z)
  input (j : Fin 2) : SharedBinaryInputRay (sharedBinaryCoefficient j) node (p (x j))

private theorem flow_critical (k : Fin 4) (t : ℝ) : Φ t (p k) = p k :=
  trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical k) t

private theorem critical_tendsto (k : Fin 4) (l : Filter ℝ) : Tendsto (fun t ↦ Φ t (p k)) l (𝓝 (p k)) :=
  tendsto_const_nhds.congr (fun t ↦ (flow_critical k t).symm)

private theorem root_ext {x : Fin 2 → Fin 4} {z : Fin 4} {u v : SharedBinaryY x z}
    (h : u.node = v.node) : u = v := by
  obtain ⟨a, out, inp⟩ := u
  obtain ⟨b, out', inp'⟩ := v
  change a = b at h
  subst b
  have hi : inp = inp' := funext fun j ↦ SharedBinaryInputRay.eq_of_same_node _ _
  rw [hi, HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic out out']

def sharedMinimumY : SharedBinaryY ![0, 0] 0 where
  node := p 0
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0) (critical_tendsto 0 atBot)
  input j := by
    have hj : (![0, 0] : Fin 2 → Fin 4) j = 0 := by fin_cases j <;> rfl
    rw [hj]
    have hs : (p 0) ∈ (Φ).stableSet (p 0) := Flow.mem_stableSet.2 (critical_tendsto 0 atTop)
    let a := sharedBinaryCoefficient j
    let ray := SharedBinaryInputRay.ofStable (a := a) (p 0) hs
    exact cast (congrArg (fun q ↦ SharedBinaryInputRay a q (p 0)) (sharedBinaryMove_minimum a)) ray

theorem sharedMinimumY_unique (u : SharedBinaryY ![0, 0] 0) : u = sharedMinimumY := by
  apply root_ext
  have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
    isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rw [trineAdaptive_same_unstable, unstableSet_minimum, mem_singleton_iff] at h
  exact h

/-- The unchanged minimum input curve is literally stationary under both ordered equations. -/
theorem sharedMinimumY_input_curve (j : Fin 2) (t : Ici (0 : ℝ)) :
    (sharedMinimumY.input j).curve t = p 0 := by
  let a := sharedBinaryCoefficient j
  have he := (sharedMinimumY.input j).eqOn_flow t.property
  rw [extendCurve_apply _ _ t.property] at he
  change (sharedMinimumY.input j).curve t = sharedBinaryInputFamily a t.val ((sharedBinaryMove a).symm (p 0)) at he
  have hi : (sharedBinaryMove a).symm (p 0) = p 0 :=
    (sharedBinaryMove_inverse a _).trans (sharedBinaryMove_minimum (-a))
  have hf : sharedBinaryInputFamily a t.val (p 0) = p 0 := by
    change sharedBinaryMove (a * topCommonTimeCut t.val) (Φ t.val (p 0)) = p 0
    rw [flow_critical, sharedBinaryMove_minimum]
  calc
    _ = sharedBinaryInputFamily a t.val ((sharedBinaryMove a).symm (p 0)) := he
    _ = sharedBinaryInputFamily a t.val (p 0) := congrArg (sharedBinaryInputFamily a t.val) hi
    _ = _ := hf

/-- The generator tuple for each choice of the exterior top input flag. -/
@[expose] def sharedTopBinaryInputs (exterior j : Fin 2) : Fin 4 := if j = exterior then 3 else 0

def sharedTopBinaryY (exterior : Fin 2) : SharedBinaryY (sharedTopBinaryInputs exterior) 3 where
  node := sharedBinaryRoot (sharedBinaryCoefficient exterior)
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (sharedBinaryRoot_top_unstable _))
  input j := by
    by_cases h : j = exterior
    · subst j
      rw [sharedTopBinaryInputs, ite_eq_left rfl]
      exact SharedBinaryInputRay.ofStable _ (Flow.mem_stableSet.2 (critical_tendsto 3 atTop))
    · rw [sharedTopBinaryInputs, ite_eq_right h]
      apply SharedBinaryInputRay.atNode
      rw [sharedBinaryCoefficient_opposite h]
      exact sharedBinaryRoot_opposite_input _ (sharedBinaryCoefficient_ne exterior)

/-- The exterior top input forces the distinct root associated to its flag. -/
theorem sharedTopBinaryY_node (exterior : Fin 2) (u : SharedBinaryY (sharedTopBinaryInputs exterior) 3) :
    u.node = sharedBinaryRoot (sharedBinaryCoefficient exterior) := by
  let a := sharedBinaryCoefficient exterior
  have hs := (u.input exterior).original_stable
  rw [sharedTopBinaryInputs, ite_eq_left rfl] at hs
  have hp := input_start_eq_top ((trineAdaptive_same_stable 3 _).1 hs)
  let e := sharedBinaryMove a
  exact (e.apply_symm_apply u.node).symm.trans (congrArg e hp)

theorem sharedTopBinaryY_unique (exterior : Fin 2) (u : SharedBinaryY (sharedTopBinaryInputs exterior) 3) :
    u = sharedTopBinaryY exterior :=
  root_ext (sharedTopBinaryY_node exterior u)

theorem sharedTopBinaryY_node_ne : (sharedTopBinaryY 0).node ≠ (sharedTopBinaryY 1).node := by
  intro h
  have hh := sharedBinaryRoot_injective h
  norm_num [sharedBinaryCoefficient] at hh

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
