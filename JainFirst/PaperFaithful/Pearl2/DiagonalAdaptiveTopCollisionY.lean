module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryRay
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-! The actual zero-disc Y at the top collision, in both ordered input slots. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

theorem zero_mem_input_ray : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl

/-- The additional physical forward edge of the trivalent constant root. -/
structure TopCollisionInputRay (node : TrineLevel) where
  curve : Ici (0 : ℝ) → TrineLevel
  nodeValue : curve ⟨0, zero_mem_input_ray⟩ = node
  solves (t : ℝ) (_ht : t ∈ Ici (0 : ℝ)) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 (extendCurve zero_mem_input_ray curve) (Ici 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (topAttachmentField t (extendCurve zero_mem_input_ray curve t)))
  endLimit : Tendsto (extendCurve zero_mem_input_ray curve) atTop (𝓝 p₀)

def topCollisionInputRay : TopCollisionInputRay p₃ where
  curve t := topAttachmentCurve t.val
  nodeValue := topAttachmentCurve_left 0 (by norm_num)
  solves t ht := by
    have he : extendCurve zero_mem_input_ray (fun r : Ici (0 : ℝ) ↦ topAttachmentCurve r.val) t =
        topAttachmentCurve t := extendCurve_apply zero_mem_input_ray _ ht
    apply ((topAttachmentCurve_solves t).hasMFDerivWithinAt.congr_mono
      (fun _ hu ↦ extendCurve_apply _ _ hu) he (subset_rfl : Ici (0 : ℝ) ⊆ Ici 0)).congr_mfderiv
    rw [he]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  endLimit := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h0 : t ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith only [ht])
    rw [extendCurve_apply _ _ h0]
    exact (topAttachmentCurve_right t (by linarith only [ht])).symm)

private theorem forward_lift {γ : ℝ → TrineLevel}
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 γ (Ici 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (topAttachmentField t (γ t)))) :
    IsMIntegralCurveOn (fun t ↦ (t, γ t)) (timeDependentSuspensionField topAttachmentField) (Ici 0) := by
  intro t ht
  have hclock : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u) (Ici 0) t (1 : ℝ →L[ℝ] ℝ) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).hasMFDerivWithinAt
  exact (hclock.prodMk (hγ t ht)).congr_mfderiv
    (ContinuousLinearMap.ext fun u ↦ Prod.ext (mul_one (M := ℝ) u).symm rfl)

theorem topCollisionInputRay_unique (a : TopCollisionInputRay p₃) : a = topCollisionInputRay := by
  let γ := extendCurve zero_mem_input_ray a.curve
  have ha := forward_lift a.solves
  have hb := forward_lift (fun t _ ↦ (topAttachmentCurve_solves t).hasMFDerivWithinAt)
  have h₀ : γ 0 = topAttachmentCurve 0 :=
    (extendCurve_apply _ _ zero_mem_input_ray).trans
      (a.nodeValue.trans (topAttachmentCurve_left 0 (by norm_num)).symm)
  have he := ha.eqOn_of_isPreconnected hb isPreconnected_Ici zero_mem_input_ray
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField (topAttachmentField_smooth.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl h₀)
  have hc : a.curve = topCollisionInputRay.curve := by
    funext t
    have h := congrArg Prod.snd (he t.property)
    change extendCurve zero_mem_input_ray a.curve t.val = topAttachmentCurve t.val at h
    rw [extendCurve_apply _ _ t.property] at h
    exact h
  have hsame {u v : TopCollisionInputRay p₃} (h : u.curve = v.curve) : u = v := by
    cases u
    cases v
    cases h
    rfl
  exact hsame hc

/-- A physical zero-disc solution of the three equations at the top
curvature insertion. The old external equations use the original field. -/
structure TopCollisionBinaryY where
  node : TrineLevel
  inserted : TopCollisionInputRay node
  input : ForwardEdge trineAdaptiveField node p₃
  output : BackwardEdge trineAdaptiveField node p₃

theorem TopCollisionBinaryY.node_eq (a : TopCollisionBinaryY) : a.node = p₃ :=
  input_start_eq_top ((trineAdaptive_same_stable 3 a.node).1
    (Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
      isPreconnected_Ici a.input (Ici_mem_atTop 0))))

private theorem top_constant_limit (l : Filter ℝ) : Tendsto (fun t ↦ Φ t p₃) l (𝓝 p₃) :=
  tendsto_const_nhds.congr (fun t ↦ (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
    (trineShearMorsePoint_critical 3) t).symm)

def topCollisionBinaryY : TopCollisionBinaryY where
  node := p₃
  inserted := topCollisionInputRay
  input := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0) (top_constant_limit atTop)
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0) (top_constant_limit atBot)

theorem topCollisionBinaryY_unique (a : TopCollisionBinaryY) : a = topCollisionBinaryY := by
  have h := a.node_eq
  obtain ⟨q, g, x, z⟩ := a
  change q = p₃ at h
  subst q
  rw [topCollisionInputRay_unique g,
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Ici x topCollisionBinaryY.input,
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic z topCollisionBinaryY.output]
  rfl

theorem topCollisionBinaryY_card : Nat.card TopCollisionBinaryY = 1 := by
  let : Unique TopCollisionBinaryY := ⟨⟨topCollisionBinaryY⟩, topCollisionBinaryY_unique⟩
  exact Nat.card_unique

def topCollisionBinaryInputs (upper : Bool) (j : Fin 2) : Fin 4 :=
  if j = nodeSlot upper then 0 else 3

def TopCollisionBinaryY.orderedRays (a : TopCollisionBinaryY) (upper : Bool) (j : Fin 2) :
    Ici (0 : ℝ) → TrineLevel :=
  if j = nodeSlot upper then a.inserted.curve else a.input.curve

theorem topCollisionBinaryY_inserted_ray (a : TopCollisionBinaryY) (upper : Bool) :
    a.orderedRays upper (nodeSlot upper) = fun t ↦ topAttachmentCurve t.val := by
  rw [topCollisionBinaryY_unique a]
  simp [TopCollisionBinaryY.orderedRays, topCollisionBinaryY, topCollisionInputRay]

theorem topCollisionBinaryY_root_eval (a : TopCollisionBinaryY) (i : Fin 3) (upper : Bool) :
    a.node = (topCollisionTarget i upper).tree.eval :=
  a.node_eq.trans (topCollisionTarget_eval i upper).1.symm

theorem topCollisionBinaryY_external_rays (a : TopCollisionBinaryY) (i : Fin 3) (upper : Bool) :
    (∀ j : Fin 2, j ≠ nodeSlot upper →
      a.orderedRays upper j = fun t ↦ adaptiveRay (Ici 0) (topCollisionTarget i upper).tree.eval t) ∧
    a.output.curve = fun t ↦ adaptiveRay (Iic 0) (topCollisionTarget i upper).tree.eval t := by
  rw [topCollisionBinaryY_unique a, (topCollisionTarget_eval i upper).1]
  refine ⟨fun j hj ↦ ?_, rfl⟩
  rw [TopCollisionBinaryY.orderedRays, ite_eq_right hj]
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
