module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopInterior
public import JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCarrier

/-! Both physical top mark-collision limits occur at the top critical point. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open Incidence HighUnary MiddleUnary TopUnary FirstUnaryStrings

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

private def reciprocalPhase (r : ℝ) : ℂ :=
  (((1 - r ^ 2) / (1 + r ^ 2) : ℝ) : ℂ) + (((2 * r) / (1 + r ^ 2) : ℝ) : ℂ) * Complex.I

private theorem continuous_reciprocalPhase : Continuous reciprocalPhase := by
  have hn : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r ↦ by positivity
  have hRe : Continuous (fun r : ℝ ↦ (1 - r ^ 2) / (1 + r ^ 2)) :=
    (continuous_const.sub (continuous_id.pow 2)).div (continuous_const.add (continuous_id.pow 2)) hn
  have hIm : Continuous (fun r : ℝ ↦ (2 * r) / (1 + r ^ 2)) :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2)) hn
  exact (Complex.continuous_ofReal.comp hRe).add ((Complex.continuous_ofReal.comp hIm).mul continuous_const)

private theorem reciprocalPhase_eq (s : ℝ) (hs : s ≠ 0) :
    reciprocalPhase s⁻¹ = (sourcePhase s : ℂ) := by
  have hd : (1 : ℝ) + (s⁻¹)^2 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [reciprocalPhase, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    change (1 - (s⁻¹)^2) / (1 + (s⁻¹)^2) = (s^2 - 1) / (s^2 + 1)
    field_simp [hs, (phaseDen_pos s).ne', hd]
  · simp only [reciprocalPhase, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
    change (2 * s⁻¹) / (1 + (s⁻¹)^2) = (2 * s) / (s^2 + 1)
    field_simp [hs, (phaseDen_pos s).ne', hd]

private theorem sourcePhase_tendsto_one_of_inv {l : Filter ℝ}
    (h : Tendsto (fun s : ℝ ↦ s⁻¹) l (𝓝 0)) (hn : ∀ᶠ s in l, s ≠ 0) :
    Tendsto sourcePhase l (𝓝 1) := by
  apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2
  have hs : Tendsto (fun s : ℝ ↦ reciprocalPhase s⁻¹) l (𝓝 (reciprocalPhase 0)) :=
    continuous_reciprocalPhase.continuousAt.tendsto.comp h
  rw [show reciprocalPhase 0 = (1 : ℂ) by norm_num [reciprocalPhase]] at hs
  exact hs.congr' (hn.mono reciprocalPhase_eq)

theorem sourcePhase_tendsto_top_collision_left : Tendsto sourcePhase atBot (𝓝 1) :=
  sourcePhase_tendsto_one_of_inv tendsto_inv_atBot_zero
    ((eventually_lt_atBot (0 : ℝ)).mono fun _ h ↦ h.ne)

theorem sourcePhase_tendsto_top_collision_right : Tendsto sourcePhase atTop (𝓝 1) :=
  sourcePhase_tendsto_one_of_inv tendsto_inv_atTop_zero
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')

private theorem continuous_basedBoundary (i : Fin 3) (p : TrineLevel) :
    Continuous (basedBoundary i p) := by
  let a := (triangleRotatedReference i (basedRotation i p)).map.val
  let w (z : Circle) : closedDisc := ⟨z.val, sphere_subset_closedBall z.property⟩
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  apply continuous_induced_rng.2
  refine (a.closedMap.continuous.comp hw).congr fun z ↦ ?_
  exact (congrArg Subtype.val (basedBoundary_eval i p z)).symm

private theorem upperOrbit_output_phase (i : Fin 3) (s : ℝ) :
    (upperOrbit i s).eval 0 = basedBoundary i p₃ (sourcePhase s) := by
  let q := triangleTwoMarkedOrbit i p₃ (HighUnary.phaseMark s)
  have he := secondEvaluation_eq_based i p₃ q
  rw [triangleTwoMarkedFibreEquiv_orbit] at he
  change DiscModuli.eval 1 q.val = basedBoundary i p₃ (sourcePhase s) at he
  change DiscModuli.eval 0 (swapOrbit q.val) = _
  rw [swapOrbit_eval]
  exact he

/-- Both actual marks approach the top at either physical collision end. -/
theorem upperOrbit_output_tendsto_top_collision (i : Fin 3) :
    Tendsto (fun s ↦ (upperOrbit i s).eval 0) atBot (𝓝 p₃) ∧
    Tendsto (fun s ↦ (upperOrbit i s).eval 0) atTop (𝓝 p₃) := by
  have h := (continuous_basedBoundary i p₃).continuousAt (x := (1 : Circle)).tendsto
  rw [basedBoundary_one] at h
  constructor
  · exact (h.comp sourcePhase_tendsto_top_collision_left).congr fun s ↦ (upperOrbit_output_phase i s).symm
  · exact (h.comp sourcePhase_tendsto_top_collision_right).congr fun s ↦ (upperOrbit_output_phase i s).symm

/-- At both collision limits the actual backward sections converge in the
compact-open topology to the stationary section at the top critical point. -/
theorem upperOrbit_outputRay_tendsto_top_collision (i : Fin 3) :
    Tendsto (fun s ↦ AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ)) ((upperOrbit i s).eval 0))
      atBot (𝓝 (AdaptiveMinimum.adaptiveRay (Iic 0) p₃)) ∧
    Tendsto (fun s ↦ AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ)) ((upperOrbit i s).eval 0))
      atTop (𝓝 (AdaptiveMinimum.adaptiveRay (Iic 0) p₃)) := by
  have hc := (AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ))).continuous.continuousAt (x := p₃).tendsto
  exact ⟨hc.comp (upperOrbit_output_tendsto_top_collision i).1, hc.comp (upperOrbit_output_tendsto_top_collision i).2⟩

/-- The physical one-marked bead under the merging top marks. -/
def topCollisionDisc (i : Fin 3) : TriangleNullaryCarrier.OneMarkedDisc (trineDiagonalBasis i) :=
  triangleRotatedReference i (basedRotation i p₃)

theorem topCollisionDisc_eval (i : Fin 3) :
    (topCollisionDisc i).map.val.eval ((topCollisionDisc i).mark 0) = p₃ := by
  have hm : (topCollisionDisc i).mark 0 = (⟨1, by simp [discBoundary]⟩ : discBoundary) :=
    Subtype.ext (triangleRotatedReference_mark i (basedRotation i p₃))
  rw [hm]
  exact (basedBoundary_eval i p₃ 1).symm.trans (basedBoundary_one i p₃)

private theorem top_ne_min : p₃ ≠ p₀ := by
  intro he
  have ht := congrArg trineShearMorseFunction he
  rw [MorseCarriers.trineShearMorsePoint_value, MorseCarriers.trineShearMorsePoint_value] at ht
  norm_num at ht

/-- The retained top-based bead cannot be the actual fixed nullary bead
under any biholomorphic marked reparametrization. -/
theorem topCollisionDisc_no_nullary_reparam (i : Fin 3)
    (u : TriangleNullaryCarrier.Raw (trineDiagonalBasis i)) :
    ¬ (topCollisionDisc i).Reparametrized u.disc := by
  intro h
  have he := congrArg (DiscModuli.eval (J := triangleProductStructure) 0) (Quotient.sound h)
  change (topCollisionDisc i).map.val.eval ((topCollisionDisc i).mark 0) =
    u.disc.map.val.eval (u.disc.mark 0) at he
  rw [topCollisionDisc_eval, u.eval_first, ← trineShearMorsePoint_zero] at he
  exact top_ne_min he

/-- A finite segment of the same complete field cannot repair the mismatch
between the physical top collision and the fixed minimum nullary mark. -/
theorem topCollisionDisc_no_nullary_attachment (i : Fin 3)
    (u : TriangleNullaryCarrier.Raw (trineDiagonalBasis i)) (t : ℝ) :
    trineAdaptiveField_adapted.flow t ((topCollisionDisc i).map.val.eval ((topCollisionDisc i).mark 0)) ≠
      u.disc.map.val.eval (u.disc.mark 0) := by
  rw [topCollisionDisc_eval, u.eval_first, ← trineShearMorsePoint_zero,
    trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 3)]
  exact top_ne_min

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
